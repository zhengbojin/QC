/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaStructure
import QC.Shor

/-!
# QC：一次选择机器的 κ⃗ 恰为 1，以及 Shor 过程的机器识别

本文件把"一次选择"具体化为一台满足 ACC₀-CBTM 四公理的机器 `oneMachine`，机检它的
选择层数（κ⃗）**恰好为 1**，并把 Shor 求阶过程的概率内容（`Shor.ShorOneChoice`）
识别为这台机器"一次运行 + 确定性后处理"的并列结论。

## 主要内容

**第 1 级：构造一次选择机器。**
* `sym q b`：带虚部标记的符号 `(q, b)`；
* `oneTape` / `oneCfg`：只在读写头格位 `0` 带虚部 `true` 的初始带与初始格局；
* `oneNext`：后继关系——读到虚部 `1` 时分裂为两个相异后继（把读写头格位写成实部
  `0` / `1`、虚部清零），读到虚部 `0` 时唯一后继（写回实部、虚部清零）；
* `oneMachine`：验证 `trigger` / `quiet` / `frame` / `project` 四公理得到的机器。

**第 2 级：κ⃗ ≥ 1。** 初始格局读到虚部 `1` 的符号，故有两个相异分支后继
（`oneBranch` / `oneBranch₂` / `branchCfg₀_ne_branchCfg₁`），于是
`one_kappa_ge_one : ¬ KappaLe oneMachine 0` 由 `Kappa.zero_kappa_no_branch` 直接给出。

**第 3 级：κ⃗ ≤ 1。** 一次分支之后读写头格位的虚部被清零，且读写头不再移动，于是之后
每一步都读到虚部 `0`、都是确定性步；沿 `Reach` 归纳即得 `one_kappa_le_one`。
全带版本的不变式 `Inv`（整条带虚部全零，即 `NoImag` 的格局版）在 `oneCfg` 的第一个后继
格局上成立并被保持，它把"一次选择之后机器落入经典区域"机检为 0 层（全确定性）计算。

**第 4 级：Shor 识别。**
* `one_kappa_eq_one`：κ⃗ 恰为 1（上界 + 下界）；
* `ShorHasKappaOne`：把"一次选择机器的 κ⃗ = 1"、"初始格局恰好触发一次选择"、
  "选择之后全确定性（后处理）"与 Shor 一次选择模型的全部概率内容
  （`Shor.shor_is_one_choice'` 的验证集 `S.good`）打包；
* `shor_kappa_eq_one`：该打包结论。严格的"过程相等"不做形式化，改为上述并列结论。

## 关于 `KappaLe` 的说明

`Kappa.KappaLe M k` 量化的是**所有**格局（不只是初始格局的后继），因此第 3 级的归纳
不能直接用全带不变式 `Inv`（一般格局的其它格位可能带虚部标记，一步后 `Inv` 不一定成立），
而用读写头层级的不变式 `HeadQuiet`（当前读到格位的虚部为零）；全带不变式 `Inv` 只对从
`oneCfg` 后继出发的格局成立（见 `inv_of_oneCfg_next` / `inv_reach`），用于"一次选择之后
全经典"的表述（`runsWith_zero_of_inv_reach`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorKappa

open Kappa

/-! ## 第 1 级：符号、初始格局与后继关系 -/

/-- 构造符号 `(q, b)`：实部 `q`、虚部标记 `b`。 -/
def sym (q : ℚ) (b : Bool) : QC.Symbol := ⟨q, b⟩

/-- 一次选择机器的初始带：只有 `0` 号格位带虚部标记 `true`，其余格位虚部为 `false`。 -/
def oneTape : QC.Tape := fun n => if n = 0 then sym 0 true else sym 0 false

/-- 一次选择机器的初始格局：读写头在 `0` 号格位，控制状态为 `0`。 -/
def oneCfg : QC.Config := ⟨oneTape, 0, 0⟩

/-- 一次选择机器的后继关系。

* 读到 `im = true`（**唯一一次选择点**）：给出两个相异后继，二者只把读写头格位写成
  `sym 0 false` / `sym 1 false`（虚部清零、实部不同），控制状态加一；
* 读到 `im = false`（确定性步）：唯一后继，把读到符号的实部写回、虚部清零。

两种情形都保持读写头位置不变，故 `frame` 公理成立。 -/
def oneNext (c c' : QC.Config) : Prop :=
  c'.head = c.head ∧ c'.state = c.state + 1 ∧
    (((QC.Read c).im = true ∧
        (c'.tape = Function.update c.tape c.head (sym 0 false) ∨
          c'.tape = Function.update c.tape c.head (sym 1 false))) ∨
      ((QC.Read c).im = false ∧
        c'.tape = Function.update c.tape c.head (sym (QC.Read c).re false)))

/-- 初始带在 `0` 号格位读到虚部 `1` 的符号（唯一一次选择点）。 -/
theorem oneTape_zero_im : (oneTape 0).im = true := by
  simp [oneTape, sym]

/-- 初始带除 `0` 号格位外虚部全为零。 -/
theorem oneTape_im_false_of_ne_zero {n : Nat} (hn : n ≠ 0) : (oneTape n).im = false := by
  unfold oneTape
  rw [if_neg hn]
  rfl

/-- 初始格局读到虚部 `1` 的符号。 -/
theorem oneCfg_read_im : (QC.Read oneCfg).im = true := by
  simp [QC.Read, oneCfg, oneTape, sym]

/-! ### 后继关系的基本投影 -/

/-- 后继保持读写头位置不变。 -/
theorem oneNext_head {c c' : QC.Config} (h : oneNext c c') : c'.head = c.head := h.1

/-- 后继使控制状态加一。 -/
theorem oneNext_state {c c' : QC.Config} (h : oneNext c c') : c'.state = c.state + 1 :=
  h.2.1

/-- 每一步写回读写头格位的符号虚部为零（无论是哪一个分支）。

这是 `project` 公理的实质内容；它也说明一次分支之后读到格位的虚部被清零。 -/
theorem oneNext_written_false {c c' : QC.Config} (h : oneNext c c') :
    (c'.tape c.head).im = false := by
  unfold oneNext at h
  rcases h with ⟨_, _, hrest⟩
  rcases hrest with hbranch | hquiet
  · rcases hbranch.2 with ht | ht
    · rw [ht, Function.update_self]
      rfl
    · rw [ht, Function.update_self]
      rfl
  · rw [hquiet.2, Function.update_self]
    rfl

/-- 一步之后读到的符号虚部为零。 -/
theorem oneNext_read_false {c c' : QC.Config} (h : oneNext c c') :
    (QC.Read c').im = false := by
  change (c'.tape c'.head).im = false
  rw [oneNext_head h]
  exact oneNext_written_false h

/-- `frame` 公理的实质内容：后继只可能改变读写头格位。 -/
theorem oneNext_frame {c c' : QC.Config} (h : oneNext c c') {n : Nat} (hn : n ≠ c.head) :
    c'.tape n = c.tape n := by
  unfold oneNext at h
  rcases h with ⟨_, _, hrest⟩
  rcases hrest with hbranch | hquiet
  · rcases hbranch.2 with ht | ht
    · rw [ht, Function.update_of_ne hn]
    · rw [ht, Function.update_of_ne hn]
  · rw [hquiet.2, Function.update_of_ne hn]

/-- 读到虚部 `0` 的符号时后继唯一（`quiet` 公理的实质内容）。 -/
theorem oneNext_quiet_eq (c : QC.Config) (him : (QC.Read c).im = false) :
    ∀ c₁ c₂ : QC.Config, oneNext c c₁ → oneNext c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  unfold oneNext at h₁ h₂
  rcases h₁ with ⟨hh₁, hs₁, hrest₁⟩
  rcases h₂ with ⟨hh₂, hs₂, hrest₂⟩
  rcases hrest₁ with hbranch₁ | hquiet₁
  · rw [him] at hbranch₁
    cases hbranch₁.1
  · rcases hrest₂ with hbranch₂ | hquiet₂
    · rw [him] at hbranch₂
      cases hbranch₂.1
    · refine Eq.mpr (QC.Config.mk.injEq c₁.tape c₁.head c₁.state
        c₂.tape c₂.head c₂.state) ?_
      exact ⟨hquiet₁.2.trans hquiet₂.2.symm, hh₁.trans hh₂.symm, hs₁.trans hs₂.symm⟩

/-- 核心事实 `(0 : ℚ) ≠ 1`（用分子 `Rat.num` 与整数构造性判定，避免 `ℚ` 的
`DecidableEq` 里的经典成分）。 -/
theorem rat_zero_ne_one : (0 : ℚ) ≠ 1 := by
  intro h
  have hnum : (0 : ℤ) = 1 := congrArg Rat.num h
  exact absurd hnum (by decide)

/-- `sym 0 false` 与 `sym 1 false` 相异（实部不同），用于两个分支后继的分离性。 -/
theorem sym_zero_false_ne_sym_one_false : sym 0 false ≠ sym 1 false := by
  intro h
  exact rat_zero_ne_one (congrArg QC.Symbol.re h)

/-- 在读写头格位写入 `sym 0 false` 与写入 `sym 1 false` 得到的带不同。 -/
theorem update_head_ne {c : QC.Config} :
    Function.update c.tape c.head (sym 0 false) ≠
      Function.update c.tape c.head (sym 1 false) := by
  intro h
  exact sym_zero_false_ne_sym_one_false (by
    have hc := congrFun h c.head
    simpa [Function.update_self] using hc)

/-- `trigger` 公理的实质内容：读到虚部 `1` 时分裂为两个相异后继。 -/
theorem oneNext_trigger (c : QC.Config) (him : (QC.Read c).im = true) :
    ∃ c₁ c₂ : QC.Config, oneNext c c₁ ∧ oneNext c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨⟨Function.update c.tape c.head (sym 0 false), c.head, c.state + 1⟩,
    ⟨Function.update c.tape c.head (sym 1 false), c.head, c.state + 1⟩, ?_, ?_, ?_⟩
  · unfold oneNext
    exact ⟨rfl, rfl, Or.inl ⟨him, Or.inl rfl⟩⟩
  · unfold oneNext
    exact ⟨rfl, rfl, Or.inl ⟨him, Or.inr rfl⟩⟩
  · intro heq
    exact update_head_ne (c := c) (congrArg QC.Config.tape heq)

/-- **一次选择机器**：满足 ACC₀-CBTM 四公理。读到虚部 `1` 时恰好分裂一次；每一步都把
读写头格位的虚部清零，故第一次选择之后整机退化为确定性机器。 -/
def oneMachine : QC.Machine where
  next := oneNext
  trigger := fun c him => oneNext_trigger c him
  quiet := fun c him c₁ c₂ h₁ h₂ => oneNext_quiet_eq c him c₁ c₂ h₁ h₂
  frame := fun c c' h n hn => oneNext_frame (c := c) (c' := c') (n := n) h hn
  project := fun c c' h _ => oneNext_written_false (c := c) (c' := c') h

/-- **第 2 级**：初始格局的分支后继之一（读写头格位写入 `sym 0 false`）。 -/
def branchCfg₀ : QC.Config := ⟨Function.update oneTape 0 (sym 0 false), 0, 1⟩

/-- **第 2 级**：初始格局的分支后继之二（读写头格位写入 `sym 1 false`）。 -/
def branchCfg₁ : QC.Config := ⟨Function.update oneTape 0 (sym 1 false), 0, 1⟩

/-- 初始格局走 `sym 0 false` 分支是哪一步：它是 `oneMachine` 的分支步。 -/
theorem oneBranch : Kappa.BranchStep oneMachine oneCfg branchCfg₀ :=
  ⟨by
    show oneNext oneCfg branchCfg₀
    unfold oneNext
    exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩,
   oneCfg_read_im⟩

/-- 初始格局走 `sym 1 false` 分支是哪一步：它是 `oneMachine` 的分支步。 -/
theorem oneBranch₂ : Kappa.BranchStep oneMachine oneCfg branchCfg₁ :=
  ⟨by
    show oneNext oneCfg branchCfg₁
    unfold oneNext
    exact ⟨rfl, rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩,
   oneCfg_read_im⟩

/-- 两个分支后继相异。 -/
theorem branchCfg₀_ne_branchCfg₁ : branchCfg₀ ≠ branchCfg₁ := by
  intro heq
  exact update_head_ne (c := oneCfg) (congrArg QC.Config.tape heq)

/-- 一次选择机器在初始格局上确实发生**一次**选择（两个相异分支后继）。 -/
theorem one_branch_pair :
    ∃ c₁ c₂ : QC.Config, Kappa.BranchStep oneMachine oneCfg c₁ ∧
      Kappa.BranchStep oneMachine oneCfg c₂ ∧ c₁ ≠ c₂ :=
  ⟨branchCfg₀, branchCfg₁, oneBranch, oneBranch₂, branchCfg₀_ne_branchCfg₁⟩

/-- **第 2 级（κ⃗ ≥ 1）**：一次选择机器不是 0 层（确定性）机器。

由 `Kappa.zero_kappa_no_branch` 反证：`KappaLe M 0` 的机器不可能有分支步，而
`oneBranch` 就是一个分支步。 -/
theorem one_kappa_ge_one : ¬ Kappa.KappaLe oneMachine 0 := by
  intro hk
  exact Kappa.zero_kappa_no_branch hk oneBranch

/-! ## 第 3 级：κ⃗ ≤ 1——一次选择之后全确定性 -/

/-- 读写头层级的不变式：当前读到的格位虚部为零，即这一步是确定性步。 -/
def HeadQuiet (c : QC.Config) : Prop := (QC.Read c).im = false

/-- 全带不变式：整条带的虚部全为零（`CBTM.NoImag` 的格局版本）。 -/
def Inv (c : QC.Config) : Prop := ∀ n, (c.tape n).im = false

/-- `Inv` 正是 `CBTM.NoImag`。 -/
theorem inv_iff_noImag (c : QC.Config) : Inv c ↔ QC.NoImag c.tape := Iff.rfl

/-- 全带虚部全零的格局，其读到格位的虚部为零。 -/
theorem headQuiet_of_inv {c : QC.Config} (hinv : Inv c) : HeadQuiet c := hinv c.head

/-- 一步之后读到格位的虚部为零。 -/
theorem headQuiet_of_next {c c' : QC.Config} (h : oneNext c c') : HeadQuiet c' :=
  oneNext_read_false h

/-- 全带不变式沿一步保持（一步只写回虚部为零的符号，其余格位不变）。 -/
theorem inv_step {c c' : QC.Config} (hinv : Inv c) (h : oneNext c c') : Inv c' := by
  intro n
  by_cases hn : n = c.head
  · rw [hn]
    exact oneNext_written_false h
  · rw [oneNext_frame h hn]
    exact hinv n

/-- 从 `oneCfg` 走一步之后，整条带的虚部全为零：机器进入经典区域。 -/
theorem inv_of_oneCfg_next {c' : QC.Config} (h : oneNext oneCfg c') : Inv c' := by
  intro n
  by_cases hn : n = oneCfg.head
  · rw [hn]
    exact oneNext_written_false h
  · rw [oneNext_frame h hn]
    exact oneTape_im_false_of_ne_zero hn

/-- 全带不变式沿可达性保持。 -/
theorem inv_reach {c c' : QC.Config} (hinv : Inv c) (hr : Reach oneNext c c') : Inv c' := by
  induction hr with
  | refl => exact hinv
  | tail _ hs ih => exact inv_step ih hs

/-- 全带不变式 + 可达 ⇒ 0 层（全确定性）计算：经典区域里的计算不含任何选择。 -/
theorem inv_and_runsWith_zero {c c' : QC.Config} (hinv : Inv c)
    (hr : Reach oneNext c c') : Inv c' ∧ RunsWith oneMachine c 0 c' := by
  induction hr with
  | refl => exact ⟨hinv, RunsWith.refl c 0⟩
  | tail _ hs ih =>
      exact ⟨inv_step ih.1 hs, runsWith_quiet_suffix ih.2 ⟨hs, headQuiet_of_inv ih.1⟩⟩

/-- 全带不变式 + 可达 ⇒ 0 层计算。 -/
theorem runsWith_zero_of_inv_reach {c c' : QC.Config} (hinv : Inv c)
    (hr : Reach oneNext c c') : RunsWith oneMachine c 0 c' :=
  (inv_and_runsWith_zero hinv hr).2

/-- 读到格位虚部为零的格局出发，一切可达步都是确定性步，层数不增（0 层）。 -/
theorem headQuiet_and_runsWith_zero {c c' : QC.Config} (hc : HeadQuiet c)
    (hr : Reach oneNext c c') : HeadQuiet c' ∧ RunsWith oneMachine c 0 c' := by
  induction hr with
  | refl => exact ⟨hc, RunsWith.refl c 0⟩
  | tail _ hs ih =>
      exact ⟨headQuiet_of_next hs, runsWith_quiet_suffix ih.2 ⟨hs, ih.1⟩⟩

/-- 读到格位虚部为零的格局出发，一切可达步都是确定性步（0 层计算）。 -/
theorem runsWith_zero_of_headQuiet {c c' : QC.Config} (hc : HeadQuiet c)
    (hr : Reach oneNext c c') : RunsWith oneMachine c 0 c' :=
  (headQuiet_and_runsWith_zero hc hr).2

/-- 可达性归纳（加强陈述）：每个可达格局要么是初始格局本身，要么读到虚部 `0`；并且从
初始格局到它存在一条分支步数 ≤ 1 的计算。加强的不变式使"分支只可能发生在第一步"这一
事实可以在归纳步中使用。 -/
theorem reach_one_kappa (c : QC.Config) :
    ∀ {c' : QC.Config}, Reach oneNext c c' →
      (c' = c ∨ HeadQuiet c') ∧ RunsWith oneMachine c 1 c' := by
  intro c' hr
  induction hr with
  | refl => exact ⟨Or.inl rfl, RunsWith.refl c 1⟩
  | tail _ hs ih =>
      refine ⟨Or.inr (headQuiet_of_next hs), ?_⟩
      rcases ih.1 with hmid | hmid
      · rw [hmid] at hs
        cases hc : (QC.Read c).im
        · exact RunsWith.quiet ⟨hs, hc⟩ (RunsWith.refl _ 1)
        · exact RunsWith.branch ⟨hs, hc⟩ (RunsWith.refl _ 0)
      · exact runsWith_quiet_suffix ih.2 ⟨hs, hmid⟩

/-- **第 3 级（κ⃗ ≤ 1）**：一次选择机器的选择层数至多为 1。

对 `Reach` 归纳，归纳假设加强为"可达格局要么是初始格局本身、要么读到虚部 `0`，且存在
一条分支步数 ≤ 1 的计算"（`reach_one_kappa`）。加强的不变式使归纳步可以分两种情形：
若上一步的中转格局就是初始格局，则用 `RunsWith.branch` / `RunsWith.quiet` 构造第一步；
否则中转格局读到虚部 `0`，追加一个确定性步（`runsWith_quiet_suffix`）不增加层数。 -/
theorem one_kappa_le_one : Kappa.KappaLe oneMachine 1 := by
  intro c c' hr
  exact (reach_one_kappa c hr).2

/-- 一次选择运行的结构：第一步之后机器落在虚部全零的经典区域，此后全确定性。 -/
theorem one_choice_then_classical :
    (∀ c', oneNext oneCfg c' → Inv c') ∧
      (∀ c' c'', Inv c' → Reach oneNext c' c'' → RunsWith oneMachine c' 0 c'') :=
  ⟨fun _ h => inv_of_oneCfg_next h,
   fun _ _ hinv hr => runsWith_zero_of_inv_reach hinv hr⟩

/-! ## 第 4 级：κ⃗ = 1 与 Shor 过程的机器识别 -/

/-- **第 4 级**：一次选择机器的选择层数**恰好为 1**（上界 + 下界）。 -/
theorem one_kappa_eq_one : Kappa.KappaLe oneMachine 1 ∧ ¬ Kappa.KappaLe oneMachine 0 :=
  ⟨one_kappa_le_one, one_kappa_ge_one⟩

/-- **Shor 过程的机器识别包**。

两条并列结论（严格的"过程相等"不做形式化，改写成可机检的分解）：

1. 一次选择机器 `oneMachine` 的 κ⃗ **恰为 1**：`KappaLe oneMachine 1` 且
   `¬ KappaLe oneMachine 0`；
2. 初始格局恰好触发**一次**选择（两个相异分支后继），并且一次选择之后整机进入虚部
   全零的经典区域，此后一切步都是确定性步（即"确定性后处理"）；
3. Shor 求阶的全部概率内容 = 一次 `2^n` 选一的成功概率
   （`Shor.shor_is_one_choice'`；验证集 `S.good` 就是确定性后处理的判定）。

即：Shor 过程 = 该机器的一次运行（第一步）+ 确定性后处理（验证集 `S.good`）。 -/
structure ShorHasKappaOne : Prop where
  /-- 一次选择机器的选择层数恰为 1。 -/
  machine_kappa_one : Kappa.KappaLe oneMachine 1 ∧ ¬ Kappa.KappaLe oneMachine 0
  /-- 初始格局上恰好发生一次选择（两个相异分支后继）。 -/
  one_choice_at_start : ∃ c₁ c₂ : QC.Config,
    Kappa.BranchStep oneMachine oneCfg c₁ ∧ Kappa.BranchStep oneMachine oneCfg c₂ ∧ c₁ ≠ c₂
  /-- 一次选择之后：虚部全零、此后全确定性（确定性后处理）。 -/
  postprocessing_deterministic : ∀ (c' c'' : QC.Config), Inv c' → Reach oneNext c' c'' →
    RunsWith oneMachine c' 0 c''
  /-- Shor 一次选择模型的全部概率内容。 -/
  shor_one_choice : ∀ (n : Nat) (S : Shor.ShorOneChoice n),
    (∑ k, (if S.good k = true then
        Quantum.probAt (Quantum.uniform n (ArbN.hAmp n)) k else 0)) = Shor.successProb S

/-- **第 4 级**：Shor 过程被识别为"一次选择机器 `oneMachine` 的一次运行 + 确定性后处理"。 -/
theorem shor_kappa_eq_one : ShorHasKappaOne :=
  { machine_kappa_one := one_kappa_eq_one
    one_choice_at_start := one_branch_pair
    postprocessing_deterministic := fun _ _ hinv hr => runsWith_zero_of_inv_reach hinv hr
    shor_one_choice := fun _ S => Shor.shor_is_one_choice' S }

/-! ## 公理审计 -/

#print axioms one_kappa_le_one
#print axioms one_kappa_ge_one
#print axioms one_kappa_eq_one
#print axioms shor_kappa_eq_one
#print axioms oneMachine

end ShorKappa
end QC
