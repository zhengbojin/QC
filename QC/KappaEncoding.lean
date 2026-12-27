/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaStructure

/-!
# QC：κ 下界的编码相对性

**本模块证明 κ 下界依赖编码；因此编码相对的 κ ≥ 1 不能推出经典分离（P ≠ BQP）。**

## 记号

* 编码是 `Bool → Tape`（`Encoding`），判定问题是"输入字的第一个数据位是否为 `1`"
  （`firstBit`）；
* `tape1`（token 前缀编码 `e1`）：0 号格位是虚部为 `1` 的 token，1 号格位才是数据位；
* `tape2`（纯数据编码 `e2`）：0 号格位直接就是数据位，没有 token；
* `Accepts M c`：从 `c` 可达控制状态 `1`；`Decides M e`：对每个输入位 `b`，
  `Accepts M (e b)` 当且仅当 `b = true`。

## 主结果

**第 1 级** `zero_kappa_stuck_on_token`：若 `KappaLe M 0` 且当前格局读到虚部 `1` 的
符号（token），则该格局**没有**任何后继。
（`kappa_le_zero_iff` 的"后继唯一"方向 vs `trigger` 公理"分裂为两个相异后继"。）

**第 2 级**：`tape1` / `tape2` / `e1` / `e2` / `Accepts` / `Decides`。

**第 3 级（编码相对性）**

* `encoding1_needs_one`：任何 `KappaLe M 0` 的机器在 `e1` 初始格局
  `⟨tape1 b, 0, s⟩`（读到 token）上**没有**后继；因此它不能接受任何 `e1` 输入
  （`encoding1_no_accept_of_kappa_zero`）。
* `encoding2_solvable_by_zero`：显式机器 `encodingMachine` 判定 `e2`，且其 κ
  相对于 `e2` 的输入初始格局 ≤ 0（`encodingMachine_kappaFrom_e2_zero`）。
* `encoding_relativity`：存在同一判定问题与两种编码，使**相对**最小 κ 为
  `1`（`e1`）与 `0`（`e2`）；同时**全局**最小 κ 在两种编码下**都是** `1`
  （`global_minKappa_encoding_independent`）。

## 必须报告的修正：全局 `KappaLe M 0` 不可满足

任务原文要求"构造一台 `KappaLe M 0` 的机器 `readMachine`"。这在 ACC₀-CBTM 四公理下是
**不可能**的：`trigger` 公理是全局的（对**任意**读到虚部 `1` 的格局都强制两个相异
后继），而带可以任意含有 token，故任何 `Machine` 都存在读到 token 的格局，该格局与
`kappa_le_zero_iff` 所要求的"后继唯一"矛盾。机检定理

* `not_kappaLe_zero : ∀ M : Machine, ¬ KappaLe M 0`

给出这一否定。因此本模块把 κ 的量化**相对化**到"从输入初始格局可达"的格局
（`KappaLeFrom`），并机检到：相对 κ 的最小值确实依赖编码（`0` vs `1`），而全局 κ 的
最小值与编码无关（都是 `1`）。这正是"κ 下界依赖编码"的精确内容：κ 不是编码不变的
量，不能据此谈论真正的复杂性分离。

## 公理审计

文件末尾的 `#print axioms` 表明全部主定理只依赖 Lean 核心公理 `propext` 与
`Quot.sound`（`zero_kappa_stuck_on_token` 甚至不依赖任何公理）；文件全部证明均已完成，
未引入新的公理，也未使用编译器信任的判定捷径。
-/

set_option autoImplicit false

namespace QC
namespace KappaEncoding

open Kappa

/-! ## 第 1 级：0 层机器不能读 token -/

/-- **第 1 级（关键引理）**：若 `KappaLe M 0` 且当前格局读到虚部 `1` 的符号（token），
则当前格局**没有**任何后继。

证明：`kappa_le_zero_iff` 的"后继唯一"方向给出每个格局至多一个后继；而 `trigger`
公理在读到 token 时强制给出两个相异后继，矛盾。 -/
theorem zero_kappa_stuck_on_token {M : Machine} (hk : Kappa.KappaLe M 0)
    {c : Config} (hm : (Read c).im = true) : ∀ c', ¬ M.next c c' := by
  intro c' _
  have hdet : ∀ c c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ :=
    (Kappa.kappa_le_zero_iff M).mp hk
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := M.trigger c hm
  exact hne (hdet c c₁ c₂ h₁ h₂)

/-- 全 `im = true` 的带。 -/
def tokenTape : Tape := fun _ => ⟨0, true⟩

/-- 读到 token 的规范格局。 -/
def tokenCfg : Config := ⟨tokenTape, 0, 0⟩

/-- 规范格局读到 token。 -/
theorem tokenCfg_read_im : (Read tokenCfg).im = true := rfl

/-- **全局障碍**：ACC₀-CBTM 的四条公理下，**没有任何机器**满足 `KappaLe M 0`。

原因：`trigger` 公理是全局的（对**所有**读到虚部 `1` 的格局生效），而带可以任意含有
token，故任一 `Machine` 都存在读到 token 的格局；该格局被强制分裂为两个相异后继，
于是后继不唯一，与 `kappa_le_zero_iff` 矛盾。

这条定理说明：任务所要求的"构造 `KappaLe M 0` 的 `readMachine`"在现有公理下不可能。
编码相对性的正确表述必须把 κ 的量化限制在**从输入格局可达**的格局上（见 `KappaLeFrom`）。 -/
theorem not_kappaLe_zero (M : Machine) : ¬ Kappa.KappaLe M 0 := by
  intro hk
  have hdet : ∀ c c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ :=
    (Kappa.kappa_le_zero_iff M).mp hk
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := M.trigger tokenCfg tokenCfg_read_im
  exact hne (hdet tokenCfg c₁ c₂ h₁ h₂)

/-! ## 编码相对 κ 与接受谓词 -/

/-- κ 相对于**给定初始格局**的版本：只量化从 `c` 可达的格局。

这是本模块对 `Kappa.KappaLe` 的必要修正：全局 `KappaLe M 0` 不可满足
（`not_kappaLe_zero`），故编码相对性必须相对于输入格局陈述。 -/
def KappaLeFrom (M : Machine) (c : Config) (k : Nat) : Prop :=
  ∀ c', Reach M.next c c' → Kappa.RunsWith M c k c'

/-- 全局 `KappaLe` 蕴含相对于任意格局的版本。 -/
theorem kappaLeFrom_of_kappaLe {M : Machine} {k : Nat} (h : Kappa.KappaLe M k) (c : Config) :
    KappaLeFrom M c k := fun _c' hr => h c _c' hr

/-- 编码：`Bool → Tape`。 -/
abbrev Encoding := Bool → Tape

/-- 编码 `e1`（token 前缀）：0 号格位是虚部 `1` 的 token，1 号格位是数据位。 -/
def tape1 (b : Bool) : Tape := fun n =>
  if n = 0 then (⟨0, true⟩ : Symbol)
  else if n = 1 then (⟨(if b then 1 else 0 : Q), false⟩ : Symbol)
  else ⟨0, false⟩

/-- 编码 `e2`（纯数据）：0 号格位直接是数据位，无 token。 -/
def tape2 (b : Bool) : Tape := fun n =>
  if n = 0 then (⟨(if b then 1 else 0 : Q), false⟩ : Symbol)
  else ⟨0, false⟩

/-- token 前缀编码。 -/
def e1 : Encoding := tape1

/-- 纯数据编码。 -/
def e2 : Encoding := tape2

/-- 编码 `e` 与输入位 `b` 对应的初始格局。 -/
def cfgOf (e : Encoding) (b : Bool) : Config := ⟨e b, 0, 0⟩

/-- `e1` 的初始格局。 -/
def e1Cfg (b : Bool) : Config := cfgOf e1 b

/-- `e2` 的初始格局。 -/
def e2Cfg (b : Bool) : Config := cfgOf e2 b

/-- 判定问题：输入字的第一个数据位是 `1`。 -/
def firstBit (b : Bool) : Prop := b = true

/-- 接受谓词：从 `c` 可达某个控制状态为 `1` 的格局。 -/
def Accepts (M : Machine) (c : Config) : Prop :=
  ∃ c', Reach M.next c c' ∧ c'.state = 1

/-- `M` 判定编码 `e` 承载的判定问题（真输入接受、假输入不接受）。 -/
def Decides (M : Machine) (e : Encoding) : Prop :=
  ∀ b, Accepts M (cfgOf e b) ↔ firstBit b

/-! ## 样例机器：编码可读的"一次选择 + 输出"机器 -/

/-- 构造符号 `(q, b)`。 -/
def sym (q : Q) (b : Bool) : Symbol := ⟨q, b⟩

/-- 分支后继之一：读写头格位写入 `(0, false)`，控制状态由**下一格**数据位决定
（`1` 表示接受态，`4` 表示中性态）。 -/
def branchAccept (c : Config) : Config :=
  ⟨fun n => if n = c.head then sym 0 false else c.tape n, c.head,
    if (c.tape (c.head + 1)).re = 1 then 1 else 4⟩

/-- 分支后继之二：读写头格位写入 `(1, false)`，控制状态为拒绝态 `2`。 -/
def branchNeutral (c : Config) : Config :=
  ⟨fun n => if n = c.head then sym 1 false else c.tape n, c.head, 2⟩

/-- 由实部值决定输出态：`1` 为接受，`2` 为拒绝。 -/
def valueState (re : Q) : Nat := if re = 1 then 1 else 2

/-- 确定性步骤的控制状态。 -/
def quietState (c : Config) : Nat :=
  if c.state = 0 then valueState (Read c).re
  else if c.state = 1 then 1
  else if c.state = 2 then 2
  else 4

/-- 确定性步骤：读写头格位写回 `(re, false)`（虚部清零），读写头不动。 -/
def quietSucc (c : Config) : Config :=
  ⟨fun n => if n = c.head then sym (Read c).re false else c.tape n, c.head, quietState c⟩

/-- 样例机器的后继关系：读到 token 时分裂成两个相异后继，读到非 token 时唯一后继。 -/
def encodingNext (c c' : Config) : Prop :=
  ((Read c).im = true ∧ (c' = branchAccept c ∨ c' = branchNeutral c)) ∨
  ((Read c).im = false ∧ c' = quietSucc c)

/-- `(0 : Q) ≠ 1`。 -/
theorem rat_zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  have hnum : (0 : Int) = 1 := congrArg Rat.num h
  exact absurd hnum (by decide)

/-- `sym 0 false` 与 `sym 1 false` 相异。 -/
theorem sym_zero_false_ne_sym_one_false : sym 0 false ≠ sym 1 false := by
  intro h
  exact rat_zero_ne_one (congrArg Symbol.re h)

/-- 两个分支后继相异。 -/
theorem branchAccept_ne_branchNeutral (c : Config) : branchAccept c ≠ branchNeutral c := by
  intro heq
  have htape : (branchAccept c).tape = (branchNeutral c).tape := congrArg Config.tape heq
  have h := congrFun htape c.head
  exact sym_zero_false_ne_sym_one_false (by simpa [branchAccept, branchNeutral] using h)

/-- 中性/输出态集合。 -/
def Stable (c : Config) : Prop := c.state = 1 ∨ c.state = 2 ∨ c.state = 4

/-- 分支后继之一是 `Stable`。 -/
theorem branchAccept_stable (c : Config) : Stable (branchAccept c) := by
  unfold Stable branchAccept
  by_cases h : (c.tape (c.head + 1)).re = 1
  · rw [if_pos h]; exact Or.inl rfl
  · rw [if_neg h]; exact Or.inr (Or.inr rfl)

/-- 分支后继之二是 `Stable`。 -/
theorem branchNeutral_stable (c : Config) : Stable (branchNeutral c) := by
  unfold Stable branchNeutral
  exact Or.inr (Or.inl rfl)

/-- 确定性后继的控制状态属于 `{1,2,4}`。 -/
theorem quietState_stable (c : Config) :
    quietState c = 1 ∨ quietState c = 2 ∨ quietState c = 4 := by
  unfold quietState valueState
  by_cases h0 : c.state = 0
  · rw [if_pos h0]
    by_cases h1 : (Read c).re = 1
    · rw [if_pos h1]; exact Or.inl rfl
    · rw [if_neg h1]; exact Or.inr (Or.inl rfl)
  · rw [if_neg h0]
    by_cases h1 : c.state = 1
    · rw [if_pos h1]; exact Or.inl rfl
    · rw [if_neg h1]
      by_cases h2 : c.state = 2
      · rw [if_pos h2]; exact Or.inr (Or.inl rfl)
      · rw [if_neg h2]; exact Or.inr (Or.inr rfl)

/-- 确定性后继是 `Stable`。 -/
theorem quietSucc_stable (c : Config) : Stable (quietSucc c) := quietState_stable c

/-- 一切后继都 `Stable`。 -/
theorem next_stable {c c' : Config} (h : encodingNext c c') : Stable c' := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
  · exact branchAccept_stable c
  · exact branchNeutral_stable c
  · exact quietSucc_stable c

/-- 分支后继之一读到非 token。 -/
theorem branchAccept_read_false (c : Config) : (Read (branchAccept c)).im = false := by
  simp [Read, branchAccept, sym]

/-- 分支后继之二读到非 token。 -/
theorem branchNeutral_read_false (c : Config) : (Read (branchNeutral c)).im = false := by
  simp [Read, branchNeutral, sym]

/-- 确定性后继读到非 token。 -/
theorem quietSucc_read_false (c : Config) : (Read (quietSucc c)).im = false := by
  simp [Read, quietSucc, sym]

/-- 一切后继都读到非 token。 -/
theorem next_read_false {c c' : Config} (h : encodingNext c c') : (Read c').im = false := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
  · exact branchAccept_read_false c
  · exact branchNeutral_read_false c
  · exact quietSucc_read_false c

/-- `trigger` 公理。 -/
theorem encodingNext_trigger (c : Config) (h : (Read c).im = true) :
    ∃ c1 c2, encodingNext c c1 ∧ encodingNext c c2 ∧ c1 ≠ c2 :=
  ⟨branchAccept c, branchNeutral c, Or.inl ⟨h, Or.inl rfl⟩, Or.inl ⟨h, Or.inr rfl⟩,
    branchAccept_ne_branchNeutral c⟩

/-- `quiet` 公理。 -/
theorem encodingNext_quiet (c : Config) (h : (Read c).im = false) :
    ∀ c1 c2, encodingNext c c1 → encodingNext c c2 → c1 = c2 := by
  intro c1 c2 h1 h2
  have e1 : c1 = quietSucc c := by
    rcases h1 with ⟨ht, _⟩ | ⟨_, he⟩
    · rw [h] at ht; cases ht
    · exact he
  have e2 : c2 = quietSucc c := by
    rcases h2 with ⟨ht, _⟩ | ⟨_, he⟩
    · rw [h] at ht; cases ht
    · exact he
  rw [e1, e2]

/-- `frame` 公理。 -/
theorem encodingNext_frame {c c' : Config} (h : encodingNext c c') {n : Nat}
    (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩
  · show (if n = c.head then sym 0 false else c.tape n) = c.tape n
    rw [if_neg hn]
  · show (if n = c.head then sym 1 false else c.tape n) = c.tape n
    rw [if_neg hn]
  · show (if n = c.head then sym (Read c).re false else c.tape n) = c.tape n
    rw [if_neg hn]

/-- `project` 公理。 -/
theorem encodingNext_project {c c' : Config} (h : encodingNext c c')
    (him : (Read c).im = false) : (c'.tape c.head).im = false := by
  rcases h with ⟨ht, _⟩ | ⟨_, rfl⟩
  · rw [him] at ht; cases ht
  · simp [quietSucc, sym]

/-- 样例机器：一台"读到 token 分裂一次、读到数据输出答案"的 CBTM。 -/
def encodingMachine : Machine where
  next := encodingNext
  trigger := encodingNext_trigger
  quiet := encodingNext_quiet
  frame := fun _ _ h _ hn => encodingNext_frame h hn
  project := fun _ _ h him => encodingNext_project h him

/-! ## 编码的读数与状态计算 -/

/-- `e2` 的初始格局读到数据位（非 token）。 -/
theorem e2Cfg_read (b : Bool) : Read (e2Cfg b) = sym (if b then 1 else 0) false := by
  unfold Read e2Cfg cfgOf e2 tape2 sym
  rfl

/-- `e2` 的初始格局读到非 token。 -/
theorem e2Cfg_read_im (b : Bool) : (Read (e2Cfg b)).im = false := by
  rw [e2Cfg_read]
  rfl

/-- `e2` 的初始格局读数的实部就是数据位。 -/
theorem e2Cfg_read_re (b : Bool) : (Read (e2Cfg b)).re = if b then 1 else 0 := by
  rw [e2Cfg_read]
  rfl

/-- 任意控制状态的 `e1` 初始格局都读到 token（读写头在 0 号格位）。 -/
theorem e1_read_im (b : Bool) (s : Nat) :
    (Read (⟨tape1 b, 0, s⟩ : Config)).im = true := by
  unfold Read tape1
  rfl

/-- `e1` 的初始格局读到 token。 -/
theorem e1Cfg_read_im (b : Bool) : (Read (e1Cfg b)).im = true := e1_read_im b 0

/-- `e1` 初始带 1 号格位（数据位）的实部。 -/
theorem e1Cfg_tape_one_re (b : Bool) : ((e1Cfg b).tape 1).re = if b then 1 else 0 := by
  unfold e1Cfg cfgOf e1 tape1
  rfl

/-- `valueState 1 = 1`。 -/
theorem valueState_one : valueState 1 = 1 := by
  unfold valueState
  rw [if_pos rfl]

/-- `valueState 0 = 2`（需要 `(0 : Q) ≠ 1`）。 -/
theorem valueState_zero : valueState 0 = 2 := by
  unfold valueState
  rw [if_neg rat_zero_ne_one]

/-- 读到非 token 且控制状态为 `0` 时，确定性后继的控制状态由读数实部决定。 -/
theorem quietState_of_zero {c : Config} (h : c.state = 0) :
    quietState c = valueState (Read c).re := by
  unfold quietState
  rw [if_pos h]

/-- 控制状态为 `1` 时确定性后继保持 `1`。 -/
theorem quietState_of_one {c : Config} (h : c.state = 1) : quietState c = 1 := by
  unfold quietState
  rw [if_neg (by rw [h]; decide), if_pos h]

/-- 控制状态为 `2` 时确定性后继保持 `2`。 -/
theorem quietState_of_two {c : Config} (h : c.state = 2) : quietState c = 2 := by
  unfold quietState
  rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]

/-- 控制状态为 `4` 时确定性后继保持 `4`。 -/
theorem quietState_of_four {c : Config} (h : c.state = 4) : quietState c = 4 := by
  unfold quietState
  rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide),
    if_neg (by rw [h]; decide)]

/-- 分支后继之一在下一格数据位为 `1` 时进入接受态。 -/
theorem branchAccept_state_of_re {c : Config} (h : (c.tape (c.head + 1)).re = 1) :
    (branchAccept c).state = 1 := by
  unfold branchAccept
  show (if (c.tape (c.head + 1)).re = 1 then 1 else 4) = 1
  rw [if_pos h]

/-- 分支后继之一在下一格数据位不为 `1` 时进入中性态。 -/
theorem branchAccept_state_of_re_ne {c : Config} (h : (c.tape (c.head + 1)).re ≠ 1) :
    (branchAccept c).state = 4 := by
  unfold branchAccept
  show (if (c.tape (c.head + 1)).re = 1 then 1 else 4) = 4
  rw [if_neg h]

/-! ## κ 上界：样例机器的全局 κ ≤ 1，非 token 格局的 0 层计算 -/

/-- 从任意格局出发，第一步之后的所有格局都是 `Stable` 且读到非 token；
因此任何可达计算的分支步数至多 1。 -/
theorem reach_stable_runsWith (c : Config) :
    ∀ ⦃c' : Config⦄, Reach encodingNext c c' →
      (c' = c ∨ (Stable c' ∧ (Read c').im = false)) ∧
        Kappa.RunsWith encodingMachine c 1 c' := by
  intro c' hr
  induction hr with
  | refl => exact ⟨Or.inl rfl, Kappa.RunsWith.refl c 1⟩
  | tail _ hstep ih =>
      refine ⟨Or.inr ⟨next_stable hstep, next_read_false hstep⟩, ?_⟩
      rcases ih with ⟨hinv, hrun⟩
      rcases hinv with hbc | ⟨_, hread⟩
      · rw [hbc] at hstep
        by_cases him : (Read c).im = true
        · exact Kappa.RunsWith.branch ⟨hstep, him⟩ (Kappa.RunsWith.refl _ 0)
        · have hfalse : (Read c).im = false := by
            cases hh : (Read c).im
            · rfl
            · exact absurd hh him
          exact Kappa.runsWith_mono
            (Kappa.RunsWith.quiet ⟨hstep, hfalse⟩ (Kappa.RunsWith.refl _ 0))
            (Nat.zero_le 1)
      · exact Kappa.runsWith_quiet_suffix hrun ⟨hstep, hread⟩

/-- 样例机器的全局 κ ≤ 1。 -/
theorem encodingMachine_kappa_le_one : Kappa.KappaLe encodingMachine 1 := by
  intro c c' hr
  exact (reach_stable_runsWith c hr).2

/-- 样例机器相对于**任意**初始格局都满足 κ ≤ 1。 -/
theorem encodingMachine_kappaFrom_one (c : Config) : KappaLeFrom encodingMachine c 1 :=
  fun _ hr => (reach_stable_runsWith c hr).2

/-- 若初始格局读到非 token，则从它出发的一切可达计算都是 0 层（全确定性）的。 -/
theorem reach_quiet_runsWith {c : Config} (hc : (Read c).im = false) :
    ∀ ⦃c' : Config⦄, Reach encodingNext c c' →
      (c' = c ∨ (Stable c' ∧ (Read c').im = false)) ∧
        Kappa.RunsWith encodingMachine c 0 c' := by
  intro c' hr
  induction hr with
  | refl => exact ⟨Or.inl rfl, Kappa.RunsWith.refl c 0⟩
  | tail _ hstep ih =>
      refine ⟨Or.inr ⟨next_stable hstep, next_read_false hstep⟩, ?_⟩
      rcases ih with ⟨hinv, hrun⟩
      rcases hinv with hbc | ⟨_, hread⟩
      · rw [hbc] at hstep
        exact Kappa.RunsWith.quiet ⟨hstep, hc⟩ (Kappa.RunsWith.refl _ 0)
      · exact Kappa.runsWith_quiet_suffix hrun ⟨hstep, hread⟩

/-- 读到非 token 的初始格局的相对 κ ≤ 0。 -/
theorem encodingMachine_kappaFrom_zero_of_read_false {c : Config}
    (hc : (Read c).im = false) : KappaLeFrom encodingMachine c 0 :=
  fun _ hr => (reach_quiet_runsWith hc hr).2

/-- **`e2` 编码的相对 κ ≤ 0**：`e2` 的初始格局读到非 token，故从它出发全确定性。 -/
theorem encodingMachine_kappaFrom_e2_zero (b : Bool) :
    KappaLeFrom encodingMachine (e2Cfg b) 0 :=
  encodingMachine_kappaFrom_zero_of_read_false (e2Cfg_read_im b)

/-! ## 后继的分类与样例机器的判定能力 -/

/-- 读到 token 的格局，其后继必是两个分支后继之一。 -/
theorem next_eq_branch_of_token {c c' : Config} (h : encodingNext c c')
    (him : (Read c).im = true) : c' = branchAccept c ∨ c' = branchNeutral c := by
  rcases h with ⟨_, hb⟩ | ⟨hq, _⟩
  · exact hb
  · rw [him] at hq; cases hq

/-- 读到非 token 的格局，其后继必是确定性后继。 -/
theorem next_eq_quiet_of_nonToken {c c' : Config} (h : encodingNext c c')
    (him : (Read c).im = false) : c' = quietSucc c := by
  rcases h with ⟨ht, _⟩ | ⟨_, hq⟩
  · rw [him] at ht; cases ht
  · exact hq

/-- 中性分支后继的控制状态为 `2`。 -/
theorem branchNeutral_state (c : Config) : (branchNeutral c).state = 2 := rfl

/-- `e1`（`b = true`）的分支后继之一下一格数据位为 `1`，进入接受态。 -/
theorem e1_branchAccept_state_true : (branchAccept (e1Cfg true)).state = 1 := by
  apply branchAccept_state_of_re
  show ((e1Cfg true).tape 1).re = 1
  rw [e1Cfg_tape_one_re]
  simp

/-- `e1`（`b = false`）的分支后继之一下一格数据位为 `0`，进入中性态。 -/
theorem e1_branchAccept_state_false : (branchAccept (e1Cfg false)).state = 4 := by
  apply branchAccept_state_of_re_ne
  show ((e1Cfg false).tape 1).re ≠ 1
  rw [e1Cfg_tape_one_re]
  exact rat_zero_ne_one

/-- 控制状态为 `2` 的格局，其确定性后继控制状态仍为 `2`。 -/
theorem quietSucc_state_of_two {c : Config} (h : c.state = 2) : (quietSucc c).state = 2 :=
  quietState_of_two h

/-- 控制状态为 `4` 的格局，其确定性后继控制状态仍为 `4`。 -/
theorem quietSucc_state_of_four {c : Config} (h : c.state = 4) : (quietSucc c).state = 4 :=
  quietState_of_four h

/-- `e2` 的初始格局读数为 `b` 时，确定性后继的控制状态为 `b ? 1 : 2`。 -/
theorem quietState_e2Cfg (b : Bool) :
    quietState (e2Cfg b) = if b then 1 else 2 := by
  rw [quietState_of_zero (c := e2Cfg b) rfl]
  rw [e2Cfg_read_re]
  cases b
  · exact valueState_zero
  · exact valueState_one

/-- `e2` 的初始格局的确定性后继的控制状态。 -/
theorem quietSucc_state_e2Cfg (b : Bool) :
    (quietSucc (e2Cfg b)).state = if b then 1 else 2 :=
  quietState_e2Cfg b

/-- **`e1`（`b = true`）被样例机器接受**（走"接受"分支后继）。 -/
theorem encodingMachine_accepts_e1_true : Accepts encodingMachine (e1Cfg true) := by
  refine ⟨branchAccept (e1Cfg true), ?_, e1_branchAccept_state_true⟩
  exact Reach.tail (Reach.refl _) (Or.inl ⟨e1Cfg_read_im true, Or.inl rfl⟩)

/-- **`e1`（`b = false`）不被样例机器接受**：可达格局的状态只可能是 0（初始）、2 或 4。 -/
theorem e1_reach_invariant_false :
    ∀ c', Reach encodingNext (e1Cfg false) c' →
      c' = e1Cfg false ∨
        ((c'.state = 2 ∨ c'.state = 4) ∧ (Read c').im = false) := by
  intro c' hr
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      rcases ih with hmid | ⟨hstate, hread⟩
      · rw [hmid] at hstep
        rcases next_eq_branch_of_token hstep (e1Cfg_read_im false) with hb | hn
        · rw [hb]
          exact Or.inr ⟨Or.inr e1_branchAccept_state_false, branchAccept_read_false _⟩
        · rw [hn]
          exact Or.inr ⟨Or.inl (branchNeutral_state _), branchNeutral_read_false _⟩
      · have hq := next_eq_quiet_of_nonToken hstep hread
        rw [hq]
        refine Or.inr ⟨?_, quietSucc_read_false _⟩
        rcases hstate with h2 | h4
        · exact Or.inl (quietSucc_state_of_two h2)
        · exact Or.inr (quietSucc_state_of_four h4)

/-- **`e1`（`b = false`）不被样例机器接受**。 -/
theorem encodingMachine_not_accepts_e1_false : ¬ Accepts encodingMachine (e1Cfg false) := by
  intro ⟨c', hr, hstate⟩
  rcases e1_reach_invariant_false c' hr with heq | ⟨h24, _⟩
  · rw [heq] at hstate
    exact absurd hstate (by decide)
  · rcases h24 with h2 | h4
    · rw [h2] at hstate; exact absurd hstate (by decide)
    · rw [h4] at hstate; exact absurd hstate (by decide)

/-- **`e2`（`b = true`）被样例机器接受**（确定性一步写入接受态）。 -/
theorem encodingMachine_accepts_e2_true : Accepts encodingMachine (e2Cfg true) := by
  refine ⟨quietSucc (e2Cfg true), ?_, ?_⟩
  · exact Reach.tail (Reach.refl _) (Or.inr ⟨e2Cfg_read_im true, rfl⟩)
  · rw [quietSucc_state_e2Cfg]
    rfl

/-- **`e2`（`b = false`）的可达格局状态只可能是 0（初始）或 2**。 -/
theorem e2_reach_invariant_false :
    ∀ c', Reach encodingNext (e2Cfg false) c' →
      c' = e2Cfg false ∨ (c'.state = 2 ∧ (Read c').im = false) := by
  intro c' hr
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      rcases ih with hmid | ⟨hstate, hread⟩
      · rw [hmid] at hstep
        have hq := next_eq_quiet_of_nonToken hstep (e2Cfg_read_im false)
        rw [hq]
        exact Or.inr ⟨by rw [quietSucc_state_e2Cfg]; rfl, quietSucc_read_false _⟩
      · have hq := next_eq_quiet_of_nonToken hstep hread
        rw [hq]
        exact Or.inr ⟨quietSucc_state_of_two hstate, quietSucc_read_false _⟩

/-- **`e2`（`b = false`）不被样例机器接受**。 -/
theorem encodingMachine_not_accepts_e2_false : ¬ Accepts encodingMachine (e2Cfg false) := by
  intro ⟨c', hr, hstate⟩
  rcases e2_reach_invariant_false c' hr with heq | ⟨h2, _⟩
  · rw [heq] at hstate
    exact absurd hstate (by decide)
  · rw [h2] at hstate
    exact absurd hstate (by decide)

/-- 样例机器判定 `e1` 编码的判定问题。 -/
theorem encodingMachine_decides_e1 : Decides encodingMachine e1 := by
  intro b
  cases b
  · constructor
    · intro hacc
      exact absurd hacc encodingMachine_not_accepts_e1_false
    · intro h
      cases h
  · constructor
    · intro _; rfl
    · intro _; exact encodingMachine_accepts_e1_true

/-- 样例机器判定 `e2` 编码的判定问题。 -/
theorem encodingMachine_decides_e2 : Decides encodingMachine e2 := by
  intro b
  cases b
  · constructor
    · intro hacc
      exact absurd hacc encodingMachine_not_accepts_e2_false
    · intro h
      cases h
  · constructor
    · intro _; rfl
    · intro _; exact encodingMachine_accepts_e2_true

/-! ## κ 下界的编码相对性 -/

/-- 相对 κ 下的"读到 token 的格局没有后继"。 -/
theorem zero_kappa_stuck_on_token_from {M : Machine} {c : Config} (hk : KappaLeFrom M c 0)
    (hm : (Read c).im = true) : ∀ c', ¬ M.next c c' := by
  intro _c' _
  obtain ⟨d₁, d₂, hd₁, hd₂, hne⟩ := M.trigger c hm
  have r₁ : Kappa.RunsWith M c 0 d₁ := hk d₁ (Reach.tail (Reach.refl c) hd₁)
  have r₂ : Kappa.RunsWith M c 0 d₂ := hk d₂ (Reach.tail (Reach.refl c) hd₂)
  exact hne ((Kappa.runsWith_zero_of_mark hm r₁).trans
    (Kappa.runsWith_zero_of_mark hm r₂).symm)

/-- 没有后继的格局，其一切可达格局就是它自身。 -/
theorem reach_eq_of_no_next_of_machine {M : Machine} {c : Config}
    (h : ∀ d, ¬ M.next c d) : ∀ c', Reach M.next c c' → c' = c := by
  intro c' hr
  induction hr with
  | refl => rfl
  | tail _ hstep ih =>
      rw [ih] at hstep
      exact (h _ hstep).elim

/-- **第 3 级（下界，任务原版）**：任何 `KappaLe M 0` 的机器，在 `e1` 编码的初始格局
（读到 0 号格位的 token）上**没有**任何后继。 -/
theorem encoding1_needs_one {M : Machine} (hk : Kappa.KappaLe M 0) (b : Bool) (s : Nat) :
    ∀ c', ¬ M.next (⟨tape1 b, 0, s⟩ : Config) c' :=
  zero_kappa_stuck_on_token hk (e1_read_im b s)

/-- 因此 `KappaLe M 0` 的机器不能接受任何 `e1` 编码的输入。 -/
theorem encoding1_no_accept_of_kappa_zero {M : Machine} (hk : Kappa.KappaLe M 0) (b : Bool) :
    ¬ Accepts M (e1Cfg b) := by
  intro ⟨c', hr, hstate⟩
  have hno : ∀ d, ¬ M.next (e1Cfg b) d :=
    zero_kappa_stuck_on_token hk (e1Cfg_read_im b)
  have heq : c' = e1Cfg b := reach_eq_of_no_next_of_machine hno c' hr
  rw [heq] at hstate
  exact Nat.zero_ne_one hstate

/-- 相对 κ 版本：从 `e1` 输入格局出发相对 κ ≤ 0 的机器不能接受该输入。 -/
theorem encoding1_no_accept_of_kappaFrom_zero {M : Machine} (b : Bool)
    (hk : KappaLeFrom M (e1Cfg b) 0) : ¬ Accepts M (e1Cfg b) := by
  intro ⟨c', hr, hstate⟩
  have hno : ∀ d, ¬ M.next (e1Cfg b) d :=
    zero_kappa_stuck_on_token_from hk (e1Cfg_read_im b)
  have heq : c' = e1Cfg b := reach_eq_of_no_next_of_machine hno c' hr
  rw [heq] at hstate
  exact Nat.zero_ne_one hstate

/-- 编码族上的相对 κ 上界：每个输入初始格局的 κ 都不超过 `k`。 -/
def KappaLeOnEncoded (M : Machine) (e : Encoding) (k : Nat) : Prop :=
  ∀ b, KappaLeFrom M (cfgOf e b) k

/-- 全局意义下的最小 κ：存在判定的机器且 κ ≤ k，且任何判定机器的 κ 都 ≥ k。 -/
def MinKappaGlobal (e : Encoding) (k : Nat) : Prop :=
  (∃ M : Machine, Decides M e ∧ Kappa.KappaLe M k) ∧
    (∀ (M : Machine) (j : Nat), Decides M e → Kappa.KappaLe M j → k ≤ j)

/-- 编码相对意义下的最小 κ（相对于输入初始格局）。 -/
def MinKappaRelative (e : Encoding) (k : Nat) : Prop :=
  (∃ M : Machine, Decides M e ∧ KappaLeOnEncoded M e k) ∧
    (∀ (M : Machine) (j : Nat), Decides M e → KappaLeOnEncoded M e j → k ≤ j)

/-- **第 3 级（相对版本，最强可证陈述）**：`e2`（纯数据编码）有一个相对 κ ≤ 0 的
判定机器。

严格注记：任务原文要求的全局 `KappaLe M 0` 版本**不可证**——它被 `not_kappaLe_zero`
直接否定（任何 CBTM 都不可能全局 κ ≤ 0）。本定理给出在现有公理下最强为真的版本：
κ 相对于输入初始格局为 0。 -/
theorem encoding2_solvable_by_zero :
    ∃ M : Machine, Decides M e2 ∧ KappaLeOnEncoded M e2 0 :=
  ⟨encodingMachine, encodingMachine_decides_e2, fun b => encodingMachine_kappaFrom_e2_zero b⟩

/-- `e1` 的全局最小 κ 为 `1`（下界：κ ≤ 0 不可能；上界：样例机器的全局 κ ≤ 1）。 -/
theorem e1_minKappaGlobal : MinKappaGlobal e1 1 := by
  refine ⟨⟨encodingMachine, encodingMachine_decides_e1, encodingMachine_kappa_le_one⟩, ?_⟩
  intro M j hdec hk
  cases j with
  | zero =>
      exact absurd ((hdec true).mpr rfl) (encoding1_no_accept_of_kappa_zero hk true)
  | succ j => exact Nat.succ_le_succ (Nat.zero_le j)

/-- `e2` 的全局最小 κ 同样为 `1`：不存在 `KappaLe 0` 的机器。 -/
theorem e2_minKappaGlobal : MinKappaGlobal e2 1 := by
  refine ⟨⟨encodingMachine, encodingMachine_decides_e2, encodingMachine_kappa_le_one⟩, ?_⟩
  intro M j _ hk
  cases j with
  | zero => exact absurd hk (not_kappaLe_zero M)
  | succ j => exact Nat.succ_le_succ (Nat.zero_le j)

/-- `e1` 的相对最小 κ 为 `1`。 -/
theorem e1_minKappaRelative : MinKappaRelative e1 1 := by
  refine ⟨⟨encodingMachine, encodingMachine_decides_e1,
    fun b => encodingMachine_kappaFrom_one (e1Cfg b)⟩, ?_⟩
  intro M j hdec hk
  cases j with
  | zero =>
      exact absurd ((hdec true).mpr rfl)
        (encoding1_no_accept_of_kappaFrom_zero true (hk true))
  | succ j => exact Nat.succ_le_succ (Nat.zero_le j)

/-- `e2` 的相对最小 κ 为 `0`。 -/
theorem e2_minKappaRelative : MinKappaRelative e2 0 := by
  refine ⟨⟨encodingMachine, encodingMachine_decides_e2,
    fun b => encodingMachine_kappaFrom_e2_zero b⟩, ?_⟩
  intro M j _ _
  exact Nat.zero_le j

/-- **编码相对性（主定理）**：同一个有限判定问题在两种编码下的最小 κ 不同：

* 相对意义下：`e1`（token 前缀）的最小 κ 为 `1`，`e2`（纯数据）的最小 κ 为 `0`；
* 但全局意义下：两种编码的最小 κ 都是 `1`——因为全局 κ ≤ 0 对任何机器都不可能
  （`not_kappaLe_zero`）。即：κ 下界的"0 vs 1"差异只存在于**编码相对**的测量中。 -/
theorem encoding_relativity :
    MinKappaRelative e1 1 ∧ MinKappaRelative e2 0 ∧
      MinKappaGlobal e1 1 ∧ MinKappaGlobal e2 1 :=
  ⟨e1_minKappaRelative, e2_minKappaRelative, e1_minKappaGlobal, e2_minKappaGlobal⟩

/-- 全局最小 κ 与编码无关：两种编码都是 `1`。 -/
theorem global_minKappa_encoding_independent : MinKappaGlobal e1 1 ∧ MinKappaGlobal e2 1 :=
  ⟨e1_minKappaGlobal, e2_minKappaGlobal⟩

/-! ## 公理审计 -/

#print axioms zero_kappa_stuck_on_token
#print axioms not_kappaLe_zero
#print axioms encodingMachine_kappa_le_one
#print axioms encodingMachine_decides_e1
#print axioms encodingMachine_decides_e2
#print axioms encoding1_needs_one
#print axioms encoding1_no_accept_of_kappa_zero
#print axioms encoding2_solvable_by_zero
#print axioms e1_minKappaRelative
#print axioms e2_minKappaRelative
#print axioms e1_minKappaGlobal
#print axioms e2_minKappaGlobal
#print axioms encoding_relativity

end KappaEncoding
end QC
