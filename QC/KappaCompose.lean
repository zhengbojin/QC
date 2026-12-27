/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaUnify
import QC.CBTMPoly
import QC.PCharacterization

/-!
# QC：κ 在机器串联下的合成律（纲领 1 的最后一块）

## 本文件在做什么

在 `QC.CBTMPoly` 中，`seqMachine M₁ M₂` 用控制状态的**奇偶性**编码相位标签
（偶数 = `tag1`，相位 1，运行 `M₁`；奇数 = `tag2`，相位 2，运行 `M₂`），并把
"先跑 `M₁`、停机后接着跑 `M₂`"的串联建模为一台合法的 ACC₀-CBTM。
`CBTMPoly.polyTime_closure` 已经机检了 **P 类对串联封闭**（确定性 + 多项式时间），
其时间界为 `p₁ n + p₂ n + 1`（`+1` 是切换步的时间开销）。

本文件补上**选择层数向量 κ⃗ 的合成律**，并把两块对齐：

* **第 1 级（分支计数分解）**：串联机器上的一条精确计数 run 的分支数
  **恰好**分解为 `M₁` 段的分支数 + `M₂` 段的分支数；**相位标签步的开销是 0**
  （不是 1）。反向的"精确可加性可达"也机检了（`runsExact_seq_switch_assembled`）：
  两段 run 拼起来的分支数恰为 `m + l`。关键机检点：切换步 `tag1 a₀ → tag2 a₀`
  （`M₁` 在 `a₀` 停机时发生）的读数是 `Read a₀`，由 `read_false_of_no_next` 其虚部为
  `false`，故它是 **quiet 步**，在 `RunsExact` 中不增加分支计数。这是串联与
  `Kappa.BranchStep` 标记机制之间唯一可能的冲突点，本文件把它机检掉了
  （`tagSwitch_quiet`、`tagSwitch_not_branch`）。
* **第 2 级（合成律，`Canon` 形式）**：`canon_seq`——
  若 `KappaCanon.Canon M₁ c₀ k`，且 `M₂` 从**任一读到虚部 `0` 的格局**出发有
  `l` 层界，则 `KappaCanon.Canon (seqMachine M₁ M₂) (tag1 c₀) (k + l)`。
  与时间界对齐：时间多 1 步切换，κ 多 0 层。
* **第 3 级（与时间界对齐）**：`P_CBTM_seq`——`IsP_CBTM M₁ c₀ n` 与 `M₂` 在安静格局上
  多项式时间且确定性蕴含 `IsP_CBTM (seqMachine M₁ M₂) (tag1 c₀) n`；
  `seq_time_kappa` 把时间界 `T₁ + 1 + T₂` 与层数界 `k + l` 并排陈述；
  `canon_seq_zero`：两个 0 层界合成后合成机器仍有 0 层界（`Canon … 0`）。
* **第 4 级（说明）**：见本节、"合成律的准确形式"与文件末尾。

## 合成律的准确形式（诚实说明）

1. **接口要求初始格局带相位标签。** `seqMachine` 用控制状态的奇偶性决定相位，
   因此"从初始格局 `c₀` 出发跑 `M₁`"在串联机器里的准确写法是从 `tag1 c₀` 出发；
   这也正是 `CBTMPoly.seqMachine_timeBounded` / `polyTime_closure` 的结论形状。
   对**任意**（未标签的）初始格局 `c₀`，不存在仅由 `Canon M₁ c₀ k` 推出结论的定理：
   若 `c₀.state` 为奇数，串联机器实际直接运行 `M₂`（相位 2）；
   若为偶数，则 `c₀ = tag1 (untag c₀)`，而 `M₁` 看到的是 `untag c₀` 而非 `c₀`，
   故需要 `Canon M₁ (untag c₀) k`。这两种一般形式也机检为
   `canon_seq_of_state_even` / `canon_seq_of_state_odd`
   （以及 `P_CBTM_seq_of_state_even`）。
2. **`M₁` 停机格局的安静性自动成立**，不需要额外假设：由 `read_false_of_no_next`，
   停机（无后继）格局的读数虚部必为 `0`。`M₂` 的"安静格局相对"假设则不可去掉：
   串联机器没有"复制输入 / 重置带"的操作，`M₂` 只能从 `M₁` 的停机格局继续
   （与 `CBTMPoly.polyTime_closure` 的建模限制一致，见该文件"串联"一节）。
3. **相位标签开销是 0，不是 1。** 时间界里切换步占 1 步（`T₁ + 1 + T₂`），
   但 κ 的分支计数里它占 **0** 层（`k + l`）。两者不矛盾：quiet 步只消耗时间、
   不引入新的选择层。`runsExact_seq_decomp` 给出的正是精确等式 `n = m + l`。
4. **这就是纲领 1 的最后一块：`κ⃗` 在串联下可加（至多差常数）。**
   本文件的机检结论更强：差常数是 0（`n = m + l`），即 `κ⃗` 在串联下精确可加。

## 内容与分级

**第 0 级（准备）**
* 读数不变性：`read_tag1`、`read_tag1_im`、`read_tag2`、`read_tag2_im`；
* 单步构造：`seqNext_tag1_of_next`、`seqNext_tag1_switch`、`seqNext_tag2_of_next`；
* 单步提升：`quietStep_tag1`、`branchStep_tag1`、`quietStep_tag2`、`branchStep_tag2`
  （串联机器的 quiet / branch 步与其对应子机器的 quiet / branch 步一致）；
* **相位标签步是 quiet 步**：`tagSwitch_quiet`、`tagSwitch_not_branch`。

**第 1 级（分支计数分解）**
* `runsExact_seq_phase_decomp`：串联 run 的相位分解（从任意格局出发，同时刻画两个相位）；
* `runsExact_seq_tag2`：相位 2 的 run 就是 `M₂` 的 run（分支数相同）；
* `runsExact_seq_decomp`：相位 1 的精确分解——要么全程是 `M₁` 的 run（分支数相同），
  要么在停机处切换：`n = m + l`，其中 `m` 是 `M₁` 段的分支数、`l` 是 `M₂` 段的分支数，
  切换步贡献 **0**；
* `runsExact_trans`：精确计数 run 的拼接（分支数相加）；
* `runsExact_seq_tag1_lift` / `runsExact_seq_tag2_lift`：把子机器的 run 提升到对应相位
  （分支数相同）；
* `runsExact_seq_switch_assembled`：精确可加性**可达**——`M₁` 段 + 切换步 + `M₂` 段
  拼出的 run 分支数恰为 `m + l`（与分解合起来说明 `n = m + l` 不是仅上界）；
* `runsExact_seq_branch_le`：`n ≤ k + l` 的不等式形式（层数界的形式）。

**第 2 级（合成律）**
* `canon_seq`：`Canon M₁ c₀ k → (∀ a, Read a quiet → Canon M₂ a l) →
  Canon (seqMachine M₁ M₂) (tag1 c₀) (k + l)`；
* `canon_seq_zero`：两个 0 层界合成 `Canon (seqMachine M₁ M₂) (tag1 c₀) 0`；
* `canon_seq_of_state_even` / `canon_seq_of_state_odd`：任意初始格局的一般形式；
* `canon_seq_nonvacuous`：假设可同时满足（`haltMachine` 实例），故合成律不是空定理。

**第 3 级（与时间界对齐）**
* `seq_time_kappa`：时间界 `T₁ + 1 + T₂` 与层数界 `k + l` 并排；
* `P_CBTM_seq`：复用 `CBTMPoly.polyTimeOnInput_seq` 与第 2 级合成律得到
  `IsP_CBTM (seqMachine M₁ M₂) (tag1 c₀) n`；
* `P_CBTM_seq_of_state_even`：一般（偶数状态）初始格局版本；
* `seq_time_kappa_nonvacuous`：时间界与层数界同时可满足。

## 实现说明

* 只依赖 `QC.KappaUnify`（从而 `QC.PCharacterization`、`QC.CBTMPoly`、
  `QC.KappaRelative`、`QC.KappaStructure`），不引入新公理；
* 未使用 `sorry`/`admit`/`native_decide`；文件末尾 `#print axioms` 给出审计。
-/

set_option autoImplicit false

namespace QC
namespace KappaCompose

open CBTMPoly
open KappaRelative (RunsExact)

/-! ## 第 0 级：相位标签的读数不变性 -/

/-- `tag1` 只改控制状态（加相位标签 1），带与读写头不动，故读数不变。 -/
theorem read_tag1 (a : Config) : Read (tag1 a) = Read a := rfl

/-- 相位 1 标签不改变读数的虚部。 -/
theorem read_tag1_im (a : Config) : (Read (tag1 a)).im = (Read a).im := rfl

/-- `tag2` 只改控制状态（加相位标签 2），带与读写头不动，故读数不变。 -/
theorem read_tag2 (a : Config) : Read (tag2 a) = Read a := rfl

/-- 相位 2 标签不改变读数的虚部。 -/
theorem read_tag2_im (a : Config) : (Read (tag2 a)).im = (Read a).im := rfl

/-! ## 第 0 级：串联机器的单步构造与单步提升 -/

/-- 相位 1：`M₁` 的一步提升为串联机器的一步（相位标签保持）。 -/
theorem seqNext_tag1_of_next {M₁ M₂ : Machine} {a b : Config} (h : M₁.next a b) :
    seqNext M₁ M₂ (tag1 a) (tag1 b) := by
  unfold seqNext
  rw [tag1_mod a, if_pos rfl, untag_tag1]
  exact Or.inl ⟨b, h, rfl⟩

/-- 相位 1：`M₁` 停机（无后继）后切换到相位 2。 -/
theorem seqNext_tag1_switch {M₁ M₂ : Machine} {a : Config}
    (hnone : ∀ b : Config, ¬ M₁.next a b) :
    seqNext M₁ M₂ (tag1 a) (tag2 a) := by
  unfold seqNext
  rw [tag1_mod a, if_pos rfl, untag_tag1]
  exact Or.inr ⟨hnone, rfl⟩

/-- 相位 2：`M₂` 的一步提升为串联机器的一步（相位标签保持）。 -/
theorem seqNext_tag2_of_next {M₁ M₂ : Machine} {a b : Config} (h : M₂.next a b) :
    seqNext M₁ M₂ (tag2 a) (tag2 b) := by
  unfold seqNext
  rw [tag2_mod a]
  rw [if_neg (by decide : ¬ ((1 : Nat) = 0)), untag_tag2]
  exact ⟨b, h, rfl⟩

/-- 相位 1 的 quiet 步对应 `M₁` 的 quiet 步：相位标签不改变读数，故分支标记一致。 -/
theorem quietStep_tag1 {M₁ M₂ : Machine} {a b : Config}
    (h : Kappa.QuietStep (seqMachine M₁ M₂) (tag1 a) (tag1 b)) :
    Kappa.QuietStep M₁ a b := by
  rcases seqNext_tag1_cases h.1 with ⟨b', hn, heq⟩ | ⟨_, heq⟩
  · have hb : b = b' := tag1_inj heq
    subst hb
    exact ⟨hn, h.2⟩
  · exact absurd heq (tag1_ne_tag2 b a)

/-- 相位 1 的 branch 步对应 `M₁` 的 branch 步。切换步是 quiet 步，故不可能误分类。 -/
theorem branchStep_tag1 {M₁ M₂ : Machine} {a b : Config}
    (h : Kappa.BranchStep (seqMachine M₁ M₂) (tag1 a) (tag1 b)) :
    Kappa.BranchStep M₁ a b := by
  rcases seqNext_tag1_cases h.1 with ⟨b', hn, heq⟩ | ⟨hnone, heq⟩
  · have hb : b = b' := tag1_inj heq
    subst hb
    exact ⟨hn, h.2⟩
  · exfalso
    have hf : (Read a).im = false := read_false_of_no_next hnone
    have ht : (Read a).im = true := h.2
    rw [hf] at ht
    exact absurd ht (by decide)

/-- 相位 2 的 quiet 步对应 `M₂` 的 quiet 步。 -/
theorem quietStep_tag2 {M₁ M₂ : Machine} {a b : Config}
    (h : Kappa.QuietStep (seqMachine M₁ M₂) (tag2 a) (tag2 b)) :
    Kappa.QuietStep M₂ a b := by
  rcases seqNext_tag2_cases h.1 with ⟨b', hn, heq⟩
  have hb : b = b' := tag2_inj heq
  subst hb
  exact ⟨hn, h.2⟩

/-- 相位 2 的 branch 步对应 `M₂` 的 branch 步。 -/
theorem branchStep_tag2 {M₁ M₂ : Machine} {a b : Config}
    (h : Kappa.BranchStep (seqMachine M₁ M₂) (tag2 a) (tag2 b)) :
    Kappa.BranchStep M₂ a b := by
  rcases seqNext_tag2_cases h.1 with ⟨b', hn, heq⟩
  have hb : b = b' := tag2_inj heq
  subst hb
  exact ⟨hn, h.2⟩

/-! ### 关键机检点：相位标签步是 quiet 步（不增分支计数） -/

/-- **相位标签开销为 0（核心机检点）**：`M₁` 在 `a` 停机（无后继）时，从 `tag1 a`
到 `tag2 a` 的切换步是 **quiet 步**。

理由：切换步的读数就是 `Read (tag1 a) = Read a`，而停机格局由
`read_false_of_no_next` 保证读数虚部为 `false`。因此在 `RunsExact` 中这一步
不增加分支计数——串联的相位标签开销是 **0**，不是 1。 -/
theorem tagSwitch_quiet {M₁ M₂ : Machine} {a : Config}
    (hnone : ∀ b : Config, ¬ M₁.next a b) :
    Kappa.QuietStep (seqMachine M₁ M₂) (tag1 a) (tag2 a) :=
  ⟨seqNext_tag1_switch hnone, read_false_of_no_next (M := M₁) (c := a) hnone⟩

/-- **相位标签步不是 branch 步**：切换步的读数虚部为 `false`，故它永远不可能是
`Kappa.BranchStep`（不引入选择层）。 -/
theorem tagSwitch_not_branch {M₁ M₂ : Machine} {a : Config}
    (hnone : ∀ b : Config, ¬ M₁.next a b) :
    ¬ Kappa.BranchStep (seqMachine M₁ M₂) (tag1 a) (tag2 a) := by
  intro hb
  have hf : (Read (tag1 a)).im = false := read_false_of_no_next (M := M₁) (c := a) hnone
  have ht : (Read (tag1 a)).im = true := hb.2
  rw [hf] at ht
  exact absurd ht (by decide)

/-! ## 第 1 级：串联 run 的相位分解 -/

/-- **第 1 级（相位分解，核心引理）**：串联机器上的一条精确计数 run，按起点所在相位
分解：

* 若起点是相位 1（`c = tag1 a`），则要么全程停在相位 1，且就是 `M₁` 的一条 run
  （分支数相同）；要么在某个 `M₁` 停机格局 `a₀` 处切换到相位 2，此后是 `M₂` 的一条 run，
  总分支数 `n = m + l`（`m` 为 `M₁` 段、`l` 为 `M₂` 段；切换步是 quiet 步，贡献 0）；
* 若起点是相位 2（`c = tag2 a`），则它就是 `M₂` 的一条 run（分支数相同）。

证明对 `RunsExact` 归纳；每一步用 `quietStep_tag1` / `branchStep_tag1` /
`quietStep_tag2` / `branchStep_tag2` 把 quiet / branch 分类传回子机器，
用 `tagSwitch_quiet` 说明切换步不贡献分支计数。 -/
theorem runsExact_seq_phase_decomp {M₁ M₂ : Machine} :
    ∀ (c : Config) (n : Nat) (c' : Config),
      RunsExact (seqMachine M₁ M₂) c n c' →
        (∀ a : Config, c = tag1 a →
          (∃ a' : Config, c' = tag1 a' ∧ RunsExact M₁ a n a') ∨
            (∃ (a₀ a' : Config) (m l : Nat),
              RunsExact M₁ a m a₀ ∧ (∀ b : Config, ¬ M₁.next a₀ b) ∧
                n = m + l ∧ RunsExact M₂ a₀ l a' ∧ c' = tag2 a')) ∧
        (∀ a : Config, c = tag2 a →
          ∃ a' : Config, c' = tag2 a' ∧ RunsExact M₂ a n a') := by
  intro c n c' h
  induction h with
  | refl c =>
      constructor
      · intro a ha
        subst ha
        exact Or.inl ⟨a, rfl, RunsExact.refl a⟩
      · intro a ha
        subst ha
        exact ⟨a, rfl, RunsExact.refl a⟩
  | quiet hstep hsub ih =>
      constructor
      · intro a ha
        subst ha
        rcases seqNext_tag1_cases hstep.1 with ⟨b, hn, heq⟩ | ⟨hnone, heq⟩
        · -- 相位 1 继续：`M₁` 的一步（quiet）
          subst heq
          rcases ih.1 b rfl with
            ⟨a', hc', hr⟩ | ⟨a₀, a', m, l, hrM, hterm, hn_eq, hrM₂, hc'⟩
          · exact Or.inl ⟨a', hc', RunsExact.quiet ⟨hn, hstep.2⟩ hr⟩
          · exact Or.inr
              ⟨a₀, a', m, l, RunsExact.quiet ⟨hn, hstep.2⟩ hrM, hterm, hn_eq, hrM₂, hc'⟩
        · -- 切换步（quiet）：`M₁` 停机，之后全部在相位 2
          subst heq
          obtain ⟨a', hc', hr⟩ := ih.2 a rfl
          exact Or.inr
            ⟨a, a', 0, _, RunsExact.refl a, hnone, (Nat.zero_add _).symm, hr, hc'⟩
      · intro a ha
        subst ha
        rcases seqNext_tag2_cases hstep.1 with ⟨b, hn, heq⟩
        subst heq
        obtain ⟨a', hc', hr⟩ := ih.2 b rfl
        exact ⟨a', hc', RunsExact.quiet ⟨hn, hstep.2⟩ hr⟩
  | branch hstep hsub ih =>
      constructor
      · intro a ha
        subst ha
        rcases seqNext_tag1_cases hstep.1 with ⟨b, hn, heq⟩ | ⟨hnone, heq⟩
        · -- 相位 1 继续：`M₁` 的一步（branch）
          subst heq
          rcases ih.1 b rfl with
            ⟨a', hc', hr⟩ | ⟨a₀, a', m, l, hrM, hterm, hn_eq, hrM₂, hc'⟩
          · exact Or.inl ⟨a', hc', RunsExact.branch ⟨hn, hstep.2⟩ hr⟩
          · refine Or.inr
              ⟨a₀, a', m + 1, l, RunsExact.branch ⟨hn, hstep.2⟩ hrM, hterm, ?_, hrM₂, hc'⟩
            omega
        · -- 切换步是 quiet 步，不可能同时是 branch 步
          exfalso
          have hf : (Read a).im = false := read_false_of_no_next hnone
          have ht : (Read a).im = true := hstep.2
          rw [hf] at ht
          exact absurd ht (by decide)
      · intro a ha
        subst ha
        rcases seqNext_tag2_cases hstep.1 with ⟨b, hn, heq⟩
        subst heq
        obtain ⟨a', hc', hr⟩ := ih.2 b rfl
        exact ⟨a', hc', RunsExact.branch ⟨hn, hstep.2⟩ hr⟩

/-- **第 1 级（相位 2 分解）**：从 `tag2 a` 出发的串联 run 就是 `M₂` 从 `a` 出发的 run，
分支数完全相同（相位标签不改变读数，故 quiet / branch 分类一致）。 -/
theorem runsExact_seq_tag2 {M₁ M₂ : Machine} {a : Config} {n : Nat} {c' : Config}
    (hr : RunsExact (seqMachine M₁ M₂) (tag2 a) n c') :
    ∃ a' : Config, c' = tag2 a' ∧ RunsExact M₂ a n a' :=
  (runsExact_seq_phase_decomp (tag2 a) n c' hr).2 a rfl

/-- **第 1 级（`runsExact_seq_decomp`，分支计数分解）**：从 `tag1 c₀` 出发的串联 run
分解为两段：

* 要么全程在相位 1：`c' = tag1 a'` 且 `RunsExact M₁ c₀ n a'`——分支数相同；
* 要么在 `M₁` 的停机格局 `a₀` 处切换：`n = m + l`，其中 `RunsExact M₁ c₀ m a₀`、
  `a₀` 无后继、`RunsExact M₂ a₀ l a'`、`c' = tag2 a'`。

于是"串联 run 的分支数 ≤ `M₁` 部分的分支数 + `M₂` 部分的分支数 + 相位标签开销"中，
**相位标签开销为 0**：`n = m + l` 是精确等式，不是不等式。 -/
theorem runsExact_seq_decomp {M₁ M₂ : Machine} {c₀ : Config} {n : Nat} {c' : Config}
    (hr : RunsExact (seqMachine M₁ M₂) (tag1 c₀) n c') :
    (∃ a' : Config, c' = tag1 a' ∧ RunsExact M₁ c₀ n a') ∨
      (∃ (a₀ a' : Config) (m l : Nat),
        RunsExact M₁ c₀ m a₀ ∧ (∀ b : Config, ¬ M₁.next a₀ b) ∧
          n = m + l ∧ RunsExact M₂ a₀ l a' ∧ c' = tag2 a') :=
  (runsExact_seq_phase_decomp (tag1 c₀) n c' hr).1 c₀ rfl

/-- **第 1 级（精确计数 run 的拼接）**：两条精确计数 run 首尾相接，分支数相加。 -/
theorem runsExact_trans {M : Machine} {c c₁ c₂ : Config} {n m : Nat}
    (h₁ : RunsExact M c n c₁) (h₂ : RunsExact M c₁ m c₂) :
    RunsExact M c (n + m) c₂ := by
  revert h₂
  induction h₁ with
  | refl c =>
      intro h₂
      rw [Nat.zero_add]
      exact h₂
  | quiet hstep hsub ih =>
      intro h₂
      exact RunsExact.quiet hstep (ih h₂)
  | branch hstep hsub ih =>
      intro h₂
      rw [Nat.add_right_comm]
      exact RunsExact.branch hstep (ih h₂)

/-- **第 1 级（相位 1 的提升）**：`M₁` 的精确计数 run 提升为串联机器相位 1 的 run，
分支数相同（相位标签不改变读数，故 quiet / branch 分类一致）。 -/
theorem runsExact_seq_tag1_lift {M₁ M₂ : Machine} {a a' : Config} {n : Nat}
    (h : RunsExact M₁ a n a') :
    RunsExact (seqMachine M₁ M₂) (tag1 a) n (tag1 a') := by
  induction h with
  | refl c => exact RunsExact.refl (tag1 c)
  | quiet hstep hsub ih =>
      exact RunsExact.quiet ⟨seqNext_tag1_of_next hstep.1, hstep.2⟩ ih
  | branch hstep hsub ih =>
      exact RunsExact.branch ⟨seqNext_tag1_of_next hstep.1, hstep.2⟩ ih

/-- **第 1 级（相位 2 的提升）**：`M₂` 的精确计数 run 提升为串联机器相位 2 的 run，
分支数相同。 -/
theorem runsExact_seq_tag2_lift {M₁ M₂ : Machine} {a a' : Config} {n : Nat}
    (h : RunsExact M₂ a n a') :
    RunsExact (seqMachine M₁ M₂) (tag2 a) n (tag2 a') := by
  induction h with
  | refl c => exact RunsExact.refl (tag2 c)
  | quiet hstep hsub ih =>
      exact RunsExact.quiet ⟨seqNext_tag2_of_next hstep.1, hstep.2⟩ ih
  | branch hstep hsub ih =>
      exact RunsExact.branch ⟨seqNext_tag2_of_next hstep.1, hstep.2⟩ ih

/-- **第 1 级（精确可加性可达）**：把 `M₁` 的一段 run、切换步（quiet，0 层）、
`M₂` 的一段 run 拼起来，得到串联机器上一条分支数**恰好**为 `m + l` 的 run。

与 `runsExact_seq_decomp` 合起来说明：分解 `n = m + l` 不仅是上界，而且可达到——
串联的分支计数精确可加，相位标签步贡献 0。 -/
theorem runsExact_seq_switch_assembled {M₁ M₂ : Machine} {a a₀ a' : Config} {m l : Nat}
    (hnone : ∀ b : Config, ¬ M₁.next a₀ b)
    (hM : RunsExact M₁ a m a₀) (hM₂ : RunsExact M₂ a₀ l a') :
    RunsExact (seqMachine M₁ M₂) (tag1 a) (m + l) (tag2 a') := by
  have h₁ : RunsExact (seqMachine M₁ M₂) (tag1 a) m (tag1 a₀) :=
    runsExact_seq_tag1_lift hM
  have h₂ : RunsExact (seqMachine M₁ M₂) (tag1 a) m (tag2 a₀) :=
    KappaRelative.runsExact_quiet_suffix h₁ (tagSwitch_quiet hnone)
  have h₃ : RunsExact (seqMachine M₁ M₂) (tag2 a₀) l (tag2 a') :=
    runsExact_seq_tag2_lift hM₂
  exact runsExact_trans h₂ h₃

/-- **第 1 级（分支计数不等式）**：若 `M₁` 从 `c₀` 出发有 `k` 层界，`M₂` 从任一安静
格局出发有 `l` 层界，则串联机器从 `tag1 c₀` 出发的每条 run 的分支数 `≤ k + l`
（相位标签开销为 0）。

这是第 2 级合成律的计数形式：`n ≤ （M₁ 段的分支数）+（M₂ 段的分支数）+ 0`。 -/
theorem runsExact_seq_branch_le {M₁ M₂ : Machine} {c₀ : Config} {k l : Nat}
    (h₁ : KappaCanon.Canon M₁ c₀ k)
    (h₂ : ∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a l)
    {c' : Config} {n : Nat}
    (hr : RunsExact (seqMachine M₁ M₂) (tag1 c₀) n c') : n ≤ k + l := by
  rcases runsExact_seq_decomp hr with
    ⟨a', _, hrM⟩ | ⟨a₀, a', m, l', hrM, hterm, hn, hrM₂, _⟩
  · exact Nat.le_trans (h₁ a' n hrM) (Nat.le_add_right k l)
  · have hm : m ≤ k := h₁ a₀ m hrM
    have hl : l' ≤ l := h₂ a₀ (read_false_of_no_next hterm) a' l' hrM₂
    omega

/-! ## 第 2 级：`Canon` 形式的合成律 -/

/-- **第 2 级（合成律，`Canon` 形式）**：若

* `M₁` 从 `c₀` 出发的每条精确计数 run 的分支数 `≤ k`（`Canon M₁ c₀ k`），
* `M₂` 从**任一读到虚部 `0` 的格局** `a` 出发的每条 run 的分支数 `≤ l`
  （`∀ a, (Read a).im = false → Canon M₂ a l`），

则串联机器 `seqMachine M₁ M₂` 从 `tag1 c₀` 出发的每条 run 的分支数 `≤ k + l`。

**相位标签开销为 0**：时间界里切换步占 1 步，但 κ 的层数里占 0 层。
`M₁` 停机格局的安静性是自动的（`read_false_of_no_next`），不需额外假设；
`M₂` 的安静格局相对假设不可去掉（串联没有重置带 / 复制输入的操作）。 -/
theorem canon_seq {M₁ M₂ : Machine} {c₀ : Config} {k l : Nat}
    (h₁ : KappaCanon.Canon M₁ c₀ k)
    (h₂ : ∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a l) :
    KappaCanon.Canon (seqMachine M₁ M₂) (tag1 c₀) (k + l) := by
  intro c' n hr
  exact runsExact_seq_branch_le h₁ h₂ hr

/-- **第 2 级（0 层界的合成）**：两个 0 层界合成后，串联机器从 `tag1 c₀` 出发仍有
0 层界：`Canon (seqMachine M₁ M₂) (tag1 c₀) 0`。

这是合成律在与 P 刻画对齐时用到的形式（P ⟺ 多项式时间 ∧ `Canon … 0`）。 -/
theorem canon_seq_zero {M₁ M₂ : Machine} {c₀ : Config}
    (h₁ : KappaCanon.Canon M₁ c₀ 0)
    (h₂ : ∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a 0) :
    KappaCanon.Canon (seqMachine M₁ M₂) (tag1 c₀) 0 := by
  simpa using canon_seq (k := 0) (l := 0) h₁ h₂

/-- **第 2 级（任意初始格局，偶数控制状态 = 相位 1）**：若初始格局的控制状态为偶数，
则它就是某个格局的相位 1 标签（`c₀ = tag1 (untag c₀)`），合成律直接适用于原始格局：
`Canon (seqMachine M₁ M₂) c₀ (k + l)`，其中 `M₁` 的界取在 `untag c₀` 上。

这是对任务中"从 `c₀` 出发"字面形式的准确回答：未标签的 `c₀` 上，`M₁` 实际看到的
格局是 `untag c₀`。 -/
theorem canon_seq_of_state_even {M₁ M₂ : Machine} {c₀ : Config} {k l : Nat}
    (heven : c₀.state % 2 = 0)
    (h₁ : KappaCanon.Canon M₁ (untag c₀) k)
    (h₂ : ∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a l) :
    KappaCanon.Canon (seqMachine M₁ M₂) c₀ (k + l) := by
  have hc : c₀ = tag1 (untag c₀) := by
    apply config_ext
    · rfl
    · rfl
    · show c₀.state = 2 * (c₀.state / 2)
      have h := Nat.div_add_mod c₀.state 2
      omega
  rw [hc]
  exact canon_seq h₁ h₂

/-- **第 2 级（任意初始格局，奇数控制状态 = 相位 2）**：若初始格局的控制状态为奇数，
则它已是某个格局的相位 2 标签（`c₀ = tag2 (untag c₀)`），串联机器直接从相位 2 启动，
只运行 `M₂`；若 `M₂` 从该安静格局出发有 `l` 层界，则 `Canon (seqMachine M₁ M₂) c₀ l`。 -/
theorem canon_seq_of_state_odd {M₁ M₂ : Machine} {c₀ : Config} {l : Nat}
    (hodd : c₀.state % 2 = 1)
    (hquiet : (Read c₀).im = false)
    (h₂ : ∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a l) :
    KappaCanon.Canon (seqMachine M₁ M₂) c₀ l := by
  have hc : c₀ = tag2 (untag c₀) := by
    apply config_ext
    · rfl
    · rfl
    · show c₀.state = 2 * (c₀.state / 2) + 1
      have h := Nat.div_add_mod c₀.state 2
      omega
  rw [hc]
  intro c' n hr
  obtain ⟨a', _, hrM₂⟩ := runsExact_seq_tag2 hr
  have hq : (Read (untag c₀)).im = false := hquiet
  exact h₂ (untag c₀) hq a' n hrM₂

/-! ### 第 2 级的非空性 -/

/-- `CBTMPoly.haltMachine` 从 `haltCfg` 出发有 0 层界。 -/
theorem haltMachine_canon_zero :
    KappaCanon.Canon CBTMPoly.haltMachine CBTMPoly.haltCfg 0 :=
  PChar.kappaLeFrom_zero_of_deterministic CBTMPoly.haltMachine_deterministic

/-- `CBTMPoly.haltMachine` 从任一安静格局出发有 0 层界。 -/
theorem haltMachine_canon_zero_of_read_false {a : Config} (h : (Read a).im = false) :
    KappaCanon.Canon CBTMPoly.haltMachine a 0 :=
  PChar.kappaLeFrom_zero_of_deterministic (CBTMPoly.haltMachine_deterministicOnQuiet a h)

/-- **第 2 级的非空性**：`canon_seq` 的假设可以同时满足（取 `M₁ = M₂ = haltMachine`，
`c₀ = haltCfg`，`k = l = 0`），故合成律不是空定理。 -/
theorem canon_seq_nonvacuous :
    ∃ (M₁ M₂ : Machine) (c₀ : Config),
      KappaCanon.Canon M₁ c₀ 0 ∧
        (∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a 0) ∧
          KappaCanon.Canon (seqMachine M₁ M₂) (tag1 c₀) 0 :=
  ⟨CBTMPoly.haltMachine, CBTMPoly.haltMachine, CBTMPoly.haltCfg,
    haltMachine_canon_zero,
    fun _ h => haltMachine_canon_zero_of_read_false h,
    canon_seq_zero haltMachine_canon_zero
      (fun _ h => haltMachine_canon_zero_of_read_false h)⟩

/-! ## 第 3 级：与时间界对齐 -/

/-- **第 3 级（时间界与层数界并排）**：串联机器从 `tag1 c₀` 出发

* 在 `T₁ + 1 + T₂` 步内停机（`+1` 是相位切换步的时间开销，
  `CBTMPoly.seqMachine_timeBounded`）；
* 且每条 run 的分支数 `≤ k + l`（相位切换步的分支开销为 **0**，`canon_seq`）。

两者对齐：同一台串联机器，时间加 1，层数加 0。 -/
theorem seq_time_kappa {M₁ M₂ : Machine} {c₀ : Config} {T₁ T₂ k l : Nat}
    (hT₁ : CBTMPoly.TimeBoundedFrom M₁ c₀ T₁)
    (hT₂ : ∀ a : Config, (Read a).im = false → CBTMPoly.TimeBoundedFrom M₂ a T₂)
    (hκ₁ : KappaCanon.Canon M₁ c₀ k)
    (hκ₂ : ∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a l) :
    CBTMPoly.TimeBoundedFrom (seqMachine M₁ M₂) (tag1 c₀) (T₁ + 1 + T₂) ∧
      KappaCanon.Canon (seqMachine M₁ M₂) (tag1 c₀) (k + l) :=
  ⟨CBTMPoly.seqMachine_timeBounded hT₁ hT₂, canon_seq hκ₁ hκ₂⟩

/-- **第 3 级（`P_CBTM_seq`，P 类对串联封闭的 κ 版）**：若

* `M₁` 从 `c₀` 出发是 P 类机器（确定性 + 多项式时间），
* `M₂` 在安静格局（读到虚部 `0`）上有一致的多项式时间界，且在安静格局上确定，

则串联机器 `seqMachine M₁ M₂` 从 `tag1 c₀` 出发仍是 P 类机器。

证明复用：时间部分 `CBTMPoly.polyTimeOnInput_seq`（多项式 + 多项式 + 1 仍是多项式）；
确定性部分经 **第 2 级合成律** 得到 0 层界 `Canon (seqMachine M₁ M₂) (tag1 c₀) 0`，
再由 `KappaCanon.isP_CBTM_iff_canon` 转回 `IsP_CBTM`。这与
`CBTMPoly.polyTime_closure` 的结论一致，但走的是 κ 合成律的路线。 -/
theorem P_CBTM_seq {M₁ M₂ : Machine} {c₀ : Config} {n : Nat}
    (h₁ : CBTMPoly.IsP_CBTM M₁ c₀ n)
    (h₂poly : CBTMPoly.PolyTimeUniformOnQuiet M₂ n)
    (h₂det : ∀ a : Config, (Read a).im = false → CBTMPoly.DeterministicFrom M₂ a) :
    CBTMPoly.IsP_CBTM (seqMachine M₁ M₂) (tag1 c₀) n := by
  have hpoly : CBTMPoly.PolyTimeOnInput (seqMachine M₁ M₂) (tag1 c₀) n :=
    CBTMPoly.polyTimeOnInput_seq h₁.1 h₂poly
  have hcanon₁ : KappaCanon.Canon M₁ c₀ 0 :=
    PChar.kappaLeFrom_zero_of_deterministic h₁.2
  have hcanon₂ : ∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a 0 :=
    fun a ha => PChar.kappaLeFrom_zero_of_deterministic (h₂det a ha)
  have hcanon : KappaCanon.Canon (seqMachine M₁ M₂) (tag1 c₀) 0 :=
    canon_seq_zero hcanon₁ hcanon₂
  exact (KappaCanon.isP_CBTM_iff_canon (seqMachine M₁ M₂) (tag1 c₀) n).mpr
    ⟨hpoly, hcanon⟩

/-- **第 3 级（任意偶数状态初始格局的 P 类串联封闭）**：`c₀` 的控制状态为偶数时，
`c₀ = tag1 (untag c₀)`，故若 `M₁` 从 `untag c₀` 出发是 P 类机器、`M₂` 在安静格局上
多项式时间且确定，则串联机器从原始格局 `c₀` 出发仍是 P 类机器。 -/
theorem P_CBTM_seq_of_state_even {M₁ M₂ : Machine} {c₀ : Config} {n : Nat}
    (heven : c₀.state % 2 = 0)
    (h₁ : CBTMPoly.IsP_CBTM M₁ (untag c₀) n)
    (h₂poly : CBTMPoly.PolyTimeUniformOnQuiet M₂ n)
    (h₂det : ∀ a : Config, (Read a).im = false → CBTMPoly.DeterministicFrom M₂ a) :
    CBTMPoly.IsP_CBTM (seqMachine M₁ M₂) c₀ n := by
  have hc : c₀ = tag1 (untag c₀) := by
    apply config_ext
    · rfl
    · rfl
    · show c₀.state = 2 * (c₀.state / 2)
      have h := Nat.div_add_mod c₀.state 2
      omega
  rw [hc]
  exact P_CBTM_seq h₁ h₂poly h₂det

/-! ### 第 3 级的非空性 -/

/-- **第 3 级的非空性**：时间界与层数界可以同时对同一台串联机器成立
（`haltMachine` 实例：`T₁ = T₂ = k = l = 0`）。 -/
theorem seq_time_kappa_nonvacuous :
    ∃ (M₁ M₂ : Machine) (c₀ : Config) (T₁ T₂ k l : Nat),
      CBTMPoly.TimeBoundedFrom M₁ c₀ T₁ ∧
        (∀ a : Config, (Read a).im = false → CBTMPoly.TimeBoundedFrom M₂ a T₂) ∧
          KappaCanon.Canon M₁ c₀ k ∧
            (∀ a : Config, (Read a).im = false → KappaCanon.Canon M₂ a l) ∧
              CBTMPoly.TimeBoundedFrom (seqMachine M₁ M₂) (tag1 c₀) (T₁ + 1 + T₂) ∧
                KappaCanon.Canon (seqMachine M₁ M₂) (tag1 c₀) (k + l) :=
  ⟨CBTMPoly.haltMachine, CBTMPoly.haltMachine, CBTMPoly.haltCfg, 0, 0, 0, 0,
    CBTMPoly.haltMachine_timeBounded,
    fun _ h => CBTMPoly.haltMachine_timeBounded_of_read_false h,
    haltMachine_canon_zero,
    fun _ h => haltMachine_canon_zero_of_read_false h,
    seq_time_kappa CBTMPoly.haltMachine_timeBounded
      (fun _ h => CBTMPoly.haltMachine_timeBounded_of_read_false h)
      haltMachine_canon_zero
      (fun _ h => haltMachine_canon_zero_of_read_false h)⟩

/-! ## 第 4 级：合成律的准确形式（总结）

### 结论

1. **精确计数（第 1 级）**：`runsExact_seq_decomp`
   `RunsExact (seqMachine M₁ M₂) (tag1 c₀) n c'` ⟹
   要么 `RunsExact M₁ c₀ n a'`（`c' = tag1 a'`，分支数不变），
   要么存在 `m l`：`RunsExact M₁ c₀ m a₀`（`a₀` 停机）、`RunsExact M₂ a₀ l a'`、
   `c' = tag2 a'`，且 **`n = m + l`**。
   即：串联的分支数 = 两段分支数之和 **+ 0**（相位标签步是 quiet 步，
   `tagSwitch_quiet` 机检）。
2. **层数界（第 2 级）**：`canon_seq`
   `Canon M₁ c₀ k → (∀ a, Read a quiet → Canon M₂ a l) →
   Canon (seqMachine M₁ M₂) (tag1 c₀) (k + l)`。
3. **0 层合成（第 2 级）**：`canon_seq_zero`——两个 0 层界合成 0 层界
   `Canon (seqMachine M₁ M₂) (tag1 c₀) 0`。
4. **与时间界对齐（第 3 级）**：`seq_time_kappa`——
   时间界 `T₁ + 1 + T₂`，层数界 `k + l`；`P_CBTM_seq` 给出 P 类串联封闭的 κ 路线。

### 结论的意义

"`κ⃗` 在串联下可加（至多差常数）"——本文件机检了更强的精确形式：差常数是 **0**。
它是纲领 1（选择层数演算）的最后一块：`Canon` 的合成律与 `polyTime_closure` 的
时间界共同给出"P 类对串联封闭"的完整框架内证明。
-/

/-! ## 公理审计 -/

#print axioms read_tag1
#print axioms read_tag1_im
#print axioms read_tag2
#print axioms read_tag2_im
#print axioms seqNext_tag1_of_next
#print axioms seqNext_tag1_switch
#print axioms seqNext_tag2_of_next
#print axioms quietStep_tag1
#print axioms branchStep_tag1
#print axioms quietStep_tag2
#print axioms branchStep_tag2
#print axioms tagSwitch_quiet
#print axioms tagSwitch_not_branch
#print axioms runsExact_seq_phase_decomp
#print axioms runsExact_seq_tag2
#print axioms runsExact_seq_decomp
#print axioms runsExact_trans
#print axioms runsExact_seq_tag1_lift
#print axioms runsExact_seq_tag2_lift
#print axioms runsExact_seq_switch_assembled
#print axioms runsExact_seq_branch_le
#print axioms canon_seq
#print axioms canon_seq_zero
#print axioms canon_seq_of_state_even
#print axioms canon_seq_of_state_odd
#print axioms haltMachine_canon_zero
#print axioms haltMachine_canon_zero_of_read_false
#print axioms canon_seq_nonvacuous
#print axioms seq_time_kappa
#print axioms P_CBTM_seq
#print axioms P_CBTM_seq_of_state_even
#print axioms seq_time_kappa_nonvacuous

end KappaCompose
end QC
