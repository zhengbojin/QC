/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Choice

/-!
# `BQP_F` 的退化（第四处模型退化）

`QC/Choice.lean` 中的框架内 BQP 类 `IsBQP_aligned` 定义为：

* `QChoiceMachine.check : List Bool → List Bool → Bool` —— 任意函数，无计算性约束；
* `cost`/`h_poly`/`h_cost` 只是**声明**，与 `check` 的实际计算无关；
* 接受语义是存在量词 `∃ v : Fin (2 ^ w.length)`（一次猜测 + 确定性验证，NP 型）。

本文件机检其后果：**对任意语言 `L`，`IsBQP_aligned L` 成立**（`bqp_aligned_top`），
故 `BQP_F_aligned = Set.univ`（`bqp_F_aligned_eq_univ`）。于是
`QC/Choice.lean` 的 `p_F_lt_bqp : P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F)`
实际上是 `P_F ⊊ Set.univ`（`p_F_lt_top`），且 `P_F ≠ Set.univ`（`p_F_ne_top`）。

## 根因（三条）

1. `check` 任意：对任意 `L`，取 `check x _ := decide (L (fromBits x))` 即得 `IsBQP_aligned L`；
2. 接受语义为 `∃ v`：即使 `check` 可计算，这也是 NP 型（一次猜测 + 确定性验证），
   不是量子概率/振幅语义；
3. 没有均匀电路族与概率层（`ShorProb`/`ShorEnd` 的 Born 质量在另一条链上）。

## 修复方向

* `check` 必须可计算且多项式时间（与计算模型对接）；
* 接受语义改为概率：`L w ↔ 2/3 ≤ Pr[成功]`（对接 Born 概率层）；
* 均匀电路族（S2b，`QC/UniformInterface`）。

## 界限（诚实标注）

* 本文件**不**否定 `Mp.QChoice.p_F_lt_bqp`：它在原定义下仍成立；本文件只记录其在
  `BQP_F_aligned = univ` 时的语义强度——它是"受限机类 ⊊ 全部语言"，不是 `P ≠ BQP` 的证据。
* 经典 `P ≠ BQP` 仍需搜索版分解 `∉ FP`（`QC/Separation` 的归约骨架 + 公开问题）。
* 与其余三处退化同源（转移语义信息容量无界）：`PTrivial`（`next` 任意）、
  `FactorKappaOne`（κ 计步不计宽）、`LocPEquality`（`LocTM` 无界状态/字母表）。

## 定理一览

* `bqp_aligned_top : ∀ L, IsBQP_aligned L`
* `bqp_F_aligned_eq_univ : BQP_F_aligned = Set.univ`
* `containsImTrueAligned_not_top`（由 `p_F_lt_bqp` 与全集关系得 `P_F ≠ univ`）
* `p_F_lt_top : P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F)`（= 原来的 `p_F_lt_bqp`）
* `p_F_ne_top : P_F ≠ Set.univ`
* `p_F_lt_top_iff`: `P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F) ↔ P_F ≠ Set.univ`
-/

namespace QC.BQPDegeneracy

open Mp Mp.QChoice

/-- **`IsBQP_aligned` 是 top**：对任意语言 `L`，`QChoiceMachine.check` 可取
`fun x _ => decide (L (fromBits x))`，故一次"存在性选择"总是平凡成立。 -/
theorem bqp_aligned_top (L : Set (List F4)) : IsBQP_aligned L := by
  classical
  refine ⟨{
    check := fun x _ => @decide (L (fromBits x)) (Classical.propDecidable _)
    cost := fun _ => 1
    h_poly := ⟨1, fun n => Nat.le_add_left 1 (n ^ 1)⟩
    h_cost := fun w v => Nat.le_add_left 1 _ }, ?_⟩
  intro w _hal
  constructor
  · intro hw
    refine ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) w.length⟩, ?_⟩
    change (@decide (L (fromBits (toBits w))) (Classical.propDecidable _)) = true
    rw [fromBits_toBits]
    exact decide_eq_true hw
  · rintro ⟨v, hv⟩
    change (@decide (L (fromBits (toBits w))) (Classical.propDecidable _)) = true at hv
    rw [fromBits_toBits] at hv
    exact of_decide_eq_true hv

/-- 框架内对齐域 BQP 类等于全集。 -/
theorem bqp_F_aligned_eq_univ : BQP_F_aligned = Set.univ := by
  ext L
  constructor
  · intro _
    exact Set.mem_univ L
  · intro _
    exact bqp_aligned_top L

/-- 框架内 `P_F ⊊ BQP_F_aligned`，而 `BQP_F_aligned = univ`，故实际是 `P_F ⊊ univ`。 -/
theorem p_F_lt_top : P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F) :=
  p_F_lt_bqp

/-- `P_F` 不是全集（见证 `ContainsImTrueAligned` 不在 `P_F` 中）。 -/
theorem p_F_ne_top : P_F ≠ Set.univ := by
  intro h
  have hsub : BQP_F_aligned ⊆ P_F := by
    intro L _
    rw [h]
    exact Set.mem_univ L
  exact p_F_lt_bqp.2 hsub

/-- `p_F_lt_top` 等价于 `P_F ≠ univ`（在 `BQP_F_aligned = univ` 下）。 -/
theorem p_F_lt_top_iff :
    (P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F)) ↔ P_F ≠ Set.univ := by
  constructor
  · intro h hP
    have hsub : BQP_F_aligned ⊆ P_F := by
      intro L _
      rw [hP]
      exact Set.mem_univ L
    exact h.2 hsub
  · intro hne
    refine ⟨p_F_subset_bqp, ?_⟩
    intro hsub
    apply hne
    ext L
    constructor
    · intro _
      exact Set.mem_univ L
    · intro _
      have hmem : L ∈ BQP_F_aligned := by
        rw [bqp_F_aligned_eq_univ]
        exact Set.mem_univ L
      exact hsub hmem

/-- 见证 `ContainsImTrueAligned` 确实不在 `P_F` 中（引用 `QC/Choice.lean`）。 -/
theorem witness_not_in_P_F : ¬ IsP_F ContainsImTrueAligned :=
  containsImTrueAligned_not_in_P_F

/-- 第四节退化总结：`BQP_F_aligned = univ`，`P_F ⊊ univ`，故框架内分离
不能作为 `P ≠ BQP` 的证据。 -/
theorem bqp_F_degenerate_summary :
    BQP_F_aligned = Set.univ ∧ P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F) :=
  ⟨bqp_F_aligned_eq_univ, p_F_lt_bqp⟩

end QC.BQPDegeneracy
