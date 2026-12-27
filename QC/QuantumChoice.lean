/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QuantumMechanics

/-!
# 用量子操作实现"一次选择"模型（κ = 1）

一次选择（κ=1）的量子实现只有三步：

1. **均匀叠加**：$n$ 个 Hadamard 把 $|0\cdots0\rangle$ 变成 $2^n$ 个候选的均匀叠加；
2. **确定性验证**：对候选作用可逆的验证电路（不引入新的分支）；
3. **一次测量**：Born 采样给出**一个**结果——这就是"一次选择"。

本模块机检其机制核心（状态层）：

* `QState n`、`normSqQ`、`NormalizedQ`：$2^n$ 维态与归一化；
* `uniform`：均匀叠加态（振幅 `a`），`uniform_normalized`：`|a|²·2^n = 1` 时归一化；
* `probAt`：Born 概率；`successCount`：命中集合的计数；
* **`successProb_uniform`**：均匀叠加下"命中"概率 = 命中数 × `|a|²`
  ——由 `|a|² = 2^{-n}` 即得 $|S|/2^n$；
* `measure`：测量后的基态（坍缩），`measure_normalized`。

结论：一次选择的概率内容完全由"均匀叠加 + 计数 + 一次测量"给出；
这正是 `QC/Choice.lean` 中 `IsBQP_aligned`（一次 $2^n$ 选一 + 确定性验证）的量子实现。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Quantum

open Complex
open scoped BigOperators

/-- $n$ 比特的态：$2^n$ 维复向量。 -/
abbrev QState (n : Nat) : Type := Fin (2 ^ n) → ℂ

/-- 模平方和。 -/
def normSqQ {n : Nat} (ψ : QState n) : ℝ := ∑ k, Complex.normSq (ψ k)

/-- 归一化。 -/
def NormalizedQ {n : Nat} (ψ : QState n) : Prop := normSqQ ψ = 1

/-- 均匀叠加态：所有振幅等于 `a`。 -/
noncomputable def uniform (n : Nat) (a : ℂ) : QState n := fun _ => a

/-- **均匀叠加归一化**：`|a|²·2^n = 1` 时，态归一化。 -/
theorem uniform_normalized {n : Nat} {a : ℂ}
    (h : Complex.normSq a * (2 : ℝ) ^ n = 1) : NormalizedQ (uniform n a) := by
  simp only [NormalizedQ, normSqQ, uniform]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa [Nat.cast_pow, mul_comm] using h

/-- Born 概率：结果 `k` 的概率。 -/
def probAt {n : Nat} (ψ : QState n) (k : Fin (2 ^ n)) : ℝ := Complex.normSq (ψ k)

/-- 命中集合的计数（检查函数为真者的个数）。 -/
def successCount (n : Nat) (check : Fin (2 ^ n) → Bool) : ℕ :=
  (Finset.univ.filter (fun k => check k = true)).card

/-- **一次选择的概率内容**：均匀叠加下，命中概率 = 命中数 × `|a|²`。
    由 `|a|² = 2^{-n}` 即得 $|S|/2^n$。 -/
theorem successProb_uniform {n : Nat} {a : ℂ} (check : Fin (2 ^ n) → Bool) :
    (∑ k, (if check k = true then probAt (uniform n a) k else 0)) =
      (successCount n check : ℝ) * Complex.normSq a := by
  simp only [probAt, uniform, successCount]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]

/-- 测量后的基态（坍缩）：只有 `k` 处振幅为 1。 -/
def measure {n : Nat} (k : Fin (2 ^ n)) : QState n := fun j => if j = k then 1 else 0

/-- 测量后的态归一化：一次测量给出**一个**确定结果。 -/
theorem measure_normalized {n : Nat} (k : Fin (2 ^ n)) : NormalizedQ (measure k) := by
  simp only [NormalizedQ, normSqQ, measure]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

end Quantum
end QC
