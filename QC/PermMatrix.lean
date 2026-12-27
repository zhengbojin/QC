/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

/-!
# 置换矩阵是酉矩阵：可逆验证步的矩阵层

"一次选择"的验证步（`QC/QuantumCheck.oracle`）是置换，本模块把它提升到矩阵层：

* `permMatrix σ`：置换矩阵 `(P_σ)_{ij} = 1` 当 `i = σ j`，否则 0；
* `permMatrix_mulVec`：作用于态就是把分量按 `σ` 重排；
* **`permMatrix_unitary`**：置换矩阵是**酉矩阵**（`Pᵀ P = 1`）；
* **`perm_preserves_norm`**：因此对任意叠加态保持模平方和（归一化保持）。

与 `QuantumCheck`（oracle 对合/双射、命中计数不变）合起来：
验证步是酉操作，不产生分支；选择只发生在最后那一次测量。
-/

set_option autoImplicit false

namespace QC
namespace Perm

variable {m : Type} [Fintype m] [DecidableEq m]

/-- 置换矩阵：`(P_σ)_{ij} = 1` 当 `i = σ j`，否则 0。 -/
def permMatrix (σ : m ≃ m) : Matrix m m ℂ := fun i j => if i = σ j then (1 : ℂ) else 0

/-- 置换矩阵作用于态：分量按 `σ` 重排。 -/
theorem permMatrix_mulVec (σ : m ≃ m) (v : m → ℂ) :
    (permMatrix σ).mulVec v = fun i => v (σ.symm i) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, permMatrix]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    by_cases h : i = σ j
    · exfalso
      apply hj
      calc j = σ.symm (σ j) := (Equiv.symm_apply_apply σ j).symm
        _ = σ.symm i := by rw [h]
    · simp [h]
  · intro h
    exact absurd (Finset.mem_univ (σ.symm i)) h

/-- **置换矩阵是酉矩阵**：`P_σᵀ P_σ = 1`。 -/
theorem permMatrix_unitary (σ : m ≃ m) :
    star (permMatrix σ) * permMatrix σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, permMatrix]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [if_true]
    by_cases h : i = j
    · subst h; simp
    · have hne : σ i ≠ σ j := fun e => h (σ.injective e)
      simp [h, hne]
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ (σ i)) h

/-- **归一化保持**：置换矩阵作用后模平方和不变（对任意叠加态）。 -/
theorem perm_preserves_norm (σ : m ≃ m) (v : m → ℂ) :
    (∑ i, Complex.normSq ((permMatrix σ).mulVec v i)) = ∑ i, Complex.normSq (v i) := by
  rw [permMatrix_mulVec]
  exact Equiv.sum_comp σ.symm (fun i => Complex.normSq (v i))

end Perm
end QC
