/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFT
import QC.Modexp
import QC.PermMatrix
import QC.TensorGate
import QC.ArbitraryN

/-!
# Shor 求阶电路：矩阵定义与酉性

本模块把 Shor 求阶电路的器件在**矩阵层**组装起来并机检整条电路是酉矩阵
（"完整电路级组装"的第一、二、三步，外加 Born 规则）。

* **第 1 级（联合模幂置换）**：`jointModexp a n` 是联合基 `Fin (2^n) × ZMod N` 上的
  双射 `(x, y) ↦ (x, y · a^x)`（`jointModexp_apply`、`jointModexp_bijective`），
  其第二分量与 `Modexp.modexpEquiv a x` 一致（`jointModexp_snd`）；
* **第 2 级（Hadamard 张量幂）**：`hMat n` 是逐位 Hadamard 的矩阵
  `H^{⊗n}`（递归 Kronecker 积，基由 `finProdFinEquiv` 规范给出）；
  **`hMat_unitary`**：`star (hMat n) * hMat n = 1`。
  注意：全部分量为 `h^n` 的常值矩阵 `uniformMat n` **不是**酉矩阵：它的每行元素
  平方和为 `1` 但不同行不正交——`uniformMat_star_mul_self` 机检它等于全 1 矩阵，
  `uniformMat_not_unitary` 机检 `n > 0` 时它不等于 `1`。真正的 Hadamard 张量幂
  必须带符号（即 `hMat`），故第 2 级按 `hMat` 表述；
* **第 3 级（电路酉性）**：
  `shorCircuit n a = (QFT ⊗ 1) · P_{jointModexp} · (H^{⊗n} ⊗ 1)`，
  **`shorCircuit_unitary`**：`star (shorCircuit n a) * shorCircuit n a = 1`；
* **第 4 级（Born 规则）**：幺正演化保持模平方和，故任意归一化态经电路演化后
  `∑ i, ‖(U ψ) i‖² = 1`（`born_norm_sq_sum_one`），对基态输入亦然
  （`born_prob_sum_ket`）。

全部定理机检通过，无占位证明、无自造公理；文末附 `#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace QC
namespace ShorCircuit

open scoped Matrix Kronecker BigOperators
open QC.Quantum

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ## 矩阵工具：Kronecker 积、reindex 与酉性 -/

/-- `star` 与 Kronecker 积交换（方阵、复数系数）。 -/
theorem star_kronecker {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    star (A ⊗ₖ B) = star A ⊗ₖ star B := by
  ext i j
  obtain ⟨i1, i2⟩ := i
  obtain ⟨j1, j2⟩ := j
  simp [Matrix.star_apply, Matrix.kronecker_apply, star_mul, mul_comm]

/-- 酉矩阵的 Kronecker 积是酉矩阵。 -/
theorem kronecker_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : star A * A = 1) (hB : star B * B = 1) :
    star (A ⊗ₖ B) * (A ⊗ₖ B) = 1 := by
  rw [star_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

/-- 矩阵重排与 `star` 交换。 -/
theorem reindex_star {m n : Type} (e : m ≃ n) (M : Matrix m m ℂ) :
    star ((Matrix.reindex e e) M) = (Matrix.reindex e e) (star M) := by
  ext i j
  simp [Matrix.star_apply, Matrix.reindex_apply]

/-- 矩阵重排保持乘法。 -/
theorem reindex_mul {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix m m ℂ) :
    (Matrix.reindex e e) (A * B) = (Matrix.reindex e e) A * (Matrix.reindex e e) B := by
  simpa [Matrix.coe_reindexRingEquiv] using (Matrix.reindexRingEquiv ℂ e).map_mul A B

/-- 矩阵重排保持单位矩阵。 -/
theorem reindex_one {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) : (Matrix.reindex e e) (1 : Matrix m m ℂ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- 矩阵重排保持酉性。 -/
theorem reindex_unitary {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {M : Matrix m m ℂ} (hM : star M * M = 1) :
    star ((Matrix.reindex e e) M) * (Matrix.reindex e e) M = 1 := by
  rw [reindex_star, ← reindex_mul, hM, reindex_one]

/-- 酉矩阵之积是酉矩阵。 -/
theorem unitary_mul {m : Type} [Fintype m] [DecidableEq m]
    {A B : Matrix m m ℂ} (hA : star A * A = 1) (hB : star B * B = 1) :
    star (A * B) * (A * B) = 1 := by
  rw [star_mul]
  have hassoc : (star B * star A) * (A * B) = star B * (star A * A) * B := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hA]
  simp [hB]

/-! ## 第 1 级：模幂的联合置换 -/

/-- **联合模幂置换**：`(x, y) ↦ (x, y · a^x)`，其中 `a : (ZMod N)ˣ`。
第 `x` 个切片正是 `Modexp.modexpEquiv a x`（见 `jointModexp_snd`）。 -/
def jointModexp (a : (ZMod N)ˣ) (n : ℕ) :
    (Fin (2 ^ n) × ZMod N) ≃ (Fin (2 ^ n) × ZMod N) :=
  Equiv.ofBijective (fun p => (p.1, p.2 * ((a ^ p.1.val : (ZMod N)ˣ) : ZMod N))) (by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨x', y'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hx, hy⟩ := h
      subst hx
      exact congrArg (fun z => (x, z)) ((Modexp.modexp_bijective a x).1 hy)
    · rintro ⟨x, z⟩
      obtain ⟨y, hy⟩ := (Modexp.modexp_bijective a x).2 z
      exact ⟨(x, y), by simp only [hy]⟩)

/-- **第 1 级**：联合模幂置换的作用公式 `(x, y) ↦ (x, y · a^x)`。 -/
theorem jointModexp_apply (a : (ZMod N)ˣ) (n : ℕ) (x : Fin (2 ^ n)) (y : ZMod N) :
    jointModexp a n (x, y) = (x, y * ((a ^ x.val : (ZMod N)ˣ) : ZMod N)) := rfl

/-- 第 `x` 个切片与 `Modexp.modexpEquiv a x` 一致。 -/
theorem jointModexp_snd (a : (ZMod N)ˣ) (n : ℕ) (x : Fin (2 ^ n)) (y : ZMod N) :
    (jointModexp a n (x, y)).2 = Modexp.modexpEquiv a x.val y := rfl

/-- **第 1 级**：联合模幂映射是双射。 -/
theorem jointModexp_bijective (a : (ZMod N)ˣ) (n : ℕ) :
    Function.Bijective (jointModexp a n) :=
  (jointModexp a n).bijective

/-- 联合模幂置换矩阵是酉矩阵。 -/
theorem jointModexp_unitary (a : (ZMod N)ˣ) (n : ℕ) :
    star (Perm.permMatrix (jointModexp a n)) * Perm.permMatrix (jointModexp a n) = 1 :=
  Perm.permMatrix_unitary _

/-! ## 第 2 级：Hadamard 张量幂的矩阵与酉性 -/

/-- **`H^{⊗n}` 矩阵**：逐位 Hadamard。递归定义为
`hMat 0 = 1`，`hMat (n+1) = reindex (hMat n ⊗ₖ H)`，其中
`finProdFinEquiv : Fin (2^n) × Fin 2 ≃ Fin (2^(n+1))`。 -/
def hMat : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => 1
  | n + 1 => (Matrix.reindex finProdFinEquiv finProdFinEquiv) (hMat n ⊗ₖ Quantum.H)

/-- `hMat` 的递归展开。 -/
theorem hMat_succ (n : ℕ) :
    hMat (n + 1) = (Matrix.reindex finProdFinEquiv finProdFinEquiv) (hMat n ⊗ₖ Quantum.H) :=
  rfl

/-- **第 2 级：Hadamard 张量幂是酉矩阵**：`(H^{⊗n})ᴴ · H^{⊗n} = 1`。 -/
theorem hMat_unitary : ∀ n : ℕ, star (hMat n) * hMat n = 1
  | 0 => by simp [hMat]
  | n + 1 => by
      rw [hMat_succ]
      exact reindex_unitary finProdFinEquiv
        (kronecker_unitary (hMat_unitary n) Quantum.H_unitary)

/-! ### 修正说明：全 `h^n` 的常值矩阵不是酉矩阵

题目建议把 `hMat n` 取为常值矩阵 `fun _ _ => h^n`（即 `1/√N` 常数矩阵）。但该矩阵是
`J/√N`（`J` 为全 1 矩阵），机检给出 `star (J/√N) * (J/√N) = J`
（`uniformMat_star_mul_self`）：它的不同行**并不正交**，右端是全 1 矩阵而非单位矩阵。
题目提到的"`(J/N)² = J/N`"说的是另一个矩阵 `J/N` 的**幂等性**，推不出酉性。
当 `n > 0` 时 `J ≠ 1`，故该常值矩阵**不是**酉矩阵（`uniformMat_not_unitary`），
原来的第 2 级陈述按字面无法成立。真正的 Hadamard 张量幂必须带符号（`±h^n`），
由下面递归 Kronecker 积给出的 `hMat` 表示。 -/

/-- 题目建议的"常值矩阵" `J/√N`：全部分量取 `h^n`。 -/
def uniformMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun _ _ => h ^ n

/-- 全 1 矩阵 `J`。 -/
def allOnes (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun _ _ => 1

/-- `star (h^n) * h^n = (1/2)^n`（`h` 为实数，故 `star h = h`）。 -/
theorem star_hpow_mul_hpow (n : ℕ) :
    star (h ^ n) * h ^ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
  rw [show star (h ^ n) = h ^ n by rw [star_pow]; simp [h, Complex.conj_ofReal]]
  rw [← mul_pow, Quantum.h_sq, Complex.ofReal_pow]
  norm_num

/-- **修正说明**：`star (J/√N) * (J/√N) = J`（右端是全 1 矩阵，不是单位矩阵）。 -/
theorem uniformMat_star_mul_self (n : ℕ) :
    star (uniformMat n) * uniformMat n = allOnes n := by
  ext i j
  rw [Matrix.mul_apply]
  calc ∑ k : Fin (2 ^ n), star (uniformMat n i k) * uniformMat n k j
      = ∑ _k : Fin (2 ^ n), (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact star_hpow_mul_hpow n
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Complex.ofReal_pow, ← mul_pow]
        norm_num

/-- 全 1 矩阵在 `n > 0` 时不是单位矩阵。 -/
theorem allOnes_ne_one (n : ℕ) (hn : 0 < n) : allOnes n ≠ 1 := by
  intro hcon
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h01 := congrArg (fun M => M ⟨0, by omega⟩ ⟨1, by omega⟩) hcon
  simp [allOnes, Matrix.one_apply] at h01

/-- **修正说明**：常值矩阵 `J/√N` 在 `n > 0` 时不是酉矩阵。 -/
theorem uniformMat_not_unitary (n : ℕ) (hn : 0 < n) :
    star (uniformMat n) * uniformMat n ≠ 1 := by
  intro hcon
  rw [uniformMat_star_mul_self] at hcon
  exact allOnes_ne_one n hn hcon

/-! ## 第 3 级：Shor 求阶电路的矩阵与酉性 -/

/-- **Shor 求阶电路**（矩阵形式）：
`(QFT ⊗ 1) · P_{jointModexp} · (H^{⊗n} ⊗ 1)`。 -/
def shorCircuit (n : ℕ) (a : (ZMod N)ˣ) :
    Matrix (Fin (2 ^ n) × ZMod N) (Fin (2 ^ n) × ZMod N) ℂ :=
  (QFT.qftMatrix n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) *
    Perm.permMatrix (jointModexp a n) *
    (hMat n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ))

/-- `QFT ⊗ 1` 是酉矩阵。 -/
theorem qftJoint_unitary (n : ℕ) :
    star (QFT.qftMatrix n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) *
      (QFT.qftMatrix n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) = 1 := by
  rw [star_kronecker, ← Matrix.mul_kronecker_mul, QFT.qft_unitary' n]
  simp only [star_one, one_mul, Matrix.one_kronecker_one]

/-- `H^{⊗n} ⊗ 1` 是酉矩阵。 -/
theorem hJoint_unitary (n : ℕ) :
    star (hMat n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) *
      (hMat n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) = 1 := by
  rw [star_kronecker, ← Matrix.mul_kronecker_mul, hMat_unitary n]
  simp only [star_one, one_mul, Matrix.one_kronecker_one]

/-- **第 3 级：Shor 求阶电路是酉矩阵**：`Uᴴ · U = 1`。 -/
theorem shorCircuit_unitary (n : ℕ) (a : (ZMod N)ˣ) :
    star (shorCircuit n a) * shorCircuit n a = 1 := by
  unfold shorCircuit
  exact unitary_mul (unitary_mul (qftJoint_unitary (N := N) n) (Perm.permMatrix_unitary _))
    (hJoint_unitary (N := N) n)

/-! ## 第 4 级：Born 规则（测量概率和为 1） -/

/-- 内积 `star w ⬝ᵥ w` 等于各分量模平方和（视作实数的复嵌入）。 -/
theorem dotProduct_star_self_eq_sum_normSq {m : Type} [Fintype m] (w : m → ℂ) :
    star w ⬝ᵥ w = (((∑ i, Complex.normSq (w i)) : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  show star (w i) * w i = (Complex.normSq (w i) : ℂ)
  rw [mul_comm]
  exact Complex.mul_conj (w i)

/-- 酉演化保持内积：`⟨Uψ, Uψ⟩ = ⟨ψ, ψ⟩`。 -/
theorem unitary_preserves_dotProduct {m : Type} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : star U * U = 1) (ψ : m → ℂ) :
    star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  have h1 : star (U *ᵥ ψ) = star ψ ᵥ* star U := by
    rw [Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose]
  have hvec : star ψ ᵥ* star U = fun j => star ψ ⬝ᵥ fun i => (star U) i j := rfl
  rw [h1, hvec, dotProduct_assoc]
  show star ψ ⬝ᵥ ((star U) *ᵥ (U *ᵥ ψ)) = star ψ ⬝ᵥ ψ
  rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

/-- **第 4 级（Born 规则，模平方和形式）**：归一化态 `ψ`
（`∑ i, normSq (ψ i) = 1`）经 Shor 电路演化后，测量概率和仍为 `1`。 -/
theorem born_sum_one (n : ℕ) (a : (ZMod N)ˣ) (ψ : Fin (2 ^ n) × ZMod N → ℂ)
    (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    ∑ i, Complex.normSq ((shorCircuit n a).mulVec ψ i) = 1 := by
  have h := unitary_preserves_dotProduct (shorCircuit_unitary n a) ψ
  rw [dotProduct_star_self_eq_sum_normSq, dotProduct_star_self_eq_sum_normSq, hψ] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- **第 4 级（Born 规则，`‖·‖²` 形式）**：任意归一化态经 Shor 电路演化后，
`∑ i, ‖(U ψ) i‖² = 1`。 -/
theorem born_norm_sq_sum_one (n : ℕ) (a : (ZMod N)ˣ) (ψ : Fin (2 ^ n) × ZMod N → ℂ)
    (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    ∑ i, ‖(shorCircuit n a).mulVec ψ i‖ ^ 2 = 1 := by
  have hψ' : ∑ i, Complex.normSq (ψ i) = 1 := by
    rw [← hψ]
    exact Finset.sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq (ψ i)
  rw [← born_sum_one (N := N) n a ψ hψ']
  exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq _).symm

/-- **第 4 级（基态输入）**：以任一计算基态 `|x₀, y₀⟩` 为输入，经 Shor 电路演化后
测量概率和为 `1`。 -/
theorem born_prob_sum_ket (n : ℕ) (a : (ZMod N)ˣ) (x0 : Fin (2 ^ n)) (y0 : ZMod N) :
    ∑ i, ‖(shorCircuit n a).mulVec
        (fun p : Fin (2 ^ n) × ZMod N => if p = (x0, y0) then 1 else 0) i‖ ^ 2 = 1 := by
  apply born_norm_sq_sum_one
  rw [Finset.sum_eq_single (x0, y0)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end

end ShorCircuit
end QC

/-! ## 公理审计：所有主定理均只依赖标准公理 -/

#print axioms QC.ShorCircuit.jointModexp_apply
#print axioms QC.ShorCircuit.jointModexp_bijective
#print axioms QC.ShorCircuit.jointModexp_unitary
#print axioms QC.ShorCircuit.hMat_unitary
#print axioms QC.ShorCircuit.uniformMat_star_mul_self
#print axioms QC.ShorCircuit.uniformMat_not_unitary
#print axioms QC.ShorCircuit.qftJoint_unitary
#print axioms QC.ShorCircuit.hJoint_unitary
#print axioms QC.ShorCircuit.shorCircuit_unitary
#print axioms QC.ShorCircuit.born_sum_one
#print axioms QC.ShorCircuit.born_norm_sq_sum_one
#print axioms QC.ShorCircuit.born_prob_sum_ket
