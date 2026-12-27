/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

/-!
# QC, Part Q: QFT 矩阵是酉矩阵

本文件用 Mathlib 的复数、矩阵与单位根 API，把**量子傅里叶变换（QFT）矩阵的酉性**
在 `N = 2^n` 维上机检。

* `omega n = exp(2πi/N)`：`N = 2^n` 次本原单位根（`N = 2^n` 恒非零，故无附加条件）；
* `qftMatrix n : Matrix (Fin N) (Fin N) ℂ`：`F_{ij} = ω^{i·j}/√N`；
* `geom_sum_pow_eq_zero`：`0 < d < N` 时单位根几何和 `∑_{k<N} (ω^d)^k = 0`；
* **`qft_unitary`**：`Fᴴ F = 1`，即 QFT 矩阵是酉矩阵。

证明思路（标准的字符正交性）：
`(Fᴴ F)_{ij} = ∑_k conj(F_{ki}) F_{kj} = (1/N) ∑_k ω^{k(j-i)}`。
当 `i = j` 时每项为 1，和为 `N`，乘以 `1/N` 得 1；当 `i ≠ j` 时，
若 `j.val > i.val` 则化为 `∑_k (ω^{d})^{k}`（`d = j.val - i.val ∈ (0,N)`），
由几何和公式与 `ω^d ≠ 1`、`(ω^d)^N = 1` 得 0；反向情形取逆 `(ω^d)⁻¹`
（同样满足 `≠ 1` 与 `N` 次幂为 1）即得。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace QC
namespace QFT

open scoped Matrix BigOperators ComplexConjugate

noncomputable section

/-! ## 定义 -/

/-- `N = 2^n` 次本原单位根 `ω = exp(2πi/N)`。 -/
def omega (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ n))

/-- QFT 的归一化系数 `1/√N`，`N = 2^n`。 -/
def qftCoeff (n : ℕ) : ℂ := ((Real.sqrt (((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ)⁻¹

/-- `N = 2^n` 维 QFT 矩阵：`F_{ij} = ω^{i·j}/√N`。 -/
def qftMatrix (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun i j => qftCoeff n * omega n ^ (i.val * j.val)

/-! ## 单位根 `ω` 的基本性质 -/

/-- `ω` 是 `N = 2^n` 次本原单位根。 -/
theorem omega_isPrimitiveRoot (n : ℕ) : IsPrimitiveRoot (omega n) (2 ^ n) := by
  simpa [omega, Nat.cast_pow] using Complex.isPrimitiveRoot_exp (2 ^ n) (by positivity)

/-- `ω^N = 1`（`N = 2^n`）。 -/
theorem omega_pow_card (n : ℕ) : omega n ^ (2 ^ n) = 1 :=
  (omega_isPrimitiveRoot n).pow_eq_one

/-- `ω ≠ 0`。 -/
theorem omega_ne_zero (n : ℕ) : omega n ≠ 0 := Complex.exp_ne_zero _

/-- 把 `ω` 写成 `exp(i·θ)` 的形式，`θ = 2π/N` 为实数。 -/
theorem omega_eq (n : ℕ) :
    omega n = Complex.exp ((((2 * Real.pi / ((2 : ℝ) ^ n) : ℝ)) : ℂ) * Complex.I) := by
  unfold omega
  congr 1
  push_cast
  ring

/-- `ω` 在单位圆上：`‖ω‖ = 1`。 -/
theorem norm_omega (n : ℕ) : ‖omega n‖ = 1 := by
  rw [omega_eq]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `ω` 的模平方为 1。 -/
theorem normSq_omega (n : ℕ) : Complex.normSq (omega n) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_omega, one_pow]

/-- `ω` 在单位圆上，故其共轭等于逆：`conj ω = ω⁻¹`。 -/
theorem conj_omega (n : ℕ) : star (omega n) = (omega n)⁻¹ := by
  have h : conj (omega n) = (omega n)⁻¹ := by
    rw [Complex.inv_def, normSq_omega]
    simp
  simpa using h

/-- 任意幂次：`conj (ω^m) = (ω^m)⁻¹`。 -/
theorem star_omega_pow (n m : ℕ) : star (omega n ^ m) = (omega n ^ m)⁻¹ := by
  rw [star_pow, conj_omega, inv_pow]

/-! ## 归一化系数 -/

/-- `(√N)·(√N) = N`（在 `ℂ` 中）。 -/
theorem sqrt_coeff_mul_self (n : ℕ) :
    ((Real.sqrt (((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast]

/-- 系数平方：`(1/√N)² = 1/N`。 -/
theorem coeff_mul_coeff (n : ℕ) :
    qftCoeff n * qftCoeff n = (((2 ^ n : ℕ)) : ℂ)⁻¹ := by
  unfold qftCoeff
  rw [← mul_inv]
  congr 1
  exact sqrt_coeff_mul_self n

/-- 系数 `1/√N` 是实数。 -/
theorem star_coeff (n : ℕ) : star (qftCoeff n) = qftCoeff n := by
  simp [qftCoeff]

/-! ## 单位根的几何和与正交性 -/

/-- 几何和的一般形式：若 `x^N = 1` 且 `x ≠ 1`，则 `∑_{k<N} x^k = 0`。 -/
theorem geom_sum_pow_eq_zero' {N : ℕ} {x : ℂ} (hx1 : x ≠ 1) (hxN : x ^ N = 1) :
    ∑ k ∈ Finset.range N, x ^ k = 0 := by
  rw [geom_sum_eq hx1, hxN, sub_self, zero_div]

/-- **几何和正交引理**：`0 < d < 2^n` 时 `∑_{k<2^n} (ω^d)^k = 0`。 -/
theorem geom_sum_pow_eq_zero (n d : ℕ) (hd0 : 0 < d) (hdN : d < 2 ^ n) :
    ∑ k ∈ Finset.range (2 ^ n), (omega n ^ d) ^ k = 0 := by
  apply geom_sum_pow_eq_zero'
  · exact (omega_isPrimitiveRoot n).pow_ne_one_of_pos_of_lt (by omega) hdN
  · rw [← pow_mul, mul_comm, pow_mul, omega_pow_card n, one_pow]

/-- `Fin N` 上的几何和：若 `x^N = 1` 且 `x ≠ 1`，则 `∑_{k : Fin N} x^k = 0`。 -/
theorem sum_pow_fin_eq_zero (N : ℕ) {x : ℂ} (hx1 : x ≠ 1) (hxN : x ^ N = 1) :
    ∑ k : Fin N, x ^ k.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => x ^ m) N]
  exact geom_sum_pow_eq_zero' hx1 hxN

/-! ## 单项与交叉项 -/

/-- 单项：`star (c·x) * (c·x) = c·c`（当 `conj x = x⁻¹`、`conj c = c`）。 -/
theorem star_mul_self_eq_coeff {x c : ℂ} (hx : star x = x⁻¹) (hx0 : x ≠ 0)
    (hc : star c = c) : star (c * x) * (c * x) = c * c := by
  rw [star_mul, hx, hc]
  calc x⁻¹ * c * (c * x) = c * c * (x⁻¹ * x) := by ring
    _ = c * c := by rw [inv_mul_cancel₀ hx0, mul_one]

/-- 交叉项：`star (c·x) * (c·y) = c·c·(x⁻¹·y)`（当 `conj x = x⁻¹`、`conj c = c`）。 -/
theorem star_mul_eq_coeff {x y c : ℂ} (hx : star x = x⁻¹) (hc : star c = c) :
    star (c * x) * (c * y) = c * c * (x⁻¹ * y) := by
  rw [star_mul, hx, hc]
  ring

/-! ## 矩阵元计算 -/

/-- 对角元：`(Fᴴ F)_{ii} = 1`。 -/
theorem qftMatrix_star_mul_self_apply (n : ℕ) (i : Fin (2 ^ n)) :
    (star (qftMatrix n) * qftMatrix n) i i = 1 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin (2 ^ n),
      star (qftMatrix n) i k * qftMatrix n k i = qftCoeff n * qftCoeff n := by
    intro k
    rw [Matrix.star_apply]
    simp only [qftMatrix]
    exact star_mul_self_eq_coeff (star_omega_pow n (k.val * i.val))
      (pow_ne_zero _ (omega_ne_zero n)) (star_coeff n)
  calc ∑ k : Fin (2 ^ n), star (qftMatrix n) i k * qftMatrix n k i
      = ∑ _k : Fin (2 ^ n), qftCoeff n * qftCoeff n :=
        Finset.sum_congr rfl fun k _ => hterm k
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          coeff_mul_coeff n]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by positivity))

/-- 非对角元：`i ≠ j` 时 `(Fᴴ F)_{ij} = 0`。 -/
theorem qftMatrix_star_mul_self_apply_offdiag (n : ℕ) (i j : Fin (2 ^ n)) (hij : i ≠ j) :
    (star (qftMatrix n) * qftMatrix n) i j = 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin (2 ^ n),
      star (qftMatrix n) i k * qftMatrix n k j
        = qftCoeff n * qftCoeff n *
            ((omega n ^ (k.val * i.val))⁻¹ * omega n ^ (k.val * j.val)) := by
    intro k
    rw [Matrix.star_apply]
    simp only [qftMatrix]
    exact star_mul_eq_coeff (star_omega_pow n (k.val * i.val)) (star_coeff n)
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · -- 正向：`i.val < j.val`，取 `d = j.val - i.val`
    have hdpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
    have hdj : j.val = i.val + (j.val - i.val) := by omega
    have hdN : j.val - i.val < 2 ^ n := by
      have hj := j.isLt
      omega
    have hx1 : omega n ^ (j.val - i.val) ≠ 1 :=
      (omega_isPrimitiveRoot n).pow_ne_one_of_pos_of_lt (by omega) hdN
    have hxN : (omega n ^ (j.val - i.val)) ^ (2 ^ n) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, omega_pow_card n, one_pow]
    have hsum : ∑ k : Fin (2 ^ n), (omega n ^ (j.val - i.val)) ^ k.val = 0 :=
      sum_pow_fin_eq_zero (2 ^ n) hx1 hxN
    calc ∑ k : Fin (2 ^ n), star (qftMatrix n) i k * qftMatrix n k j
        = ∑ k : Fin (2 ^ n), qftCoeff n * qftCoeff n *
            ((omega n ^ (k.val * i.val))⁻¹ * omega n ^ (k.val * j.val)) :=
          Finset.sum_congr rfl fun k _ => hterm k
      _ = qftCoeff n * qftCoeff n *
            ∑ k : Fin (2 ^ n), (omega n ^ (j.val - i.val)) ^ k.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : omega n ^ (k.val * j.val)
              = omega n ^ (k.val * i.val) * omega n ^ (k.val * (j.val - i.val)) := by
            rw [← pow_add]
            congr 1
            calc k.val * j.val = k.val * (i.val + (j.val - i.val)) :=
                  congrArg (fun x => k.val * x) hdj
              _ = k.val * i.val + k.val * (j.val - i.val) := Nat.mul_add _ _ _
          have hx0 : omega n ^ (k.val * i.val) ≠ 0 := pow_ne_zero _ (omega_ne_zero n)
          rw [hpow, show (omega n ^ (k.val * i.val))⁻¹ *
                (omega n ^ (k.val * i.val) * omega n ^ (k.val * (j.val - i.val)))
              = omega n ^ (k.val * (j.val - i.val)) from by
                rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul], pow_mul']
      _ = qftCoeff n * qftCoeff n * 0 := by rw [hsum]
      _ = 0 := by ring
  · -- `i.val = j.val` 与 `i ≠ j` 矛盾
    exact absurd (Fin.ext heq) hij
  · -- 反向：`j.val < i.val`，取 `d = i.val - j.val`，化为 `(ω^d)⁻¹` 的几何和
    have hdpos : 0 < i.val - j.val := Nat.sub_pos_of_lt hgt
    have hdi : i.val = j.val + (i.val - j.val) := by omega
    have hdN : i.val - j.val < 2 ^ n := by
      have hi := i.isLt
      omega
    have hx1 : (omega n ^ (i.val - j.val))⁻¹ ≠ 1 := by
      intro h
      exact (omega_isPrimitiveRoot n).pow_ne_one_of_pos_of_lt (by omega) hdN
        (inv_eq_one.mp h)
    have hxN : ((omega n ^ (i.val - j.val))⁻¹) ^ (2 ^ n) = 1 := by
      rw [inv_pow, inv_eq_one, ← pow_mul, mul_comm, pow_mul, omega_pow_card n, one_pow]
    have hsum : ∑ k : Fin (2 ^ n), ((omega n ^ (i.val - j.val))⁻¹) ^ k.val = 0 :=
      sum_pow_fin_eq_zero (2 ^ n) hx1 hxN
    calc ∑ k : Fin (2 ^ n), star (qftMatrix n) i k * qftMatrix n k j
        = ∑ k : Fin (2 ^ n), qftCoeff n * qftCoeff n *
            ((omega n ^ (k.val * i.val))⁻¹ * omega n ^ (k.val * j.val)) :=
          Finset.sum_congr rfl fun k _ => hterm k
      _ = qftCoeff n * qftCoeff n *
            ∑ k : Fin (2 ^ n), ((omega n ^ (i.val - j.val))⁻¹) ^ k.val := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hpow : omega n ^ (k.val * i.val)
              = omega n ^ (k.val * j.val) * omega n ^ (k.val * (i.val - j.val)) := by
            rw [← pow_add]
            congr 1
            calc k.val * i.val = k.val * (j.val + (i.val - j.val)) :=
                  congrArg (fun x => k.val * x) hdi
              _ = k.val * j.val + k.val * (i.val - j.val) := Nat.mul_add _ _ _
          have hx0 : omega n ^ (k.val * j.val) ≠ 0 := pow_ne_zero _ (omega_ne_zero n)
          rw [hpow, mul_inv,
            show (omega n ^ (k.val * j.val))⁻¹ *
                  (omega n ^ (k.val * (i.val - j.val)))⁻¹ *
                  omega n ^ (k.val * j.val)
                = (omega n ^ (k.val * (i.val - j.val)))⁻¹ from by
              calc (omega n ^ (k.val * j.val))⁻¹ *
                    (omega n ^ (k.val * (i.val - j.val)))⁻¹ *
                    omega n ^ (k.val * j.val)
                  = (omega n ^ (k.val * (i.val - j.val)))⁻¹ *
                      ((omega n ^ (k.val * j.val))⁻¹ * omega n ^ (k.val * j.val)) := by
                    ring
                _ = (omega n ^ (k.val * (i.val - j.val)))⁻¹ := by
                    rw [inv_mul_cancel₀ hx0, mul_one],
            pow_mul', ← inv_pow]
      _ = qftCoeff n * qftCoeff n * 0 := by rw [hsum]
      _ = 0 := by ring

/-! ## 主定理 -/

/-- **QFT 矩阵是酉矩阵**：`Fᴴ F = 1`（`N = 2^n`）。 -/
theorem qft_unitary' (n : ℕ) : star (qftMatrix n) * qftMatrix n = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply, if_pos rfl]
    exact qftMatrix_star_mul_self_apply n i
  · rw [Matrix.one_apply, if_neg h]
    exact qftMatrix_star_mul_self_apply_offdiag n i j h

/-- **QFT 矩阵是酉矩阵**（要求 `n > 0` 的版本，`N = 2^n ≥ 2`）。 -/
theorem qft_unitary (n : ℕ) (hn : 0 < n) :
    star (qftMatrix n) * qftMatrix n = 1 := by
  have _hn : n ≠ 0 := by omega
  exact qft_unitary' n

end
end QFT
end QC
