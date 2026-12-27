/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QuantumMechanics

/-!
# Clifford 判据的机制级形式化：Pauli 群、共轭、T 门的非成员性

用 `QuantumMechanics` 的幺正矩阵语言，把"克利福德门 vs 非克利福德门"的**真实判据**
形式化并机检——这是论文"Galois 阿贝尔/非阿贝尔"判据被证伪后，机制层的正确替代。

* `Pauli4`：一量子比特 Pauli 集 `{I, X, Y, Z}`；
* `IsClifford U`：`U` 幺正，且对每个 Pauli `P`，共轭 `U P U†` 等于 `{±1, ±i}` 中某相位乘某个 Pauli；
* 机检：`X`、`Z`、`S`、`H` 都是 Clifford 门；
* 机检：**T 门不是 Clifford 门**（`T_not_clifford`）——它把 `X` 共轭成
  `[[0, e^{-iπ/4}],[e^{iπ/4}, 0]]`，其相位 `e^{±iπ/4} ∉ {±1, ±i}`。

机制含义：区分"可在稳定子形式内追踪"与"需要资源"的是**矩阵/群结构**（Pauli 群的正规化），
不是相位域的 Galois 群（后者恒为分圆域、恒阿贝尔）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace QC
namespace Quantum

open Complex
open scoped Matrix

/-- 单位矩阵。 -/
def I2 : M2 := 1

/-- Pauli-Y。 -/
def Y : M2 := !![0, -Complex.I; Complex.I, 0]

/-- Pauli 集（一量子比特）。 -/
def Pauli4 (P : M2) : Prop := P = I2 ∨ P = X ∨ P = Y ∨ P = Z

/-- 相位集 `{±1, ±i}`。 -/
def Phase4 (c : ℂ) : Prop := c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I

/-- Clifford 门：幺正且把 Pauli 群共轭回 Pauli 群（允许相位 `{±1, ±i}`）。 -/
def IsClifford (U : M2) : Prop :=
  Unitary U ∧ ∀ P : M2, Pauli4 P → ∃ c : ℂ, Phase4 c ∧ ∃ P' : M2, Pauli4 P' ∧
    U * P * star U = c • P'

/-! ## 相位集的实部判别 -/

/-- 相位集元素的实部只能是 `1`、`-1`、`0`。 -/
lemma phase4_re (c : ℂ) (hc : Phase4 c) : c.re = 1 ∨ c.re = -1 ∨ c.re = 0 := by
  rcases hc with hc | hc | hc | hc
  · left; rw [hc]; simp
  · right; left; rw [hc]; simp
  · right; right; rw [hc]; simp
  · right; right; rw [hc]; simp

/-- `h = √2/2` 的实部非零。 -/
theorem h_re_ne_zero : h.re ≠ 0 := by
  simp only [h, Complex.ofReal_re]
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- `h = √2/2` 的实部不是 1。 -/
theorem h_re_ne_one : h.re ≠ 1 := by
  simp only [h, Complex.ofReal_re]
  intro hc
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 = 2 := by
    have : Real.sqrt 2 / 2 = 1 := hc
    linarith
  nlinarith [hs, h2]

/-- `h = √2/2` 的实部不是 -1。 -/
theorem h_re_ne_neg_one : h.re ≠ -1 := by
  simp only [h, Complex.ofReal_re]
  intro hc
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 = -2 := by
    have : Real.sqrt 2 / 2 = -1 := hc
    linarith
  nlinarith [hs, h2]

/-- `h` 是实数：虚部为零。 -/
theorem h_im_zero : h.im = 0 := by
  simp [h]

/-- `h(1-i)` 的实部 = `h.re`。 -/
lemma h_one_sub_I_re : (h * (1 - Complex.I)).re = h.re := by
  simp [Complex.mul_re, Complex.one_re, Complex.I_re, Complex.I_im, h_im_zero] <;> ring

/-- `h·i·h = (1/2)i`。 -/
lemma h_I_h : h * Complex.I * h = (1 / 2 : ℂ) * Complex.I := by
  calc h * Complex.I * h = (h * h) * Complex.I := by ring
    _ = (1 / 2 : ℂ) * Complex.I := by rw [h_sq]

/-- `h(1-i) ≠ 0`。 -/
lemma h_one_sub_I_ne_zero : h * (1 - Complex.I) ≠ 0 := by
  intro hz
  have hre : (h * (1 - Complex.I)).re = 0 := by rw [hz]; exact Complex.zero_re
  rw [h_one_sub_I_re] at hre
  exact h_re_ne_zero hre

/-- `h(1+i)` 的实部 = `h.re`。 -/
lemma h_one_add_I_re : (h * (1 + Complex.I)).re = h.re := by
  simp [Complex.mul_re, Complex.one_re, Complex.I_re, Complex.I_im, h_im_zero] <;> ring

/-- `h(1-i)` 不属于相位集。 -/
theorem h_one_sub_I_not_phase : ¬ Phase4 (h * (1 - Complex.I)) := by
  intro hp
  rcases phase4_re _ hp with h | h | h
  · exact h_re_ne_one (h_one_sub_I_re.symm.trans h)
  · exact h_re_ne_neg_one (h_one_sub_I_re.symm.trans h)
  · exact h_re_ne_zero (h_one_sub_I_re.symm.trans h)

/-- `h(1+i)` 不属于相位集。 -/
theorem h_one_add_I_not_phase : ¬ Phase4 (h * (1 + Complex.I)) := by
  intro hp
  rcases phase4_re _ hp with h | h | h
  · exact h_re_ne_one (h_one_add_I_re.symm.trans h)
  · exact h_re_ne_neg_one (h_one_add_I_re.symm.trans h)
  · exact h_re_ne_zero (h_one_add_I_re.symm.trans h)

/-! ## 共轭的显式计算 -/

theorem X_I2 : X * I2 * star X = (1 : ℂ) • I2 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, X, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem X_X : X * X * star X = (1 : ℂ) • X := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, X, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem X_Z : X * Z * star X = (-1 : ℂ) • Z := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, X, Z, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem X_Y : X * Y * star X = (-1 : ℂ) • Y := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, X, Y, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem Z_I2 : Z * I2 * star Z = (1 : ℂ) • I2 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, Z, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem Z_X : Z * X * star Z = (-1 : ℂ) • X := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, X, Z, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem Z_Y : Z * Y * star Z = (-1 : ℂ) • Y := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, X, Y, Z, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem Z_Z : Z * Z * star Z = (1 : ℂ) • Z := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, Z, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem S_I2 : S * I2 * star S = (1 : ℂ) • I2 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, S, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem S_Z : S * Z * star S = (1 : ℂ) • Z := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, S, Z, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem S_X : S * X * star S = (1 : ℂ) • Y := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, S, X, Y, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem S_Y : S * Y * star S = (-1 : ℂ) • X := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, S, X, Y, star_h, h_sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem H_I2 : H * I2 * star H = (1 : ℂ) • I2 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, H, star_h, h_sq, h_I_h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  all_goals (try norm_num <;> try ring)

theorem H_Z : H * Z * star H = (1 : ℂ) • X := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, H, X, Z, star_h, h_sq, h_I_h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  all_goals (try norm_num <;> try ring)

theorem H_X : H * X * star H = (1 : ℂ) • Z := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, H, X, Z, star_h, h_sq, h_I_h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  all_goals (try norm_num <;> try ring)

theorem H_Y : H * Y * star H = (-1 : ℂ) • Y := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, H, X, Y, Z, star_h, h_sq, h_I_h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  all_goals (try norm_num <;> try ring)

/-! ## Clifford 门机检 -/

theorem X_clifford : IsClifford X := by
  refine ⟨X_unitary, ?_⟩
  intro P hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, I2, Or.inl rfl, X_I2⟩
  · exact ⟨1, Or.inl rfl, X, Or.inr (Or.inl rfl), X_X⟩
  · exact ⟨-1, Or.inr (Or.inl rfl), Y, Or.inr (Or.inr (Or.inl rfl)), X_Y⟩
  · exact ⟨-1, Or.inr (Or.inl rfl), Z, Or.inr (Or.inr (Or.inr rfl)), X_Z⟩

theorem Z_clifford : IsClifford Z := by
  refine ⟨Z_unitary, ?_⟩
  intro P hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, I2, Or.inl rfl, Z_I2⟩
  · exact ⟨-1, Or.inr (Or.inl rfl), X, Or.inr (Or.inl rfl), Z_X⟩
  · exact ⟨-1, Or.inr (Or.inl rfl), Y, Or.inr (Or.inr (Or.inl rfl)), Z_Y⟩
  · exact ⟨1, Or.inl rfl, Z, Or.inr (Or.inr (Or.inr rfl)), Z_Z⟩

theorem S_clifford : IsClifford S := by
  refine ⟨S_unitary, ?_⟩
  intro P hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, I2, Or.inl rfl, S_I2⟩
  · exact ⟨1, Or.inl rfl, Y, Or.inr (Or.inr (Or.inl rfl)), S_X⟩
  · exact ⟨-1, Or.inr (Or.inl rfl), X, Or.inr (Or.inl rfl), S_Y⟩
  · exact ⟨1, Or.inl rfl, Z, Or.inr (Or.inr (Or.inr rfl)), S_Z⟩

theorem H_clifford : IsClifford H := by
  refine ⟨H_unitary, ?_⟩
  intro P hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, I2, Or.inl rfl, H_I2⟩
  · exact ⟨1, Or.inl rfl, Z, Or.inr (Or.inr (Or.inr rfl)), H_X⟩
  · exact ⟨-1, Or.inr (Or.inl rfl), Y, Or.inr (Or.inr (Or.inl rfl)), H_Y⟩
  · exact ⟨1, Or.inl rfl, X, Or.inr (Or.inl rfl), H_Z⟩

/-! ## T 门的非成员性 -/

/-- `T X T† = [[0, h(1-i)], [h(1+i), 0]]`。 -/
theorem T_X_T : T * X * star T = !![0, h * (1 - Complex.I); h * (1 + Complex.I), 0] := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [I2, T, X, star_h, h_sq, h_I_h, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply] <;>
    (try norm_num) <;> (try ring) <;> (try simp)

/-- **T 门不是 Clifford 门**：它把 `X` 共轭到非 Pauli 矩阵。 -/
theorem T_not_clifford : ¬ IsClifford T := by
  rintro ⟨_hU, hcl⟩
  obtain ⟨c, hc, P', hP', heq⟩ := hcl X (Or.inr (Or.inl rfl))
  rw [T_X_T] at heq
  have h01 : h * (1 - Complex.I) = c * P' 0 1 := by
    have := congrArg (fun M : M2 => M 0 1) heq
    simpa [Matrix.smul_apply] using this
  rcases hP' with hP' | hP' | hP' | hP'
  · -- P' = I2
    rw [hP'] at h01
    have h0 : (I2 : M2) 0 1 = 0 := by simp [I2, Matrix.one_apply]
    rw [h0, mul_zero] at h01
    exact h_one_sub_I_ne_zero h01
  · -- P' = X
    rw [hP'] at h01
    have h1 : (X : M2) 0 1 = 1 := by simp [X]
    rw [h1, mul_one] at h01
    exact h_one_sub_I_not_phase (by rw [h01]; exact hc)
  · -- P' = Y
    rw [hP'] at h01
    have hY01 : (Y : M2) 0 1 = -Complex.I := by simp [Y]
    rw [hY01] at h01
    -- h01 : h(1-I) = c·(-I)
    have hc3 : c = h * (1 + Complex.I) := by
      have hI1 : Complex.I * (1 - (Complex.I : ℂ)) = 1 + Complex.I := by
        rw [mul_sub, mul_one, Complex.I_mul_I]; ring
      have hneg : Complex.I * (c * (-Complex.I)) = c := by
        calc Complex.I * (c * (-Complex.I)) = Complex.I * (-(c * Complex.I)) := by rw [mul_neg]
          _ = -(Complex.I * (c * Complex.I)) := by rw [mul_neg]
          _ = -(c * (Complex.I * Complex.I)) := by ring
          _ = -(c * (-1)) := by rw [Complex.I_mul_I]
          _ = c := by ring
      calc c = Complex.I * (c * (-Complex.I)) := hneg.symm
        _ = Complex.I * (h * (1 - Complex.I)) := by rw [← h01]
        _ = h * (Complex.I * (1 - Complex.I)) := by ring
        _ = h * (1 + Complex.I) := by rw [hI1]
    exact h_one_add_I_not_phase (by rw [hc3] at hc; exact hc)
  · -- P' = Z
    rw [hP'] at h01
    have h0 : (Z : M2) 0 1 = 0 := by simp [Z]
    rw [h0, mul_zero] at h01
    exact h_one_sub_I_ne_zero h01

end Quantum
end QC