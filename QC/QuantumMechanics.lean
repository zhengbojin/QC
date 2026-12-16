/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

/-!
# 量子机制的形式化：振幅、叠加、幺正演化、采样

本模块用 Mathlib 的复数与矩阵 API，把量子计算中四个**具体机制**在有限维（一量子比特）上形式化并机检：

1. **振幅（amplitudes）**：态矢量 `V := Fin 2 → ℂ`，`normSqVec v = ∑ i, Complex.normSq (v i)`；
   归一化 `Normalized v := normSqVec v = 1`；基础态 `ket0`、`ket1` 的归一化机检；
2. **叠加（superposition）**：`superpose c0 c1 := ![c0, c1]`；机检
   `plus = (|0⟩+|1⟩)/√2`、`plusI = (|0⟩+i|1⟩)/√2` 的归一化（`√2` 的算术由 `Real.sq_sqrt` 闭合），
   以及 `H *ᵥ ket0 = plus`（Hadamard 把 |0⟩ 变为叠加态）；
3. **幺正演化（unitary evolution）**：`Unitary U := Uᴴ · U = 1`；`apply U v := U *ᵥ v`；
   机检 `X`、`Z`、`S`、`H`、`T` 五门幺正；核心定理 **`ip_mulVec`**：
   幺正演化保持厄米内积 `ip (Uv) (Uw) = ip v w`，由此推出
   **`normSq_preserved`：幺正演化保持态矢量的模平方**（`normSqVec` 不变），
   以及归一化态的保持（`normalized_preserved`）；
4. **采样（sampling）**：Born 规则 `prob v i = ‖v i‖²`，机检
   `prob_sum`（归一化态的概率和为 1）、`collapse`（测量后坍缩态 `ket0`/`ket1` 归一化）；
   离散分布 `Dist`（`p0 + p1 = 1`）与阈值的经典采样器 `sample d x = if x < p₀ then 0 else 1`，
   机检 **区间长度定理**：采样器输出 0 的 `x ∈ [0,1)` 集合恰为 `[0, p₀)`，
   其 Lebesgue 测度等于 `p₀`（`volume_sample_zero`；输出 1 同理 `volume_sample_one`）。

边界：一量子比特（2 维）的具体机制；不含多比特张量、不含无穷维、不含复杂度断言。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace QC
namespace Quantum

open Complex
open scoped Matrix

/-- 态矢量：一量子比特的两个振幅。 -/
abbrev V : Type := Fin 2 → ℂ

/-- 2×2 复矩阵（门）。 -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- 模平方和（振幅的 |·|² 之和）。 -/
def normSqVec (v : V) : ℝ := ∑ i, Complex.normSq (v i)

/-- 归一化态：模平方和为 1。 -/
def Normalized (v : V) : Prop := normSqVec v = 1

/-! ## 1. 振幅：基态与模平方 -/

/-- 基础态 `|0⟩`。 -/
def ket0 : V := ![1, 0]

/-- 基础态 `|1⟩`。 -/
def ket1 : V := ![0, 1]

theorem normSq_ket0 : normSqVec ket0 = 1 := by
  simp [normSqVec, ket0, Fin.sum_univ_two, Complex.normSq_apply]

theorem normSq_ket1 : normSqVec ket1 = 1 := by
  simp [normSqVec, ket1, Fin.sum_univ_two, Complex.normSq_apply]

/-! ## 2. 叠加：系数与归一化 -/

/-- 叠加：振幅 `c0`、`c1` 覆盖基态。 -/
def superpose (c0 c1 : ℂ) : V := ![c0, c1]

/-- `1/√2`（Hadamard 系数）。 -/
noncomputable def h : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

theorem star_h : (starRingEnd ℂ) h = h := by
  simp only [h, Complex.conj_ofReal]

/-- `h² = 1/2`。 -/
theorem h_sq : h * h = (1 / 2 : ℂ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, hs]; norm_num
  have hc : h * h = ((Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) : ℝ) := by
    show ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul]
  rw [hc, hr]; norm_num

/-- `|h|² = 1/2`。 -/
theorem normSq_h : Complex.normSq h = (1 / 2 : ℝ) := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, hs]; norm_num
  simp only [h, Complex.normSq_ofReal]
  exact hr

/-- 叠加态 `|+⟩ = (|0⟩+|1⟩)/√2`。 -/
noncomputable def plus : V := superpose h h

/-- 叠加态 `(|0⟩+i|1⟩)/√2`。 -/
noncomputable def plusI : V := superpose h (h * Complex.I)

theorem normSq_plus : normSqVec plus = 1 := by
  simp [normSqVec, plus, superpose, Fin.sum_univ_two, normSq_h]
  norm_num

theorem normSq_plusI : normSqVec plusI = 1 := by
  simp [normSqVec, plusI, superpose, Fin.sum_univ_two, Complex.normSq_mul,
    Complex.normSq_I, normSq_h]
  norm_num

/-! ## 3. 幺正演化：门、幺正性、内积保持 -/

/-- 幺正性：`Uᴴ · U = 1`。 -/
def Unitary (U : M2) : Prop := star U * U = 1

/-- 演化作用：矩阵乘矢量。 -/
def apply (U : M2) (v : V) : V := U.mulVec v

/-- Pauli-X 门。 -/
def X : M2 := !![0, 1; 1, 0]

/-- Pauli-Z 门。 -/
def Z : M2 := !![1, 0; 0, -1]

/-- 相位门 S。 -/
def S : M2 := !![1, 0; 0, Complex.I]

/-- Hadamard 门。 -/
noncomputable def H : M2 := !![h, h; h, -h]

/-- T 门（相位 `e^{iπ/4} = h(1+i)`）。 -/
noncomputable def T : M2 := !![1, 0; 0, h * (1 + Complex.I)]

theorem X_unitary : Unitary X := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Unitary, X, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply]

theorem Z_unitary : Unitary Z := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Unitary, Z, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply]

theorem S_unitary : Unitary S := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Unitary, S, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply]

theorem H_unitary : Unitary H := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply, star_h, h_sq] <;>
    norm_num

/-- `T` 的相位元 `e^{iπ/4} = h(1+i)` 的模平方为 1。 -/
theorem T_val : (starRingEnd ℂ) h * (1 + -Complex.I) * (h * (1 + Complex.I)) = 1 := by
  rw [star_h]
  have hmul : (1 + -(Complex.I : ℂ)) * (1 + Complex.I) = 2 := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (1 + -Complex.I) * (1 + Complex.I)
        = 1 - Complex.I * Complex.I := by ring
      _ = 1 - (-1) := by rw [hI]
      _ = 2 := by norm_num
  rw [show h * (1 + -Complex.I) * (h * (1 + Complex.I))
      = h * h * ((1 + -Complex.I) * (1 + Complex.I)) by ring]
  rw [h_sq, hmul]
  norm_num

theorem T_unitary : Unitary T := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [T, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
      Matrix.one_apply, T_val]

/-- 厄米内积 `⟨x, y⟩ = ∑ x̄ᵢ yᵢ`。 -/
def ip (x y : V) : ℂ := ∑ i, star (x i) * y i

/-- 内积自配对 = 模平方和。 -/
theorem ip_self (v : V) : ip v v = ↑(normSqVec v) := by
  have h1 : ip v v = ∑ i, ↑(Complex.normSq (v i)) := by
    simp only [ip]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
    exact Complex.mul_conj (v i)
  rw [h1, ← Complex.ofReal_sum]
  rfl

/-- 矩阵的行元素。 -/
theorem star_row (U : M2) (i k : Fin 2) : star U i k = star (U k i) :=
  Matrix.star_apply U i k

/-- **幺正演化保持内积**：`⟨Uv, Uw⟩ = ⟨v, w⟩`。 -/
theorem ip_mulVec (U : M2) (hU : Unitary U) (v w : V) :
    ip (apply U v) (apply U w) = ip v w := by
  have h00 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 := by
    have := congrArg (fun M : M2 => M 0 0) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have h01 : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0 := by
    have := congrArg (fun M : M2 => M 0 1) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have h10 : star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0 = 0 := by
    have := congrArg (fun M : M2 => M 1 0) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  have h11 : star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1 = 1 := by
    have := congrArg (fun M : M2 => M 1 1) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.one_apply] using this
  simp only [ip, apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    star_add, star_mul]
  linear_combination
    (star (v 0) * w 0) * h00 + (star (v 0) * w 1) * h01 +
    (star (v 1) * w 0) * h10 + (star (v 1) * w 1) * h11

/-- **幺正演化保持模平方**。 -/
theorem normSq_preserved (U : M2) (hU : Unitary U) (v : V) :
    normSqVec (apply U v) = normSqVec v := by
  have h := ip_mulVec U hU v v
  have h1 : ip (apply U v) (apply U v) = ↑(normSqVec (apply U v)) := ip_self _
  have h2 : ip v v = ↑(normSqVec v) := ip_self v
  exact Complex.ofReal_injective (h1.symm.trans (h.trans h2))

/-- 幺正演化保持归一化。 -/
theorem normalized_preserved (U : M2) (hU : Unitary U) (v : V)
    (hv : Normalized v) : Normalized (apply U v) := by
  rw [Normalized, normSq_preserved U hU v, hv]

/-- Hadamard 把 `|0⟩` 变为叠加态 `|+⟩`。 -/
theorem H_ket0 : apply H ket0 = plus := by
  ext i <;> fin_cases i <;>
    simp [apply, H, ket0, plus, superpose, Matrix.mulVec, Fin.sum_univ_two]

/-! ## 4. 采样：Born 规则、坍缩、区间采样器 -/

/-- Born 规则：测量得到结果 `i` 的概率为 `‖v i‖²`。 -/
def prob (v : V) (i : Fin 2) : ℝ := Complex.normSq (v i)

/-- 归一化态的概率和为 1。 -/
theorem prob_sum (v : V) (hv : Normalized v) : prob v 0 + prob v 1 = 1 := by
  have h := hv
  simp only [Normalized, normSqVec, Fin.sum_univ_two] at h
  simpa [prob] using h

/-- 测量后坍缩态。 -/
def collapse (i : Fin 2) : V := if i = 0 then ket0 else ket1

theorem collapse_normalized (i : Fin 2) : Normalized (collapse i) := by
  fin_cases i
  · simp [collapse, Normalized, ket0, normSqVec, Fin.sum_univ_two, Complex.normSq_apply]
  · simp [collapse, Normalized, ket1, normSqVec, Fin.sum_univ_two, Complex.normSq_apply]

/-- 离散概率分布（两结果）。 -/
structure Dist where
  p0 : ℝ
  p1 : ℝ
  h0 : 0 ≤ p0
  h1 : 0 ≤ p1
  sum : p0 + p1 = 1

/-- 由归一化态诱导的分布（Born 规则）。 -/
def distOfState (v : V) (hv : Normalized v) : Dist where
  p0 := prob v 0
  p1 := prob v 1
  h0 := Complex.normSq_nonneg (v 0)
  h1 := Complex.normSq_nonneg (v 1)
  sum := prob_sum v hv

/-- 经典采样器：均匀随机数 `x ∈ [0,1)` 映射到结果。 -/
noncomputable def sample (d : Dist) (x : ℝ) : Fin 2 := if x < d.p0 then 0 else 1

/-- 采样器输出 0 的 `x` 集合恰为 `[0, p₀)`。 -/
theorem sample_interval_zero (d : Dist) :
    {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ sample d x = 0} = Set.Ico 0 d.p0 := by
  have hp01 : d.p0 ≤ 1 := by linarith [d.h1, d.sum]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ico, sample]
  constructor
  · rintro ⟨⟨h0, h1⟩, hs⟩
    by_cases hlt : x < d.p0
    · exact ⟨h0, hlt⟩
    · simp [hlt] at hs
  · rintro ⟨h0, hlt⟩
    exact ⟨⟨h0, by linarith⟩, by simp [hlt]⟩

/-- 采样器输出 1 的 `x` 集合恰为 `[p₀, 1)`。 -/
theorem sample_interval_one (d : Dist) :
    {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ sample d x = 1} = Set.Ico d.p0 1 := by
  have hp01 : d.p0 ≤ 1 := by linarith [d.h1, d.sum]
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ico, sample]
  constructor
  · rintro ⟨⟨h0, h1⟩, hs⟩
    by_cases hlt : x < d.p0
    · simp [hlt] at hs
    · exact ⟨by linarith [d.h0, not_lt.mp hlt], h1⟩
  · rintro ⟨hp, h1⟩
    have hnot : ¬ x < d.p0 := not_lt.mpr hp
    exact ⟨⟨by linarith [d.h0], h1⟩, by simp [hnot]⟩

/-- 区间测度：采样器输出 0 的概率 = `p₀`。 -/
theorem volume_sample_zero (d : Dist) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ sample d x = 0}
      = ENNReal.ofReal d.p0 := by
  rw [sample_interval_zero]
  rw [Real.volume_Ico, sub_zero]

/-- 区间测度：采样器输出 1 的概率 = `p₁`。 -/
theorem volume_sample_one (d : Dist) :
    MeasureTheory.volume {x : ℝ | x ∈ Set.Ico (0 : ℝ) 1 ∧ sample d x = 1}
      = ENNReal.ofReal d.p1 := by
  rw [sample_interval_one, Real.volume_Ico]
  rw [show d.p1 = 1 - d.p0 by linarith [d.sum]]

end Quantum
end QC
