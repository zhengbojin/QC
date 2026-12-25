/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib
import QC.QFT

/-!
# QC, Part QFTPeak: QFT 之后测量落在峰值附近（初等可证部分）

求阶电路中 QFT 前的状态（对固定阶 `r`，简化为单寄存器）在理想情形下是
`ψ a = 1/√A`（`a < A`），QFT 后的振幅是

`c k = (1/√(A·Q)) · ∑_{a<A} ω^{a·k}`，其中 `Q = 2^n`、`ω = e^{2πi/Q}`。

本文件机检该分析中**不需要实分析/渐近估计的初等部分**（第 1、2 级），
并对理想情形（`A·r = Q`，即 `r ∣ Q`）给出第 3 级的精确峰值结构。

* `omegaQ Q`：一般 `Q` 次单位根 `exp(2πi/Q)`；
* `qftAmp A Q k`：振幅 `(1/√(A·Q))·∑_{a<A} ω_Q^{a·k}`；
* `qftAmpR A r Q k`：带周期 `r` 的振幅 `qftAmp A Q (r·k) = (1/√(A·Q))·∑_{a<A} ω_Q^{a·r·k}`；
* `peakOffset Q r k`：偏移 `δ = ‖1 - ω_Q^{r·k}‖`。

**第 1 级（几何和与相位恒等式）**
* `qftAmp_exact`：`Q ∣ k` 时 `qftAmp A Q k = A/√(A·Q)`；
* `qftAmp_prob_exact`：此时 `‖qftAmp A Q k‖² = A/Q`；
* `geom_sum_mul_eq`：部分和公式 `(x-1)·∑_{a<A} x^a = x^A - 1`（对 `A` 归纳手推）；
* `norm_geom_sum_le`：`‖x‖ = 1`、`x ≠ 1` 时 `‖∑_{a<A} x^a‖ ≤ 2/‖x-1‖`；
* `norm_pow_sub_one_le`：`‖x^a - 1‖ ≤ a·‖x-1‖`（`‖x‖ = 1` 时的位移界）。

**第 2 级（正弦/余弦下界型估计）**
* `qftAmp_norm_le` / `qftAmpR_norm_le`：`‖c k‖ ≤ 2/(√(A·Q)·δ)`，`δ = ‖1 - ω^{kr}‖`；
* `qftAmpR_prob_le`：非峰值概率 `‖c k‖² ≤ 4/(A·Q·δ²)`；
* `geom_sum_norm_ge`：三角不等式下界 `‖∑_{a<A} x^a‖ ≥ A - A(A-1)/2·‖x-1‖`；
* `geom_sum_norm_ge_half`：`δ·A ≤ 1` 时 `‖∑_{a<A} x^a‖ ≥ A/2`（峰值正下界）；
* `qftAmpR_norm_ge` / `qftAmpR_prob_ge`：此时 `‖c k‖ ≥ A/(2√(A·Q))`、`‖c k‖² ≥ A/(4Q)`；
* `one_sub_cos_ge`：`1 - cos θ ≥ 2θ²/π²`（`|θ| ≤ π`）；
* `norm_exp_mul_I_sub_one_sq` / `norm_exp_mul_I_sub_one`：`‖e^{iθ} - 1‖² = 2(1 - cos θ)`、`‖e^{iθ} - 1‖ = 2|sin(θ/2)|`；
* `geom_sum_norm_ge_of_angle`：**Jordan 型峰值下界**，`A·|θ| ≤ π` 时 `‖∑_{a<A} e^{iθa}‖ ≥ 2A/π`。

**第 3 级（理想情形 `A·r = Q` 的精确峰值结构）**
* `qftAmpR_eq_zero_of_not_dvd`：非峰值 `k`（`Q ∤ r·k`）振幅为 `0`；
* `qftAmpR_prob_exact`：峰值处概率为 `A/Q`；
* `peakSet_eq_image` / `card_peakSet`：峰值集合恰为 `{m·A | m < r}`，共 `r` 个；
* `peak_prob_sum` / `total_prob_eq_one`：`r` 个峰值上的概率和为 `1`、所有 `k < Q` 的概率和为 `1`；
* `prob_sum_ge_of_pointwise`：**条件形式**，把"逐点概率下界"作为假设 `h`，只做计数与代数组装。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace QC
namespace QFTPeak

open scoped BigOperators ComplexConjugate
open Finset

noncomputable section

/-! ## 1. 一般单位根 `ω_Q = exp(2πi/Q)` -/

/-- `Q` 次本原单位根 `ω_Q = exp(2πi/Q)`。 -/
def omegaQ (Q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))

/-- 等价写法：`ω_Q = exp((2π/Q)·i)`，其中 `2π/Q` 是实数。 -/
theorem omegaQ_eq (Q : ℕ) :
    omegaQ Q = Complex.exp (((2 * Real.pi / (Q : ℝ)) : ℝ) * Complex.I) := by
  unfold omegaQ
  congr 1
  push_cast
  ring

/-- `ω_Q` 是 `Q` 次本原单位根（`Q ≠ 0`）。 -/
theorem omegaQ_isPrimitiveRoot (Q : ℕ) (hQ : Q ≠ 0) : IsPrimitiveRoot (omegaQ Q) Q :=
  Complex.isPrimitiveRoot_exp Q hQ

/-- `ω_Q^Q = 1`。 -/
theorem omegaQ_pow_card (Q : ℕ) (hQ : Q ≠ 0) : omegaQ Q ^ Q = 1 :=
  (omegaQ_isPrimitiveRoot Q hQ).pow_eq_one

/-- `ω_Q ≠ 0`。 -/
theorem omegaQ_ne_zero (Q : ℕ) : omegaQ Q ≠ 0 := Complex.exp_ne_zero _

/-- `‖ω_Q‖ = 1`：`ω_Q` 在单位圆上。 -/
theorem norm_omegaQ (Q : ℕ) : ‖omegaQ Q‖ = 1 := by
  rw [omegaQ_eq]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `Q = 2^n` 时与 `QC.QFT.omega` 一致。 -/
theorem omegaQ_two_pow (n : ℕ) : omegaQ (2 ^ n) = QFT.omega n := by
  unfold omegaQ QFT.omega
  congr 1
  push_cast
  ring

/-- `Q ∣ k` 时 `ω_Q^k = 1`。 -/
theorem omegaQ_pow_eq_one_of_dvd {Q k : ℕ} (hQ : Q ≠ 0) (h : Q ∣ k) : omegaQ Q ^ k = 1 := by
  obtain ⟨m, rfl⟩ := h
  rw [pow_mul, omegaQ_pow_card Q hQ, one_pow]

/-! ## 2. 几何和：部分和公式与模界 -/

/-- **部分和公式**：`(x-1)·∑_{a<A} x^a = x^A - 1`（对 `A` 归纳，不用 Mathlib 的现成引理）。 -/
theorem geom_sum_mul_eq (x : ℂ) (A : ℕ) :
    (x - 1) * ∑ a ∈ Finset.range A, x ^ a = x ^ A - 1 := by
  induction A with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- **几何和模界**：`‖x‖ = 1`、`x ≠ 1` 时 `‖∑_{a<A} x^a‖ ≤ 2/‖x-1‖`。 -/
theorem norm_geom_sum_le {A : ℕ} {x : ℂ} (hx : ‖x‖ = 1) (hx1 : x ≠ 1) :
    ‖∑ a ∈ Finset.range A, x ^ a‖ ≤ 2 / ‖x - 1‖ := by
  have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hsum : ∑ a ∈ Finset.range A, x ^ a = (x ^ A - 1) / (x - 1) := by
    rw [eq_div_iff hx1', mul_comm]
    exact geom_sum_mul_eq x A
  have hnum : ‖x ^ A - 1‖ ≤ 2 := by
    calc ‖x ^ A - 1‖ ≤ ‖x ^ A‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hx, one_pow, norm_one]; norm_num
  rw [hsum, norm_div]
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

/-- 位移界：`‖x‖ = 1` 时 `‖x^a - 1‖ ≤ a·‖x - 1‖`。 -/
theorem norm_pow_sub_one_le {x : ℂ} (hx : ‖x‖ = 1) (a : ℕ) :
    ‖x ^ a - 1‖ ≤ (a : ℝ) * ‖x - 1‖ := by
  rw [← geom_sum_mul_eq x a, norm_mul]
  calc ‖x - 1‖ * ‖∑ i ∈ Finset.range a, x ^ i‖ ≤ ‖x - 1‖ * (a : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        calc ‖∑ i ∈ Finset.range a, x ^ i‖ ≤ ∑ i ∈ Finset.range a, ‖x ^ i‖ :=
              norm_sum_le _ _
          _ = ∑ _i ∈ Finset.range a, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [norm_pow, hx, one_pow]
          _ = (a : ℝ) := by simp
    _ = (a : ℝ) * ‖x - 1‖ := by ring

/-- `∑_{a<A} a = A(A-1)/2`（实数形式）。 -/
theorem sum_range_cast_id (A : ℕ) :
    ∑ a ∈ Finset.range A, (a : ℝ) = (A : ℝ) * ((A : ℝ) - 1) / 2 := by
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **三角不等式下界**：`‖x‖ = 1` 时
`‖∑_{a<A} x^a‖ ≥ A - A(A-1)/2·‖x-1‖`。 -/
theorem geom_sum_norm_ge {A : ℕ} {x : ℂ} (hx : ‖x‖ = 1) :
    (A : ℝ) - (A : ℝ) * ((A : ℝ) - 1) / 2 * ‖x - 1‖
      ≤ ‖∑ a ∈ Finset.range A, x ^ a‖ := by
  have hdecomp : ∑ a ∈ Finset.range A, x ^ a
      = (A : ℂ) + ∑ a ∈ Finset.range A, (x ^ a - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have htri : ‖∑ a ∈ Finset.range A, (x ^ a - 1)‖
      ≤ (A : ℝ) * ((A : ℝ) - 1) / 2 * ‖x - 1‖ := by
    calc ‖∑ a ∈ Finset.range A, (x ^ a - 1)‖
        ≤ ∑ a ∈ Finset.range A, ‖x ^ a - 1‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range A, (a : ℝ) * ‖x - 1‖ :=
          Finset.sum_le_sum fun a _ => norm_pow_sub_one_le hx a
      _ = (∑ a ∈ Finset.range A, (a : ℝ)) * ‖x - 1‖ := by rw [Finset.sum_mul]
      _ = (A : ℝ) * ((A : ℝ) - 1) / 2 * ‖x - 1‖ := by rw [sum_range_cast_id A]
  have hmain : (A : ℝ) - ((A : ℝ) * ((A : ℝ) - 1) / 2 * ‖x - 1‖)
      ≤ ‖(A : ℂ) + ∑ a ∈ Finset.range A, (x ^ a - 1)‖ := by
    have h2 : ‖((A : ℂ) + ∑ a ∈ Finset.range A, (x ^ a - 1))
          - ∑ a ∈ Finset.range A, (x ^ a - 1)‖
        ≤ ‖(A : ℂ) + ∑ a ∈ Finset.range A, (x ^ a - 1)‖
            + ‖∑ a ∈ Finset.range A, (x ^ a - 1)‖ := norm_sub_le _ _
    have h3 : ((A : ℂ) + ∑ a ∈ Finset.range A, (x ^ a - 1))
        - ∑ a ∈ Finset.range A, (x ^ a - 1) = (A : ℂ) := by ring
    rw [h3, Complex.norm_natCast] at h2
    linarith
  rw [hdecomp]
  exact hmain

/-- **峰值正下界**：若 `‖x-1‖·A ≤ 1`（`‖x‖ = 1`），则 `‖∑_{a<A} x^a‖ ≥ A/2`。 -/
theorem geom_sum_norm_ge_half {A : ℕ} {x : ℂ} (hx : ‖x‖ = 1)
    (hδ : ‖x - 1‖ * (A : ℝ) ≤ 1) :
    (A : ℝ) / 2 ≤ ‖∑ a ∈ Finset.range A, x ^ a‖ := by
  rcases A with _ | A
  · simp
  have h := geom_sum_norm_ge (A := A + 1) hx
  have hcast : (((A + 1 : ℕ)) : ℝ) = (A : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h
  have hδA : ((A : ℝ) + 1) * ‖x - 1‖ ≤ 1 := by
    rw [hcast] at hδ
    linarith [hδ, mul_comm (‖x - 1‖) ((A : ℝ) + 1)]
  have hstep : ((A : ℝ) + 1) * (((A : ℝ) + 1) - 1) / 2 * ‖x - 1‖ ≤ (A : ℝ) / 2 := by
    have hrw : ((A : ℝ) + 1) * (((A : ℝ) + 1) - 1) / 2 * ‖x - 1‖
        = ((A : ℝ) / 2) * (((A : ℝ) + 1) * ‖x - 1‖) := by ring
    rw [hrw]
    calc ((A : ℝ) / 2) * (((A : ℝ) + 1) * ‖x - 1‖)
        ≤ ((A : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left hδA (by positivity)
      _ = (A : ℝ) / 2 := by ring
  have hhalf : ((A : ℝ) + 1) / 2 ≤ ‖∑ a ∈ Finset.range (A + 1), x ^ a‖ := by
    linarith
  rw [hcast]
  exact hhalf

/-! ## 3. 振幅定义与精确命中（第 1 级） -/

/-- 归一化因子 `√(A·Q)`（看作实数）。 -/
def normCoeff (A Q : ℕ) : ℝ := Real.sqrt (((A * Q : ℕ) : ℝ))

/-- `A,Q > 0` 时 `√(A·Q) > 0`。 -/
theorem normCoeff_pos {A Q : ℕ} (hA : 0 < A) (hQ : 0 < Q) : 0 < normCoeff A Q := by
  unfold normCoeff
  rw [Real.sqrt_pos]
  positivity

/-- `(√(A·Q))² = A·Q`。 -/
theorem normCoeff_sq (A Q : ℕ) : normCoeff A Q ^ 2 = ((A * Q : ℕ) : ℝ) := by
  unfold normCoeff
  rw [Real.sq_sqrt]
  positivity

/-- `√(A·Q)` 作为复数元素的范数还是它自己。 -/
theorem norm_normCoeff (A Q : ℕ) : ‖((normCoeff A Q : ℝ) : ℂ)‖ = normCoeff A Q := by
  rw [Complex.norm_real, Real.norm_of_nonneg]
  unfold normCoeff
  positivity

/-- **QFT 后的振幅**：`c k = (1/√(A·Q)) · ∑_{a<A} ω_Q^{a·k}`。 -/
def qftAmp (A Q k : ℕ) : ℂ :=
  ((normCoeff A Q : ℝ) : ℂ)⁻¹ * ∑ a ∈ Finset.range A, omegaQ Q ^ (a * k)

/-- **带周期 `r` 的振幅**：`c k = (1/√(A·Q)) · ∑_{a<A} ω_Q^{a·r·k}`。 -/
def qftAmpR (A r Q k : ℕ) : ℂ := qftAmp A Q (r * k)

/-- 振幅的范数：`‖c k‖ = (1/√(A·Q))·‖∑_{a<A} ω_Q^{a·k}‖`。 -/
theorem norm_qftAmp (A Q k : ℕ) :
    ‖qftAmp A Q k‖
      = (normCoeff A Q)⁻¹ * ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * k)‖ := by
  unfold qftAmp
  rw [norm_mul, norm_inv, norm_normCoeff]

/-- **精确命中（第一步）**：`Q ∣ k` 时 `∑_{a<A} ω_Q^{a·k} = A`。 -/
theorem sum_omegaQ_eq_of_dvd (A Q k : ℕ) (hQ : Q ≠ 0) (hdiv : Q ∣ k) :
    ∑ a ∈ Finset.range A, omegaQ Q ^ (a * k) = (A : ℂ) := by
  have hk : omegaQ Q ^ k = 1 := omegaQ_pow_eq_one_of_dvd hQ hdiv
  calc ∑ a ∈ Finset.range A, omegaQ Q ^ (a * k)
      = ∑ a ∈ Finset.range A, (omegaQ Q ^ k) ^ a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_comm a k, pow_mul]
    _ = ∑ _a ∈ Finset.range A, (1 : ℂ) := by simp [hk]
    _ = (A : ℂ) := by simp

/-- **精确命中**：`Q ∣ k` 时 `qftAmp A Q k = A/√(A·Q)`。 -/
theorem qftAmp_exact (A Q k : ℕ) (hQ : Q ≠ 0) (hdiv : Q ∣ k) :
    qftAmp A Q k = ((normCoeff A Q : ℝ) : ℂ)⁻¹ * (A : ℂ) := by
  unfold qftAmp
  rw [sum_omegaQ_eq_of_dvd A Q k hQ hdiv]

/-- **精确命中处的概率**：`Q ∣ k` 时 `‖c k‖² = A/Q`。 -/
theorem qftAmp_prob_exact (A Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hdiv : Q ∣ k) :
    ‖qftAmp A Q k‖ ^ 2 = (A : ℝ) / (Q : ℝ) := by
  rw [qftAmp_exact A Q k hQ.ne' hdiv, norm_mul, norm_inv, norm_normCoeff,
    Complex.norm_natCast]
  have hs : normCoeff A Q ^ 2 = ((A * Q : ℕ) : ℝ) := normCoeff_sq A Q
  have hs0 : normCoeff A Q ≠ 0 := (normCoeff_pos hA hQ).ne'
  have hAQ : ((A * Q : ℕ) : ℝ) = (A : ℝ) * (Q : ℝ) := by push_cast; ring
  have hA0 : (A : ℝ) ≠ 0 := by positivity
  have hQ0 : (Q : ℝ) ≠ 0 := by positivity
  calc ((normCoeff A Q)⁻¹ * (A : ℝ)) ^ 2
      = (A : ℝ) ^ 2 * ((A * Q : ℕ) : ℝ)⁻¹ := by
        rw [mul_pow, inv_pow, hs]
        ring
    _ = (A : ℝ) / (Q : ℝ) := by
        rw [hAQ]
        field_simp [hA0, hQ0]

/-! ## 4. 上界与峰值下界（第 2 级） -/

/-- 峰值偏移 `δ = ‖1 - ω_Q^{r·k}‖`。 -/
def peakOffset (Q r k : ℕ) : ℝ := ‖1 - omegaQ Q ^ (r * k)‖

/-- `δ` 也可写成 `‖ω_Q^{r·k} - 1‖`。 -/
theorem peakOffset_eq (Q r k : ℕ) : peakOffset Q r k = ‖omegaQ Q ^ (r * k) - 1‖ := by
  unfold peakOffset
  rw [norm_sub_rev]

/-- **非峰值点的振幅上界**（`ω_Q^k ≠ 1` 时）：`‖c k‖ ≤ 2/(√(A·Q)·δ)`。 -/
theorem qftAmp_norm_le (A Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q)
    (hx : omegaQ Q ^ k ≠ 1) :
    ‖qftAmp A Q k‖ ≤ 2 / (normCoeff A Q * ‖omegaQ Q ^ k - 1‖) := by
  rw [norm_qftAmp]
  have hxnorm : ‖omegaQ Q ^ k‖ = 1 := by rw [norm_pow, norm_omegaQ, one_pow]
  have hS : ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * k)‖ ≤ 2 / ‖omegaQ Q ^ k - 1‖ := by
    have h := norm_geom_sum_le (A := A) (x := omegaQ Q ^ k) hxnorm hx
    calc ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * k)‖
        = ‖∑ a ∈ Finset.range A, (omegaQ Q ^ k) ^ a‖ := by
          congr 1
          exact Finset.sum_congr rfl fun a _ => by rw [mul_comm a k, pow_mul]
      _ ≤ 2 / ‖omegaQ Q ^ k - 1‖ := h
  have hs : 0 < normCoeff A Q := normCoeff_pos hA hQ
  have hδ : ‖omegaQ Q ^ k - 1‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact sub_ne_zero.mpr hx
  calc (normCoeff A Q)⁻¹ * ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * k)‖
      ≤ (normCoeff A Q)⁻¹ * (2 / ‖omegaQ Q ^ k - 1‖) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 / (normCoeff A Q * ‖omegaQ Q ^ k - 1‖) := by
        field_simp [hs.ne', hδ]

/-- **带周期 `r` 的振幅上界**：`‖c k‖ ≤ 2/(√(A·Q)·δ)`，`δ = peakOffset Q r k`。 -/
theorem qftAmpR_norm_le (A r Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q)
    (hx : omegaQ Q ^ (r * k) ≠ 1) :
    ‖qftAmpR A r Q k‖ ≤ 2 / (normCoeff A Q * peakOffset Q r k) := by
  rw [peakOffset_eq]
  exact qftAmp_norm_le A Q (r * k) hA hQ hx

/-- **非峰值点的概率上界**：`‖c k‖² ≤ 4/(A·Q·δ²)`。 -/
theorem qftAmpR_prob_le (A r Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q)
    (hx : omegaQ Q ^ (r * k) ≠ 1) :
    ‖qftAmpR A r Q k‖ ^ 2
      ≤ 4 / (((A * Q : ℕ) : ℝ) * ‖omegaQ Q ^ (r * k) - 1‖ ^ 2) := by
  have hle := qftAmpR_norm_le A r Q k hA hQ hx
  rw [peakOffset_eq] at hle
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hs : normCoeff A Q ^ 2 = ((A * Q : ℕ) : ℝ) := normCoeff_sq A Q
  have heq : (2 / (normCoeff A Q * ‖omegaQ Q ^ (r * k) - 1‖)) ^ 2
      = 4 / (((A * Q : ℕ) : ℝ) * ‖omegaQ Q ^ (r * k) - 1‖ ^ 2) := by
    rw [div_pow, mul_pow, hs]
    norm_num
  rwa [heq] at hsq

/-- **峰值下界（范数形式）**：`δ·A ≤ 1` 时 `‖c k‖ ≥ A/(2√(A·Q))`。 -/
theorem qftAmpR_norm_ge (A r Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q)
    (hδ : ‖omegaQ Q ^ (r * k) - 1‖ * (A : ℝ) ≤ 1) :
    (A : ℝ) / (2 * normCoeff A Q) ≤ ‖qftAmpR A r Q k‖ := by
  unfold qftAmpR
  rw [norm_qftAmp]
  have hxnorm : ‖omegaQ Q ^ (r * k)‖ = 1 := by rw [norm_pow, norm_omegaQ, one_pow]
  have hS : (A : ℝ) / 2
      ≤ ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * (r * k))‖ := by
    have h := geom_sum_norm_ge_half (A := A) (x := omegaQ Q ^ (r * k)) hxnorm hδ
    calc (A : ℝ) / 2 ≤ ‖∑ a ∈ Finset.range A, (omegaQ Q ^ (r * k)) ^ a‖ := h
      _ = ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * (r * k))‖ := by
          congr 1
          exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul']
  have hs : 0 < normCoeff A Q := normCoeff_pos hA hQ
  have hpos : 0 ≤ (normCoeff A Q)⁻¹ := inv_nonneg.mpr hs.le
  calc (A : ℝ) / (2 * normCoeff A Q) = (normCoeff A Q)⁻¹ * ((A : ℝ) / 2) := by
        field_simp [hs.ne']
    _ ≤ (normCoeff A Q)⁻¹ * ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * (r * k))‖ :=
        mul_le_mul_of_nonneg_left hS hpos

/-- **峰值处的概率下界**：`δ·A ≤ 1` 时 `‖c k‖² ≥ A/(4Q)`。 -/
theorem qftAmpR_prob_ge (A r Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q)
    (hδ : ‖omegaQ Q ^ (r * k) - 1‖ * (A : ℝ) ≤ 1) :
    (A : ℝ) / (4 * (Q : ℝ)) ≤ ‖qftAmpR A r Q k‖ ^ 2 := by
  have h1 := qftAmpR_norm_ge A r Q k hA hQ hδ
  have hbase : 0 ≤ (A : ℝ) / (2 * normCoeff A Q) := by
    have hs : 0 < normCoeff A Q := normCoeff_pos hA hQ
    exact div_nonneg (Nat.cast_nonneg A) (by linarith)
  have h2 : ((A : ℝ) / (2 * normCoeff A Q)) ^ 2 ≤ ‖qftAmpR A r Q k‖ ^ 2 :=
    pow_le_pow_left₀ hbase h1 2
  have hs : normCoeff A Q ^ 2 = ((A * Q : ℕ) : ℝ) := normCoeff_sq A Q
  have hs0 : normCoeff A Q ≠ 0 := (normCoeff_pos hA hQ).ne'
  have hA0 : (A : ℝ) ≠ 0 := by positivity
  have hQ0 : (Q : ℝ) ≠ 0 := by positivity
  have hAQ : ((A * Q : ℕ) : ℝ) = (A : ℝ) * (Q : ℝ) := by push_cast; ring
  have heq : ((A : ℝ) / (2 * normCoeff A Q)) ^ 2 = (A : ℝ) / (4 * (Q : ℝ)) := by
    rw [div_pow, mul_pow, hs, hAQ]
    field_simp [hs0, hA0, hQ0]
    norm_num
  rwa [heq] at h2

/-! ## 5. 余弦/正弦初等界（第 2 级的三角工具） -/

/-- **余弦二阶下界**：`|θ| ≤ π` 时 `1 - cos θ ≥ 2θ²/π²`。 -/
theorem one_sub_cos_ge (θ : ℝ) (hθ : |θ| ≤ Real.pi) :
    2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
  have h := Real.cos_le_one_sub_mul_cos_sq hθ
  linarith

/-- 单位圆上两点的距离：`‖e^{iθ} - 1‖² = 2(1 - cos θ)`。 -/
theorem norm_exp_mul_I_sub_one_sq (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- 弦长公式：`‖e^{iθ} - 1‖ = 2|sin(θ/2)|`。 -/
theorem norm_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (θ * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖Complex.exp (θ * Complex.I) - 1‖ ^ 2
      = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [norm_exp_mul_I_sub_one_sq, mul_pow, sq_abs, Real.sin_sq_eq_half_sub]
    have h2 : Real.cos (2 * (θ / 2)) = Real.cos θ := by ring_nf
    rw [h2]
    ring
  have h1 : 0 ≤ ‖Complex.exp (θ * Complex.I) - 1‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq h1, Real.sqrt_sq h2] at h

/-- 幂次写成 `exp((A·θ)i)`（`(A·θ)` 在实数中计算）。 -/
theorem exp_mul_I_pow (θ : ℝ) (A : ℕ) :
    (Complex.exp (θ * Complex.I)) ^ A
      = Complex.exp (Complex.ofReal ((A : ℝ) * θ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **峰值下界（正弦/Jordan 型）**：若 `A·|θ| ≤ π`，则 `‖∑_{a<A} e^{iθa}‖ ≥ 2A/π`。 -/
theorem geom_sum_norm_ge_of_angle {A : ℕ} {θ : ℝ} (hA : 0 < A)
    (hθA : (A : ℝ) * |θ| ≤ Real.pi) :
    2 * (A : ℝ) / Real.pi
      ≤ ‖∑ a ∈ Finset.range A, (Complex.exp (θ * Complex.I)) ^ a‖ := by
  rcases eq_or_ne (Complex.exp (θ * Complex.I)) 1 with hx1 | hx1
  · rw [hx1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    have hpi : (2 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.two_le_pi
    have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hmul := mul_le_mul_of_nonneg_right hpi hA0
    have heq : 2 * (A : ℝ) / Real.pi = (2 / Real.pi) * (A : ℝ) := by ring
    rw [heq]
    linarith [hmul]
  · have hgeom : ∑ a ∈ Finset.range A, (Complex.exp (θ * Complex.I)) ^ a
        = (Complex.exp (Complex.ofReal ((A : ℝ) * θ) * Complex.I) - 1)
            / (Complex.exp (θ * Complex.I) - 1) := by
      rw [geom_sum_eq hx1, exp_mul_I_pow]
    have hθne : θ ≠ 0 := by
      intro h0
      exact hx1 (by rw [h0]; simp)
    have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    have hAabs : |(A : ℝ) * θ| = (A : ℝ) * |θ| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg A)]
    have hAθ : |(A : ℝ) * θ| ≤ Real.pi := by rw [hAabs]; exact hθA
    have hθpos : 0 < |θ| := abs_pos.mpr hθne
    have hnum : 2 * (A : ℝ) * |θ| / Real.pi
        ≤ 2 * |Real.sin (((A : ℝ) * θ) / 2)| := by
      have hx2 : |((A : ℝ) * θ) / 2| ≤ Real.pi / 2 := by
        rw [abs_div, abs_two]
        linarith
      have hJ := Real.mul_abs_le_abs_sin hx2
      have hx3 : |((A : ℝ) * θ) / 2| = (A : ℝ) * |θ| / 2 := by
        rw [abs_div, abs_two, hAabs]
      rw [hx3] at hJ
      have hmul : 2 * (2 / Real.pi * ((A : ℝ) * |θ| / 2))
          ≤ 2 * |Real.sin (((A : ℝ) * θ) / 2)| :=
        mul_le_mul_of_nonneg_left hJ (by norm_num)
      have heq : 2 * (A : ℝ) * |θ| / Real.pi
          = 2 * (2 / Real.pi * ((A : ℝ) * |θ| / 2)) := by ring
      rw [heq]
      exact hmul
    have hden : 2 * |Real.sin (θ / 2)| ≤ |θ| := by
      have h := Real.abs_sin_le_abs (x := θ / 2)
      have h2 : |θ / 2| = |θ| / 2 := by
        rw [abs_div, abs_two]
      rw [h2] at h
      linarith
    have hsinne : Real.sin (θ / 2) ≠ 0 := by
      intro hs
      have hnorm0 : ‖Complex.exp (θ * Complex.I) - 1‖ = 0 := by
        rw [norm_exp_mul_I_sub_one, hs]
        simp
      have hz : Complex.exp (θ * Complex.I) - 1 = 0 := norm_eq_zero.mp hnorm0
      exact hx1 (sub_eq_zero.mp hz)
    have hdenpos : 0 < 2 * |Real.sin (θ / 2)| :=
      mul_pos two_pos (abs_pos.mpr hsinne)
    rw [hgeom, norm_div, norm_exp_mul_I_sub_one ((A : ℝ) * θ), norm_exp_mul_I_sub_one θ]
    rw [le_div_iff₀ hdenpos]
    have step1 : 2 * (A : ℝ) / Real.pi * (2 * |Real.sin (θ / 2)|)
        ≤ 2 * (A : ℝ) / Real.pi * |θ| :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    calc 2 * (A : ℝ) / Real.pi * (2 * |Real.sin (θ / 2)|)
        ≤ 2 * (A : ℝ) / Real.pi * |θ| := step1
      _ = 2 * (A : ℝ) * |θ| / Real.pi := by ring
      _ ≤ 2 * |Real.sin (((A : ℝ) * θ) / 2)| := hnum

/-! ## 6. 理想情形 `A·r = Q` 的精确峰值结构（第 3 级） -/

/-- 若 `A·r = Q`，`A,Q>0`，则 `r > 0`。 -/
theorem pos_of_mul_eq {A r Q : ℕ} (hA : 0 < A) (hQ : 0 < Q) (hAr : A * r = Q) :
    0 < r := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · rw [hr, mul_zero] at hAr
    omega
  · exact hr

/-- **理想情形：非峰值处振幅为零**。`A·r = Q` 且 `Q ∤ r·k` 时 `c k = 0`。 -/
theorem qftAmpR_eq_zero_of_not_dvd (A r Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q)
    (hAr : A * r = Q) (hk : ¬ Q ∣ r * k) :
    qftAmpR A r Q k = 0 := by
  have hx1 : omegaQ Q ^ (r * k) ≠ 1 := by
    intro h1
    exact hk ((omegaQ_isPrimitiveRoot Q hQ.ne').dvd_of_pow_eq_one (r * k) h1)
  have hxA : (omegaQ Q ^ (r * k)) ^ A = 1 := by
    rw [← pow_mul]
    have hexp : r * k * A = Q * k := by
      calc r * k * A = A * r * k := by ring
        _ = Q * k := by rw [hAr]
    rw [hexp, pow_mul, omegaQ_pow_card Q hQ.ne', one_pow]
  have hsum : ∑ a ∈ Finset.range A, (omegaQ Q ^ (r * k)) ^ a = 0 := by
    rw [geom_sum_eq hx1, hxA, sub_self, zero_div]
  have hmain : ∑ a ∈ Finset.range A, omegaQ Q ^ (a * (r * k)) = 0 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun a _ => by rw [pow_mul']
  unfold qftAmpR qftAmp
  rw [hmain, mul_zero]

/-- **理想情形：峰值处概率为 `A/Q`**（`= 1/r`）。 -/
theorem qftAmpR_prob_exact (A r Q k : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hdiv : Q ∣ r * k) :
    ‖qftAmpR A r Q k‖ ^ 2 = (A : ℝ) / (Q : ℝ) :=
  qftAmp_prob_exact A Q (r * k) hA hQ hdiv

/-- 峰值集合：`{k < Q | Q ∣ r·k}`。 -/
def peakSet (r Q : ℕ) : Finset ℕ := (Finset.range Q).filter fun k => Q ∣ r * k

/-- 峰值集合的成员刻画。 -/
theorem mem_peakSet {r Q k : ℕ} : k ∈ peakSet r Q ↔ k < Q ∧ Q ∣ r * k := by
  unfold peakSet
  rw [Finset.mem_filter, Finset.mem_range]

/-- **理想情形的峰值结构**：`A·r = Q` 时峰值恰为 `k = m·A`（`m < r`）。 -/
theorem peakSet_eq_image (A r Q : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hAr : A * r = Q) :
    peakSet r Q = (Finset.range r).image (fun m => m * A) := by
  have hr0 : 0 < r := pos_of_mul_eq hA hQ hAr
  ext k
  rw [mem_peakSet, Finset.mem_image]
  constructor
  · rintro ⟨hkQ, t, ht⟩
    have hkt : k = A * t := by
      have h1 : r * k = r * (A * t) := by
        calc r * k = Q * t := ht
          _ = A * r * t := by rw [hAr]
          _ = r * (A * t) := by ring
      exact Nat.mul_left_cancel hr0 h1
    have ht_lt : t < r := by
      rw [hkt, ← hAr] at hkQ
      exact (Nat.mul_lt_mul_left hA).mp hkQ
    exact ⟨t, Finset.mem_range.mpr ht_lt, by rw [hkt, mul_comm]⟩
  · rintro ⟨m, hm, rfl⟩
    rw [Finset.mem_range] at hm
    refine ⟨?_, ?_⟩
    · calc m * A < r * A := Nat.mul_lt_mul_of_pos_right hm hA
        _ = Q := by rw [mul_comm, hAr]
    · refine ⟨m, ?_⟩
      rw [← hAr]
      ring

/-- **峰值个数**：`A·r = Q` 时恰有 `r` 个峰值。 -/
theorem card_peakSet (A r Q : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hAr : A * r = Q) :
    (peakSet r Q).card = r := by
  have hinj : Set.InjOn (fun m : ℕ => m * A) ↑(Finset.range r) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hA hxy
  rw [peakSet_eq_image A r Q hA hQ hAr, Finset.card_image_of_injOn hinj,
    Finset.card_range]

/-- **理想情形下峰值处概率之和为 `1`**：`r` 个峰值各 `A/Q`。 -/
theorem peak_prob_sum (A r Q : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hAr : A * r = Q) :
    ∑ k ∈ peakSet r Q, ‖qftAmpR A r Q k‖ ^ 2 = 1 := by
  have hterm : ∀ k ∈ peakSet r Q, ‖qftAmpR A r Q k‖ ^ 2 = (A : ℝ) / (Q : ℝ) :=
    fun k hk => qftAmpR_prob_exact A r Q k hA hQ (mem_peakSet.mp hk).2
  calc ∑ k ∈ peakSet r Q, ‖qftAmpR A r Q k‖ ^ 2
      = ∑ _k ∈ peakSet r Q, (A : ℝ) / (Q : ℝ) := Finset.sum_congr rfl hterm
    _ = (peakSet r Q).card • ((A : ℝ) / (Q : ℝ)) := by rw [Finset.sum_const]
    _ = 1 := by
        rw [card_peakSet A r Q hA hQ hAr, nsmul_eq_mul]
        have hr0 : 0 < r := pos_of_mul_eq hA hQ hAr
        have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.ne'
        have hr0' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
        have hQcast : (Q : ℝ) = (A : ℝ) * (r : ℝ) := by
          rw [← hAr]; push_cast; ring
        rw [hQcast]
        field_simp

/-- **概率全部集中在峰值上**：理想情形 `A·r = Q` 下，所有 `k < Q` 的概率和为 `1`，
非峰值处逐点为零。 -/
theorem total_prob_eq_one (A r Q : ℕ) (hA : 0 < A) (hQ : 0 < Q) (hAr : A * r = Q) :
    ∑ k ∈ Finset.range Q, ‖qftAmpR A r Q k‖ ^ 2 = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range Q) (fun k => Q ∣ r * k)
    (fun k => ‖qftAmpR A r Q k‖ ^ 2)]
  have hpeak : ∑ k ∈ (Finset.range Q).filter (fun k => Q ∣ r * k),
      ‖qftAmpR A r Q k‖ ^ 2 = 1 := peak_prob_sum A r Q hA hQ hAr
  have hzero : ∑ k ∈ (Finset.range Q).filter (fun k => ¬ Q ∣ r * k),
      ‖qftAmpR A r Q k‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    rw [qftAmpR_eq_zero_of_not_dvd A r Q k hA hQ hAr hk.2]
    simp
  rw [hpeak, hzero, add_zero]

/-- **条件形式（第 3 级）**：把"每个 `k` 处振幅平方 ≥ `c`"的实分析估计作为显式假设 `h`，
只机检计数与代数组装：好集 `S` 上的总概率至少为 `#S · c`。 -/
theorem prob_sum_ge_of_pointwise {A r Q : ℕ} {S : Finset ℕ} {c : ℝ}
    (h : ∀ k ∈ S, c ≤ ‖qftAmpR A r Q k‖ ^ 2) :
    (S.card : ℝ) * c ≤ ∑ k ∈ S, ‖qftAmpR A r Q k‖ ^ 2 := by
  calc (S.card : ℝ) * c = ∑ _k ∈ S, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, ‖qftAmpR A r Q k‖ ^ 2 := Finset.sum_le_sum h

end

end QFTPeak
end QC
