/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib
import QC.QFTPeak
import QC.Count6

/-!
# QC, Part QFTPeakGeneral: QFT 峰值质量的一般情形与具体角度实例化

本文件在 `QC.QFTPeak` 的基础上完成两件事：

**(A) 角度实例化（第 1 级）**：把 `QFTPeak.geom_sum_norm_ge_of_angle`
（Jordan 型下界：`A·|θ| ≤ π ⟹ ‖∑_{a<A} e^{iθa}‖ ≥ 2A/π`）实例化到
`θ = angle Q r k = 2π·((r·k) mod Q)/Q`，即 `e^{iθ} = ω_Q^{r·k}`：
* `exp_I_angle`：`exp(I·angle Q r k) = omegaQ Q ^ (r·k)`（关键：`exp(2πi·m)=1`，`m = r·k/Q` 为整数）；
* `geom_sum_norm_ge_angle`：`A·|angle| ≤ π ⟹ ‖∑_{a<A} (ω_Q^{r·k})^a‖ ≥ 2A/π`；
* `qftAmpR_prob_ge_of_angle`：此时 `‖c k‖² ≥ 4A/(π²Q)`。

**(B) 一般情形的峰值质量（第 2 级）**：`Q ∤ A·r` 的一般情形。
峰值窗口 `peakWindow A Q r = {k < Q | ‖1 - ω_Q^{r·k}‖·A ≤ 1}`。
* `peakWindow_prob_ge`：窗口内逐点 `‖c k‖² ≥ A/(4Q)`（`QFTPeak.qftAmpR_prob_ge` 的重述）；
* `card_filter_mul_mod_ge`：**计数下界** `#{k < Q | (r·k) mod Q ≤ M} ≥ M+1`（`M < Q`）；
* `peakWindow_card_ge`：`|peakWindow| ≥ Q/(2πA)`（**如实修正**：不是 `Q/(2r)`，
  参见下文的"真实标度"说明）；
* `peakWindow_card_ge_one`：窗口至少含精确峰值 `k = 0`；
* `peakWindow_mass_ge`：**峰值总质量 `≥ 1/(8π)`**（与 `A,Q,r` 无关的常数标度）；
* `angleWindow_mass_ge`：更宽的角度窗口 `{A·|angle| ≤ π}` 上**总质量 `≥ 2/π²`**。

**真实标度（与任务书目标 `A/(8r)`、`|W| ≥ Q/(2r)` 的差异，如实报告）**：
任务书中的推导 `|W| ≥ Q/(2r)` 与 `∑_W ‖c k‖² ≥ A/(8r)` **在一般情形下为假**。
反例：`Q = 12, r = 1, A = 12`。此时对 `k ≠ 0`，`m = k mod 12 ≠ 0`，
`‖1 - ω^{k}‖ = 2|sin(πk/12)| ≥ 2 sin(π/12) ≈ 0.518 > 1/12`，
故窗口 `W = {0}`，`|W| = 1 < 6 = Q/(2r)`；而 `‖c 0‖² = A/Q = 1 < 1.5 = A/(8r)`。
两条断言均不成立。机检得到的**正确标度是常数**：由于
`#{k < Q | 2πA·((rk) mod Q)/Q ≤ 1} ≥ Q/(2πA)`，
窗口质量下界为 `(Q/(2πA))·(A/(4Q)) = 1/(8π)`，只依赖窗口定义而与 `r` 无关。
`r`（以及 `φ(r)`）只会通过"窗口落在哪些 `k/r` 附近"进入**恢复/连分数**环节，
而不是通过质量下界本身；因此第 3 级只能给出**带显式假设的条件形式**。

**第 3 级（尽力，两部分）**：
* **理想情形 `A·r = Q` 的精确 `φ(r)` 结构**（无额外假设）：
  `goodPeakSet A r Q = {m·A | m < r, (m,r)=1}`，`card_goodPeakSet`（`= φ(r)`，用
  `QC.Count.card_coprime_eq_totient`）、`goodPeakSet_mass_eq`（质量 `= φ(r)·A/Q`）、
  `goodPeakSet_mass_eq_phi_div`（`A·r = Q` 时 `= φ(r)/r`）；
* **一般情形的条件形式**：`goodSet_mass_ge_of_peak` 把 `φ(r)` 计数
  （`QC.Count.card_goodSet_ge`）与窗口内逐点下界组装成条件命题；所需的
  "`good` 集落在峰值窗口内"是一个显式的、不能由质量估计推出的假设 `hpeak`
  （实际上 `good` 集是模 `r` 的互素类，一般并不落在小角度窗口里）。

本文件只使用 `QC.QFTPeak`、`QC.QFT`（与 `QC.Count6` 的计数引理）；所有证明完整，
未使用任何占位证明、自定义公理或计算机判定捷径。顶层定理的公理依赖只有
`propext`、`Classical.choice`、`Quot.sound`。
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

/-! ## 1. 具体角度 `angle Q r k = 2π·((r·k) mod Q)/Q`（第 1 级） -/

/-- 具体角度 `θ = 2π·((r·k) mod Q)/Q`，对应单位根 `ω_Q^{r·k}` 的辐角。 -/
def angle (Q r k : ℕ) : ℝ := 2 * Real.pi * ((((r * k) % Q : ℕ)) : ℝ) / (Q : ℝ)

/-- 角度非负。 -/
theorem angle_nonneg (Q r k : ℕ) : 0 ≤ angle Q r k := by
  unfold angle
  positivity

/-- `Q > 0` 时角度的绝对值就是它自己。 -/
theorem abs_angle {Q : ℕ} (hQ : 0 < Q) (r k : ℕ) :
    |angle Q r k| = 2 * Real.pi * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ) :=
  abs_of_nonneg (angle_nonneg Q r k)

/-- `Q ∣ r·k` 时角度为 `0`（精确峰值）。 -/
theorem angle_eq_zero_of_dvd {Q r k : ℕ} (h : Q ∣ r * k) : angle Q r k = 0 := by
  unfold angle
  rw [Nat.mod_eq_zero_of_dvd h]
  simp

/-- **单位根的指数形式**：`ω_Q^n = exp((2πn/Q)·i)`。 -/
theorem omegaQ_pow_eq_exp (Q n : ℕ) (hQ : Q ≠ 0) :
    omegaQ Q ^ n
      = Complex.exp ((((2 * Real.pi * (n : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  rw [omegaQ_eq, ← Complex.exp_nat_mul]
  congr 1
  have hreal : ((n : ℝ) * (2 * Real.pi / (Q : ℝ)))
      = 2 * Real.pi * (n : ℝ) / (Q : ℝ) := by
    field_simp
  calc (n : ℂ) * ((((2 * Real.pi / (Q : ℝ)) : ℝ) : ℂ) * Complex.I)
      = ((n : ℂ) * (((2 * Real.pi / (Q : ℝ)) : ℝ) : ℂ)) * Complex.I := by ring
    _ = ((((n : ℝ) * (2 * Real.pi / (Q : ℝ))) : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.ofReal_natCast n, ← Complex.ofReal_mul]
    _ = ((((2 * Real.pi * (n : ℝ) / (Q : ℝ))) : ℝ) : ℂ) * Complex.I := by rw [hreal]

/-- **具体角度的指数恒等式**：`exp(i·angle) = exp((2π·((r·k) mod Q)/Q)·i)`。 -/
theorem exp_angle (Q r k : ℕ) :
    Complex.exp (Complex.I * ((angle Q r k : ℝ) : ℂ))
      = Complex.exp ((((2 * Real.pi * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ)) : ℝ) : ℂ)
          * Complex.I) := by
  unfold angle
  congr 1
  rw [mul_comm]

/-- **整数平移**：`exp((2πn/Q)i) = exp((2π(n mod Q)/Q)i)`（差是 `exp(2πi·⌊n/Q⌋)`）。 -/
theorem exp_two_pi_div_eq_exp_mod {Q n : ℕ} (hQ : Q ≠ 0) :
    Complex.exp ((((2 * Real.pi * (n : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I)
      = Complex.exp ((((2 * Real.pi * (((n % Q : ℕ)) : ℝ) / (Q : ℝ)) : ℝ) : ℂ)
          * Complex.I) := by
  set t := n / Q with ht
  set m := n % Q with hm
  have hn : (n : ℝ) = (Q : ℝ) * (t : ℝ) + (m : ℝ) := by
    have h := Nat.div_add_mod n Q
    have hcast : ((Q * t + m : ℕ) : ℝ) = (n : ℝ) := by rw [h]
    push_cast at hcast
    linarith [hcast]
  have harg : ((((2 * Real.pi * (n : ℝ) / (Q : ℝ)) : ℝ) : ℂ)) * Complex.I
      = ((((2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I)
        + ((((2 * Real.pi * (m : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    have hreal : 2 * Real.pi * (n : ℝ) / (Q : ℝ)
        = 2 * Real.pi * (t : ℝ) + 2 * Real.pi * (m : ℝ) / (Q : ℝ) := by
      have hQc : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ
      field_simp
      linarith
    rw [← add_mul, ← Complex.ofReal_add, hreal]
  rw [harg, Complex.exp_add]
  have hone : Complex.exp ((((2 * Real.pi * (t : ℝ)) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show ((((2 * Real.pi * (t : ℝ)) : ℝ) : ℂ)) * Complex.I
        = (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hone, one_mul]

/-- **核恒等式（第 1 级）**：`exp(I·angle Q r k) = ω_Q^{r·k}`。 -/
theorem exp_I_angle (Q r k : ℕ) (hQ : Q ≠ 0) :
    Complex.exp (Complex.I * ((angle Q r k : ℝ) : ℂ)) = omegaQ Q ^ (r * k) := by
  rw [omegaQ_pow_eq_exp Q (r * k) hQ, exp_angle]
  exact (exp_two_pi_div_eq_exp_mod (Q := Q) (n := r * k) hQ).symm

/-- 交换乘法次序的形式：`exp(angle·I) = ω_Q^{r·k}`。 -/
theorem exp_angle_mul_I (Q r k : ℕ) (hQ : Q ≠ 0) :
    Complex.exp (((angle Q r k : ℝ) : ℂ) * Complex.I) = omegaQ Q ^ (r * k) := by
  rw [mul_comm, exp_I_angle Q r k hQ]

/-- 峰值偏移与角度的关系：`δ = 2|sin(θ/2)|`。 -/
theorem peakOffset_eq_angle (Q r k : ℕ) (hQ : Q ≠ 0) :
    peakOffset Q r k = 2 * |Real.sin (angle Q r k / 2)| := by
  rw [peakOffset_eq, ← exp_I_angle Q r k hQ, mul_comm]
  exact norm_exp_mul_I_sub_one (angle Q r k)

/-- `δ ≤ 2π·((r·k) mod Q)/Q = |angle|`（正弦的线性上界）。 -/
theorem peakOffset_le_angle {Q : ℕ} (hQ : 0 < Q) (r k : ℕ) :
    peakOffset Q r k ≤ |angle Q r k| := by
  rw [peakOffset_eq_angle Q r k hQ.ne', abs_angle hQ]
  have hsin : |Real.sin (angle Q r k / 2)| ≤ |angle Q r k / 2| := Real.abs_sin_le_abs
  have h2 : 2 * |Real.sin (angle Q r k / 2)| ≤ 2 * |angle Q r k / 2| := by linarith
  have habs : 2 * |angle Q r k / 2|
      = 2 * Real.pi * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ) := by
    rw [abs_div, abs_two, abs_angle hQ]
    ring
  linarith [h2, habs.le, habs.ge]

/-- `2·A·((r·k) mod Q) ≤ Q` 时角度落在 Jordan 条件 `A·|angle| ≤ π` 内。 -/
theorem mul_abs_angle_le_pi_of_two_mul {Q A r k : ℕ} (hQ : 0 < Q)
    (h : 2 * A * ((r * k) % Q) ≤ Q) :
    (A : ℝ) * |angle Q r k| ≤ Real.pi := by
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hrepr : (A : ℝ) * |angle Q r k|
      = Real.pi * (((2 * A * ((r * k) % Q) : ℕ)) : ℝ) / (Q : ℝ) := by
    rw [abs_angle hQ]
    push_cast
    ring
  rw [hrepr, div_le_iff₀ hQ0]
  have hc : (((2 * A * ((r * k) % Q) : ℕ)) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h
  nlinarith [Real.pi_pos, hc]

/-- **第 1 级主定理（Jordan 型下界的角度实例化）**：
若 `A·|angle Q r k| ≤ π`，则 `‖∑_{a<A} (ω_Q^{r·k})^a‖ ≥ 2A/π`。 -/
theorem geom_sum_norm_ge_angle {A Q r k : ℕ} (hA : 0 < A) (hQ : Q ≠ 0)
    (hθA : (A : ℝ) * |angle Q r k| ≤ Real.pi) :
    2 * (A : ℝ) / Real.pi
      ≤ ‖∑ a ∈ Finset.range A, (omegaQ Q ^ (r * k)) ^ a‖ := by
  have h := geom_sum_norm_ge_of_angle (A := A) (θ := angle Q r k) hA hθA
  rwa [exp_angle_mul_I Q r k hQ] at h

/-- **第 1 级推论（概率形式）**：`A·|angle| ≤ π` 时 `‖c k‖² ≥ 4A/(π²Q)`。 -/
theorem qftAmpR_prob_ge_of_angle {A r Q k : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (hθA : (A : ℝ) * |angle Q r k| ≤ Real.pi) :
    4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)) ≤ ‖qftAmpR A r Q k‖ ^ 2 := by
  have key : 4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ))
      ≤ ‖qftAmp A Q (r * k)‖ ^ 2 := by
    have hS : 2 * (A : ℝ) / Real.pi
        ≤ ‖∑ a ∈ Finset.range A, omegaQ Q ^ (a * (r * k))‖ := by
      have h := geom_sum_norm_ge_angle (A := A) (Q := Q) (r := r) (k := k) hA hQ.ne' hθA
      rw [show (∑ a ∈ Finset.range A, (omegaQ Q ^ (r * k)) ^ a)
          = ∑ a ∈ Finset.range A, omegaQ Q ^ (a * (r * k)) from
        Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm (r * k) a]] at h
      exact h
    have hs : 0 < normCoeff A Q := normCoeff_pos hA hQ
    have hnn : 0 ≤ (normCoeff A Q)⁻¹ * (2 * (A : ℝ) / Real.pi) :=
      mul_nonneg (le_of_lt (inv_pos.mpr hs)) (by positivity)
    have hnorm : (normCoeff A Q)⁻¹ * (2 * (A : ℝ) / Real.pi)
        ≤ ‖qftAmp A Q (r * k)‖ := by
      rw [norm_qftAmp]
      exact mul_le_mul_of_nonneg_left hS (le_of_lt (inv_pos.mpr hs))
    have hbase : 0 ≤ (normCoeff A Q)⁻¹ * (2 * (A : ℝ) / Real.pi) := hnn
    have h2 : ((normCoeff A Q)⁻¹ * (2 * (A : ℝ) / Real.pi)) ^ 2
        ≤ ‖qftAmp A Q (r * k)‖ ^ 2 := pow_le_pow_left₀ hbase hnorm 2
    have heq : ((normCoeff A Q)⁻¹ * (2 * (A : ℝ) / Real.pi)) ^ 2
        = 4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)) := by
      rw [mul_pow, inv_pow, normCoeff_sq]
      have hA0 : (A : ℝ) ≠ 0 := by positivity
      have hQ0 : (Q : ℝ) ≠ 0 := by positivity
      have hAQ : ((A * Q : ℕ) : ℝ) = (A : ℝ) * (Q : ℝ) := by push_cast; ring
      have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hAQ]
      field_simp
      ring
    rwa [heq] at h2
  simpa [qftAmpR] using key

/-! ## 2. 峰值窗口与一般情形（第 2 级） -/

/-- 峰值窗口：`k < Q` 且 `A·‖1 - ω_Q^{r·k}‖ ≤ 1`。 -/
def peakWindow (A Q r : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun k => ‖1 - omegaQ Q ^ (r * k)‖ * (A : ℝ) ≤ 1)

/-- 峰值窗口的成员刻画。 -/
theorem mem_peakWindow {A Q r k : ℕ} :
    k ∈ peakWindow A Q r ↔ k < Q ∧ ‖1 - omegaQ Q ^ (r * k)‖ * (A : ℝ) ≤ 1 := by
  unfold peakWindow
  rw [Finset.mem_filter, Finset.mem_range]

/-- **窗口内逐点质量下界**：`A·δ ≤ 1` 时 `‖c k‖² ≥ A/(4Q)`（`qftAmpR_prob_ge` 的重述）。 -/
theorem peakWindow_prob_ge {A Q r k : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (hk : k ∈ peakWindow A Q r) :
    (A : ℝ) / (4 * (Q : ℝ)) ≤ ‖qftAmpR A r Q k‖ ^ 2 := by
  refine qftAmpR_prob_ge A r Q k hA hQ ?_
  rw [norm_sub_rev]
  exact (mem_peakWindow.mp hk).2

/-- **窗口上的总质量**（以窗口基数计的条件形式）。 -/
theorem peakWindow_mass_ge_card {A Q r : ℕ} (hA : 0 < A) (hQ : 0 < Q) :
    ((peakWindow A Q r).card : ℝ) * ((A : ℝ) / (4 * (Q : ℝ)))
      ≤ ∑ k ∈ peakWindow A Q r, ‖qftAmpR A r Q k‖ ^ 2 :=
  prob_sum_ge_of_pointwise (S := peakWindow A Q r) (c := (A : ℝ) / (4 * (Q : ℝ)))
    (fun k hk => peakWindow_prob_ge hA hQ hk)

/-- `k = 0` 总在峰值窗口内（精确峰值）。 -/
theorem zero_mem_peakWindow (A Q r : ℕ) (hQ : 0 < Q) : 0 ∈ peakWindow A Q r := by
  rw [mem_peakWindow]
  refine ⟨hQ, ?_⟩
  simp

/-- 峰值窗口非空：`|W| ≥ 1`（但这远弱于任务书中的 `Q/(2r)`，后者为假）。 -/
theorem peakWindow_card_ge_one (A Q r : ℕ) (hQ : 0 < Q) : 1 ≤ (peakWindow A Q r).card :=
  Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨0, zero_mem_peakWindow A Q r hQ⟩)

/-! ### 2.1 计数引理：`#{k < Q | (r·k) mod Q ≤ M} ≥ M + 1` -/

/-- `(a·n + b) mod n = b`（`b < n`）。 -/
theorem add_mul_mod_self (n a b : ℕ) (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm (a * n) b, Nat.mul_comm a n, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb]

/-- `(a·n + b) / n = a`（`b < n`）。 -/
theorem add_mul_div_self (n a b : ℕ) (hn : 0 < n) (hb : b < n) : (a * n + b) / n = a := by
  rw [Nat.add_comm (a * n) b, Nat.mul_comm a n, Nat.add_mul_div_left b a hn,
    Nat.div_eq_of_lt hb, Nat.zero_add]

/-- **互素情形的精确计数**：`(r, Q) = 1`、`M < Q` 时
`#{k < Q | (r·k) mod Q ≤ M} = M + 1`（乘 `r` 在 `ZMod Q` 上置换剩余类）。 -/
theorem card_filter_mul_mod_coprime {r Q M : ℕ} (hQ : 0 < Q) (hcop : Nat.Coprime r Q)
    (hM : M < Q) :
    ((Finset.range Q).filter (fun k => (r * k) % Q ≤ M)).card = M + 1 := by
  classical
  have hinj : Set.InjOn (fun k => (r * k) % Q) (↑(Finset.range Q) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hmod : r * a ≡ r * b [MOD Q] := hab
    have hcancel := Nat.ModEq.cancel_left_div_gcd (m := Q) (c := r) hQ hmod
    have hgcd : Q.gcd r = 1 := by
      rw [Nat.gcd_comm]
      exact hcop
    rw [hgcd, Nat.div_one] at hcancel
    exact Nat.ModEq.eq_of_lt_of_lt hcancel ha hb
  have hmaps : ∀ k ∈ Finset.range Q, (r * k) % Q ∈ Finset.range Q := by
    intro k _
    rw [Finset.mem_range]
    exact Nat.mod_lt _ hQ
  have himage : (Finset.range Q).image (fun k => (r * k) % Q) = Finset.range Q := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      exact hmaps k hk
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have himg2 : ((Finset.range Q).filter (fun k => (r * k) % Q ≤ M)).image
        (fun k => (r * k) % Q)
      = (Finset.range Q).filter (fun m => m ≤ M) := by
    ext m
    constructor
    · intro hm
      rw [Finset.mem_image] at hm
      obtain ⟨k, hk, rfl⟩ := hm
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hmaps k hk.1, hk.2⟩
    · intro hm
      rw [Finset.mem_filter] at hm
      have hm' : m ∈ (Finset.range Q).image (fun k => (r * k) % Q) := by
        rw [himage]
        exact hm.1
      rw [Finset.mem_image] at hm' ⊢
      obtain ⟨k, hk, hfk⟩ := hm'
      exact ⟨k, by rw [Finset.mem_filter]; exact ⟨hk, hfk ▸ hm.2⟩, hfk⟩
  have hcard1 : ((Finset.range Q).filter (fun k => (r * k) % Q ≤ M)).card
      = (((Finset.range Q).filter (fun k => (r * k) % Q ≤ M)).image
          (fun k => (r * k) % Q)).card := by
    rw [Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  rw [hcard1, himg2]
  have hfin : (Finset.range Q).filter (fun m => m ≤ M) = Finset.range (M + 1) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  rw [hfin, Finset.card_range]

/-- **周期块分解**：`#{k < n·m | P (k mod n)} = m · #{b < n | P b}`。 -/
theorem card_filter_mod_period (n m : ℕ) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (n * m)).filter (fun k => P (k % n))).card
      = m * ((Finset.range n).filter P).card := by
  classical
  have hbij : (((Finset.range n).filter P) ×ˢ (Finset.range m)).card
      = ((Finset.range (n * m)).filter (fun k => P (k % n))).card := by
    refine Finset.card_bij (fun p _ => p.2 * n + p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
      obtain ⟨⟨hb1, hPb⟩, ht⟩ := hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · calc p.2 * n + p.1 < p.2 * n + n := Nat.add_lt_add_left hb1 (p.2 * n)
          _ = (p.2 + 1) * n := by ring
          _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt (Finset.mem_range.mp ht))
          _ = n * m := Nat.mul_comm m n
      · rw [add_mul_mod_self n p.2 p.1 hb1]
        exact hPb
    · intro p hp q hq hpq
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp hq
      obtain ⟨⟨hpb, _⟩, _⟩ := hp
      obtain ⟨⟨hqb, _⟩, _⟩ := hq
      have hmod1 : (p.2 * n + p.1) % n = p.1 := add_mul_mod_self n p.2 p.1 hpb
      have hmod2 : (q.2 * n + q.1) % n = q.1 := add_mul_mod_self n q.2 q.1 hqb
      have h1 : p.1 = q.1 := by rw [← hmod1, ← hmod2, hpq]
      have h2 : p.2 = q.2 := by
        have hsum : p.2 * n = q.2 * n := by
          rw [h1] at hpq
          exact Nat.add_right_cancel hpq
        exact Nat.mul_right_cancel hn hsum
      exact Prod.ext h1 h2
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hklt, hPk⟩ := hk
      refine ⟨(k % n, k / n), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨Nat.mod_lt k hn, hPk⟩, ?_⟩
        rw [Nat.div_lt_iff_lt_mul hn, Nat.mul_comm m n]
        exact hklt
      · show (k / n) * n + k % n = k
        rw [Nat.mul_comm (k / n) n, Nat.div_add_mod k n]
  rw [← hbij, Finset.card_product, Finset.card_range]
  exact Nat.mul_comm _ _

/-- **模 `Q` 的剩余类按 `gcd` 分解**：
`(r·k) mod Q = d·(((r/d)·(k mod Q/d)) mod Q/d)`，`d = gcd r Q`。 -/
theorem mul_mod_gcd_decomp (Q r k : ℕ) (hQ : 0 < Q) :
    (r * k) % Q
      = r.gcd Q * (((r / r.gcd Q) * (k % (Q / r.gcd Q))) % (Q / r.gcd Q)) := by
  set d := r.gcd Q with hd
  set Q' := Q / d with hQ'
  set r' := r / d with hr'
  have hQeq : Q = Q' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right r Q)).symm
  have hreq : r = r' * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left r Q)).symm
  rw [hreq]
  conv_lhs => rw [hQeq]
  rw [show r' * d * k = d * (r' * k) by ring, show Q' * d = d * Q' by ring,
    Nat.mul_mod_mul_left]
  congr 1
  exact (Nat.ModEq.mul_left r' (Nat.mod_modEq k Q')).symm

/-- **一般情形计数下界**：`M < Q` 时 `#{k < Q | (r·k) mod Q ≤ M} ≥ M + 1`。
（`gcd` 分解成 `d` 层周期块 + 互素情形的精确计数。） -/
theorem card_filter_mul_mod_ge {Q r M : ℕ} (hQ : 0 < Q) (hM : M < Q) :
    M + 1 ≤ ((Finset.range Q).filter (fun k => (r * k) % Q ≤ M)).card := by
  classical
  have hdpos : 0 < r.gcd Q := Nat.gcd_pos_of_pos_right r hQ
  have hQ'pos : 0 < Q / r.gcd Q :=
    Nat.div_pos (Nat.le_of_dvd hQ (Nat.gcd_dvd_right r Q)) hdpos
  have hcop : Nat.Coprime (r / r.gcd Q) (Q / r.gcd Q) :=
    Nat.coprime_div_gcd_div_gcd hdpos
  have hfilter : (Finset.range Q).filter (fun k => (r * k) % Q ≤ M)
      = (Finset.range (Q / r.gcd Q * r.gcd Q)).filter
          (fun k => r.gcd Q * (((r / r.gcd Q) * (k % (Q / r.gcd Q))) % (Q / r.gcd Q))
            ≤ M) := by
    have hQeq : Q = Q / r.gcd Q * r.gcd Q :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_right r Q)).symm
    conv_lhs => rw [hQeq]
    apply Finset.filter_congr
    intro k _
    rw [show (r * k) % (Q / r.gcd Q * r.gcd Q) = (r * k) % Q from by rw [← hQeq]]
    rw [mul_mod_gcd_decomp Q r k hQ]
  have hcard1 : ((Finset.range (Q / r.gcd Q * r.gcd Q)).filter
        (fun k => r.gcd Q * (((r / r.gcd Q) * (k % (Q / r.gcd Q))) % (Q / r.gcd Q))
          ≤ M)).card
      = r.gcd Q * ((Finset.range (Q / r.gcd Q)).filter
          (fun b => r.gcd Q * (((r / r.gcd Q) * b) % (Q / r.gcd Q)) ≤ M)).card :=
    card_filter_mod_period (Q / r.gcd Q) (r.gcd Q) hQ'pos
      (fun b => r.gcd Q * (((r / r.gcd Q) * b) % (Q / r.gcd Q)) ≤ M)
  have hfil2 : (Finset.range (Q / r.gcd Q)).filter
        (fun b => r.gcd Q * (((r / r.gcd Q) * b) % (Q / r.gcd Q)) ≤ M)
      = (Finset.range (Q / r.gcd Q)).filter
          (fun b => ((r / r.gcd Q) * b) % (Q / r.gcd Q) ≤ M / r.gcd Q) := by
    apply Finset.filter_congr
    intro b _
    rw [Nat.le_div_iff_mul_le hdpos, Nat.mul_comm (r.gcd Q)]
  have hM' : M / r.gcd Q < Q / r.gcd Q := by
    rw [Nat.div_lt_iff_lt_mul hdpos, Nat.div_mul_cancel (Nat.gcd_dvd_right r Q)]
    exact hM
  have hcopcount := card_filter_mul_mod_coprime hQ'pos hcop hM'
  have harith : M + 1 ≤ r.gcd Q * (M / r.gcd Q + 1) := by
    have h1 : r.gcd Q * (M / r.gcd Q) + M % r.gcd Q = M :=
      Nat.div_add_mod M (r.gcd Q)
    have h2 : M % r.gcd Q < r.gcd Q := Nat.mod_lt M hdpos
    have h3 : r.gcd Q * (M / r.gcd Q + 1) = r.gcd Q * (M / r.gcd Q) + r.gcd Q := by
      ring
    rw [h3]
    omega
  calc M + 1 ≤ r.gcd Q * (M / r.gcd Q + 1) := harith
    _ = r.gcd Q * ((Finset.range (Q / r.gcd Q)).filter
          (fun b => ((r / r.gcd Q) * b) % (Q / r.gcd Q) ≤ M / r.gcd Q)).card := by
        rw [hcopcount]
    _ = r.gcd Q * ((Finset.range (Q / r.gcd Q)).filter
          (fun b => r.gcd Q * (((r / r.gcd Q) * b) % (Q / r.gcd Q)) ≤ M)).card := by
        rw [hfil2]
    _ = ((Finset.range (Q / r.gcd Q * r.gcd Q)).filter
          (fun k => r.gcd Q * (((r / r.gcd Q) * (k % (Q / r.gcd Q))) % (Q / r.gcd Q))
            ≤ M)).card := hcard1.symm
    _ = ((Finset.range Q).filter (fun k => (r * k) % Q ≤ M)).card := by rw [hfilter]

/-! ### 2.2 真实标度：`|W| ≥ Q/(2πA)`，窗口质量 `≥ 1/(8π)` -/

/-- **窗口基数下界（真实标度）**：`|peakWindow A Q r| ≥ Q/(2πA)`。
注意：任务书中的 `Q/(2r)` 一般为假（见文件头说明）。 -/
theorem peakWindow_card_ge {A Q r : ℕ} (hA : 0 < A) (hQ : 0 < Q) :
    (Q : ℝ) / (2 * Real.pi * (A : ℝ)) ≤ ((peakWindow A Q r).card : ℝ) := by
  set X : ℝ := (Q : ℝ) / (2 * Real.pi * (A : ℝ)) with hX
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have h2A : (0 : ℝ) < 2 * Real.pi * (A : ℝ) := by positivity
  have h2πA : 2 < 2 * Real.pi * (A : ℝ) := by nlinarith [Real.pi_gt_three]
  have hX0 : 0 ≤ X := by positivity
  have hXQ : X < (Q : ℝ) := by
    rw [hX, div_lt_iff₀ h2A]
    nlinarith
  -- 计数集的包含关系：`m ≤ X` 蕴含 `δ·A ≤ 1`
  have hsub : (Finset.range Q).filter (fun k => (r * k) % Q ≤ ⌊X⌋₊) ⊆ peakWindow A Q r := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkQ, hkm⟩ := hk
    rw [mem_peakWindow]
    refine ⟨hkQ, ?_⟩
    have hmX : (((r * k) % Q : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast hkm) (Nat.floor_le hX0)
    have hδ : ‖1 - omegaQ Q ^ (r * k)‖
        ≤ 2 * Real.pi * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ) := by
      have h := peakOffset_le_angle hQ r k
      rw [abs_angle hQ] at h
      exact h
    calc ‖1 - omegaQ Q ^ (r * k)‖ * (A : ℝ)
        ≤ (2 * Real.pi * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ)) * (A : ℝ) :=
          mul_le_mul_of_nonneg_right hδ hApos.le
      _ = 2 * Real.pi * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ) := by ring
      _ ≤ 2 * Real.pi * (A : ℝ) * X / (Q : ℝ) := by
          apply div_le_div_of_nonneg_right _ hQ0.le
          exact mul_le_mul_of_nonneg_left hmX (by positivity)
      _ = 1 := by
          rw [hX]
          have hA0 : (A : ℝ) ≠ 0 := hApos.ne'
          have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
  have hM : ⌊X⌋₊ < Q := by
    have h1 : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le (a := X) hX0
    exact_mod_cast lt_of_le_of_lt h1 hXQ
  have hcard : ⌊X⌋₊ + 1 ≤ (peakWindow A Q r).card :=
    le_trans (card_filter_mul_mod_ge hQ hM) (Finset.card_le_card hsub)
  have hlt : X < ((⌊X⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one X
  calc X ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    _ ≤ ((peakWindow A Q r).card : ℝ) := by exact_mod_cast hcard

/-- **第 2 级主定理（真实标度）**：峰值窗口上的总质量 `≥ 1/(8π)`
（常数，与 `A`、`Q`、`r` 无关；不是任务书中的 `A/(8r)` 型标度）。 -/
theorem peakWindow_mass_ge {A Q r : ℕ} (hA : 0 < A) (hQ : 0 < Q) :
    1 / (8 * Real.pi) ≤ ∑ k ∈ peakWindow A Q r, ‖qftAmpR A r Q k‖ ^ 2 := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hcard := peakWindow_card_ge (A := A) (Q := Q) (r := r) hA hQ
  have hmass := peakWindow_mass_ge_card (A := A) (Q := Q) (r := r) hA hQ
  have hX : (Q : ℝ) / (2 * Real.pi * (A : ℝ)) * ((A : ℝ) / (4 * (Q : ℝ)))
      = 1 / (8 * Real.pi) := by
    have hA0 : (A : ℝ) ≠ 0 := hApos.ne'
    have hQ0 : (Q : ℝ) ≠ 0 := hQpos.ne'
    have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  calc 1 / (8 * Real.pi)
      = (Q : ℝ) / (2 * Real.pi * (A : ℝ)) * ((A : ℝ) / (4 * (Q : ℝ))) := hX.symm
    _ ≤ ((peakWindow A Q r).card : ℝ) * ((A : ℝ) / (4 * (Q : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ∑ k ∈ peakWindow A Q r, ‖qftAmpR A r Q k‖ ^ 2 := hmass

/-! ### 2.3 角度窗口 `{k < Q | A·|angle| ≤ π}`：质量 `≥ 2/π²` -/

/-- 角度窗口：`A·|angle Q r k| ≤ π` 的 `k < Q`。 -/
def angleWindow (A Q r : ℕ) : Finset ℕ :=
  (Finset.range Q).filter (fun k => (A : ℝ) * |angle Q r k| ≤ Real.pi)

/-- 角度窗口的成员刻画。 -/
theorem mem_angleWindow {A Q r k : ℕ} :
    k ∈ angleWindow A Q r ↔ k < Q ∧ (A : ℝ) * |angle Q r k| ≤ Real.pi := by
  unfold angleWindow
  rw [Finset.mem_filter, Finset.mem_range]

/-- **角度窗口内的逐点质量下界**：`‖c k‖² ≥ 4A/(π²Q)`。 -/
theorem angleWindow_prob_ge {A Q r k : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (hk : k ∈ angleWindow A Q r) :
    4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)) ≤ ‖qftAmpR A r Q k‖ ^ 2 :=
  qftAmpR_prob_ge_of_angle hA hQ (mem_angleWindow.mp hk).2

/-- **角度窗口基数下界**：`|angleWindow A Q r| ≥ Q/(2A)`。 -/
theorem angleWindow_card_ge {A Q r : ℕ} (hA : 0 < A) (hQ : 0 < Q) :
    (Q : ℝ) / (2 * (A : ℝ)) ≤ ((angleWindow A Q r).card : ℝ) := by
  set X : ℝ := (Q : ℝ) / (2 * (A : ℝ)) with hX
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hX0 : 0 ≤ X := by positivity
  have hXQ : X < (Q : ℝ) := by
    rw [hX, div_lt_iff₀ (by positivity)]
    nlinarith
  have hsub : (Finset.range Q).filter (fun k => (r * k) % Q ≤ ⌊X⌋₊) ⊆ angleWindow A Q r := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkQ, hkm⟩ := hk
    rw [mem_angleWindow]
    refine ⟨hkQ, mul_abs_angle_le_pi_of_two_mul hQ ?_⟩
    have hmX : (((r * k) % Q : ℕ) : ℝ) ≤ X :=
      le_trans (by exact_mod_cast hkm) (Nat.floor_le hX0)
    have h2A : (0 : ℝ) < 2 * (A : ℝ) := by positivity
    have hmul : (((r * k) % Q : ℕ) : ℝ) * (2 * (A : ℝ)) ≤ (Q : ℝ) := by
      rw [hX, le_div_iff₀ h2A] at hmX
      exact hmX
    have hreal : ((2 * A * ((r * k) % Q) : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast
      linarith [hmul]
    exact_mod_cast hreal
  have hM : ⌊X⌋₊ < Q := by
    have h1 : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le (a := X) hX0
    exact_mod_cast lt_of_le_of_lt h1 hXQ
  have hcard : ⌊X⌋₊ + 1 ≤ (angleWindow A Q r).card :=
    le_trans (card_filter_mul_mod_ge hQ hM) (Finset.card_le_card hsub)
  have hlt : X < ((⌊X⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one X
  calc X ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    _ ≤ ((angleWindow A Q r).card : ℝ) := by exact_mod_cast hcard

/-- **第 2 级补充定理（更好的常数）**：角度窗口 `{A·|angle| ≤ π}` 上的总质量 `≥ 2/π²`。 -/
theorem angleWindow_mass_ge {A Q r : ℕ} (hA : 0 < A) (hQ : 0 < Q) :
    2 / Real.pi ^ 2 ≤ ∑ k ∈ angleWindow A Q r, ‖qftAmpR A r Q k‖ ^ 2 := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hcard := angleWindow_card_ge (A := A) (Q := Q) (r := r) hA hQ
  have hpoint : ∀ k ∈ angleWindow A Q r,
      4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)) ≤ ‖qftAmpR A r Q k‖ ^ 2 :=
    fun k hk => angleWindow_prob_ge hA hQ hk
  have hmass : ((angleWindow A Q r).card : ℝ) * (4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)))
      ≤ ∑ k ∈ angleWindow A Q r, ‖qftAmpR A r Q k‖ ^ 2 :=
    prob_sum_ge_of_pointwise (S := angleWindow A Q r)
      (c := 4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ))) hpoint
  have heq : (Q : ℝ) / (2 * (A : ℝ)) * (4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)))
      = 2 / Real.pi ^ 2 := by
    have hA0 : (A : ℝ) ≠ 0 := hApos.ne'
    have hQ0 : (Q : ℝ) ≠ 0 := hQpos.ne'
    have hπ0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  calc 2 / Real.pi ^ 2
      = (Q : ℝ) / (2 * (A : ℝ)) * (4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ))) := heq.symm
    _ ≤ ((angleWindow A Q r).card : ℝ) * (4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ∑ k ∈ angleWindow A Q r, ‖qftAmpR A r Q k‖ ^ 2 := hmass

/-! ## 3. 第 3 级：与 `φ(r)` 计数的组合 -/

/-- 理想情形 `A·r = Q` 下，**互素分子**的峰值集合 `{m·A | m < r, (m,r)=1}`。 -/
def goodPeakSet (A r Q : ℕ) : Finset ℕ :=
  ((Finset.range r).filter (fun m => Nat.Coprime m r)).image (fun m => m * A)

/-- 互素峰值集合的基数：恰为 `φ(r)`（`Count.card_coprime_eq_totient`）。 -/
theorem card_goodPeakSet {A r Q : ℕ} (hA : 0 < A) :
    (goodPeakSet A r Q).card = r.totient := by
  have hinj : Set.InjOn (fun m : ℕ => m * A)
      (↑((Finset.range r).filter (fun m => Nat.Coprime m r)) : Set ℕ) := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_right hA hxy
  unfold goodPeakSet
  rw [Finset.card_image_of_injOn hinj]
  exact Count.card_coprime_eq_totient r

/-- 互素峰值都是真的峰值（`Q ∣ r·k`）。 -/
theorem goodPeakSet_subset_peakSet {A r Q : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (hAr : A * r = Q) :
    goodPeakSet A r Q ⊆ peakSet r Q := by
  intro k hk
  rw [goodPeakSet, Finset.mem_image] at hk
  obtain ⟨m, hm, rfl⟩ := hk
  rw [Finset.mem_filter, Finset.mem_range] at hm
  rw [mem_peakSet]
  refine ⟨?_, ?_⟩
  · calc m * A < r * A := Nat.mul_lt_mul_of_pos_right hm.1 hA
      _ = Q := by rw [mul_comm, hAr]
  · refine ⟨m, ?_⟩
    rw [← hAr]
    ring

/-- **理想情形的 `φ(r)` 精确质量**：互素峰值上的概率质量恰为 `φ(r)·A/Q`。 -/
theorem goodPeakSet_mass_eq {A r Q : ℕ} (hA : 0 < A) (hQ : 0 < Q) (hAr : A * r = Q) :
    ∑ k ∈ goodPeakSet A r Q, ‖qftAmpR A r Q k‖ ^ 2
      = (r.totient : ℝ) * ((A : ℝ) / (Q : ℝ)) := by
  have hterm : ∀ k ∈ goodPeakSet A r Q, ‖qftAmpR A r Q k‖ ^ 2 = (A : ℝ) / (Q : ℝ) := by
    intro k hk
    exact qftAmpR_prob_exact A r Q k hA hQ
      (mem_peakSet.mp (goodPeakSet_subset_peakSet hA hQ hAr hk)).2
  calc ∑ k ∈ goodPeakSet A r Q, ‖qftAmpR A r Q k‖ ^ 2
      = ∑ _k ∈ goodPeakSet A r Q, ((A : ℝ) / (Q : ℝ)) := Finset.sum_congr rfl hterm
    _ = ((goodPeakSet A r Q).card : ℝ) * ((A : ℝ) / (Q : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (r.totient : ℝ) * ((A : ℝ) / (Q : ℝ)) := by
        rw [card_goodPeakSet hA]

/-- **理想情形的 `φ(r)/r` 标度**：`A·r = Q` 时互素峰值的总质量为 `φ(r)/r`。 -/
theorem goodPeakSet_mass_eq_phi_div {A r Q : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (hAr : A * r = Q) :
    ∑ k ∈ goodPeakSet A r Q, ‖qftAmpR A r Q k‖ ^ 2 = (r.totient : ℝ) / (r : ℝ) := by
  rw [goodPeakSet_mass_eq hA hQ hAr]
  have hr : 0 < r := pos_of_mul_eq hA hQ hAr
  have hA0 : (A : ℝ) ≠ 0 := by positivity
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hQr : (Q : ℝ) = (A : ℝ) * (r : ℝ) := by
    rw [← hAr]
    push_cast
    ring
  rw [hQr]
  field_simp

/-- **第 3 级（条件形式）**：把 `φ(r)` 计数（`Count.card_goodSet_ge`）与窗口内的逐点
下界组装起来。显式假设 `hpeak` 要求 `good` 集每个元素都落在峰值窗口内；这一步
一般**不成立**（`good` 集是模 `r` 的互素类，峰值窗口是小角度区间），
故这里只机检条件命题。 -/
theorem goodSet_mass_ge_of_peak {n r A : ℕ} (hr : 0 < r) (hA : 0 < A)
    (hpeak : ∀ k ∈ Count.goodSet n r,
      ‖1 - omegaQ (2 ^ n) ^ (r * k.val)‖ * (A : ℝ) ≤ 1) :
    (r.totient : ℝ) * (((2 ^ n / r : ℕ)) : ℝ) * ((A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ)))
      ≤ ∑ k ∈ Count.goodSet n r, ‖qftAmpR A r (2 ^ n) k.val‖ ^ 2 := by
  classical
  have hQ : 0 < 2 ^ n := by positivity
  have hc : 0 ≤ (A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ)) := by positivity
  have hcard : (r.totient : ℝ) * (((2 ^ n / r : ℕ)) : ℝ)
      ≤ ((Count.goodSet n r).card : ℝ) := by
    exact_mod_cast Count.card_goodSet_ge (n := n) (r := r) hr
  have hpoint : ∀ k ∈ Count.goodSet n r,
      (A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ)) ≤ ‖qftAmpR A r (2 ^ n) k.val‖ ^ 2 := by
    intro k hk
    refine qftAmpR_prob_ge A r (2 ^ n) k.val hA hQ ?_
    rw [norm_sub_rev]
    exact hpeak k hk
  have hmass : ((Count.goodSet n r).card : ℝ) * ((A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ)))
      ≤ ∑ k ∈ Count.goodSet n r, ‖qftAmpR A r (2 ^ n) k.val‖ ^ 2 := by
    calc ((Count.goodSet n r).card : ℝ) * ((A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ)))
        = ∑ _k ∈ Count.goodSet n r, ((A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Count.goodSet n r, ‖qftAmpR A r (2 ^ n) k.val‖ ^ 2 :=
          Finset.sum_le_sum hpoint
  calc (r.totient : ℝ) * (((2 ^ n / r : ℕ)) : ℝ) * ((A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ)))
      ≤ ((Count.goodSet n r).card : ℝ) * ((A : ℝ) / (4 * ((2 ^ n : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard hc
    _ ≤ ∑ k ∈ Count.goodSet n r, ‖qftAmpR A r (2 ^ n) k.val‖ ^ 2 := hmass

end

end QFTPeak
end QC
