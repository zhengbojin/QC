/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorCombine
import QC.Count2

/-!
# QC.ShorWindowGeneral：把 `ShorWindow` 的标度条件去掉到最小，并给出一般标度定理

本文件在 `QC.ShorWindow`（`mass_cfWindow_ge_phi_div_of_scale`：在
`0 < A, 0 < Q, 0 < r, 2r² ≤ Q, 2A(r-1) ≤ Q, Q ≤ 2Ar` 下
`(2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`）的基础上做三件事：
把能去掉的假设去掉、机检保留下来的假设哪些是本质的、并把结论接到 Shor 单次成功概率。

## 记号

`MassBound A Q r` 表示目标不等式
`(2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`。

## 第 1 级：最小假设的正面定理（如实报告）

**判断（机检反例）**：在仅假设 `0 < r`、`2r² ≤ Q`、`A` 任意正整数时，目标不等式
**不成立**。反例：`A = Q = 32`、`r = 3`（`2·3² = 18 ≤ 32`，`Q ≤ 2Ar = 192`）：
`A = Q` 时所有非精确峰值处振幅恰为 `0`（Dirichlet 核的零点：`Q ∣ A` 且 `Q ∤ r·k`
则 `∑_{a<A} ω_Q^{a·r·k} = 0`，见 `qftAmpR_eq_zero_of_dvd_of_not_dvd`），
而 `gcd(3,32) = 1` 使唯一的精确峰值是 `k = 0`，它不在 `cfWindow 32 3` 中
（`zero_not_mem_cfWindow`；配合 `not_thirty_two_dvd_three_mul`），故 `MassBound 32 32 3` 的右侧为 `0`
而左侧为 `4/(3π²) > 0`（`counterexample_A_eq_Q`）。

**最小充分条件（本文件机检的版本）**：

* `mass_cfWindow_ge_phi_div_of_pointwise_scale`：在
  `0 < A`、`0 < r`、`2r² ≤ Q`、**逐点条件**
  `∀ j < r, 2·A·(r-1 - (j·Q + r-1) % r) ≤ Q`、`Q ≤ 2Ar`
  下成立。这是 `ceilFrac` 构造（`φ(r)` 个右侧最近整数）**逐点**落在角度窗口
  `angleWindow` 中所需的最弱条件（余数 `r-1 - (jQ+r-1)%r` 恰是
  `r·⌈jQ/r⌉ mod Q`）。
* `mass_cfWindow_ge_phi_div_general`（任务书要求的定名版本）：把上面的逐点条件
  加强为干净的标度条件 `2A(r-1) ≤ Q`（因为逐点余数 `≤ r-1`），并**去掉了**原定理中
  显式假设 `0 < Q`——它由 `2r² ≤ Q`、`0 < r` 自动推出（`Q_pos_of_two_mul_sq_le`）。
  这组假设 `{0 < A, 0 < r, 2r² ≤ Q, 2A(r-1) ≤ Q, Q ≤ 2Ar}` 中：
  - `0 < A` 本质（`A = 0` 时全部振幅为 `0`，`zero_A_counterexample`）；
  - `0 < r` 对结论而言其实**不必要**（`r = 0` 时 `φ(0)/0 = 0`、`cfWindow Q 0 = ∅`，
    结论平凡成立，`r_zero_trivial`）；但其用于 `φ(r)/r` 的语义及 `2r² ≤ Q` 的推导；
  - `2r² ≤ Q` 本质（反例 `A = 1, Q = 4, r = 3`：`cfWindow 4 3 = ∅`，
    `small_Q_counterexample`）；
  - `Q ≤ 2Ar` 本质（反例 `A = 1, Q = 2·5² = 50, r = 5`：由
    `mass_cfWindow_two_mul_sq` 得右侧 `= 4/50 = 2/25 < 8/(5π²) = 左侧`，
    `small_A_counterexample`）；
  - `2A(r-1) ≤ Q` 是**充分但不必要**的干净条件：去掉它（只留 `2r² ≤ Q`、`Q ≤ 2Ar`）
    反例即第 1 级的 `A = Q = 32`；但它本身不是结论的必要条件——`A = 7, Q = 50, r = 5`
    违反它（`2·7·4 = 56 > 50`）而结论成立（`mass_cfWindow_ge_phi_div_two_mul_sq`：
    `Q = 2r²` 时 `cfWindow` 恰为 `φ(r)` 个精确峰值，质量 `= φ(r)·A/Q`，
    故只需 `A·π² ≥ 4r`），见 `upper_scale_not_necessary`。

因此**真实标度**是：该不等式需要一个关于 `A` 的**上界**（`A` 不能太大，`A = Q` 即失败），
本文件给出的干净上界是 `2A(r-1) ≤ Q`；它不是最优上界，但它是逐点构造能给出的最弱
干净形式，且"逐点条件"版本严格弱于它。**特别地，任务书猜测的"只需要 `Q ≤ 2Ar`、
`2A(r-1) ≤ Q` 不必要"不能简单成立**：`Q ≤ 2Ar` 单独不够（`A = Q` 反例），
但 `2A(r-1) ≤ Q` 本身也并非结论的必要条件（`A = 7, Q = 50, r = 5` 机检，
逐点条件版本直接适用：见 `upper_scale_not_necessary` 之后的 `example`）。

## 第 2 级：必要性/反例（全部机检）

见上文列出的五个反例定理；另外 `two_pow_self_scale_false` 机检了任务书中
"`Q = 2^n, A = 2^n = Q`（Shor 的实际标度）时无需额外标度条件"的断言**为假**：
`n = 5, r = 3` 即第 1 级的反例。

**"Shor 实际标度（`A = Q = 2^n`、`r² ≤ Q`）下，除 `r² ≤ Q` 外无额外条件"这句话为假**
（`two_pow_self_scale_false`：`n = 5, r = 3` 即 `A = Q = 32`，`r² = 9 ≤ 32`，
但结论不成立）。**正确的"实际标度"**是 `A·r = Q`（梳状态项数 `A = Q/r`，不是 `A = Q`）：
Shor 算法中第二个寄存器测量后，第一个寄存器塌缩为项数 `A = Q/r` 的梳状态。
在 `A·r = Q` 下，`cfWindow` 包含全部 `φ(r)` 个互素精确峰值
（`QFTPeak.goodPeakSet`），质量恰为 `φ(r)/r`，因此**除 `0 < A, 0 < r` 外没有任何额外标度条件**
（`actual_scale_no_extra_condition`，引用 `ShorWindow.mass_cfWindow_ge_phi_div_scaled`；
以及 Shor 成功概率版本 `actual_scale_shor`，引用
`ShorCombine.goodProb_mul_winMass_ge_phi_div_ideal`）。

## 第 3 级：一般标度与 Shor 单次成功概率

* `general_scale`：把第 1 级的一般标度定理接到
  `ShorCombine.goodProb_mul_winMass_ge_phi_div`，得到
  `φ(r)/(π²·r) ≤ goodProb N · winMass A r Q`（`N = p·q`，`p, q` 为互不相同奇素数）；
* `general_scale_successMassProb`：同一结论对端到端成功质量 `successMassProb` 的形式；
* `general_scale_two_pow`：`Q = 2^n` 的特化；
* `actual_scale_two_pow`：`A·r = 2^n` 的实际标度特化（无条件）。

## 公理依赖

文件末 `#print axioms` 机检顶层定理只依赖 `propext`、`Classical.choice`、`Quot.sound`；
未使用 `sorry`/`admit`/自造公理/`native_decide`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace QC
namespace ShorWindowGeneral

open scoped BigOperators
open Finset

noncomputable section

/-! ## 第 0 级：基本引理 -/

/-- **目标不等式**（`MassBound A Q r`）：`(2/π²)·(φ(r)/r)` 不超过可恢复窗口
`cfWindow Q r` 上的 QFT 振幅质量。 -/
def MassBound (A Q r : ℕ) : Prop :=
  2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
    ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k)

/-- `0 < r` 与 `2r² ≤ Q` 蕴含 `0 < Q`（原定理显式假设 `0 < Q` 因而是多余的）。 -/
theorem Q_pos_of_two_mul_sq_le {Q r : ℕ} (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) : 0 < Q := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
  have hQ : (2 : ℝ) ≤ (Q : ℝ) := by nlinarith
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by linarith
  exact_mod_cast hQ0

/-- `9 < π²` 的数值下界（由 `π > 3`）。 -/
theorem nine_lt_pi_sq : (9 : ℝ) < Real.pi ^ 2 := by
  nlinarith [Real.pi_gt_three]

/-- `π² < 16` 的数值上界（由 `π < 4`）。 -/
theorem pi_sq_lt_sixteen : Real.pi ^ 2 < 16 := by
  nlinarith [Real.pi_lt_four, Real.pi_pos]

/-- **`Q ∣ A` 且 `Q ∤ r·k` 时振幅为零**：几何和中 `x = ω_Q^{r·k} ≠ 1` 而 `x^A = 1`
（因为 `Q ∣ A`），故 `∑_{a<A} x^a = 0`。

这是"`A = Q`（或 `A` 是 `Q` 的倍数）时质量只落在精确峰值上"的核心引理，
也是第 1 级反例 `A = Q = 32` 的依据。 -/
theorem qftAmpR_eq_zero_of_dvd_of_not_dvd {A r Q k : ℕ} (hQ : 0 < Q)
    (hAdvd : Q ∣ A) (hk : ¬ Q ∣ r * k) : QFTPeak.qftAmpR A r Q k = 0 := by
  unfold QFTPeak.qftAmpR QFTPeak.qftAmp
  have hx1 : QFTPeak.omegaQ Q ^ (r * k) ≠ 1 := by
    intro h1
    exact hk ((QFTPeak.omegaQ_isPrimitiveRoot Q hQ.ne').dvd_of_pow_eq_one (r * k) h1)
  obtain ⟨c, rfl⟩ := hAdvd
  have hQpow : (QFTPeak.omegaQ Q ^ (r * k)) ^ Q = 1 := by
    rw [← pow_mul, Nat.mul_comm (r * k) Q, pow_mul, QFTPeak.omegaQ_pow_card Q hQ.ne',
      one_pow]
  have hxA : (QFTPeak.omegaQ Q ^ (r * k)) ^ (Q * c) = 1 := by
    rw [pow_mul, hQpow, one_pow]
  have hsum : ∑ a ∈ Finset.range (Q * c), (QFTPeak.omegaQ Q ^ (r * k)) ^ a = 0 := by
    rw [geom_sum_eq hx1, hxA, sub_self, zero_div]
  have hmain : ∑ a ∈ Finset.range (Q * c), QFTPeak.omegaQ Q ^ (a * (r * k)) = 0 := by
    rw [← hsum]
    exact Finset.sum_congr rfl fun a _ => by rw [mul_comm a (r * k), pow_mul]
  rw [hmain, mul_zero]

/-- **`r = 0` 时结论平凡成立**（`φ(0)/0 = 0`、`cfWindow Q 0 = ∅`）：
故 `0 < r` 不是结论本身所必需的假设，只用于 `φ(r)/r` 的语义与 `Q > 0` 的推导。 -/
theorem r_zero_trivial (A Q : ℕ) : MassBound A Q 0 := by
  unfold MassBound
  simp [ShorBridge.cfWindow]

/-! ## 第 1 级 (a)：`Q = 2r²` 时 `cfWindow` 的精确结构

当 `Q = 2r²` 时误差窗口宽度正好是 `1`，于是 `cfWindow (2r²) r` 恰为
`{2·r·s | s < r, (s,r) = 1}`：`φ(r)` 个**精确峰值**。这条结构引理给出
* `mass_cfWindow_two_mul_sq`：窗口质量恰为 `φ(r)·A/Q`（对任意 `A`）；
* `mass_cfWindow_ge_phi_div_two_mul_sq`：当 `A·π² ≥ 4r` 时结论成立；
* 两个第 2 级反例（`A` 太小 / 上界条件不必要）。 -/

/-- **`cfWindow (2r²) r` 的成员刻画**：`k` 在窗口中当且仅当
`k = 2·r·s`（`s < r`、`(s,r) = 1`）。 -/
theorem mem_cfWindow_two_mul_sq {r k : ℕ} (hr : 0 < r) :
    k ∈ ShorBridge.cfWindow (2 * r ^ 2) r ↔
      ∃ s, s < r ∧ Nat.Coprime s r ∧ k = 2 * r * s := by
  constructor
  · intro hk
    rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkQ, s, hsr, hcop, herr⟩ := hk
    refine ⟨s, hsr, hcop, ?_⟩
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hden : (0 : ℝ) < ((2 * r ^ 2 : ℕ) : ℝ) := by positivity
    have hQcast : (((2 * r ^ 2 : ℕ)) : ℝ) = 2 * (r : ℝ) ^ 2 := by push_cast; ring
    -- 把 `s/r` 写成同分母的 `(2rs)/(2r²)`
    have hsr' : (s : ℝ) / (r : ℝ) = ((2 * r * s : ℕ) : ℝ) / (((2 * r ^ 2 : ℕ)) : ℝ) := by
      rw [hQcast]
      push_cast
      field_simp
    have hid : |(k : ℝ) / (((2 * r ^ 2 : ℕ)) : ℝ) - (s : ℝ) / (r : ℝ)|
        = |(k : ℝ) - ((2 * r * s : ℕ) : ℝ)| / (((2 * r ^ 2 : ℕ)) : ℝ) := by
      rw [hsr', ← sub_div, abs_div, abs_of_pos hden]
    have hlt : |(k : ℝ) - ((2 * r * s : ℕ) : ℝ)| < 1 := by
      have h := herr
      rw [hid] at h
      have h' : |(k : ℝ) - ((2 * r * s : ℕ) : ℝ)|
          < (((2 * r ^ 2 : ℕ)) : ℝ) * (1 / (2 * (r : ℝ) ^ 2)) := by
        have hmul := mul_lt_mul_of_pos_left h hden
        rwa [mul_div_cancel₀ _ (ne_of_gt hden)] at hmul
      have heq : (((2 * r ^ 2 : ℕ)) : ℝ) * (1 / (2 * (r : ℝ) ^ 2)) = 1 := by
        rw [hQcast]
        field_simp
      rwa [heq] at h'
    by_contra hne
    have hle : (1 : ℝ) ≤ |(k : ℝ) - ((2 * r * s : ℕ) : ℝ)| :=
      ShorBridge.one_le_abs_nat_sub hne
    linarith
  · rintro ⟨s, hsr, hcop, rfl⟩
    rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hden : (0 : ℝ) < ((2 * r ^ 2 : ℕ) : ℝ) := by positivity
    have hQcast : (((2 * r ^ 2 : ℕ)) : ℝ) = 2 * (r : ℝ) ^ 2 := by push_cast; ring
    have hlt : 2 * r * s < 2 * r ^ 2 := by
      rw [pow_two]
      have h := Nat.mul_lt_mul_of_pos_left hsr (by positivity : 0 < 2 * r)
      simpa only [Nat.mul_assoc] using h
    refine ⟨hlt, s, hsr, hcop, ?_⟩
    have hsr' : (s : ℝ) / (r : ℝ) = ((2 * r * s : ℕ) : ℝ) / (((2 * r ^ 2 : ℕ)) : ℝ) := by
      rw [hQcast]
      push_cast
      field_simp
    rw [hsr', sub_self, abs_zero]
    positivity

/-- **`Q = 2r²` 时 `cfWindow` 的精确集合**：`cfWindow (2r²) r` 恰是互素剩余类
`coprimeResidues r` 在 `s ↦ 2·r·s` 下的像。 -/
theorem cfWindow_two_mul_sq_eq (r : ℕ) (hr : 0 < r) :
    ShorBridge.cfWindow (2 * r ^ 2) r =
      (ShorBridge.coprimeResidues r).image (fun s => 2 * r * s) := by
  ext k
  rw [mem_cfWindow_two_mul_sq hr, Finset.mem_image]
  constructor
  · rintro ⟨s, hsr, hcop, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rw [ShorBridge.coprimeResidues, Finset.mem_filter, Finset.mem_range]
    exact ⟨hsr, hcop⟩
  · rintro ⟨s, hs, hk⟩
    rw [ShorBridge.coprimeResidues, Finset.mem_filter, Finset.mem_range] at hs
    exact ⟨s, hs.1, hs.2, hk.symm⟩

/-- **`Q = 2r²` 时窗口质量恰为 `φ(r)·A/Q`**：窗口的 `φ(r)` 个点全是精确峰值
（`Q ∣ r·(2rs) = 2r²s`），每点质量 `A/Q`（`QFTPeak.qftAmpR_prob_exact`），
再用互素剩余类的计数 `ShorBridge.card_coprimeResidues`。 -/
theorem mass_cfWindow_two_mul_sq {A r : ℕ} (hA : 0 < A) (hr : 0 < r) :
    ∑ k ∈ ShorBridge.cfWindow (2 * r ^ 2) r,
        Complex.normSq (QFTPeak.qftAmpR A r (2 * r ^ 2) k)
      = (r.totient : ℝ) * ((A : ℝ) / (((2 * r ^ 2 : ℕ)) : ℝ)) := by
  classical
  rw [cfWindow_two_mul_sq_eq r hr]
  have hQ : 0 < 2 * r ^ 2 := by positivity
  have hterm : ∀ s ∈ ShorBridge.coprimeResidues r,
      Complex.normSq (QFTPeak.qftAmpR A r (2 * r ^ 2) (2 * r * s))
        = (A : ℝ) / (((2 * r ^ 2 : ℕ)) : ℝ) := by
    intro s _
    rw [Complex.normSq_eq_norm_sq]
    refine QFTPeak.qftAmpR_prob_exact A r (2 * r ^ 2) (2 * r * s) hA hQ ?_
    refine ⟨s, ?_⟩
    ring
  have hinj : ∀ x ∈ ShorBridge.coprimeResidues r, ∀ y ∈ ShorBridge.coprimeResidues r,
      (fun s => 2 * r * s) x = (fun s => 2 * r * s) y → x = y := by
    intro x _ y _ hxy
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * r) hxy
  rw [Finset.sum_image hinj]
  have hstep : ∑ s ∈ ShorBridge.coprimeResidues r,
        Complex.normSq (QFTPeak.qftAmpR A r (2 * r ^ 2) (2 * r * s))
      = ∑ _s ∈ ShorBridge.coprimeResidues r, ((A : ℝ) / (((2 * r ^ 2 : ℕ)) : ℝ)) :=
    Finset.sum_congr rfl hterm
  rw [hstep, Finset.sum_const, nsmul_eq_mul, ShorBridge.card_coprimeResidues]

/-- **`Q = 2r²` 时的正面结论**：若 `A·π² ≥ 4r`，则 `MassBound A (2r²) r`。
由 `mass_cfWindow_two_mul_sq`（质量 `φ(r)·A/(2r²)`）与
`(2/π²)·(φ(r)/r) = φ(r)·2/(π²r)` 比较得到：只需 `2/(π²r) ≤ A/(2r²) ⟺ 4r ≤ Aπ²`。 -/
theorem mass_cfWindow_ge_phi_div_two_mul_sq {A r : ℕ} (hA : 0 < A) (hr : 0 < r)
    (hbig : 4 * (r : ℝ) ≤ (A : ℝ) * Real.pi ^ 2) :
    MassBound A (2 * r ^ 2) r := by
  unfold MassBound
  rw [mass_cfWindow_two_mul_sq hA hr]
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hQcast : (((2 * r ^ 2 : ℕ)) : ℝ) = 2 * (r : ℝ) ^ 2 := by push_cast; ring
  rw [hQcast]
  have hπ2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have hφ : (0 : ℝ) ≤ (r.totient : ℝ) := Nat.cast_nonneg _
  have hkey : 2 / (Real.pi ^ 2 * (r : ℝ)) ≤ (A : ℝ) / (2 * (r : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hbig (le_of_lt hr')
    nlinarith
  have heq : 2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
      = (r.totient : ℝ) * (2 / (Real.pi ^ 2 * (r : ℝ))) := by
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left hkey hφ

/-! ## 第 1 级 (b)：`ceilFrac` 逐点条件与一般标度定理 -/

/-- **逐点版本的 `ceilFrac` 落在角度窗口中**：`r·⌈jQ/r⌉ ≡ m (mod Q)`、`m ≤ r-1`，
故只要 `2A·m ≤ Q`（而不是原定理的 `2A(r-1) ≤ Q`）就有 `⌈jQ/r⌉ ∈ angleWindow`。 -/
theorem ceilFrac_mem_angleWindow_of_le {A Q r j : ℕ} (hQ : 0 < Q) (hr : 0 < r)
    (hj : j < r) (hrQ : r ≤ Q)
    (h : 2 * A * (r - 1 - (j * Q + (r - 1)) % r) ≤ Q) :
    ShorWindow.ceilFrac Q r j ∈ QFTPeak.angleWindow A Q r := by
  have hdecomp := ShorWindow.ceilFrac_decomp (Q := Q) (r := r) (j := j) hr
  have hmlt : r - 1 - (j * Q + (r - 1)) % r < Q := by
    have hle := ShorWindow.ceilFrac_rem_le (Q := Q) (r := r) (j := j) hr
    omega
  rw [ShorWindow.mem_angleWindow_mod hQ]
  refine ⟨ShorWindow.ceilFrac_lt hr hj hrQ, ?_⟩
  have hmod : (r * ShorWindow.ceilFrac Q r j) % Q = r - 1 - (j * Q + (r - 1)) % r := by
    rw [hdecomp, Nat.add_comm (j * Q), Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hmlt
  rw [hmod]
  exact h

/-- **第 1 级（逐点最小标度条件，本文件的最弱形式）**：在
`0 < A`、`0 < r`、`2r² ≤ Q`、逐点标度条件
`∀ j < r, 2A·(r-1 - (jQ+r-1)%r) ≤ Q`、`Q ≤ 2Ar` 下，
`MassBound A Q r` 成立。

构造同 `ShorWindow.mass_cfWindow_ge_phi_div_of_scale`：对每个互素类 `j < r` 取右侧最近整数
`k_j = ⌈jQ/r⌉`，它落在 `cfWindow Q r`（`2r² ≤ Q`）中；逐点条件保证
`k_j ∈ angleWindow`，每点质量 `≥ 4A/(π²Q)`，共 `φ(r)` 点，合计
`≥ (4/π²)(A/Q)·φ(r) ≥ (2/π²)(φ(r)/r)`（最后一步用 `Q ≤ 2Ar`）。
本文件进一步**不假设 `0 < Q`**（由 `2r² ≤ Q`、`0 < r` 推出）。 -/
theorem mass_cfWindow_ge_phi_div_of_pointwise_scale {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ))
    (hpt : ∀ j < r, 2 * A * (r - 1 - (j * Q + (r - 1)) % r) ≤ Q)
    (hlo : Q ≤ 2 * A * r) :
    MassBound A Q r := by
  classical
  unfold MassBound
  have hQ : 0 < Q := Q_pos_of_two_mul_sq_le hr h2r2
  have hrQ : r ≤ Q := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h1 : (r : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
    exact_mod_cast le_trans h1 h2r2
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hjlt : ∀ j ∈ ShorBridge.coprimeResidues r, j < r := by
    intro j hj
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hjc : ∀ j ∈ ShorBridge.coprimeResidues r, Nat.Coprime j r := by
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hinj : Set.InjOn (ShorWindow.ceilFrac Q r) ↑(ShorBridge.coprimeResidues r) := by
    intro j hj j' hj' hjeq
    have hj1 : j ∈ ShorBridge.coprimeResidues r := Finset.mem_coe.mp hj
    have hj2 : j' ∈ ShorBridge.coprimeResidues r := Finset.mem_coe.mp hj'
    have h1 : (r * ShorWindow.ceilFrac Q r j) / Q = j :=
      ShorWindow.ceilFrac_div hr (hjlt j hj1) hrQ
    have h2 : (r * ShorWindow.ceilFrac Q r j') / Q = j' :=
      ShorWindow.ceilFrac_div hr (hjlt j' hj2) hrQ
    rw [← h1, ← h2, hjeq]
  set S : Finset ℕ := (ShorBridge.coprimeResidues r).image (ShorWindow.ceilFrac Q r) with hSdef
  have hScard : S.card = r.totient := by
    rw [hSdef, Finset.card_image_of_injOn hinj]
    exact ShorBridge.card_coprimeResidues r
  have hSsub : S ⊆ ShorBridge.cfWindow Q r := by
    intro k hk
    rw [hSdef, Finset.mem_image] at hk
    obtain ⟨j, hj, hjk⟩ := hk
    rw [← hjk]
    exact ShorWindow.ceilFrac_mem_cfWindow hQ hr (hjlt j hj) (hjc j hj) h2r2
  have hSangle : ∀ k ∈ S, k ∈ QFTPeak.angleWindow A Q r := by
    intro k hk
    rw [hSdef, Finset.mem_image] at hk
    obtain ⟨j, hj, hjk⟩ := hk
    rw [← hjk]
    exact ceilFrac_mem_angleWindow_of_le hQ hr (hjlt j hj) hrQ (hpt j (hjlt j hj))
  have hpoint : ∀ k ∈ S, 4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ))
      ≤ Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
    intro k hk
    rw [Complex.normSq_eq_norm_sq]
    exact QFTPeak.angleWindow_prob_ge hA hQ (hSangle k hk)
  have hsum : (S.card : ℝ) * (4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)))
      ≤ ∑ k ∈ S, Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
    have h := Finset.sum_le_sum (s := S) (fun k hk => hpoint k hk)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hmono : ∑ k ∈ S, Complex.normSq (QFTPeak.qftAmpR A r Q k)
      ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun k _ _ => Complex.normSq_nonneg _)
  have hφ : (0 : ℝ) ≤ (r.totient : ℝ) := Nat.cast_nonneg _
  have hkey : 2 / (Real.pi ^ 2 * (r : ℝ))
      ≤ 4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ)) := by
    have hlo' : (Q : ℝ) ≤ 2 * (A : ℝ) * (r : ℝ) := by exact_mod_cast hlo
    have hstep : 2 * (Q : ℝ) ≤ 4 * (A : ℝ) * (r : ℝ) := by linarith
    have hπ2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have hmul : Real.pi ^ 2 * (2 * (Q : ℝ))
        ≤ Real.pi ^ 2 * (4 * (A : ℝ) * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hstep (le_of_lt hπ2)
    rw [div_le_div_iff₀ (mul_pos hπ2 hr') (mul_pos hπ2 hQ')]
    calc 2 * (Real.pi ^ 2 * (Q : ℝ)) = Real.pi ^ 2 * (2 * (Q : ℝ)) := by ring
      _ ≤ Real.pi ^ 2 * (4 * (A : ℝ) * (r : ℝ)) := hmul
      _ = 4 * (A : ℝ) * (Real.pi ^ 2 * (r : ℝ)) := by ring
  calc 2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
      = (r.totient : ℝ) * (2 / (Real.pi ^ 2 * (r : ℝ))) := by
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr'
        have hπ0 : Real.pi ^ 2 ≠ 0 := by positivity
        field_simp
    _ ≤ (r.totient : ℝ) * (4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ))) :=
        mul_le_mul_of_nonneg_left hkey hφ
    _ = (S.card : ℝ) * (4 * (A : ℝ) / (Real.pi ^ 2 * (Q : ℝ))) := by rw [hScard]
    _ ≤ ∑ k ∈ S, Complex.normSq (QFTPeak.qftAmpR A r Q k) := hsum
    _ ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := hmono

/-- **第 1 级主定理（任务书定名版本）**：在
`0 < A`、`0 < r`、`2r² ≤ Q`、`2A(r-1) ≤ Q`、`Q ≤ 2Ar` 下 `MassBound A Q r`。

与 `ShorWindow.mass_cfWindow_ge_phi_div_of_scale` 相比**去掉了显式假设 `0 < Q`**
（由 `Q_pos_of_two_mul_sq_le` 推出）；标度条件只剩
`2A(r-1) ≤ Q`（关于 `A` 的上界）与 `Q ≤ 2Ar`（关于 `A` 的下界）。逐条说明：

* `0 < A` 本质：`A = 0` 时归一化因子 `√(A·Q) = 0`，全部振幅为 `0`
  （`zero_A_counterexample`）；
* `0 < r` 对结论本身不必要（`r = 0` 时结论平凡成立，`r_zero_trivial`），
  但用于 `φ(r)/r` 的语义和 `0 < Q` 的推出；
* `2r² ≤ Q` 本质（`small_Q_counterexample`：`A = 1, Q = 4, r = 3` 时窗口为空）；
* `Q ≤ 2Ar` 本质（`small_A_counterexample`：`A = 1, Q = 50, r = 5`）；
* `2A(r-1) ≤ Q` 是**充分但不必要**的干净上界：去掉它剩下 `2r² ≤ Q`、`Q ≤ 2Ar`
  时反例为 `A = Q = 32, r = 3`（`arbitrary_A_counterexample`）；但它本身不是结论
  的必要条件（`upper_scale_not_necessary`，以及其后的逐点条件 `example`）。
  更弱的可用条件见 `mass_cfWindow_ge_phi_div_of_pointwise_scale`。 -/
theorem mass_cfWindow_ge_phi_div_general {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ))
    (hhi : 2 * A * (r - 1) ≤ Q) (hlo : Q ≤ 2 * A * r) :
    MassBound A Q r := by
  refine mass_cfWindow_ge_phi_div_of_pointwise_scale hA hr h2r2 (fun j _ => ?_) hlo
  calc 2 * A * (r - 1 - (j * Q + (r - 1)) % r)
      ≤ 2 * A * (r - 1) :=
        Nat.mul_le_mul_left (2 * A)
          (ShorWindow.ceilFrac_rem_le (Q := Q) (r := r) (j := j) hr)
    _ ≤ Q := hhi

/-! ## 第 2 级：反例（必要性分析） -/

/-- **`0 ∉ cfWindow Q r`（`r ≥ 2`）**：`|0/Q - s/r| = s/r`，`s ≥ 1` 时
`s/r ≥ 1/r > 1/(2r²)`；故只能 `s = 0`，而 `(0,r) = 1` 仅当 `r = 1`。 -/
theorem zero_not_mem_cfWindow {Q r : ℕ} (hQ : 0 < Q) (hr : 2 ≤ r) :
    (0 : ℕ) ∉ ShorBridge.cfWindow Q r := by
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
  rintro ⟨-, s, hsr, hcop, herr⟩
  have hr0 : 0 < r := by omega
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hval : |((0 : ℕ) : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)| = (s : ℝ) / (r : ℝ) := by
    rw [Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg s) (le_of_lt hr'))]
  rw [hval] at herr
  have hs0 : s = 0 := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact h
    · exfalso
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
      have h1 : (1 : ℝ) / (r : ℝ) ≤ (s : ℝ) / (r : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hr')
        exact_mod_cast h
      have h2 : (1 : ℝ) / (2 * (r : ℝ) ^ 2) ≤ 1 / (r : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hr']
        nlinarith
      linarith
  subst hs0
  rw [Nat.coprime_zero_left] at hcop
  omega

/-- **`A = Q = 32, r = 3` 时窗口中无精确峰值**：`k ∈ cfWindow 32 3` 蕴含
`32 ∤ 3k`。由 `k < 32`、`gcd(3,32) = 1`：若 `32 ∣ 3k` 则 `32 ∣ k`，故 `k = 0`，
但 `0 ∉ cfWindow`（`zero_not_mem_cfWindow`）。 -/
theorem not_thirty_two_dvd_three_mul {k : ℕ} (hk : k ∈ ShorBridge.cfWindow 32 3) :
    ¬ 32 ∣ 3 * k := by
  intro hdiv
  have hk' := hk
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range] at hk'
  have hklt : k < 32 := hk'.1
  have hk32 : 32 ∣ k := by
    have hc : Nat.Coprime 32 3 := by norm_num
    have hdiv' : 32 ∣ k * 3 := by simpa [Nat.mul_comm] using hdiv
    exact hc.dvd_of_dvd_mul_right hdiv'
  obtain ⟨c, hc⟩ := hk32
  have hk0 : k = 0 := by
    subst hc
    omega
  subst hk0
  exact zero_not_mem_cfWindow (Q := 32) (r := 3) (by norm_num) (by norm_num) hk

/-- **第 2 级反例（`A = Q`，去掉任何上界条件都不行）**：
`A = Q = 32, r = 3` 时 `MassBound 32 32 3` 不成立。
此时 `2·3² = 18 ≤ 32`、`32 ≤ 2·32·3 = 192` 均成立，唯独"`A` 的上界"不成立：
`A = Q` 使所有非精确峰值的振幅为 `0`（`qftAmpR_eq_zero_of_dvd_of_not_dvd`），
而 `cfWindow 32 3` 中无精确峰值（`not_thirty_two_dvd_three_mul`），
故右侧 `= 0`；左侧 `= (2/π²)·(φ(3)/3) = 4/(3π²) > 0`。 -/
theorem counterexample_A_eq_Q : ¬ MassBound 32 32 3 := by
  unfold MassBound
  have hzero : ∑ k ∈ ShorBridge.cfWindow 32 3,
      Complex.normSq (QFTPeak.qftAmpR 32 3 32 k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hz : QFTPeak.qftAmpR 32 3 32 k = 0 :=
      qftAmpR_eq_zero_of_dvd_of_not_dvd (Q := 32) (A := 32) (r := 3) (k := k)
        (by norm_num) (by norm_num) (not_thirty_two_dvd_three_mul hk)
    rw [hz]
    simp
  rw [hzero]
  intro hle
  have hφpos : (0 : ℝ) < ((3 : ℕ).totient : ℝ) := by
    have h := Nat.totient_pos.mpr (by norm_num : 0 < (3 : ℕ))
    exact_mod_cast h
  have hL : (0 : ℝ) < 2 / Real.pi ^ 2 * (((3 : ℕ).totient : ℝ) / 3) := by
    have h1 : (0 : ℝ) < 2 / Real.pi ^ 2 := by positivity
    have h2 : (0 : ℝ) < ((3 : ℕ).totient : ℝ) / 3 := div_pos hφpos (by norm_num)
    exact mul_pos h1 h2
  linarith

/-- **"`A` 任意正整数"的断言反例**：存在 `0 < A`、`0 < r`、`2r² ≤ Q`、`Q ≤ 2Ar`
但 `MassBound A Q r` 不成立（`A = Q = 32, r = 3`）。 -/
theorem arbitrary_A_counterexample :
    ∃ A Q r : ℕ, 0 < A ∧ 0 < r ∧ 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ) ∧ Q ≤ 2 * A * r ∧
      ¬ MassBound A Q r := by
  refine ⟨32, 32, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact counterexample_A_eq_Q

/-- **`cfWindow 4 3 = ∅`**（`Q = 4 < 2·3² = 18`：窗口可以完全空）。 -/
theorem cfWindow_four_three_empty : ShorBridge.cfWindow 4 3 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨hklt, s, hs, hcop, herr⟩ := hk
  interval_cases s
  · rw [Nat.coprime_zero_left] at hcop
    omega
  · interval_cases k <;> norm_num at herr
  · interval_cases k <;> norm_num at herr

/-- **第 2 级反例（`2r² ≤ Q` 不能去掉）**：`A = 1, Q = 4, r = 3` 时
`2A(r-1) = 4 ≤ 4`、`Q = 4 ≤ 6 = 2Ar` 成立，但 `2r² = 18 > 4 = Q`，
且 `cfWindow 4 3 = ∅`，故右侧 `= 0 < 4/(3π²) =` 左侧。 -/
theorem small_Q_counterexample :
    ∃ A Q r : ℕ, 0 < A ∧ 0 < r ∧ 2 * A * (r - 1) ≤ Q ∧ Q ≤ 2 * A * r ∧
      ¬ MassBound A Q r := by
  refine ⟨1, 4, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold MassBound
  rw [cfWindow_four_three_empty]
  simp only [Finset.sum_empty]
  intro hle
  have hφpos : (0 : ℝ) < ((3 : ℕ).totient : ℝ) := by
    have h := Nat.totient_pos.mpr (by norm_num : 0 < (3 : ℕ))
    exact_mod_cast h
  have hL : (0 : ℝ) < 2 / Real.pi ^ 2 * (((3 : ℕ).totient : ℝ) / 3) := by
    have h1 : (0 : ℝ) < 2 / Real.pi ^ 2 := by positivity
    have h2 : (0 : ℝ) < ((3 : ℕ).totient : ℝ) / 3 := div_pos hφpos (by norm_num)
    exact mul_pos h1 h2
  linarith

/-- **第 2 级反例（`Q ≤ 2Ar` 不能去掉，"`A` 太小"）**：`A = 1, Q = 2·5² = 50, r = 5`。
除 `Q ≤ 2Ar` 外全部假设成立（`2r² ≤ Q` 取等、`2A(r-1) = 8 ≤ 50`），
但由 `mass_cfWindow_two_mul_sq`，右侧 `= φ(5)·1/50 = 2/25`，
而左侧 `= (2/π²)(4/5) = 8/(5π²) > 2/25`（用 `π < 4` 得 `π² < 16`）。 -/
theorem small_A_counterexample :
    ∃ A Q r : ℕ, 0 < A ∧ 0 < r ∧ 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ) ∧
      2 * A * (r - 1) ≤ Q ∧ ¬ MassBound A Q r := by
  refine ⟨1, 50, 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold MassBound
  have hφ : ((5 : ℕ).totient : ℝ) = 4 := by
    rw [Nat.totient_prime (by norm_num : Nat.Prime (5 : ℕ))]
    norm_num
  have hsum : ∑ k ∈ ShorBridge.cfWindow 50 5,
      Complex.normSq (QFTPeak.qftAmpR 1 5 50 k) = 2 / 25 := by
    have h := mass_cfWindow_two_mul_sq (A := 1) (r := 5) (by norm_num) (by norm_num)
    rw [hφ] at h
    norm_num at h
    exact h
  rw [hsum]
  intro hle
  have hφ : ((5 : ℕ).totient : ℝ) = 4 := by
    rw [Nat.totient_prime (by norm_num : Nat.Prime (5 : ℕ))]
    norm_num
  have hp : ((5 : ℕ).totient : ℝ) / ((5 : ℕ) : ℝ) = 4 / 5 := by
    rw [hφ]
    norm_num
  rw [hp] at hle
  have hπ2 : Real.pi ^ 2 < 16 := pi_sq_lt_sixteen
  have hgt : (2 : ℝ) / 25 < 2 / Real.pi ^ 2 * (4 / 5) := by
    have h1 : (2 : ℝ) / 25 < 8 / (5 * Real.pi ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h2 : (8 : ℝ) / (5 * Real.pi ^ 2) = 2 / Real.pi ^ 2 * (4 / 5) := by
      field_simp
      try ring
    linarith [h2 ▸ h1]
  linarith

/-- **第 2 级反例（`0 < A` 不能去掉）**：`A = 0, Q = 50, r = 5` 时
`qftAmpR 0 r Q k = 0`（归一化因子 `√(0·Q) = 0`），右侧 `= 0 < 8/(5π²) =` 左侧。 -/
theorem zero_A_counterexample : ¬ MassBound 0 50 5 := by
  unfold MassBound
  have hzero : ∀ k : ℕ, QFTPeak.qftAmpR 0 5 50 k = 0 := by
    intro k
    unfold QFTPeak.qftAmpR QFTPeak.qftAmp QFTPeak.normCoeff
    simp
  have hsum : ∑ k ∈ ShorBridge.cfWindow 50 5,
      Complex.normSq (QFTPeak.qftAmpR 0 5 50 k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hzero k]
    simp
  rw [hsum]
  intro hle
  have hφpos : (0 : ℝ) < ((5 : ℕ).totient : ℝ) := by
    have h := Nat.totient_pos.mpr (by norm_num : 0 < (5 : ℕ))
    exact_mod_cast h
  have hL : (0 : ℝ) < 2 / Real.pi ^ 2 * (((5 : ℕ).totient : ℝ) / 5) := by
    have h1 : (0 : ℝ) < 2 / Real.pi ^ 2 := by positivity
    have h2 : (0 : ℝ) < ((5 : ℕ).totient : ℝ) / 5 := div_pos hφpos (by norm_num)
    exact mul_pos h1 h2
  linarith

/-- **第 2 级：`2A(r-1) ≤ Q` 不是必要的**：`A = 7, Q = 2·5² = 50, r = 5` 违反它
（`2·7·4 = 56 > 50`），但 `2r² ≤ Q`、`Q ≤ 2Ar` 成立，且结论成立
（由 `mass_cfWindow_ge_phi_div_two_mul_sq`：`4r = 20 ≤ 7π²`）。

即"最弱标度条件"不能是简单地把 `2A(r-1) ≤ Q` 砍掉后剩下的条件：
`A` 的上界必须是某种形式的条件，而 `2A(r-1) ≤ Q` 只是充分条件之一。 -/
theorem upper_scale_not_necessary :
    ∃ A Q r : ℕ, 0 < A ∧ 0 < r ∧ 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ) ∧ Q ≤ 2 * A * r ∧
      ¬ (2 * A * (r - 1) ≤ Q) ∧ MassBound A Q r := by
  refine ⟨7, 50, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have h := mass_cfWindow_ge_phi_div_two_mul_sq (A := 7) (r := 5) (by norm_num) (by norm_num)
    (by
      have hπ2 : (9 : ℝ) < Real.pi ^ 2 := nine_lt_pi_sq
      push_cast
      nlinarith)
  simpa using h

/-- **机检：逐点条件版本确实严格弱于 `2A(r-1) ≤ Q` 版本**。
`A = 7, Q = 50, r = 5` 违反 `2A(r-1) ≤ Q`（`56 > 50`），但逐点条件全部成立
（`Q = 2r²` 使每个余数 `r-1 - (jQ+r-1)%r = 0`），故
`mass_cfWindow_ge_phi_div_of_pointwise_scale` 直接给出结论。 -/
example : MassBound 7 50 5 := by
  refine mass_cfWindow_ge_phi_div_of_pointwise_scale (A := 7) (Q := 50) (r := 5)
    (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
  intro j hj
  interval_cases j <;> norm_num

/-- **机检：一般标度定理的实例** `A = 9, Q = 64, r = 4`
（`2·4² = 32 ≤ 64`、`2·9·3 = 54 ≤ 64`、`64 ≤ 72 = 2·9·4` 均成立）。 -/
example : MassBound 9 64 4 :=
  mass_cfWindow_ge_phi_div_general (A := 9) (Q := 64) (r := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **任务书"`A = Q = 2^n` 特化"的断言为假**：`n = 5, r = 3` 时
`Q = A = 2^5 = 32`、`2r² = 18 ≤ 32`、`2Ar = 192 ≥ Q` 全部成立，
`2Ar ≥ Q` 确实自动成立，但 `MassBound (2^n) (2^n) r` **不成立**（`counterexample_A_eq_Q`）。

即 `A = Q = 2^n` 不是正确的"Shor 实际标度"；正确标度见
`actual_scale_no_extra_condition`（`A·r = Q`，即梳状态的项数 `A = Q/r`）。 -/
theorem two_pow_self_scale_false :
    ∃ n r : ℕ, 0 < r ∧ 2 * (r : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ∧
      (2 ^ n) ≤ 2 * (2 ^ n) * r ∧ ¬ MassBound (2 ^ n) (2 ^ n) r := by
  refine ⟨5, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  show ¬ MassBound 32 32 3
  exact counterexample_A_eq_Q

/-! ## 第 3 级：一般标度与 Shor 单次成功概率 -/

/-- **第 3 级（一般标度，Shor 乘积形式）**：设 `N = p·q`（`p, q` 为互不相同奇素数）。
在 `0 < A`、`0 < r`、`2r² ≤ Q`、`2A(r-1) ≤ Q`、`Q ≤ 2Ar` 下，
`φ(r)/(π²·r) ≤ goodProb N · winMass A r Q`。

证明：`mass_cfWindow_ge_phi_div_general` 给出 `winMass ≥ (2/π²)(φ(r)/r)`，
再由 `ShorCombine.goodProb_mul_winMass_ge_phi_div`（`goodProb ≥ 1/2`）收拢常数
`(1/2)·(2/π²) = 1/π²`。 -/
theorem general_scale {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ))
    (hhi : 2 * A * (r - 1) ≤ Q) (hlo : Q ≤ 2 * A * r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ ShorCombine.goodProb (p * q) * ShorCombine.winMass A r Q := by
  refine ShorCombine.goodProb_mul_winMass_ge_phi_div hp hq hpq hp2 hq2 hr ?_
  have hm := mass_cfWindow_ge_phi_div_general hA hr h2r2 hhi hlo
  unfold MassBound at hm
  simpa only [ShorCombine.winMass] using hm

/-- **第 3 级（端到端成功质量形式）**：同一常数下界对
`ShorCombine.successMassProb`（"`a` 均匀 × `k` 按 QFT 质量"乘积空间上的成功质量）
也成立，由 `ShorCombine.successMassProb_eq` 化成 `general_scale`。 -/
theorem general_scale_successMassProb {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ))
    (hhi : 2 * A * (r - 1) ≤ Q) (hlo : Q ≤ 2 * A * r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ ShorCombine.successMassProb (p * q) A r Q := by
  rw [ShorCombine.successMassProb_eq]
  exact general_scale hp hq hpq hp2 hq2 hA hr h2r2 hhi hlo

/-- **第 3 级（`Q = 2^n` 特化）**：把 `Q` 取为 `2^n`，其余假设照搬。
注意：本文件的第 1 级反例说明 `A = 2^n`（即 `A = Q`）**不能**用此定理，
因为 `2A(r-1) = 2^{n+1}(r-1) ≤ 2^n` 只对 `r ≤ 1` 成立。 -/
theorem general_scale_two_pow {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A r : ℕ}
    (hA : 0 < A) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ ((2 ^ n : ℕ) : ℝ))
    (hhi : 2 * A * (r - 1) ≤ 2 ^ n) (hlo : 2 ^ n ≤ 2 * A * r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ ShorCombine.goodProb (p * q) * ShorCombine.winMass A r (2 ^ n) :=
  general_scale hp hq hpq hp2 hq2 hA hr h2r2 hhi hlo

/-- **正确的"Shor 实际标度"：`A·r = Q` 时无需任何额外标度条件**。

Shor 算法中第二个寄存器测量后，第一个寄存器塌缩为项数 `A ≈ Q/r` 的梳状态
（即 `A·r = Q`，不是 `A = Q`）。此时 `cfWindow Q r` 包含全部 `φ(r)` 个互素精确峰值
（`QFTPeak.goodPeakSet`），质量恰为 `φ(r)/r`，故只需 `0 < A`、`0 < r`：
`MassBound A Q r` 成立。**不需要** `2r² ≤ Q`、`2A(r-1) ≤ Q`、`Q ≤ 2Ar` 中的任何一条。
（引用 `ShorWindow.mass_cfWindow_ge_phi_div_scaled`。） -/
theorem actual_scale_no_extra_condition {A Q r : ℕ} (hA : 0 < A) (hr : 0 < r)
    (hAr : A * r = Q) : MassBound A Q r :=
  ShorWindow.mass_cfWindow_ge_phi_div_scaled hA hr hAr

/-- **机检：实际标度 `A·r = Q` 的实例** `A = 4, Q = 12, r = 3`，
只需 `0 < A`、`0 < r`（引用 `ShorWindow.mass_cfWindow_ge_phi_div_scaled`）。 -/
example : MassBound 4 12 3 :=
  actual_scale_no_extra_condition (A := 4) (Q := 12) (r := 3)
    (by norm_num) (by norm_num) (by norm_num)

/-- **正确的"Shor 实际标度"（Shor 成功概率形式）**：`A·r = Q` 时
`φ(r)/(π²·r) ≤ goodProb N · winMass A r Q`，无需任何额外标度条件。
（引用 `ShorCombine.goodProb_mul_winMass_ge_phi_div_ideal`。） -/
theorem actual_scale_shor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r) (hAr : A * r = Q) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ ShorCombine.goodProb (p * q) * ShorCombine.winMass A r Q :=
  ShorCombine.goodProb_mul_winMass_ge_phi_div_ideal hp hq hpq hp2 hq2 hA hr hAr

/-- **正确的"Shor 实际标度"（`Q = 2^n` 特化）**：`A·r = 2^n` 时除 `0 < A`、`0 < r`
外无需任何条件。 -/
theorem actual_scale_two_pow {A r n : ℕ} (hA : 0 < A) (hr : 0 < r) (hAr : A * r = 2 ^ n) :
    MassBound A (2 ^ n) r :=
  ShorWindow.mass_cfWindow_ge_phi_div_scaled hA hr hAr

/-- **正确的"Shor 实际标度"（`Q = 2^n`，Shor 成功概率形式）**：
`A·r = 2^n` 时 `φ(r)/(π²·r) ≤ goodProb N · winMass A r (2^n)`，无额外标度条件。 -/
theorem actual_scale_two_pow_shor {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A r : ℕ}
    (hA : 0 < A) (hr : 0 < r) (hAr : A * r = 2 ^ n) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ ShorCombine.goodProb (p * q) * ShorCombine.winMass A r (2 ^ n) :=
  ShorCombine.goodProb_mul_winMass_ge_phi_div_ideal hp hq hpq hp2 hq2 hA hr hAr

/-! ## 公理依赖检查（`#print axioms`） -/

#print axioms Q_pos_of_two_mul_sq_le
#print axioms qftAmpR_eq_zero_of_dvd_of_not_dvd
#print axioms r_zero_trivial
#print axioms mem_cfWindow_two_mul_sq
#print axioms cfWindow_two_mul_sq_eq
#print axioms mass_cfWindow_two_mul_sq
#print axioms mass_cfWindow_ge_phi_div_two_mul_sq
#print axioms ceilFrac_mem_angleWindow_of_le
#print axioms mass_cfWindow_ge_phi_div_of_pointwise_scale
#print axioms mass_cfWindow_ge_phi_div_general
#print axioms zero_not_mem_cfWindow
#print axioms not_thirty_two_dvd_three_mul
#print axioms counterexample_A_eq_Q
#print axioms arbitrary_A_counterexample
#print axioms cfWindow_four_three_empty
#print axioms small_Q_counterexample
#print axioms small_A_counterexample
#print axioms zero_A_counterexample
#print axioms upper_scale_not_necessary
#print axioms two_pow_self_scale_false
#print axioms general_scale
#print axioms general_scale_successMassProb
#print axioms general_scale_two_pow
#print axioms actual_scale_no_extra_condition
#print axioms actual_scale_shor
#print axioms actual_scale_two_pow
#print axioms actual_scale_two_pow_shor

end

end ShorWindowGeneral
end QC
