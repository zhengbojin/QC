/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFTPeakGeneral
import QC.ShorBridge
import QC.Count6
import QC.Count2

/-!
# QC, Part ShorWindow: 把 QFT 峰值常数质量与可恢复窗口组装成 Shor 单次成功概率下界

本文件把 `QC.QFTPeak` 的**峰值常数质量**（`angleWindow_mass_ge`：角度窗口
`{k < Q | A·|angle| ≤ π}` 上的总质量 `≥ 2/π²`）与 `QC.ShorBridge` 的
**可恢复窗口**（`cfWindow Q r`：连分数误差窗口 `|k/Q - s/r| < 1/(2r²)`，
其中 `s < r` 且 `(s,r)=1`）组装起来，并对"角度窗口含于可恢复窗口"这一假设
`h` 的**真伪**给出机检结论。

## 第 1 级（必做，一般求和单调性）

`sum_angleWindow_le_sum_cfWindow`：若 `h : ∀ k ∈ angleWindow A Q r, k ∈ cfWindow Q r`，
则 `∑_{k∈angleWindow} normSq(qftAmpR) ≤ ∑_{k∈cfWindow} normSq(qftAmpR)`。

## 第 2 级（必做，条件形式的质量下界）

`mass_cfWindow_ge`：在同样的假设 `h` 下，
`2/π² ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`。

## 第 3 级（关键，如实分析 `h`）

**如实结论：`h` 在一般情形下不成立。** 准确地说：

* `angleWindow_nearest_frac`（3a，角度条件的算术翻译）：`k ∈ angleWindow A Q r` 时，
  令 `j = (r·k) / Q`、`m = (r·k) % Q`，则 `j < r`、`r·k = j·Q + m`、
  `2·A·m ≤ Q`，且 `|k/Q - j/r| = m/(r·Q) ≤ 1/(2·A·r)`。
  即角度条件只说明 `k/Q` 在某个（不必既约的）分数 `j/r` **右侧**很近处；
  既约性要求 `(j,r)=1` 是 `cfWindow` 定义强加的、角度条件完全不提供的额外条件。
* `angleWindow_not_subset_cfWindow`（3b，反例）：**对任意 `A`、`Q > 0`、`r ≥ 2`**，
  `k = 0 ∈ angleWindow A Q r` 但 `0 ∉ cfWindow Q r`。故 `h` 对一切 `r ≥ 2` 为假；
  `h` 只可能在退化情形 `r ≤ 1` 成立（`r = 0` 时 `cfWindow Q 0 = ∅` 而
  `angleWindow` 非空，同样失败；`r = 1` 的正面结果见下）。
* `exists_angleWindow_not_cfWindow`（3b，非平凡反例）：理想情形 `A = 2, r = 4, Q = 8`
  下 `k = 4` 是**非既约**峰值 `2/4` 的精确峰值（`angle = 0`），
  但 `4 ∉ cfWindow 8 4`。这验证了 `h` 的失败是**结构性**的
  （角度条件对准所有峰值 `j/r`，而 `cfWindow` 只接受 `(j,r)=1` 的峰值），
  而非仅仅 `k = 0` 的边界现象。
* `angleWindow_subset_cfWindow_one`（3b，正面情形）：`r = 1` 且 `1 < A` 时 `h` 成立，
  故第 2 级的常数下界并非空洞（末尾 `example` 机检 `A = 2, Q = 5, r = 1` 的实例）。
* `mem_cfWindow_of_mem_angleWindow_of_coprime`（3b，**正确条件**）：在 `r < A` 下，
  把 `h` 限制到"峰值类互素"的部分即可成立：
  `k ∈ angleWindow A Q r` 且 `(j,r) = 1`（`j = (r·k)/Q`）蕴含 `k ∈ cfWindow Q r`。
  即正确的假设是
  `h' : ∀ k ∈ angleWindow A Q r, Nat.Coprime ((r*k)/Q) r → k ∈ cfWindow Q r`。
* `mass_cfWindow_ge_phi_div`（3b，条件形式的最终定理，理想情形）：若 `A·r = Q`，
  则 `φ(r)/r ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`；结合 `2/π² < 1` 得
  `(2/π²)·(φ(r)/r) ≤ 上述质量`（`mass_cfWindow_ge_phi_div_scaled`）。
  这里不需要 `h`：理想情形下 `cfWindow` 包含全部 `φ(r)` 个互素精确峰值
  `goodPeakSet`，其质量恰为 `φ(r)/r`（`QFTPeak.goodPeakSet_mass_eq_phi_div`）。
* `mass_cfWindow_ge_phi_div_of_scale`（3b，条件形式的最终定理，非理想的一般情形）：
  在 `2r² ≤ Q`、`2·A·(r-1) ≤ Q`、`Q ≤ 2·A·r` 下同样得到
  `(2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`；
  证明用 `φ(r)` 个互素类 `j/r` 的**右侧最近整数** `k_j = ⌈j·Q/r⌉`
  （`ceilFrac`；互素类计数经由 `ShorBridge.card_coprimeResidues`，
  即 `Count.card_coprime_eq_totient`），它们同时落在 `angleWindow` 与 `cfWindow` 中，
  每点质量 `≥ 4A/(π²Q)`，合计 `≥ (4/π²)·(A/Q)·φ(r) ≥ (2/π²)·(φ(r)/r)`。
* `mass_cfWindow_ge_phi_div_sq`（3b，普适特化）：取 `Q = 2r²`、`A = r`
  即对**每个** `r ≥ 1` 满足上述全部假设，得到
  `(2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow (2r²) r} normSq(qftAmpR r r (2r²) k)`—— 
  故一般情形的单次成功概率下界对一切阶 `r ≥ 1` 非空洞。

**关于"还需哪一步"的如实说明**：本文件已把"峰值常数质量 + 可恢复窗口"
组装成两种可机检的条件形式（理想情形 `A·r = Q`，以及一般情形
`2r² ≤ Q`、`2·A·(r-1) ≤ Q`、`Q ≤ 2·A·r` 的非空参数范围），
并用 `ceilFrac` 直接构造出 `φ(r)` 个同时可恢复、且满足角度条件的测量值。
超出这些参数范围的一般情形仍需要：先证明**正确条件** `h'`
（互素峰值类才可能可恢复），再给出"互素峰值类上的质量计数下界"；
本文件证明 `h` 本身（不限制互素性）不可能提供这样的下界。
本文件所有证明完整，未使用 `sorry`/`admit`/自造公理/`native_decide`；
顶层定理的公理依赖只有 `propext`、`Classical.choice`、`Quot.sound`（见文件末）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace QC
namespace ShorWindow

open scoped BigOperators

noncomputable section

/-! ## 第 1 级：一般求和单调性 -/

/-- **第 1 级（一般求和单调性）**：若角度窗口含于可恢复窗口，则角度窗口上的质量
不超过可恢复窗口上的质量（`normSq` 非负，故用
`Finset.sum_le_sum_of_subset_of_nonneg`）。 -/
theorem sum_angleWindow_le_sum_cfWindow {A Q r : ℕ}
    (h : ∀ k ∈ QFTPeak.angleWindow A Q r, k ∈ ShorBridge.cfWindow Q r) :
    ∑ k ∈ QFTPeak.angleWindow A Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k)
      ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
  classical
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro k hk
    exact h k hk
  · intro k _ _
    exact Complex.normSq_nonneg _

/-! ## 第 2 级：条件形式的质量下界 `mass(cfWindow) ≥ 2/π²` -/

/-- **第 2 级（条件形式）**：在假设 `h : angleWindow ⊆ cfWindow` 下，
可恢复窗口 `cfWindow Q r` 上的总质量仍不小于角度窗口的常数下界 `2/π²`。 -/
theorem mass_cfWindow_ge {A Q r : ℕ} (hA : 0 < A) (hQ : 0 < Q)
    (h : ∀ k ∈ QFTPeak.angleWindow A Q r, k ∈ ShorBridge.cfWindow Q r) :
    2 / Real.pi ^ 2
      ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
  have hangle : 2 / Real.pi ^ 2
      ≤ ∑ k ∈ QFTPeak.angleWindow A Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
    simpa only [Complex.normSq_eq_norm_sq] using
      QFTPeak.angleWindow_mass_ge (A := A) (Q := Q) (r := r) hA hQ
  exact le_trans hangle (sum_angleWindow_le_sum_cfWindow h)

/-! ## 第 3 级 (a)：角度条件的算术翻译 -/

/-- **角度条件的实数翻译**：`A·|angle| ≤ π` 等价于 `2·A·((r·k) mod Q) ≤ Q`。 -/
theorem mul_abs_angle_le_pi_iff {A Q r k : ℕ} (hQ : 0 < Q) :
    (A : ℝ) * |QFTPeak.angle Q r k| ≤ Real.pi ↔
      ((2 * A * ((r * k) % Q) : ℕ) : ℝ) ≤ (Q : ℝ) := by
  rw [QFTPeak.abs_angle hQ]
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hπ : 0 < Real.pi := Real.pi_pos
  have hcast : ((2 * A * ((r * k) % Q) : ℕ) : ℝ)
      = 2 * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  constructor
  · intro hle
    have h2 : Real.pi * (2 * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ))
        ≤ Real.pi * 1 := by
      have heq : Real.pi * (2 * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ))
          = (A : ℝ) * (2 * Real.pi * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ)) := by
        ring
      rw [heq, mul_one]
      exact hle
    have h3 : 2 * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ) ≤ 1 :=
      (mul_le_mul_iff_of_pos_left hπ).mp h2
    rwa [div_le_one hQ'] at h3
  · intro hnat
    have h3 : 2 * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ) ≤ 1 := by
      rw [div_le_one hQ']
      exact hnat
    have h2 : Real.pi * (2 * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ))
        ≤ Real.pi * 1 := (mul_le_mul_iff_of_pos_left hπ).mpr h3
    have heq : Real.pi * (2 * (A : ℝ) * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ))
        = (A : ℝ) * (2 * Real.pi * (((r * k) % Q : ℕ) : ℝ) / (Q : ℝ)) := by
      ring
    rw [heq, mul_one] at h2
    exact h2

/-- **角度窗口的算术刻画**：`k ∈ angleWindow A Q r ↔ k < Q ∧ 2·A·((r·k) mod Q) ≤ Q`。 -/
theorem mem_angleWindow_mod {A Q r k : ℕ} (hQ : 0 < Q) :
    k ∈ QFTPeak.angleWindow A Q r ↔ k < Q ∧ 2 * A * ((r * k) % Q) ≤ Q := by
  rw [QFTPeak.mem_angleWindow, mul_abs_angle_le_pi_iff hQ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by exact_mod_cast h2⟩

/-- **第 3 级 (a)：把角度条件翻译成"最近整数 `j`"**。

若 `k` 在角度窗口中，令 `j = (r·k)/Q`、`m = (r·k) % Q`，则
* `j < r`；
* `r·k = j·Q + m` 且 `2·A·m ≤ Q`；
* `|k/Q - j/r| = m/(r·Q) ≤ 1/(2·A·r)`。

也就是说，角度条件只保证 `k/Q` 落在分数 `j/r` 的**右侧**很近处，
完全没有保证 `(j, r) = 1`——这正是 `cfWindow` 额外要求的、`h` 所缺少的条件。 -/
theorem angleWindow_nearest_frac {A Q r k : ℕ} (hA : 0 < A) (hQ : 0 < Q) (hr : 0 < r)
    (hk : k ∈ QFTPeak.angleWindow A Q r) :
    (r * k) / Q < r ∧ 2 * A * ((r * k) % Q) ≤ Q ∧
      |(k : ℝ) / (Q : ℝ) - (((r * k) / Q : ℕ) : ℝ) / (r : ℝ)|
          = (((r * k) % Q : ℕ) : ℝ) / ((r : ℝ) * (Q : ℝ)) ∧
      (((r * k) % Q : ℕ) : ℝ) / ((r : ℝ) * (Q : ℝ))
          ≤ 1 / (2 * (A : ℝ) * (r : ℝ)) := by
  classical
  set j : ℕ := (r * k) / Q with hjdef
  set m : ℕ := (r * k) % Q with hmdef
  have hkQ : k < Q := (QFTPeak.mem_angleWindow.mp hk).1
  have hdecomp : r * k = j * Q + m := by
    rw [hjdef, hmdef, Nat.mul_comm j Q]
    exact (Nat.div_add_mod (r * k) Q).symm
  have hjr : j < r := by
    rw [hjdef, Nat.div_lt_iff_lt_mul hQ]
    exact Nat.mul_lt_mul_of_pos_left hkQ hr
  have h2Am : 2 * A * m ≤ Q := by
    have h := (mem_angleWindow_mod hQ).mp hk
    rw [hmdef]
    exact h.2
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hcast : (r : ℝ) * (k : ℝ) = (j : ℝ) * (Q : ℝ) + (m : ℝ) := by
    have h : ((r * k : ℕ) : ℝ) = ((j * Q + m : ℕ) : ℝ) := by rw [hdecomp]
    push_cast at h
    exact h
  have hid : (k : ℝ) / (Q : ℝ) - (j : ℝ) / (r : ℝ)
      = (m : ℝ) / ((r : ℝ) * (Q : ℝ)) := by
    field_simp
    linarith [hcast]
  have habs : |(k : ℝ) / (Q : ℝ) - (j : ℝ) / (r : ℝ)|
      = (m : ℝ) / ((r : ℝ) * (Q : ℝ)) := by
    rw [hid]
    exact abs_of_nonneg (by positivity)
  have hmle : (m : ℝ) * (2 * (A : ℝ)) ≤ (Q : ℝ) := by
    have h : ((2 * A * m : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2Am
    push_cast at h
    linarith
  have hbound : (m : ℝ) / ((r : ℝ) * (Q : ℝ)) ≤ 1 / (2 * (A : ℝ) * (r : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (m : ℝ) * (2 * (A : ℝ)) * (r : ℝ) ≤ (Q : ℝ) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hmle (le_of_lt hr')
    nlinarith [h2]
  exact ⟨hjr, h2Am, habs, hbound⟩

/-! ## 第 3 级 (b)：`h` 的反例（一般情形为假） -/

/-- **第 3 级 (b) 反例（一般形式）**：对任意 `A`、`Q > 0`、`r ≥ 2`，
`k = 0` 属于角度窗口（`angle = 0`），但不属于可恢复窗口
（`0` 只能与既约分数 `s/r`（`s < r`）的误差 `< 1/(2r²)`：由 `s/r < 1/(2r²)`
得 `s = 0`，而 `(0, r) = 1` 仅当 `r = 1`）。

故假设 `h : angleWindow ⊆ cfWindow` **对一切 `r ≥ 2` 为假**。 -/
theorem angleWindow_not_subset_cfWindow {A Q r : ℕ} (hQ : 0 < Q) (hr : 2 ≤ r) :
    ∃ k : ℕ, k ∈ QFTPeak.angleWindow A Q r ∧ k ∉ ShorBridge.cfWindow Q r := by
  classical
  refine ⟨0, ?_, ?_⟩
  · rw [QFTPeak.mem_angleWindow]
    refine ⟨hQ, ?_⟩
    have hangle : QFTPeak.angle Q r 0 = 0 := by
      unfold QFTPeak.angle
      simp
    rw [hangle, abs_zero, mul_zero]
    exact Real.pi_pos.le
  · rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
    rintro ⟨-, s, hsr, hcop, herr⟩
    have hr0 : 0 < r := by omega
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    have hval : |((0 : ℕ) : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)| = (s : ℝ) / (r : ℝ) := by
      rw [Nat.cast_zero, zero_div, zero_sub, abs_neg,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg s) hr'.le)]
    rw [hval] at herr
    have hs0 : s = 0 := by
      by_contra hsne
      have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hsne
      have hle : (1 : ℝ) / (r : ℝ) ≤ (s : ℝ) / (r : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hr')
        exact_mod_cast hs1
      have hlt : (1 : ℝ) / (r : ℝ) < 1 / (2 * (r : ℝ) ^ 2) := lt_of_le_of_lt hle herr
      have hpos : (0 : ℝ) < 2 * (r : ℝ) ^ 2 := by positivity
      have h2 := mul_lt_mul_of_pos_right hlt hpos
      have e1 : (1 / (r : ℝ)) * (2 * (r : ℝ) ^ 2) = 2 * (r : ℝ) := by
        field_simp
      have e2 : (1 / (2 * (r : ℝ) ^ 2)) * (2 * (r : ℝ) ^ 2) = 1 := by
        field_simp
      rw [e1, e2] at h2
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    subst hs0
    rw [Nat.coprime_zero_left] at hcop
    omega

/-- **第 3 级 (b) 非平凡反例**：理想情形 `A = 2, r = 4, Q = 8` 下，
`k = 4` 是**非既约**峰值 `2/4` 的精确峰值（`r·k = 16 = 2·8`，故 `angle = 0`），
从而属于角度窗口；但 `k = 4` 到任何既约分数 `s/4`（`(s,4)=1`，即 `s = 1, 3`）
的距离都是 `1/4 > 1/32 = 1/(2·4²)`，故不属于可恢复窗口。

这验证 `h` 的失败是结构性的：角度条件对准**所有**峰值 `j/r`（包括非既约的），
而 `cfWindow` 只接受 `(j,r)=1` 的峰值——并不仅仅是 `k = 0` 的边界现象。 -/
theorem exists_angleWindow_not_cfWindow :
    ∃ (A Q r k : ℕ), 0 < k ∧ k ∈ QFTPeak.angleWindow A Q r ∧
      k ∉ ShorBridge.cfWindow Q r := by
  refine ⟨2, 8, 4, 4, by norm_num, ?_, ?_⟩
  · rw [QFTPeak.mem_angleWindow]
    refine ⟨by norm_num, ?_⟩
    have hangle : QFTPeak.angle 8 4 4 = 0 := by
      unfold QFTPeak.angle
      norm_num
    rw [hangle, abs_zero, mul_zero]
    exact Real.pi_pos.le
  · rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
    rintro ⟨-, s, hs, hcop, herr⟩
    interval_cases s
    · norm_num at hcop
    · norm_num at herr
    · norm_num at hcop
    · norm_num at herr

/-- **第 3 级 (b) 正面情形（`r = 1`）**：`r = 1` 且 `1 < A` 时 `h` 成立。

此时 `cfWindow Q 1 = {k < Q | 2k < Q}`、`angleWindow A Q 1 = {k < Q | 2Ak ≤ Q}`，
而 `2Ak ≤ Q`、`A ≥ 2` 给出 `4k ≤ Q`，故 `2k < Q`。 -/
theorem angleWindow_subset_cfWindow_one {A Q : ℕ} (hQ : 0 < Q) (hA : 1 < A) :
    ∀ k ∈ QFTPeak.angleWindow A Q 1, k ∈ ShorBridge.cfWindow Q 1 := by
  intro k hk
  have hkQ : k < Q := (QFTPeak.mem_angleWindow.mp hk).1
  have h2Ak : 2 * A * ((1 * k) % Q) ≤ Q := (mem_angleWindow_mod hQ).mp hk |>.2
  rw [one_mul, Nat.mod_eq_of_lt hkQ] at h2Ak
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
  refine ⟨hkQ, 0, by norm_num, ?_, ?_⟩
  · exact (Nat.coprime_zero_left 1).mpr rfl
  · have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have hA2 : (2 : ℕ) ≤ A := hA
    have hA' : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hcast : ((2 * A * k : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2Ak
    push_cast at hcast
    have h4k : 4 * (k : ℝ) ≤ (Q : ℝ) := by nlinarith
    have h2k : 2 * (k : ℝ) < (Q : ℝ) := by nlinarith
    have habs : |(k : ℝ) / (Q : ℝ) - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)| = (k : ℝ) / (Q : ℝ) := by
      rw [Nat.cast_zero, Nat.cast_one, zero_div, sub_zero]
      exact abs_of_nonneg (div_nonneg hk0 (le_of_lt hQ'))
    rw [habs]
    have hone : (1 : ℝ) / (2 * ((1 : ℕ) : ℝ) ^ 2) = 1 / 2 := by norm_num
    rw [hone]
    rw [div_lt_iff₀ hQ']
    linarith

/-! ## 第 3 级 (b)：正确条件——只对"互素峰值类"要求可恢复 -/

/-- **第 3 级 (b) 正确条件**：若 `k` 在角度窗口中，且其峰值类 `j = (r·k)/Q`
与 `r` 互素，则 `k` 落在可恢复窗口内（需要 `r < A`）。

这给出正确的假设形式
`h' : ∀ k ∈ angleWindow A Q r, Nat.Coprime ((r*k)/Q) r → k ∈ cfWindow Q r`，
它只比 `h` 多出"峰值类互素"这一**角度条件本来就不保证**的限定。 -/
theorem mem_cfWindow_of_mem_angleWindow_of_coprime {A Q r k : ℕ}
    (hA : 0 < A) (hQ : 0 < Q) (hr : 0 < r) (hrA : r < A)
    (hcop : Nat.Coprime ((r * k) / Q) r)
    (hk : k ∈ QFTPeak.angleWindow A Q r) :
    k ∈ ShorBridge.cfWindow Q r := by
  classical
  obtain ⟨hjr, h2Am, habs, hbound⟩ := angleWindow_nearest_frac hA hQ hr hk
  have hkQ : k < Q := (QFTPeak.mem_angleWindow.mp hk).1
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hAr' : (r : ℝ) < (A : ℝ) := by exact_mod_cast hrA
  have hlt : (1 : ℝ) / (2 * (A : ℝ) * (r : ℝ)) < 1 / (2 * (r : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  have herr : |(k : ℝ) / (Q : ℝ) - (((r * k) / Q : ℕ) : ℝ) / (r : ℝ)|
      < 1 / (2 * (r : ℝ) ^ 2) := by
    rw [habs]
    exact lt_of_le_of_lt hbound hlt
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
  exact ⟨hkQ, (r * k) / Q, hjr, hcop, herr⟩

/-! ## 第 3 级 (b)：条件形式的最终定理——理想情形 `A·r = Q` 下的 `φ(r)/r` -/

/-- **第 3 级 (b) 理想情形**：若 `A·r = Q`，则可恢复窗口 `cfWindow Q r`
包含全部 `φ(r)` 个互素精确峰值（`goodPeakSet`），其质量恰为 `φ(r)/r`。

即：`φ(r)/r ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`。

（不需要假设 `h`；这正是"峰值质量"与"可恢复窗口"的正确组装方式：
理想情形下两者都对准互素峰值类，而不是整个角度窗口。） -/
theorem mass_cfWindow_ge_phi_div {A Q r : ℕ} (hA : 0 < A) (hr : 0 < r)
    (hAr : A * r = Q) :
    (r.totient : ℝ) / (r : ℝ)
      ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
  classical
  have hQ : 0 < Q := by
    rw [← hAr]
    exact Nat.mul_pos hA hr
  have hsub : QFTPeak.goodPeakSet A r Q ⊆ ShorBridge.cfWindow Q r := by
    intro k hk
    rw [QFTPeak.goodPeakSet, Finset.mem_image] at hk
    obtain ⟨m, hm, hkm⟩ := hk
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [← hkm]
    rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, m, hm.1, hm.2, ?_⟩
    · calc m * A < r * A := Nat.mul_lt_mul_of_pos_right hm.1 hA
        _ = Q := by rw [mul_comm r A, hAr]
    · have hQ' : (Q : ℝ) ≠ 0 := by positivity
      have hr' : (r : ℝ) ≠ 0 := by positivity
      have h1 : ((m * A : ℕ) : ℝ) / (Q : ℝ) = (m : ℝ) / (r : ℝ) := by
        rw [← hAr]
        push_cast
        field_simp
      rw [h1, sub_self, abs_zero]
      exact div_pos one_pos (by positivity)
  have hmono : ∑ k ∈ QFTPeak.goodPeakSet A r Q,
        Complex.normSq (QFTPeak.qftAmpR A r Q k)
      ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => Complex.normSq_nonneg _)
  have hmass : ∑ k ∈ QFTPeak.goodPeakSet A r Q,
        Complex.normSq (QFTPeak.qftAmpR A r Q k) = (r.totient : ℝ) / (r : ℝ) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact QFTPeak.goodPeakSet_mass_eq_phi_div hA hQ hAr
  calc (r.totient : ℝ) / (r : ℝ)
      = ∑ k ∈ QFTPeak.goodPeakSet A r Q,
          Complex.normSq (QFTPeak.qftAmpR A r Q k) := hmass.symm
    _ ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := hmono

/-- **第 3 级 (b) 理想情形（任务书形式）**：`A·r = Q` 时
`(2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`。

（由 `mass_cfWindow_ge_phi_div` 与 `2/π² ≤ 1` 得到。） -/
theorem mass_cfWindow_ge_phi_div_scaled {A Q r : ℕ} (hA : 0 < A) (hr : 0 < r)
    (hAr : A * r = Q) :
    2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
      ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
  have hphi : (0 : ℝ) ≤ (r.totient : ℝ) / (r : ℝ) := by positivity
  have hπ2 : 2 / Real.pi ^ 2 ≤ 1 := by
    have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpos : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have h2 : (2 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    exact (div_le_one hpos).mpr h2
  calc 2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
      ≤ 1 * ((r.totient : ℝ) / (r : ℝ)) := mul_le_mul_of_nonneg_right hπ2 hphi
    _ = (r.totient : ℝ) / (r : ℝ) := one_mul _
    _ ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) :=
        mass_cfWindow_ge_phi_div hA hr hAr

/-! ## 第 3 级 (b)：条件形式的最终定理——非理想情形的一般标度 -/

/-- 互素类 `j/r` 的**右侧最近整数** `⌈j·Q/r⌉ = (j·Q + r - 1) / r`。

角度窗口 `angleWindow` 捕捉的是每个峰值 `j/r` **右侧**、宽度 `Q/(2A·r)` 的测量值；
本构造取每个互素类右侧第一个整数，使它同时落在 `cfWindow` 与 `angleWindow` 中。 -/
def ceilFrac (Q r j : ℕ) : ℕ := (j * Q + (r - 1)) / r

/-- `⌈j·Q/r⌉` 的带余分解：`r·⌈j·Q/r⌉ = j·Q + m`，
其中 `m = r-1 - (j·Q+r-1) % r ∈ [0, r-1]`。 -/
theorem ceilFrac_decomp {Q r j : ℕ} (hr : 0 < r) :
    r * ceilFrac Q r j = j * Q + (r - 1 - (j * Q + (r - 1)) % r) := by
  have h := Nat.div_add_mod (j * Q + (r - 1)) r
  have htle : (j * Q + (r - 1)) % r ≤ r - 1 :=
    Nat.le_sub_one_of_lt (Nat.mod_lt _ hr)
  unfold ceilFrac
  omega

/-- 分解中的余数 `m` 不超过 `r - 1`。 -/
theorem ceilFrac_rem_le {Q r j : ℕ} (hr : 0 < r) :
    r - 1 - (j * Q + (r - 1)) % r ≤ r - 1 :=
  Nat.sub_le _ _

/-- 分解中的余数 `m` 严格小于 `r`。 -/
theorem ceilFrac_rem_lt {Q r j : ℕ} (hr : 0 < r) :
    r - 1 - (j * Q + (r - 1)) % r < r := by
  have h := ceilFrac_rem_le (Q := Q) (j := j) hr
  omega

/-- `⌈j·Q/r⌉ < Q`（`j < r ≤ Q`）。 -/
theorem ceilFrac_lt {Q r j : ℕ} (hr : 0 < r) (hj : j < r) (hrQ : r ≤ Q) :
    ceilFrac Q r j < Q := by
  have hdecomp := ceilFrac_decomp (Q := Q) (r := r) (j := j) hr
  have hstep : r * ceilFrac Q r j ≤ j * Q + (r - 1) := by
    rw [hdecomp]
    omega
  have hlt : r * ceilFrac Q r j < r * Q := by
    calc r * ceilFrac Q r j ≤ j * Q + (r - 1) := hstep
      _ < j * Q + Q := by omega
      _ = (j + 1) * Q := by rw [Nat.add_mul, one_mul]
      _ ≤ r * Q := Nat.mul_le_mul_right Q (by omega)
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- **关键是"右侧最近整数"的峰值类就是 `j`**：`(r·⌈j·Q/r⌉) / Q = j`。 -/
theorem ceilFrac_div {Q r j : ℕ} (hr : 0 < r) (hj : j < r) (hrQ : r ≤ Q) :
    (r * ceilFrac Q r j) / Q = j := by
  have hdecomp := ceilFrac_decomp (Q := Q) (r := r) (j := j) hr
  have hlow : j * Q ≤ r * ceilFrac Q r j := by
    rw [hdecomp]
    omega
  have hstep : r * ceilFrac Q r j ≤ j * Q + (r - 1) := by
    rw [hdecomp]
    omega
  have hhigh : r * ceilFrac Q r j < (j + 1) * Q := by
    calc r * ceilFrac Q r j ≤ j * Q + (r - 1) := hstep
      _ < j * Q + Q := by omega
      _ = (j + 1) * Q := by rw [Nat.add_mul, one_mul]
  exact Nat.div_eq_of_lt_le hlow hhigh

/-- **`⌈j·Q/r⌉` 落在角度窗口中**：需要 `2·A·(r-1) ≤ Q`。 -/
theorem ceilFrac_mem_angleWindow {A Q r j : ℕ} (hA : 0 < A) (hQ : 0 < Q) (hr : 0 < r)
    (hj : j < r) (hrQ : r ≤ Q) (hhi : 2 * A * (r - 1) ≤ Q) :
    ceilFrac Q r j ∈ QFTPeak.angleWindow A Q r := by
  have hdecomp := ceilFrac_decomp (Q := Q) (r := r) (j := j) hr
  have hmv : r - 1 - (j * Q + (r - 1)) % r ≤ r - 1 := ceilFrac_rem_le hr
  have hmlt : r - 1 - (j * Q + (r - 1)) % r < Q := by
    omega
  rw [mem_angleWindow_mod hQ]
  refine ⟨ceilFrac_lt hr hj hrQ, ?_⟩
  have hmod : (r * ceilFrac Q r j) % Q = r - 1 - (j * Q + (r - 1)) % r := by
    rw [hdecomp, Nat.add_comm (j * Q), Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hmlt
  rw [hmod]
  calc 2 * A * (r - 1 - (j * Q + (r - 1)) % r)
      ≤ 2 * A * (r - 1) := Nat.mul_le_mul_left (2 * A) hmv
    _ ≤ Q := hhi

/-- **`⌈j·Q/r⌉` 落在可恢复窗口中**：需要 `(j,r)=1` 与 `2r² ≤ Q`。 -/
theorem ceilFrac_mem_cfWindow {Q r j : ℕ} (hQ : 0 < Q) (hr : 0 < r) (hj : j < r)
    (hcop : Nat.Coprime j r) (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) :
    ceilFrac Q r j ∈ ShorBridge.cfWindow Q r := by
  classical
  have hrQ : r ≤ Q := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h1 : (r : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
    exact_mod_cast le_trans h1 h2r2
  set k : ℕ := ceilFrac Q r j with hkdef
  set m : ℕ := r - 1 - (j * Q + (r - 1)) % r with hmdef
  have hrk : r * k = j * Q + m := by
    rw [hkdef, hmdef]
    exact ceilFrac_decomp (Q := Q) (r := r) (j := j) hr
  have hklt : k < Q := by
    rw [hkdef]
    exact ceilFrac_lt hr hj hrQ
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hcast : (r : ℝ) * (k : ℝ) = (j : ℝ) * (Q : ℝ) + (m : ℝ) := by
    have h : ((r * k : ℕ) : ℝ) = ((j * Q + m : ℕ) : ℝ) := by rw [hrk]
    push_cast at h
    exact h
  have hid : (k : ℝ) / (Q : ℝ) - (j : ℝ) / (r : ℝ)
      = (m : ℝ) / ((r : ℝ) * (Q : ℝ)) := by
    field_simp
    linarith [hcast]
  have hmr : (m : ℝ) < (r : ℝ) := by
    rw [hmdef]
    exact_mod_cast ceilFrac_rem_lt (Q := Q) (j := j) hr
  have hbound : (m : ℝ) / ((r : ℝ) * (Q : ℝ)) < 1 / (2 * (r : ℝ) ^ 2) := by
    have hden : (0 : ℝ) < (r : ℝ) * (Q : ℝ) := mul_pos hr' hQ'
    have hstep1 : (m : ℝ) / ((r : ℝ) * (Q : ℝ))
        < (r : ℝ) / ((r : ℝ) * (Q : ℝ)) :=
      div_lt_div_of_pos_right hmr hden
    have hstep2 : (r : ℝ) / ((r : ℝ) * (Q : ℝ)) = 1 / (Q : ℝ) := by
      have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr'
      have hQ0 : (Q : ℝ) ≠ 0 := ne_of_gt hQ'
      field_simp
    have hstep3 : (1 : ℝ) / (Q : ℝ) ≤ 1 / (2 * (r : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) h2r2
    calc (m : ℝ) / ((r : ℝ) * (Q : ℝ))
        < (r : ℝ) / ((r : ℝ) * (Q : ℝ)) := hstep1
      _ = 1 / (Q : ℝ) := hstep2
      _ ≤ 1 / (2 * (r : ℝ) ^ 2) := hstep3
  have herr : |(k : ℝ) / (Q : ℝ) - (j : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2) := by
    rw [hid, abs_of_nonneg (div_nonneg (Nat.cast_nonneg m)
      (mul_nonneg (le_of_lt hr') (le_of_lt hQ')))]
    exact hbound
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
  exact ⟨hklt, j, hj, hcop, herr⟩

/-- **第 3 级 (b) 一般情形（任务书形式）**：在
`0 < A`、`0 < Q`、`0 < r`、`2r² ≤ Q`、`2·A·(r-1) ≤ Q`、`Q ≤ 2·A·r` 下，
`(2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow Q r} normSq(qftAmpR A r Q k)`。

**证明思路**（把"峰值常数质量"与"可恢复窗口"真正组装起来）：
对每个与 `r` 互素的 `j < r`，右侧最近整数 `k_j = ⌈j·Q/r⌉` 同时满足
* `k_j ∈ angleWindow A Q r`（因为其余数 `m_j ≤ r-1`，故 `2·A·m_j ≤ Q`），
* `k_j ∈ cfWindow Q r`（`|k_j/Q - j/r| = m_j/(r·Q) < 1/Q ≤ 1/(2r²)`），
且 `k_j` 的峰值类恰为 `j`，故不同的 `j` 给出不同的 `k_j`，共 `φ(r)` 个。
每个这样的 `k_j` 贡献质量 `≥ 4A/(π²Q)`（`angleWindow_prob_ge`），
合计 `≥ (4/π²)·(A/Q)·φ(r) ≥ (2/π²)·(φ(r)/r)`（最后一步用 `Q ≤ 2·A·r`）。 -/
theorem mass_cfWindow_ge_phi_div_of_scale {A Q r : ℕ}
    (hA : 0 < A) (hQ : 0 < Q) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ))
    (hhi : 2 * A * (r - 1) ≤ Q) (hlo : Q ≤ 2 * A * r) :
    2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
      ≤ ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k) := by
  classical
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
  have hinj : Set.InjOn (ceilFrac Q r) ↑(ShorBridge.coprimeResidues r) := by
    intro j hj j' hj' hjeq
    have hj1 : j ∈ ShorBridge.coprimeResidues r := Finset.mem_coe.mp hj
    have hj2 : j' ∈ ShorBridge.coprimeResidues r := Finset.mem_coe.mp hj'
    have h1 : (r * ceilFrac Q r j) / Q = j := ceilFrac_div hr (hjlt j hj1) hrQ
    have h2 : (r * ceilFrac Q r j') / Q = j' := ceilFrac_div hr (hjlt j' hj2) hrQ
    rw [← h1, ← h2, hjeq]
  set S : Finset ℕ := (ShorBridge.coprimeResidues r).image (ceilFrac Q r) with hSdef
  have hScard : S.card = r.totient := by
    rw [hSdef, Finset.card_image_of_injOn hinj]
    exact ShorBridge.card_coprimeResidues r
  have hSsub : S ⊆ ShorBridge.cfWindow Q r := by
    intro k hk
    rw [hSdef, Finset.mem_image] at hk
    obtain ⟨j, hj, hjk⟩ := hk
    rw [← hjk]
    exact ceilFrac_mem_cfWindow hQ hr (hjlt j hj) (hjc j hj) h2r2
  have hSangle : ∀ k ∈ S, k ∈ QFTPeak.angleWindow A Q r := by
    intro k hk
    rw [hSdef, Finset.mem_image] at hk
    obtain ⟨j, hj, hjk⟩ := hk
    rw [← hjk]
    exact ceilFrac_mem_angleWindow hA hQ hr (hjlt j hj) hrQ hhi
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

/-! ## 第 3 级 (b)：一般定理的普适特化（每个 `r ≥ 1` 都适用的参数选择） -/

/-- **第 3 级 (b) 普适特化**：取 `Q = 2r²`、`A = r`，则对**每个** `r ≥ 1`
一般情形定理的全部假设都成立（此时 `2r² = Q`、`A = r`），于是
`(2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow (2r²) r} normSq(qftAmpR r r (2r²) k)`。

这把 `mass_cfWindow_ge_phi_div_of_scale` 的条件显式化为对任意阶 `r` 都非空，
从而该一般情形的单次成功概率下界对一切 `r ≥ 1` 成立。 -/
theorem mass_cfWindow_ge_phi_div_sq (r : ℕ) (hr : 0 < r) :
    2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
      ≤ ∑ k ∈ ShorBridge.cfWindow (2 * r ^ 2) r,
          Complex.normSq (QFTPeak.qftAmpR r r (2 * r ^ 2) k) := by
  have hQ : 0 < 2 * r ^ 2 := by positivity
  refine mass_cfWindow_ge_phi_div_of_scale (A := r) (Q := 2 * r ^ 2) (r := r)
    hr hQ hr ?_ ?_ ?_
  · -- `2·r² ≤ Q`
    have h : ((2 * r ^ 2 : ℕ) : ℝ) = 2 * (r : ℝ) ^ 2 := by
      push_cast
      ring
    rw [h]
  · -- `2·A·(r-1) ≤ Q`
    calc 2 * r * (r - 1) = 2 * (r * (r - 1)) := by ring
      _ ≤ 2 * (r * r) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left r (Nat.sub_le _ _))
      _ = 2 * r ^ 2 := by ring
  · -- `Q ≤ 2·A·r`
    calc 2 * r ^ 2 = 2 * r * r := by ring
      _ ≤ 2 * r * r := le_rfl

/-! ## 非空性/一致性实例（机检假设可满足、结论非空洞） -/

/-- 第 2 级的非空洞实例：`A = 2, Q = 5, r = 1` 时 `h` 成立（`1 < A`），
故 `mass(cfWindow 5 1) ≥ 2/π²`。 -/
example : 2 / Real.pi ^ 2
    ≤ ∑ k ∈ ShorBridge.cfWindow 5 1, Complex.normSq (QFTPeak.qftAmpR 2 1 5 k) := by
  refine mass_cfWindow_ge (A := 2) (Q := 5) (r := 1) (by norm_num) (by norm_num) ?_
  intro k hk
  exact angleWindow_subset_cfWindow_one (A := 2) (Q := 5) (by norm_num) (by norm_num) k hk

/-- 理想情形最终定理的实例：`A = 4, r = 3, Q = 12`（`4·3 = 12`）。 -/
example : 2 / Real.pi ^ 2 * (((3 : ℕ).totient : ℝ) / 3)
    ≤ ∑ k ∈ ShorBridge.cfWindow 12 3, Complex.normSq (QFTPeak.qftAmpR 4 3 12 k) :=
  mass_cfWindow_ge_phi_div_scaled (A := 4) (Q := 12) (r := 3)
    (by norm_num) (by norm_num) (by norm_num)

/-- 一般情形最终定理的实例：`A = 9, Q = 64, r = 4`
（`2·4² = 32 ≤ 64`、`2·9·(4-1) = 54 ≤ 64`、`64 ≤ 2·9·4 = 72` 均成立）。 -/
example : 2 / Real.pi ^ 2 * (((4 : ℕ).totient : ℝ) / 4)
    ≤ ∑ k ∈ ShorBridge.cfWindow 64 4, Complex.normSq (QFTPeak.qftAmpR 9 4 64 k) :=
  mass_cfWindow_ge_phi_div_of_scale (A := 9) (Q := 64) (r := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## 公理依赖检查（`#print axioms`） -/

#print axioms sum_angleWindow_le_sum_cfWindow
#print axioms mass_cfWindow_ge
#print axioms mul_abs_angle_le_pi_iff
#print axioms mem_angleWindow_mod
#print axioms angleWindow_nearest_frac
#print axioms angleWindow_not_subset_cfWindow
#print axioms exists_angleWindow_not_cfWindow
#print axioms angleWindow_subset_cfWindow_one
#print axioms mem_cfWindow_of_mem_angleWindow_of_coprime
#print axioms mass_cfWindow_ge_phi_div
#print axioms mass_cfWindow_ge_phi_div_scaled
#print axioms mass_cfWindow_ge_phi_div_of_scale
#print axioms mass_cfWindow_ge_phi_div_sq

end

end ShorWindow
end QC
