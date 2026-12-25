/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.AmpConstant

/-!
# QC.ShorSeparate：窗口分离——从全窗口常数质量到 `cfWindow` 上的质量界

本模块（计划 S4）在标度 `2r² ≤ Q` 下研究**窗口分离**，目标是把
`AmpConstant.window_mass_ge_constant`（全窗口
`angleWindow (Q/r+1) Q r` 上的常数质量 `1/(3π²)`）转成
连分数可恢复窗口 `cfWindow Q r` 上的质量界。

## 记号与主结论

* `classWindow Q r j`（第 1 级）：以第 `j` 个峰值 `j·Q/r` 为中心、半宽 `r/2` 的
  **类窗口**，用整数不等式 `|2·r·k - 2·j·Q| ≤ r²` 表述（避免除法）。
* `classWindow_disjoint`（第 1 级，机检）：`2r² ≤ Q`、`j ≠ j'`、`j, j' < r` 时
  两个类窗口不交。关键是峰值间距 `Q/r ≥ 2r` 而窗口总宽为 `r`。
* `classWindow_card`（第 1 级，机检）：`1 ≤ j < r`、`2r² ≤ Q` 时
  `r ≤ |classWindow Q r j|`（窗口内含 `r` 个连续整数）。
  `j = 0` 时窗口被 `k ≥ 0` 截断，基数可以小于 `r`（见 `classWindow_zero_lt`）。
* `classWindow_subset_cfWindow`（第 2 级，**修正版**）：在**更强**的标度
  `r³ < Q` 下，互素 `j` 的类窗口含于 `cfWindow Q r`。
  **如实说明**：任务书猜想的标度 `2r² ≤ Q` 下这是**假的**——
  `classWindow_not_subset_cfWindow` 机检反例：`Q = 18, r = 3, j = 1` 时
  `5 ∈ classWindow 18 3 1` 但 `5 ∉ cfWindow 18 3`。原因是类窗口半宽 `r/2`
  对应连分数误差 `≤ r/(2Q)`，要 `< 1/(2r²)` 需要 `Q > r³`，而 `2r² ≤ Q`
  只保证窗口非空/分离，不保证它整体落进连分数窗口。
* `cfWindow_card_ge_phi`（第 2 级）：`2r² ≤ Q` 时 `φ(r) ≤ |cfWindow Q r|`
  （引用 `ShorBridge.card_cfWindow_ge`）。
* `classSep_cfWindow_rep`（第 2 级，**正确的窗口分离桥**）：对每个互素的
  `j < r`，右侧最近整数 `ceilFrac Q r j` 同时落在类窗口 `classWindow Q r j`
  与 `cfWindow Q r` 中；不同的 `j` 给出的类窗口互不相交，故这些代表点互不相同，
  给出 `φ(r)` 个"各居其类窗口"的可恢复测量值。这才是"分离"的正确用法：
  不是包含关系，而是**每个互素类各取代表点**。
* **`cfWindow_mass_ge_scaled`（第 3 级主定理，无条件形式，机检）**：
  `Q = 2^n`、`0 < r`、`2r² ≤ Q` 时
  `(φ(r)/r)·(1/(3π²)) ≤ ∑_{k ∈ cfWindow Q r} measProb ψ3' k`。
  证明路线（**窗口分离 + 类代表点 + 近峰值 Dirichlet 下界**）：
  1. 对每个互素 `s < r` 取 `k_s = nearestK Q r s`（`s·Q/r` 的四舍五入）；
  2. `nearestK_error'` 给出 `k_s ∈ cfWindow Q r`（用 `2r² ≤ Q`），
     `nearestK_injective` 给出这 `φ(r)` 个点互不相同；
  3. **新的近峰值下界**（`qftInner_norm_lower`）：`k_s` 距峰值 `s·Q/r` 不超过
     `1/2`（整数意义下 `|r·k_s - s·Q| ≤ r/2`），于是纤维上的 Dirichlet 核
     `∑_{t<A} ω_Q^{t·r·k_s}`（`A = ⌊Q/r⌋` 或 `⌊Q/r⌋+1`）的模至少
     `Q/(π·r)`：Jordan 型下界 `2A/π` 或"半步情况"的 `1/|θ|` 型下界；
  4. 由 `AmpGeneral.measProb_eq_sum_fibers_qftAmpR` 的精确分解，
     `measProb ψ3' k_s ≥ 1/(π²r)`（对每个 `k_s`）；
  5. `φ(r)` 个点求和得 `φ(r)/(π²r) ≥ (φ(r)/r)·(1/(3π²))`。
  这条链**不需要** `cfWindow ⊆ angleWindow`（该包含关系在
  `AmpConstant.cfWindow_not_subset_angleWindow` 中机检为假），也不需要
  `r ∣ Q`；全窗口常数质量的作用被"每类一个近峰值代表点"的逐点估计替代。
  **如实说明**：因此本文件的主定理**没有使用** `AmpConstant.window_mass_ge_constant`
  这一全窗口常数质量定理——它给出的是**无条件**的 `cfWindow` 质量界，
  比"把全窗口常数转成 cfWindow 质量"的任务书要求更强；两者分别约束
  不同的集合，不构成矛盾。

## 与 `ShorWindowGeneral.two_pow_self_scale_false` 的对照（第 4 级）

* `ShorWindowGeneral.two_pow_self_scale_false` 机检：在 `A = Q = 2^n` 的
  （错误）标度下，无需额外标度的断言为假（`n = 5, r = 3` 时
  `MassBound 32 32 3` 不成立）。本文件的 `cfWindow_mass_ge_scaled` 与之
  **不矛盾**：那是 `A = Q` 下**全窗口振幅**的质量陈述，本文件是 `measProb ψ3'`
  （按纤维混合的真实 Born 质量）在 `2r² ≤ Q` 下的陈述。
* `ShorWindowGeneral.small_Q_counterexample` 机检：去掉 `2r² ≤ Q` 后
  `cfWindow` 可以为空（`Q = 4, r = 3`），φ(r)-质量下界不可能成立。故某个标度
  下界是本质的；本文件把 `2r² ≤ Q` 作为（充分）标度，用于
  `nearestK_error'`（可恢复性）与近峰值下界中的 `2A·m' ≤ Q + r` 估计。
  `2r² ≤ Q` 是否**最优**本文件不下结论（未机检必要性）。

## 公理依赖

全文无 `sorry`/`admit`/自造公理/`native_decide`；文末 `#print axioms` 显示
顶层定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace QC
namespace ShorSep

open scoped BigOperators
open Finset

noncomputable section

/-! ## 第 1 级：类窗口的定义、分离性与基数 -/

/-- 类窗口的成员谓词（整数形式）：`k` 落在以 `j·Q/r` 为中心、半宽 `r/2` 的闭区间内，
等价于 `|2·r·k - 2·j·Q| ≤ r²`。 -/
def inClassWindow (Q r j k : ℕ) : Prop :=
  |(2 : ℤ) * ((r * k : ℕ) : ℤ) - 2 * ((j * Q : ℕ) : ℤ)| ≤ ((r * r : ℕ) : ℤ)

/-- 第 `j` 个类窗口（`j < r`）：峰值 `j·Q/r` 附近宽度 `r` 的测量值集合。 -/
noncomputable def classWindow (Q r j : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range Q).filter (fun k => inClassWindow Q r j k)

/-- 类窗口的成员刻画。 -/
theorem mem_classWindow {Q r j k : ℕ} :
    k ∈ classWindow Q r j ↔ k < Q ∧ inClassWindow Q r j k := by
  classical
  unfold classWindow
  rw [Finset.mem_filter, Finset.mem_range]

/-- 类窗口左端点构造：`⌈j·Q/r - r/2⌉`（整数形式
`(2jQ - r² + 2r - 1) / (2r)`）。 -/
def classCenter (Q r j : ℕ) : ℕ :=
  (2 * (j * Q) - r * r + (2 * r - 1)) / (2 * r)

/-- **第 1 级核心（类窗口含 `r` 个连续整数）**：`1 ≤ j < r`、`2r² ≤ Q` 时
`classCenter Q r j + i`（`i < r`）全部落在类窗口 `j` 内。 -/
theorem classCenter_add_mem {Q r j i : ℕ} (hr : 0 < r) (hj1 : 1 ≤ j) (hj : j < r)
    (hQ2 : 2 * (r * r) ≤ Q) (hi : i < r) :
    classCenter Q r j + i ∈ classWindow Q r j := by
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hjQ : r * r ≤ 2 * (j * Q) := by
    have hjQ' : Q ≤ j * Q := Nat.le_mul_of_pos_left Q (by omega)
    nlinarith
  set p : ℕ := 2 * (j * Q) - r * r with hp
  have hp_eq : p + r * r = 2 * (j * Q) := Nat.sub_add_cancel hjQ
  set c : ℕ := (p + (2 * r - 1)) / (2 * r) with hc
  have hcdef : classCenter Q r j = c := by rw [classCenter, hc, hp]
  have h2r : 0 < 2 * r := by omega
  have hdm : 2 * r * c + (p + (2 * r - 1)) % (2 * r) = p + (2 * r - 1) := by
    rw [hc]; exact Nat.div_add_mod _ _
  have hmodlt : (p + (2 * r - 1)) % (2 * r) < 2 * r := Nat.mod_lt _ h2r
  have hlow : p ≤ 2 * r * c := by omega
  have hhigh : 2 * r * c ≤ p + (2 * r - 1) := by omega
  -- 整数版的界
  have hlowZ : (p : ℤ) ≤ 2 * (r : ℤ) * (c : ℤ) := by
    have h : (p : ℤ) ≤ ((2 * r * c : ℕ) : ℤ) := by exact_mod_cast hlow
    have h2 : ((2 * r * c : ℕ) : ℤ) = 2 * (r : ℤ) * (c : ℤ) := by push_cast; ring
    linarith
  have hcast2r1 : ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 := by
    have h1 : (1 : ℕ) ≤ 2 * r := by omega
    have h := Nat.cast_sub (R := ℤ) h1
    push_cast at h
    exact h
  have hhighZ : 2 * (r : ℤ) * (c : ℤ) ≤ (p : ℤ) + (2 * (r : ℤ) - 1) := by
    have h : ((2 * r * c : ℕ) : ℤ) ≤ ((p + (2 * r - 1) : ℕ) : ℤ) := by exact_mod_cast hhigh
    push_cast at h
    rw [hcast2r1] at h
    exact h
  have hpZ : (p : ℤ) + (r : ℤ) * r = 2 * ((j * Q : ℕ) : ℤ) := by
    have h : (p : ℤ) + ((r * r : ℕ) : ℤ) = ((2 * (j * Q) : ℕ) : ℤ) := by exact_mod_cast hp_eq
    push_cast at h
    exact h
  have hci : ((r * (c + i) : ℕ) : ℤ) = (r : ℤ) * ((c : ℤ) + (i : ℤ)) := by
    push_cast; ring
  have hiZ0 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
  have hiZ : (i : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hi2 : 2 * (r : ℤ) * (i : ℤ) ≤ 2 * (r : ℤ) * ((r : ℤ) - 1) := by nlinarith [hiZ, hr1]
  -- 两个整数界
  have hlowB : -((r : ℤ) * r) ≤ 2 * ((r * (c + i) : ℕ) : ℤ) - 2 * ((j * Q : ℕ) : ℤ) := by
    rw [hci]
    nlinarith [hlowZ, hpZ, hiZ0]
  have hupB : 2 * ((r * (c + i) : ℕ) : ℤ) - 2 * ((j * Q : ℕ) : ℤ) ≤ (r : ℤ) * r := by
    have hrr : 2 * (r : ℤ) * ((r : ℤ) - 1) = 2 * ((r : ℤ) * r) - 2 * (r : ℤ) := by ring
    rw [hci]
    nlinarith [hhighZ, hpZ, hi2, hrr]
  have hmain : inClassWindow Q r j (classCenter Q r j + i) := by
    unfold inClassWindow
    rw [hcdef]
    rw [show ((r * r : ℕ) : ℤ) = (r : ℤ) * r by push_cast; ring]
    exact abs_le.mpr ⟨hlowB, hupB⟩
  -- k < Q
  have hrQpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hQ2Z : 2 * (r : ℤ) * r ≤ (Q : ℤ) := by
    have h : ((2 * (r * r) : ℕ) : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ2
    push_cast at h
    nlinarith
  have hjZ : (j : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hupper : 2 * ((r * (c + i) : ℕ) : ℤ) - 2 * ((j * Q : ℕ) : ℤ) ≤ (r : ℤ) * r - 1 := by
    have hrr : 2 * (r : ℤ) * ((r : ℤ) - 1) = 2 * ((r : ℤ) * r) - 2 * (r : ℤ) := by ring
    rw [hci]
    nlinarith [hhighZ, hpZ, hi2, hrr]
  have hltZ : ((c : ℤ) + (i : ℤ)) < (Q : ℤ) := by
    have hjQZ : (j : ℤ) * (Q : ℤ) ≤ ((r : ℤ) - 1) * (Q : ℤ) := by nlinarith [hjZ, hrQpos]
    have h2rQ : (0 : ℤ) < 2 * (r : ℤ) := by linarith
    have hlt : 2 * (r : ℤ) * ((c : ℤ) + (i : ℤ)) < 2 * (r : ℤ) * (Q : ℤ) := by
      nlinarith [hupper, hjQZ]
    exact (mul_lt_mul_iff_of_pos_left h2rQ).mp hlt
  have hklt : ((c + i : ℕ) : ℤ) < (Q : ℤ) := by push_cast; exact hltZ
  have hkltNat : classCenter Q r j + i < Q := by
    rw [hcdef]
    exact_mod_cast hklt
  exact (mem_classWindow).mpr ⟨hkltNat, hmain⟩

/-- **第 1 级（类窗口的基数下界）**：`1 ≤ j < r`、`2r² ≤ Q` 时类窗口至少含 `r` 个点。 -/
theorem classWindow_card {Q r j : ℕ} (hr : 0 < r) (hj1 : 1 ≤ j) (hj : j < r)
    (hQ2 : 2 * (r * r) ≤ Q) : r ≤ (classWindow Q r j).card := by
  have hinj : Set.InjOn (fun i => classCenter Q r j + i) ↑(Finset.range r) := by
    intro a _ b _ hab
    simp only at hab
    omega
  have hsub : (Finset.range r).image (fun i => classCenter Q r j + i)
      ⊆ classWindow Q r j := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact classCenter_add_mem hr hj1 hj hQ2 (Finset.mem_range.mp hi)
  calc r = ((Finset.range r).image (fun i => classCenter Q r j + i)).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ (classWindow Q r j).card := Finset.card_le_card hsub

/-- **第 1 级（窗口分离）**：`2r² ≤ Q` 时，不同类 `j ≠ j'`（均 `< r`）的类窗口不交。
证明：两窗口同时含 `k` 会给出 `2·|j-j'|·Q ≤ 2r²`，而 `|j-j'| ≥ 1` 与 `2r² ≤ Q` 矛盾。 -/
theorem classWindow_disjoint {Q r j j' : ℕ} (hr : 0 < r) (hQ2 : 2 * (r * r) ≤ Q)
    (hj : j < r) (hj' : j' < r) (hne : j ≠ j') :
    Disjoint (classWindow Q r j) (classWindow Q r j') := by
  have hQpos : 0 < Q := by
    have h2 : 0 < 2 * (r * r) := by positivity
    omega
  rw [Finset.disjoint_left]
  intro k hk hk'
  rw [mem_classWindow] at hk hk'
  obtain ⟨-, h1⟩ := hk
  obtain ⟨-, h2⟩ := hk'
  unfold inClassWindow at h1 h2
  push_cast at h1 h2
  have key : ∀ a b : ℕ,
      |2 * ((r : ℤ) * (k : ℤ)) - 2 * ((a : ℤ) * (Q : ℤ))| ≤ (r : ℤ) * r →
      |2 * ((r : ℤ) * (k : ℤ)) - 2 * ((b : ℤ) * (Q : ℤ))| ≤ (r : ℤ) * r →
      2 * ((b : ℤ) * (Q : ℤ)) - 2 * ((a : ℤ) * (Q : ℤ)) ≤ 2 * ((r : ℤ) * r) := by
    intro a b ha hb
    have h1 := (abs_le.mp hb).1
    have h2 := (abs_le.mp ha).2
    linarith
  have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hQZ : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQpos
  have hQ2Z : 2 * ((r : ℤ) * r) ≤ (Q : ℤ) := by
    have h : ((2 * (r * r) : ℕ) : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ2
    push_cast at h
    exact h
  have hsqpos : (1 : ℤ) ≤ (r : ℤ) * r := by nlinarith [hrZ]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hkey := key j j' h1 h2
    have hd : (1 : ℤ) ≤ (j' : ℤ) - (j : ℤ) := by omega
    have hQle : (Q : ℤ) ≤ ((j' : ℤ) - (j : ℤ)) * (Q : ℤ) := by
      have h := mul_le_mul_of_nonneg_right hd (le_of_lt hQZ)
      simpa using h
    have e : 2 * ((j' : ℤ) * (Q : ℤ)) - 2 * ((j : ℤ) * (Q : ℤ))
        = 2 * (((j' : ℤ) - (j : ℤ)) * (Q : ℤ)) := by ring
    have hQle2 : (Q : ℤ) ≤ (r : ℤ) * r := by nlinarith [hkey, hQle, e]
    nlinarith [hQ2Z, hQle2, hsqpos]
  · have hkey := key j' j h2 h1
    have hd : (1 : ℤ) ≤ (j : ℤ) - (j' : ℤ) := by omega
    have hQle : (Q : ℤ) ≤ ((j : ℤ) - (j' : ℤ)) * (Q : ℤ) := by
      have h := mul_le_mul_of_nonneg_right hd (le_of_lt hQZ)
      simpa using h
    have e : 2 * ((j : ℤ) * (Q : ℤ)) - 2 * ((j' : ℤ) * (Q : ℤ))
        = 2 * (((j : ℤ) - (j' : ℤ)) * (Q : ℤ)) := by ring
    have hQle2 : (Q : ℤ) ≤ (r : ℤ) * r := by nlinarith [hkey, hQle, e]
    nlinarith [hQ2Z, hQle2, hsqpos]

/-- **第 1 级（`j = 0` 的边界现象）**：`j = 0` 时窗口被 `k ≥ 0` 截断，基数可以小于 `r`：
`Q = 50, r = 5` 时 `classWindow 50 5 0` 含于 `{0,1,2}`，故基数 `≤ 3 < 5`。 -/
theorem classWindow_zero_lt : (classWindow 50 5 0).card < 5 := by
  have hsub : classWindow 50 5 0 ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro k hk
    rw [mem_classWindow] at hk
    obtain ⟨hkQ, hineq⟩ := hk
    unfold inClassWindow at hineq
    push_cast at hineq
    have h1 : (2 : ℤ) * (5 * (k : ℤ)) ≤ 25 := (abs_le.mp hineq).2
    have hk' : (k : ℤ) ≤ 2 := by omega
    have hk2 : k ≤ 2 := by exact_mod_cast hk'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : (classWindow 50 5 0).card ≤ 3 := by
    have h := Finset.card_le_card hsub
    have h2 : (({0, 1, 2} : Finset ℕ)).card = 3 := by decide
    omega
  omega

/-! ## 第 2 级：与 `cfWindow` 的关系 -/

/-- **第 2 级（任务书字面形式的反例）**：标度 `2r² ≤ Q` 下
`classWindow Q r j ⊆ cfWindow Q r` **不成立**：
`Q = 18, r = 3, j = 1`，`2·3² = 18 ≤ 18`、`(1,3) = 1`，但
`5 ∈ classWindow 18 3 1`（`|2·3·5 - 2·1·18| = |30-36| = 6 ≤ 9`）
而 `5 ∉ cfWindow 18 3`（`|5/18 - 1/3| = 1/18` 不 `< 1/18`，
`|5/18 - 2/3| = 7/18` 也不 `< 1/18`）。 -/
theorem classWindow_not_subset_cfWindow :
    ∃ (Q r j k : ℕ), 2 * (r * r) ≤ Q ∧ 1 ≤ j ∧ j < r ∧ Nat.Coprime j r ∧
      k ∈ classWindow Q r j ∧ k ∉ ShorBridge.cfWindow Q r := by
  refine ⟨18, 3, 1, 5, by norm_num, by norm_num, by norm_num, by decide, ?_, ?_⟩
  · rw [mem_classWindow]
    refine ⟨by norm_num, ?_⟩
    unfold inClassWindow
    decide
  · rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
    rintro ⟨-, s, hs, hcop, herr⟩
    interval_cases s <;> norm_num at herr

/-- **第 2 级（修正版包含关系）**：在更强标度 `r³ < Q` 下，互素 `j < r` 的类窗口
整体含于 `cfWindow Q r`。

证明：类窗口给 `|2rk - 2jQ| ≤ r²`，即 `|k/Q - j/r| ≤ r/(2Q)`；而
`r³ < Q` 推出 `r/(2Q) < 1/(2r²)`。 -/
theorem classWindow_subset_cfWindow {Q r j : ℕ} (hQ : 0 < Q) (hr : 0 < r)
    (hcop : Nat.Coprime j r) (hj : j < r) (hcube : r ^ 3 < Q) :
    classWindow Q r j ⊆ ShorBridge.cfWindow Q r := by
  intro k hk
  rw [mem_classWindow] at hk
  obtain ⟨hkQ, hineq⟩ := hk
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
  refine ⟨hkQ, j, hj, hcop, ?_⟩
  unfold inClassWindow at hineq
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  -- 整数界转实数：`|r·k - j·Q| ≤ r²/2`
  have hcastR : |2 * ((r * k : ℕ) : ℝ) - 2 * ((j * Q : ℕ) : ℝ)| ≤ ((r * r : ℕ) : ℝ) := by
    exact_mod_cast hineq
  push_cast at hcastR
  have hnumR : |(r : ℝ) * (k : ℝ) - (j : ℝ) * (Q : ℝ)| ≤ (r : ℝ) * (r : ℝ) / 2 := by
    have ha := abs_le.mp hcastR
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2]
  -- 误差表达式
  have hrepr : (k : ℝ) / (Q : ℝ) - (j : ℝ) / (r : ℝ)
      = ((r : ℝ) * (k : ℝ) - (j : ℝ) * (Q : ℝ)) / ((r : ℝ) * (Q : ℝ)) := by
    field_simp
  have hden : (0 : ℝ) < (r : ℝ) * (Q : ℝ) := mul_pos hr' hQ'
  have hkey : |(k : ℝ) / (Q : ℝ) - (j : ℝ) / (r : ℝ)|
      ≤ (r : ℝ) / (2 * (Q : ℝ)) := by
    rw [hrepr, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    have heq : (r : ℝ) / (2 * (Q : ℝ)) * ((r : ℝ) * (Q : ℝ)) = (r : ℝ) * (r : ℝ) / 2 := by
      field_simp
    rw [heq]
    exact hnumR
  -- 严格性
  have hstrict : (r : ℝ) / (2 * (Q : ℝ)) < 1 / (2 * (r : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hcubeR : (r : ℝ) ^ 3 < (Q : ℝ) := by
      have h : ((r ^ 3 : ℕ) : ℝ) < (Q : ℝ) := by exact_mod_cast hcube
      push_cast at h
      exact h
    nlinarith
  exact lt_of_le_of_lt hkey hstrict

/-- **第 2 级（`cfWindow` 的基数下界）**：`2r² ≤ Q` 时 `φ(r) ≤ |cfWindow Q r|`。 -/
theorem cfWindow_card_ge_phi {Q r : ℕ} (hr : 0 < r) (hQ2 : 2 * (r * r) ≤ Q) :
    r.totient ≤ (ShorBridge.cfWindow Q r).card := by
  have hrQ : r ≤ Q := by
    have h1 : r ≤ 2 * (r * r) := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * (2 * r) := Nat.mul_le_mul_left r (by omega)
        _ = 2 * (r * r) := by ring
    omega
  refine ShorBridge.card_cfWindow_ge hr hrQ ?_
  have h : ((2 * (r * r) : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  push_cast at h
  nlinarith

/-- **第 2 级（类窗口的右端代表点）**：`ceilFrac Q r j = ⌈jQ/r⌉` 总落在类窗口 `j` 内
（其余数 `m = r·k - j·Q ∈ [0, r-1]` 给出 `|2rk - 2jQ| = 2m ≤ r²`）。 -/
theorem ceilFrac_mem_classWindow {Q r j : ℕ} (hr : 0 < r) (hj : j < r) (hrQ : r ≤ Q) :
    ShorWindow.ceilFrac Q r j ∈ classWindow Q r j := by
  have hklt := ShorWindow.ceilFrac_lt (Q := Q) (r := r) (j := j) hr hj hrQ
  rw [mem_classWindow]
  refine ⟨hklt, ?_⟩
  unfold inClassWindow
  set m : ℕ := r - 1 - (j * Q + (r - 1)) % r with hm
  have hdec : r * ShorWindow.ceilFrac Q r j = j * Q + m := by
    rw [hm]
    exact ShorWindow.ceilFrac_decomp (Q := Q) (r := r) (j := j) hr
  have hmlt : m < r := by
    rw [hm]
    exact ShorWindow.ceilFrac_rem_lt (Q := Q) (j := j) hr
  have hcast : ((r * ShorWindow.ceilFrac Q r j : ℕ) : ℤ)
      = ((j * Q : ℕ) : ℤ) + (m : ℤ) := by exact_mod_cast hdec
  have hmle : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  have hmR : (m : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hrZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hsq : 2 * (r : ℤ) - 2 ≤ (r : ℤ) * (r : ℤ) := by nlinarith [hrZ]
  rw [show ((r * r : ℕ) : ℤ) = (r : ℤ) * (r : ℤ) by push_cast; ring]
  rw [abs_le]
  constructor
  · nlinarith [hcast, hmle]
  · linarith [hcast, hmR, hsq]

/-- **第 2 级（正确的窗口分离桥）**：对互素的 `j < r`，代表点
`ceilFrac Q r j` 同时属于类窗口 `classWindow Q r j` 与连分数窗口 `cfWindow Q r`
（后者由 `ShorWindow.ceilFrac_mem_cfWindow` 在 `2r² ≤ Q` 下给出）。

因此不同的互素类给出 `φ(r)` 个互不相同、各居其类窗口的可恢复测量值——
这是"窗口分离"的正确用法（不是包含关系）。 -/
theorem classSep_cfWindow_rep {Q r j : ℕ} (hQ : 0 < Q) (hr : 0 < r)
    (hj : j < r) (hrQ : r ≤ Q) (hcop : Nat.Coprime j r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) :
    ShorWindow.ceilFrac Q r j ∈ classWindow Q r j ∧
      ShorWindow.ceilFrac Q r j ∈ ShorBridge.cfWindow Q r :=
  ⟨ceilFrac_mem_classWindow hr hj hrQ,
    ShorWindow.ceilFrac_mem_cfWindow hQ hr hj hcop h2r2⟩

/-! ## 第 3 级：单位根和的近峰值下界与 `cfWindow` 质量下界 -/

/-- `ω_Q^n` 只依赖 `n % Q`。 -/
theorem omegaQ_pow_mod {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    QFTPeak.omegaQ Q ^ n = QFTPeak.omegaQ Q ^ (n % Q) := by
  rw [QFTPeak.omegaQ_pow_eq_exp Q n hQ.ne', QFTPeak.omegaQ_pow_eq_exp Q (n % Q) hQ.ne']
  exact QFTPeak.exp_two_pi_div_eq_exp_mod (Q := Q) (n := n) hQ.ne'

/-- `ω_Q^{t·n} = ω_Q^{t·(n mod Q)}`。 -/
theorem omegaQ_pow_mul_mod {Q : ℕ} (hQ : 0 < Q) (t n : ℕ) :
    QFTPeak.omegaQ Q ^ (t * n) = QFTPeak.omegaQ Q ^ (t * (n % Q)) := by
  rw [omegaQ_pow_mod hQ (t * n), omegaQ_pow_mod hQ (t * (n % Q))]
  congr 1
  exact Nat.ModEq.mul_left t (Nat.mod_modEq n Q).symm

/-- `|sin(Aπ - x)| = |sin x|`（`A` 为自然数）。 -/
theorem abs_sin_nat_mul_pi_sub (A : ℕ) (x : ℝ) :
    |Real.sin ((A : ℝ) * Real.pi - x)| = |Real.sin x| := by
  induction A with
  | zero => simp
  | succ n ih =>
      have e : ((n + 1 : ℕ) : ℝ) * Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi := by
        push_cast
        ring
      rw [e, Real.sin_add_pi, abs_neg, ih]

/-- **几何和的正弦比值公式**（`0 < m < Q`）：
`‖∑_{t<A} ω_Q^{t·m}‖ = |sin(πAm/Q)| / sin(πm/Q)`。 -/
theorem norm_geom_sum_omegaQ_sin {Q A m : ℕ} (hQ : 0 < Q) (hm : 0 < m) (hmQ : m < Q) :
    ‖∑ t ∈ Finset.range A, QFTPeak.omegaQ Q ^ (t * m)‖
      = |Real.sin (Real.pi * ((A * m : ℕ) : ℝ) / (Q : ℝ))|
          / Real.sin (Real.pi * (m : ℝ) / (Q : ℝ)) := by
  set x : ℂ := QFTPeak.omegaQ Q ^ m with hx
  have hx1 : x ≠ 1 := by
    intro h
    have hdvd : Q ∣ m :=
      (QFTPeak.omegaQ_isPrimitiveRoot Q hQ.ne').dvd_of_pow_eq_one m (by rw [hx] at h; exact h)
    have := Nat.le_of_dvd hm hdvd
    omega
  have hsum : (∑ t ∈ Finset.range A, QFTPeak.omegaQ Q ^ (t * m))
      = ∑ t ∈ Finset.range A, x ^ t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hx, ← pow_mul, Nat.mul_comm m t]
  set θ : ℝ := 2 * Real.pi * (m : ℝ) / (Q : ℝ) with hθ
  have hexp : x = Complex.exp (θ * Complex.I) := by
    rw [hx, hθ, QFTPeak.omegaQ_pow_eq_exp Q m hQ.ne']
    try rfl
  have hAexp : x ^ A = Complex.exp (Complex.ofReal ((A : ℝ) * θ) * Complex.I) := by
    rw [hexp]
    exact QFTPeak.exp_mul_I_pow θ A
  have hnum : ‖x ^ A - 1‖ = 2 * |Real.sin (Real.pi * ((A * m : ℕ) : ℝ) / (Q : ℝ))| := by
    rw [hAexp, QFTPeak.norm_exp_mul_I_sub_one]
    have e : ((A : ℝ) * θ) / 2 = Real.pi * ((A * m : ℕ) : ℝ) / (Q : ℝ) := by
      rw [hθ]
      push_cast
      ring
    rw [e]
  have hsdenpos : 0 < Real.sin (Real.pi * (m : ℝ) / (Q : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · positivity
    · rw [div_lt_iff₀ (by positivity)]
      have hmQ' : (m : ℝ) < (Q : ℝ) := by exact_mod_cast hmQ
      nlinarith [Real.pi_pos]
  have hden : ‖x - 1‖ = 2 * Real.sin (Real.pi * (m : ℝ) / (Q : ℝ)) := by
    rw [hexp, QFTPeak.norm_exp_mul_I_sub_one]
    have e : θ / 2 = Real.pi * (m : ℝ) / (Q : ℝ) := by rw [hθ]; ring
    rw [e, abs_of_pos hsdenpos]
  rw [hsum, geom_sum_eq hx1, norm_div, hnum, hden]
  have hne : Real.sin (Real.pi * (m : ℝ) / (Q : ℝ)) ≠ 0 := ne_of_gt hsdenpos
  field_simp

/-- 三角下界：`0 < u ≤ 3/4` 时 `|sin(πu)|` 至少是 `2u`（当 `u ≤ 1/2`）或 `1/2`（当 `u > 1/2`）。 -/
theorem sin_pi_mul_lower {u : ℝ} (hu0 : 0 < u) (hu34 : u ≤ 3 / 4) :
    (if u ≤ 1 / 2 then 2 * u else 1 / 2) ≤ |Real.sin (Real.pi * u)| := by
  split_ifs with h
  · have h1 : |Real.pi * u| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 := Real.mul_abs_le_abs_sin h1
    have h3 : |Real.pi * u| = Real.pi * u := abs_of_nonneg (by positivity)
    rw [h3] at h2
    have h4 : 2 / Real.pi * (Real.pi * u) = 2 * u := by
      field_simp
      try ring
    rw [h4] at h2
    linarith [h2]
  · have hu1 : (1 : ℝ) / 2 ≤ u := le_of_lt (not_le.mp h)
    have hπu : 0 < Real.pi * u := by positivity
    have hπu' : Real.pi * u < Real.pi := by
      have : u < 1 := by linarith
      nlinarith [Real.pi_pos]
    have hpos : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi hπu hπu'
    have h1 : |Real.pi - Real.pi * u| ≤ Real.pi / 2 := by
      rw [abs_of_nonneg]
      · nlinarith [Real.pi_pos]
      · nlinarith [hu34, Real.pi_pos]
    have h2 := Real.mul_abs_le_abs_sin h1
    have h3 : |Real.pi - Real.pi * u| = Real.pi - Real.pi * u :=
      abs_of_nonneg (by nlinarith [hu34, Real.pi_pos])
    rw [h3] at h2
    have h5 : 2 / Real.pi * (Real.pi - Real.pi * u) = 2 * (1 - u) := by
      field_simp
      try ring
    rw [h5] at h2
    have h0 : 0 < Real.pi - Real.pi * u := by nlinarith [hu34, Real.pi_pos]
    have h1' : Real.pi - Real.pi * u < Real.pi := by nlinarith [hu1, Real.pi_pos]
    have hpos2 : 0 < Real.sin (Real.pi - Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi h0 h1'
    rw [abs_of_pos hpos2] at h2
    have h4 : |Real.sin (Real.pi * u)| = Real.sin (Real.pi - Real.pi * u) := by
      rw [abs_of_pos hpos, Real.sin_pi_sub]
    rw [h4]
    nlinarith [h2, hu34]

/-- **`A ≥ ⌊Q/r⌋`、`2r² ≤ Q` 时 `Q ≤ 2·A·r`**（第 3 级近峰值下界的算术准备）。 -/
theorem Q_le_two_mul_A_mul_r {Q r A : ℕ} (hr : 0 < r) (hQ2 : 2 * (r * r) ≤ Q)
    (hAlo : Q / r ≤ A) : (Q : ℝ) ≤ 2 * (A : ℝ) * (r : ℝ) := by
  have hQpos : 0 < Q := by
    have h2 : 0 < 2 * (r * r) := by positivity
    omega
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrQ : r ≤ Q := by
    have h1 : r ≤ 2 * (r * r) := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * (2 * r) := Nat.mul_le_mul_left r (by omega)
        _ = 2 * (r * r) := by ring
    omega
  have hrQ2 : 2 * (r : ℝ) ≤ (Q : ℝ) := by
    have h : ((2 * (r * r) : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    push_cast at h
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hdm : r * (Q / r) + Q % r = Q := Nat.div_add_mod Q r
  have hmodlt : Q % r < r := Nat.mod_lt Q hr
  have hcast : ((Q / r : ℕ) : ℝ) * (r : ℝ) = (Q : ℝ) - ((Q % r : ℕ) : ℝ) := by
    have h : ((r * (Q / r) + Q % r : ℕ) : ℝ) = (Q : ℝ) := by rw [hdm]
    push_cast at h
    linarith
  have hmodR : ((Q % r : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
    have h : Q % r ≤ r - 1 := Nat.le_sub_one_of_lt hmodlt
    have h' : ((Q % r : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have h2 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      have h1 : (1 : ℕ) ≤ r := by omega
      have := Nat.cast_sub (R := ℝ) h1
      simpa using this
    linarith
  have hAle : ((Q / r : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAlo
  have hstep : ((Q / r : ℕ) : ℝ) * (r : ℝ) ≤ (A : ℝ) * (r : ℝ) := by nlinarith
  nlinarith [hcast, hstep, hmodR, hrQ2]

/-- **四舍五入点的模剩余**：`k = nearestK Q r s` 满足
`min ((r·k) mod Q) (Q - (r·k) mod Q) ≤ r/2`（即 `r·k` 与某个 `Q` 的倍数相差
不超过 `r/2`）。 -/
theorem nearestK_mod_min {Q r s : ℕ} (hr : 0 < r) (hrQ : r ≤ Q) :
    ((r * ShorBridge.nearestK Q r s) % Q) ≤ r / 2 ∨
      Q - ((r * ShorBridge.nearestK Q r s) % Q) ≤ r / 2 := by
  have hQ : 0 < Q := lt_of_lt_of_le hr hrQ
  have hN : r * ShorBridge.nearestK Q r s + (s * Q + r / 2) % r = s * Q + r / 2 := by
    unfold ShorBridge.nearestK
    exact Nat.div_add_mod _ _
  set t : ℕ := (s * Q + r / 2) % r with ht
  have htlt : t < r := Nat.mod_lt _ hr
  by_cases hcase : t ≤ r / 2
  · have hk : r * ShorBridge.nearestK Q r s = s * Q + (r / 2 - t) := by omega
    have he : r / 2 - t < Q := by omega
    have hm : (r * ShorBridge.nearestK Q r s) % Q = r / 2 - t := by
      rw [hk, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
    rw [hm]
    omega
  · have hfpos : 0 < t - r / 2 := by omega
    have hk : r * ShorBridge.nearestK Q r s + (t - r / 2) = s * Q := by omega
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h
        simp at hk
        omega
      · exact h
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have hk' : r * ShorBridge.nearestK Q r (s' + 1) = s' * Q + (Q - (t - r / 2)) := by
      have hs' : (s' + 1) * Q = s' * Q + Q := by rw [Nat.succ_mul]
      omega
    have hlt : Q - (t - r / 2) < Q := by omega
    have hm : (r * ShorBridge.nearestK Q r (s' + 1)) % Q = Q - (t - r / 2) := by
      rw [hk', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hm]
    right
    have hle : t - r / 2 ≤ r / 2 := by omega
    omega

/-- **第 3 级核心（近峰值 Dirichlet 下界）**：若纤维长度 `A ∈ [⌊Q/r⌋, ⌊Q/r⌋+1]`，
`k < Q` 且 `(r·k) mod Q` 距 `0` 或 `Q` 不超过 `r/2`（`nearestK` 点满足），则
`‖∑_{t<A} ω_Q^{t·r·k}‖ ≥ Q/(π·r)`。 -/
theorem qftInner_norm_lower {Q r A k : ℕ} (hr : 0 < r) (hQ2 : 2 * (r * r) ≤ Q)
    (hAlo : Q / r ≤ A) (hAhi : A ≤ Q / r + 1) (hk : k < Q)
    (hmin : ((r * k) % Q) ≤ r / 2 ∨ Q - ((r * k) % Q) ≤ r / 2) :
    (Q : ℝ) / (Real.pi * (r : ℝ)) ≤ ‖AmpBridge.qftInner A r Q k‖ := by
  have hQ : 0 < Q := by
    have h2 : 0 < 2 * (r * r) := by positivity
    omega
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hrQ : r ≤ Q := by
    have h1 : r ≤ 2 * (r * r) := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * (2 * r) := Nat.mul_le_mul_left r (by omega)
        _ = 2 * (r * r) := by ring
    omega
  set m : ℕ := (r * k) % Q with hm
  have hmQ : m < Q := Nat.mod_lt _ hQ
  have hqft : AmpBridge.qftInner A r Q k
      = ∑ t ∈ Finset.range A, QFTPeak.omegaQ Q ^ (t * m) := by
    rw [AmpBridge.qftInner]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hm]
    exact omegaQ_pow_mul_mod hQ t (r * k)
  rw [hqft]
  have h2Ar : (Q : ℝ) ≤ 2 * (A : ℝ) * (r : ℝ) := Q_le_two_mul_A_mul_r hr hQ2 hAlo
  by_cases hm0 : m = 0
  · -- 精确峰值：和 = A
    rw [hm0]
    have hsum0 : (∑ t ∈ Finset.range A, QFTPeak.omegaQ Q ^ (t * 0)) = (A : ℂ) := by
      simp
    rw [hsum0, Complex.norm_natCast]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi * (r : ℝ))]
    nlinarith [h2Ar, Real.pi_gt_three]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    rw [norm_geom_sum_omegaQ_sin hQ hmpos hmQ]
    -- 化到 `m' = min m (Q - m)`
    set m' : ℕ := if m ≤ r / 2 then m else Q - m with hm'def
    have hm'le : m' ≤ r / 2 := by
      rw [hm'def]
      split_ifs with h
      · exact h
      · exact hmin.resolve_left h
    have hm'pos : 0 < m' := by
      rw [hm'def]
      split_ifs with h
      · exact hmpos
      · omega
    have hm'lt : m' < Q := by
      rcases Nat.eq_zero_or_pos (r / 2) with h0 | hpos
      · omega
      · have hdm := Nat.div_add_mod r 2
        have hlt : r / 2 < r := by omega
        omega
    have hmm : m' = m ∨ m' = Q - m := by
      rw [hm'def]
      split_ifs with h
      · exact Or.inl rfl
      · exact Or.inr rfl
    -- 分子化简
    have hnum_eq : |Real.sin (Real.pi * ((A * m : ℕ) : ℝ) / (Q : ℝ))|
        = |Real.sin (Real.pi * ((A * m' : ℕ) : ℝ) / (Q : ℝ))| := by
      rcases hmm with h | h
      · rw [h]
      · have hAm : ((A * m : ℕ) : ℝ) = (A : ℝ) * (Q : ℝ) - ((A * m' : ℕ) : ℝ) := by
          have h1 : A * m + A * m' = A * Q := by
            rw [← Nat.mul_add]
            congr 1
            rw [h]
            exact Nat.add_sub_cancel' (le_of_lt hmQ)
          have hc : ((A * m : ℕ) : ℝ) + ((A * m' : ℕ) : ℝ) = ((A * Q : ℕ) : ℝ) := by
            rw [← Nat.cast_add, h1]
          push_cast at hc ⊢
          linarith
        have hstep : Real.pi * ((A * m : ℕ) : ℝ) / (Q : ℝ)
            = (A : ℝ) * Real.pi - Real.pi * ((A * m' : ℕ) : ℝ) / (Q : ℝ) := by
          rw [hAm]
          field_simp
          try ring
        rw [hstep]
        exact abs_sin_nat_mul_pi_sub A (Real.pi * ((A * m' : ℕ) : ℝ) / (Q : ℝ))
    have hden_eq : Real.sin (Real.pi * (m : ℝ) / (Q : ℝ))
        = Real.sin (Real.pi * (m' : ℝ) / (Q : ℝ)) := by
      rcases hmm with h | h
      · rw [h]
      · have hmmadd : m + m' = Q := by
          rw [h]
          exact Nat.add_sub_cancel' (le_of_lt hmQ)
        have hmR : (m : ℝ) = (Q : ℝ) - (m' : ℝ) := by
          have hc : ((m + m' : ℕ) : ℝ) = (Q : ℝ) := by rw [hmmadd]
          push_cast at hc
          linarith
        have e : Real.pi * (m : ℝ) / (Q : ℝ) = Real.pi - Real.pi * (m' : ℝ) / (Q : ℝ) := by
          rw [hmR]
          field_simp
          try ring
        rw [e, Real.sin_pi_sub]
    rw [hnum_eq, hden_eq]
    -- 记 `u = A·m'/Q`，`m'` 的各种界
    set u : ℝ := (A : ℝ) * (m' : ℝ) / (Q : ℝ) with hudef
    have hm'0R : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'pos
    have hQrpos : 0 < Q / r := Nat.div_pos hrQ hr
    have hApos : 0 < A := lt_of_lt_of_le hQrpos hAlo
    have hAposR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
    have hu0 : 0 < u := by
      rw [hudef]
      exact div_pos (mul_pos hAposR hm'0R) hQposR
    have hu34 : u ≤ 3 / 4 := by
      rw [hudef]
      have hAhiR : (A : ℝ) ≤ (Q : ℝ) / (r : ℝ) + 1 := by
        have h1 : (A : ℝ) ≤ ((Q / r : ℕ) : ℝ) + 1 := by exact_mod_cast hAhi
        have h2 : ((Q / r : ℕ) : ℝ) ≤ (Q : ℝ) / (r : ℝ) := Nat.cast_div_le
        linarith
      have hm'R : (m' : ℝ) ≤ (r : ℝ) / 2 := by
        have h1 : m' ≤ r / 2 := hm'le
        have h2 : ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) / 2 := Nat.cast_div_le
        have h3 : (m' : ℝ) ≤ ((r / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hstep1 : (A : ℝ) * (m' : ℝ) ≤ ((Q : ℝ) / (r : ℝ) + 1) * ((r : ℝ) / 2) := by
        apply mul_le_mul hAhiR hm'R (by positivity) (by positivity)
      have hstep2 : ((Q : ℝ) / (r : ℝ) + 1) * ((r : ℝ) / 2) / (Q : ℝ)
          = 1 / 2 + (r : ℝ) / (2 * (Q : ℝ)) := by
        field_simp
        try ring
      have hstep3 : (r : ℝ) / (2 * (Q : ℝ)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        have h2r : 2 * (r : ℝ) ≤ (Q : ℝ) := by
          have h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ) := by
            have h : ((2 * (r * r) : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
            push_cast at h
            nlinarith
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          nlinarith
        nlinarith
      calc u = (A : ℝ) * (m' : ℝ) / (Q : ℝ) := hudef
        _ ≤ ((Q : ℝ) / (r : ℝ) + 1) * ((r : ℝ) / 2) / (Q : ℝ) :=
            div_le_div_of_nonneg_right hstep1 (le_of_lt hQposR)
        _ = 1 / 2 + (r : ℝ) / (2 * (Q : ℝ)) := hstep2
        _ ≤ 3 / 4 := by linarith
    -- 分母：`0 < sin(πm'/Q) ≤ πm'/Q`
    have hsden_pos : 0 < Real.sin (Real.pi * (m' : ℝ) / (Q : ℝ)) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ hQposR]
      have hm'ltR : (m' : ℝ) < (Q : ℝ) := by exact_mod_cast hm'lt
      nlinarith [Real.pi_pos]
    have hsden_le : Real.sin (Real.pi * (m' : ℝ) / (Q : ℝ))
        ≤ Real.pi * (m' : ℝ) / (Q : ℝ) := by
      have := Real.sin_le (show 0 ≤ Real.pi * (m' : ℝ) / (Q : ℝ) by positivity)
      exact this
    -- 两个常数界
    have hm'R2 : (m' : ℝ) ≤ (r : ℝ) / 2 := by
      have h1 : m' ≤ r / 2 := hm'le
      have h2 : ((r / 2 : ℕ) : ℝ) ≤ (r : ℝ) / 2 := Nat.cast_div_le
      have h3 : (m' : ℝ) ≤ ((r / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hQbound1 : (Q : ℝ) / (Real.pi * (r : ℝ)) ≤ 2 * (A : ℝ) / Real.pi := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hπpos : (0 : ℝ) < Real.pi := Real.pi_pos
      have := mul_le_mul_of_nonneg_right h2Ar (le_of_lt hπpos)
      nlinarith [this]
    have hQbound2 : (Q : ℝ) / (Real.pi * (r : ℝ))
        ≤ (Q : ℝ) / (2 * Real.pi * (m' : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hπpos : (0 : ℝ) < Real.pi := Real.pi_pos
      have hmm2 : (2 * Real.pi * (Q : ℝ)) * (m' : ℝ)
          ≤ (2 * Real.pi * (Q : ℝ)) * ((r : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hm'R2 (by positivity)
      nlinarith [hmm2]
    -- 三角下界 + 相除
    have hsinlow := sin_pi_mul_lower hu0 hu34
    have hcnonneg : (0 : ℝ) ≤ (if u ≤ 1 / 2 then 2 * u else 1 / 2) := by
      split_ifs with h
      · positivity
      · norm_num
    have hcK : (Q : ℝ) / (Real.pi * (r : ℝ))
        ≤ (if u ≤ 1 / 2 then 2 * u else 1 / 2)
            / (Real.pi * (m' : ℝ) / (Q : ℝ)) := by
      split_ifs with h
      · have he : (2 * u) / (Real.pi * (m' : ℝ) / (Q : ℝ)) = 2 * (A : ℝ) / Real.pi := by
          rw [hudef]
          field_simp
          try ring
        rw [he]
        exact hQbound1
      · have he : ((1 : ℝ) / 2) / (Real.pi * (m' : ℝ) / (Q : ℝ))
            = (Q : ℝ) / (2 * Real.pi * (m' : ℝ)) := by
          field_simp
          try ring
        rw [he]
        exact hQbound2
    have hnum_nonneg : (0 : ℝ) ≤ |Real.sin (Real.pi * u)| := abs_nonneg _
    have hKK : (if u ≤ 1 / 2 then 2 * u else 1 / 2)
        / (Real.pi * (m' : ℝ) / (Q : ℝ))
        ≤ |Real.sin (Real.pi * u)|
            / Real.sin (Real.pi * (m' : ℝ) / (Q : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) hsden_pos]
      have h1 : (if u ≤ 1 / 2 then 2 * u else 1 / 2)
            * Real.sin (Real.pi * (m' : ℝ) / (Q : ℝ))
          ≤ (if u ≤ 1 / 2 then 2 * u else 1 / 2)
            * (Real.pi * (m' : ℝ) / (Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hsden_le hcnonneg
      have h2 : (if u ≤ 1 / 2 then 2 * u else 1 / 2)
            * (Real.pi * (m' : ℝ) / (Q : ℝ))
          ≤ |Real.sin (Real.pi * u)| * (Real.pi * (m' : ℝ) / (Q : ℝ)) := by
        apply mul_le_mul_of_nonneg_right hsinlow (by positivity)
      linarith
    -- 目标中的 `sin(π·A·m'/Q) = sin(πu)` 与 `sin(πm'/Q)` 已对齐
    have harg : Real.pi * ((A * m' : ℕ) : ℝ) / (Q : ℝ) = Real.pi * u := by
      rw [hudef]
      push_cast
      ring
    rw [harg]
    exact le_trans hcK hKK

/-! ## 第 3 级：`measProb` 的逐点下界与主定理 -/

/-- **第 3 级（`measProb` 在类代表点上的下界）**：`k = nearestK Q r s`（`s < r`）在
`2r² ≤ Q` 时满足 `measProb ψ3' k ≥ 1/(π²r)`。

证明：`AmpGeneral.measProb_eq_sum_fibers_qftAmpR` 给出
`measProb = (1/Q)·∑_j card_j·‖qftAmpR card_j r Q k‖²`；对每个非空纤维
`card_j ∈ [⌊Q/r⌋, ⌊Q/r⌋+1]`，`qftInner_norm_lower` 给
`‖qftInner card_j r Q k‖ ≥ Q/(πr)`，故该纤维贡献
`‖qftInner‖²/Q² ≥ 1/(π²r²)`；非空纤维共 `r` 个，合计 `r/(π²r²) = 1/(π²r)`。 -/
theorem measProb_ge_of_nearestK (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) {s : ℕ}
    (hs : s < orderOf a) :
    (1 : ℝ) / (Real.pi ^ 2 * (orderOf a : ℝ))
      ≤ CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a)
          (ShorBridge.nearestK (2 ^ n) (orderOf a) s) := by
  classical
  have hQ : 0 < 2 ^ n := by positivity
  have hQn : (((2 ^ n : ℕ)) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have hQposR : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrQ : orderOf a ≤ 2 ^ n := by
    have h1 : orderOf a ≤ 2 * (orderOf a * orderOf a) := by
      calc orderOf a = orderOf a * 1 := (mul_one _).symm
        _ ≤ orderOf a * (2 * orderOf a) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (orderOf a * orderOf a) := by ring
    omega
  have hklt : ShorBridge.nearestK (2 ^ n) (orderOf a) s < 2 ^ n :=
    ShorBridge.nearestK_lt hr hs hrQ
  rw [CircuitEnd.measProbNat_of_lt n N _ hklt]
  rw [AmpGeneral.measProb_eq_sum_fibers_qftAmpR]
  set S : Finset (ZMod N) :=
    Finset.univ.filter (fun j : ZMod N => (AmpBridge.fiber a (2 ^ n) j).Nonempty) with hS
  have hScard : S.card = orderOf a := AmpConst.card_nonempty_fibers a hrQ
  -- 每个非空纤维的下界
  have hper : ∀ j ∈ S,
      ((2 ^ n : ℝ)) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ) ^ 2)
        ≤ Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
            (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)) := by
    intro j hj
    have hne : (AmpBridge.fiber a (2 ^ n) j).Nonempty := by
      rw [hS] at hj
      exact (Finset.mem_filter.mp hj).2
    have hb := AmpGeneral.fiber_card_bounds a (2 ^ n) j hne
    have hmin := nearestK_mod_min (Q := 2 ^ n) (r := orderOf a) (s := s) hr hrQ
    have hlow := qftInner_norm_lower (Q := 2 ^ n) (r := orderOf a)
      (A := (AmpBridge.fiber a (2 ^ n) j).card)
      (k := ShorBridge.nearestK (2 ^ n) (orderOf a) s) hr h2r2 hb.1 hb.2 hklt hmin
    rw [hQn] at hlow
    rw [Complex.normSq_eq_norm_sq]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ n / (Real.pi * (orderOf a : ℝ)) := by positivity
    have hpow := pow_le_pow_left₀ hnn hlow 2
    have heq : ((2 : ℝ) ^ n / (Real.pi * (orderOf a : ℝ))) ^ 2
        = ((2 : ℝ) ^ n) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ) ^ 2) := by
      rw [div_pow, mul_pow]
    rw [heq] at hpow
    exact hpow
  -- 空纤维贡献为 0
  have hzero : ∀ j : ZMod N, j ∉ S →
      Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
          (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)) = 0 := by
    intro j hj
    have hne : ¬ (AmpBridge.fiber a (2 ^ n) j).Nonempty := by
      intro h
      exact hj (by rw [hS]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    have hempty : AmpBridge.fiber a (2 ^ n) j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hempty, Finset.card_empty]
    simp [AmpGeneral.qftInner_zero]
  have hsum_eq : (∑ j : ZMod N,
      Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
        (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)))
      = ∑ j ∈ S, Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
        (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)) :=
    (Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => hzero j hj)).symm
  -- 每项转化为 `card_j·‖qftAmpR‖²`，并求总下界
  have hconv : ∀ j : ZMod N,
      (((AmpBridge.fiber a (2 ^ n) j).card : ℕ) : ℝ)
          * ‖QFTPeak.qftAmpR ((AmpBridge.fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n)
              (ShorBridge.nearestK (2 ^ n) (orderOf a) s)‖ ^ 2
        = Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
            (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)) / (2 : ℝ) ^ n := by
    intro j
    have h := AmpGeneral.normSq_qftInner_eq_card_mul ((AmpBridge.fiber a (2 ^ n) j).card)
      (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s) hQ
    rw [Complex.normSq_eq_norm_sq] at h
    have h' : ‖AmpBridge.qftInner ((AmpBridge.fiber a (2 ^ n) j).card)
        (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)‖ ^ 2
        = (((AmpBridge.fiber a (2 ^ n) j).card : ℕ) : ℝ) * (2 : ℝ) ^ n
            * ‖QFTPeak.qftAmpR ((AmpBridge.fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n)
                (ShorBridge.nearestK (2 ^ n) (orderOf a) s)‖ ^ 2 := by
      rw [h]
      have hc : ((((AmpBridge.fiber a (2 ^ n) j).card * 2 ^ n : ℕ)) : ℝ)
          = (((AmpBridge.fiber a (2 ^ n) j).card : ℕ) : ℝ) * (2 : ℝ) ^ n := by
        push_cast
        try ring
      rw [hc]
    rw [Complex.normSq_eq_norm_sq, eq_div_iff (ne_of_gt hQposR), h']
    ring
  have hSle : (S.card : ℝ) * (((2 ^ n : ℝ)) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ) ^ 2))
      ≤ ∑ j ∈ S, Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
          (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)) := by
    calc (S.card : ℝ) * (((2 ^ n : ℝ)) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ) ^ 2))
        = ∑ _j ∈ S, (((2 ^ n : ℝ)) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
            (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)) :=
          Finset.sum_le_sum hper
  -- 汇总
  have hsum_ge : ((2 ^ n : ℝ)) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ))
      ≤ ∑ j : ZMod N, Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
          (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s)) := by
    rw [hsum_eq]
    have hcard : (S.card : ℝ) = (orderOf a : ℝ) := by rw [hScard]
    have heq : (S.card : ℝ) * (((2 ^ n : ℝ)) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ) ^ 2))
        = ((2 ^ n : ℝ)) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ)) := by
      rw [hcard]
      field_simp
      try ring
    rw [← heq]
    exact hSle
  -- 目标写成 `(1/Q²)·∑`
  have hsum_conv : (∑ j : ZMod N, (((AmpBridge.fiber a (2 ^ n) j).card : ℕ) : ℝ)
        * ‖QFTPeak.qftAmpR ((AmpBridge.fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n)
            (ShorBridge.nearestK (2 ^ n) (orderOf a) s)‖ ^ 2)
      = (∑ j : ZMod N, Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
            (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s))) / (2 : ℝ) ^ n := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => hconv j
  rw [hsum_conv, hQn]
  -- `1/(π²r) = (1/Q²)·(Q²/(π²r))`
  have hmain := mul_le_mul_of_nonneg_left hsum_ge
    (show (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹ by positivity)
  have heq2 : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹
        * (((2 : ℝ) ^ n) ^ 2 / (Real.pi ^ 2 * (orderOf a : ℝ)))
      = 1 / (Real.pi ^ 2 * (orderOf a : ℝ)) := by
    field_simp
    try ring
  rw [← heq2]
  have hgoal : ((2 : ℝ) ^ n)⁻¹
        * ((∑ j : ZMod N, Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
            (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s))) / (2 : ℝ) ^ n)
      = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n)⁻¹
          * (∑ j : ZMod N, Complex.normSq (AmpBridge.qftInner (AmpBridge.fiber a (2 ^ n) j).card
              (orderOf a) (2 ^ n) (ShorBridge.nearestK (2 ^ n) (orderOf a) s))) := by
    rw [div_eq_mul_inv]
    ring
  rw [hgoal]
  exact hmain

/-- **第 3 级主定理（`cfWindow` 质量下界，无条件形式）**：
`Q = 2^n`、`0 < r = orderOf a`、`2r² ≤ Q` 时
`(φ(r)/r)·(1/(3π²)) ≤ ∑_{k ∈ cfWindow Q r} measProb ψ3' k`。

证明见文件头：`φ(r)` 个互素的类代表点 `nearestK Q r s` 全部落在 `cfWindow` 中
且互不相同（`ShorBridge.image_nearestK_subset_cfWindow`、`nearestK_injective`），
每点质量 `≥ 1/(π²r)`（`measProb_ge_of_nearestK`），求和即得。 -/
theorem cfWindow_mass_ge_scaled (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / (3 * Real.pi ^ 2))
      ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k := by
  classical
  have hQ : 0 < 2 ^ n := by positivity
  have hQposR : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hQ
  have hrQ : orderOf a ≤ 2 ^ n := by
    have h1 : orderOf a ≤ 2 * (orderOf a * orderOf a) := by
      calc orderOf a = orderOf a * 1 := (mul_one _).symm
        _ ≤ orderOf a * (2 * orderOf a) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (orderOf a * orderOf a) := by ring
    omega
  have hW : 2 * ((orderOf a : ℝ)) ^ 2 ≤ (((2 ^ n : ℕ)) : ℝ) := by
    have h : ((2 * (orderOf a * orderOf a) : ℕ) : ℝ) ≤ (((2 ^ n : ℕ)) : ℝ) := by
      exact_mod_cast h2r2
    have h' : ((2 * (orderOf a * orderOf a) : ℕ) : ℝ) = 2 * ((orderOf a : ℝ)) ^ 2 := by
      push_cast
      ring
    rw [h'] at h
    exact h
  set S : Finset ℕ :=
    (ShorBridge.coprimeResidues (orderOf a)).image (ShorBridge.nearestK (2 ^ n) (orderOf a))
    with hSdef
  have hSsub : S ⊆ ShorBridge.cfWindow (2 ^ n) (orderOf a) :=
    ShorBridge.image_nearestK_subset_cfWindow hr hrQ hW
  have hScard : S.card = (orderOf a).totient := ShorBridge.card_image_nearestK hr hrQ
  have hpoint : ∀ k ∈ S, (1 : ℝ) / (Real.pi ^ 2 * (orderOf a : ℝ))
      ≤ CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k := by
    intro k hk
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
    have hsr : s < orderOf a := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    exact measProb_ge_of_nearestK n N a hr h2r2 hsr
  have hsumS : (S.card : ℝ) * (1 / (Real.pi ^ 2 * (orderOf a : ℝ)))
      ≤ ∑ k ∈ S, CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k := by
    calc (S.card : ℝ) * (1 / (Real.pi ^ 2 * (orderOf a : ℝ)))
        = ∑ _k ∈ S, (1 / (Real.pi ^ 2 * (orderOf a : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k :=
          Finset.sum_le_sum hpoint
  have hmono : ∑ k ∈ S, CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k
      ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k :=
    Finset.sum_le_sum_of_subset_of_nonneg hSsub
      (fun k _ _ => CircuitEnd.measProbNat_nonneg n N _ k)
  have hconst : ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / (3 * Real.pi ^ 2))
      ≤ (S.card : ℝ) * (1 / (Real.pi ^ 2 * (orderOf a : ℝ))) := by
    have hφ0 : (0 : ℝ) ≤ ((orderOf a).totient : ℝ) := Nat.cast_nonneg _
    have hcard : (S.card : ℝ) = ((orderOf a).totient : ℝ) := by rw [hScard]
    rw [hcard]
    have hstep : (1 : ℝ) / (3 * Real.pi ^ 2) ≤ 1 / Real.pi ^ 2 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [Real.pi_gt_three]
    have hr0 : ((orderOf a : ℝ)) ≠ 0 := by positivity
    calc ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / (3 * Real.pi ^ 2))
        ≤ ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / Real.pi ^ 2) := by
          apply mul_le_mul_of_nonneg_left hstep
          positivity
      _ = ((orderOf a).totient : ℝ) * (1 / (Real.pi ^ 2 * (orderOf a : ℝ))) := by
          field_simp
          try ring
  exact le_trans hconst (le_trans hsumS hmono)

/-! ## 非空洞性实例（机检：主定理的假设可满足、结论非空洞） -/

/-- **非空洞性实例**：`a = 1`（故 `orderOf a = 1`）、任意 `n ≥ 1` 时
`cfWindow_mass_ge_scaled` 的全部假设可满足（`2·1² = 2 ≤ 2^n`），
故 `cfWindow (2^n) 1` 上的质量下界 `≥ (φ(1)/1)·(1/(3π²)) = 1/(3π²)` 非空洞。 -/
example (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (ha : a = 1) (hn : 1 ≤ n) :
    ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / (3 * Real.pi ^ 2))
      ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k := by
  have hr : 0 < orderOf a := by rw [ha]; simp
  have h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n := by
    rw [ha]
    simp only [orderOf_one, mul_one]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact cfWindow_mass_ge_scaled n N a hr h2r2

/-! ## 公理依赖检查（`#print axioms`） -/

#print axioms classWindow_card
#print axioms classWindow_disjoint
#print axioms classWindow_not_subset_cfWindow
#print axioms classWindow_subset_cfWindow
#print axioms cfWindow_card_ge_phi
#print axioms classSep_cfWindow_rep
#print axioms norm_geom_sum_omegaQ_sin
#print axioms qftInner_norm_lower
#print axioms measProb_ge_of_nearestK
#print axioms cfWindow_mass_ge_scaled

end

end ShorSep
end QC
