/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.AmpGeneral
import QC.ShorWindowGeneral

/-!
# QC, Part AmpConstant: 一般 `r` 的窗口质量常数下界（逐纤维估计 + 窗口取交 + 算术下界）

本模块把 `QC.AmpGeneral` 中"一般 `r`（不假设 `r ∣ Q`）"的**精确分解**
`measProb ψ3' k = (1/Q)·∑_j card_j·‖qftAmpR (card_j) r Q k‖²`
与 `QC.QFTPeakGeneral` 的**逐长度 Dirichlet 下界**
（`angleWindow_prob_ge`、`angleWindow_card_ge`）组装起来，得到一般 `r` 的
**窗口质量常数下界**。三步骤为：

1. **逐纤维估计**（第 2 级）：对每个非空纤维 `j`，在其长度窗口
   `angleWindow (card_j) Q r` 内每点 `‖qftAmpR (card_j) r Q k‖² ≥ 4·card_j/(π²Q)`；
2. **取窗口交集**（第 1 级）：一般情形下 `card_j ∈ {⌊Q/r⌋, ⌊Q/r⌋+1}`
   （`AmpGeneral.fiber_card_bounds`），窗口关于 `A` 反单调
   （`angleWindow_antitone`），故所有纤维窗口的**交**是
   **最大长度** `⌊Q/r⌋+1` 的窗口；它严格小于（含于）任务书所写的
   `angleWindow (Q/r) Q r`；
3. **算术下界**（第 3 级）：非空纤维数 `= r`、每个非空纤维 `card_j ≥ ⌊Q/r⌋ ≥ Q/(2r)`
   （用 `2r ≤ Q`），故 `∑_j card_j² ≥ Q²/(4r)`（`sum_card_sq_ge`）；
   再配上窗口基数 `|angleWindow (Q/r+1) Q r| ≥ Q/(2(⌊Q/r⌋+1)) ≥ r/3`
   得全窗口质量常数下界。

## 主结论（全部机检）

* `fiber_prob_ge` / `fiber_prob_ge_card`：逐纤维下界；
* `measProb_ge_sum_card_sq`：`(1/Q)·∑_j card_j·(4·card_j/(π²Q)) ≤ measProb ψ3' k`；
* `sum_card_sq_ge`：`∑_j card_j² ≥ Q²/(4r)`；
* `measProb_ge_inv_pi_sq_mul`：窗口内逐点 `measProb ψ3' k ≥ 1/(π²r)`；
* **`window_mass_ge_constant_sharp`**：`1/(3π²) ≤ ∑_{k∈angleWindow (Q/r+1) Q r} measProb ψ3' k`；
* **`window_mass_ge_constant`（主定理，任务书字面窗口与常数）**：
  `0 < r`、`2r ≤ Q`、`Q = 2^n` 下
  `1/(2π³) ≤ ∑_{k∈angleWindow (Q/r) Q r} measProb ψ3' k`。

（求和写在 `Finset ℕ` 上，故用 `CircuitEnd.measProbNat`（`k < Q` 时就是
`measProb ψ3' ⟨k, ·⟩`，见 `measProbNat_of_lt`），与项目里 `windowMass` 的记号一致。）

## 如实修正（与任务书的差异）

1. **公共窗口不是 `angleWindow (Q/r) Q r`，而是 `angleWindow (Q/r+1) Q r`**。
   任务书的 `mem_common_window` 写的是"若 `A_min ≤ A_j` 且 `k ∈ angleWindow A_min`，
   则 `k ∈ angleWindow A_j`"——方向反了：窗口关于 `A` **反单调**（`A` 越大窗口越小），
   所以由 `A_j ≤ A_max` 才能从"`k` 在大窗口 `W(A_max)`"推出"`k ∈ W(A_j)`"。
   一般情形下存在长度 `⌊Q/r⌋+1` 的纤维（`fiber_exists_card_div_add_one`），
   故交集恰为 `angleWindow (Q/r+1) Q r`，而不是更大的 `angleWindow (Q/r) Q r`。
   本文件把 `mem_common_window` 机检为**正确方向**的版本，并用
   `common_window` 机检交集的**精确等式**（`r ∣ Q` 时为 `W(Q/r)`，否则为 `W(Q/r+1)`）。
2. **逐纤维下界的窗口同理**：`fiber_prob_ge` 的假设窗口修正为 `angleWindow (Q/r+1) Q r`。
   在任务书原假设 `k ∈ angleWindow (Q/r) Q r` 下，长度 `⌊Q/r⌋+1` 的纤维的
   Jordan 条件可能失效，断言一般不成立。
3. **常数**：任务书写 `1/(2π³)`。本文件实际证到的是**更强的** `1/(3π²)`
   （在修正后的公共窗口上），而 `1/(3π²) ≥ 1/(2π³)`，故任务书的常数作为推论成立。
   任务书常数 `1/(2π³)` 来源于用 `|W| ≥ Q/(2πA)`（`peakWindow` 的基数常数）配合
   `A = Q/r` 得到 `r/(2π)`，再乘以 `1/(π²r)`；这里 `angleWindow_card_ge` 给出的是
   更强的 `|W| ≥ Q/(2A)`，且逐点下界可取 `1/(π²r)`，故常数提高到 `1/(3π²)`
   （差一个 `π` 因子和 `Q ≥ 2r` 带来的 `3`）。
4. **第 4 级（诚实边界）**：本文件给的是**全窗口**（所有峰值，不限于互素 `j`）的
   常数下界，**不是** `cfWindow`（连分数可恢复窗口）上的质量下界。后者还需要
   **窗口分离**：全窗口与 `cfWindow` 是两类不同的集合，机检反例
   `cfWindow_not_subset_angleWindow`（`Q = 1024, r = 3`：`cfWindow 1024 3`
   含 `k = 341`，但 `341 ∉ angleWindow 342 1024 3`）说明
   "`cfWindow ⊆ 全窗口`"**不是**自动成立的；另 `fullwindow_not_subset_cfWindow`
   说明全窗口也**不**含于 `cfWindow`（`0` 在全窗口中但不在 `cfWindow` 中，`r ≥ 2`）。
   在显式的**窗口分离假设**下（`cfWindow ⊆ 全窗口` 与 `φ(r) ≤ |cfWindow|`，
   后者在 `2r² ≤ Q` 时由 `ShorBridge.card_cfWindow_ge` 给出），
   `cfWindow` 质量 `≥ (φ(r)/r)·(1/π²)`，从而也 `≥ (φ(r)/r)·(全窗口下界常数 1/(3π²))`。
   这与 `QC.ShorWindowGeneral` 的结论一致：实际可用的是"每个互素类各取一个
   最近整数代表"的**窗口分离构造**（`nearestK`/`ceilFrac`），它不需要（且事实上
   通常不满足）全窗口包含关系；因此全窗口常数下界不能直接转成 `cfWindow` 的。

## 公理审计

全部证明完整：无 `sorry`/`admit`/自造公理，未使用 `native_decide`；
文末 `#print axioms` 显示主定理只依赖标准公理（`propext`、`Classical.choice`、
`Quot.sound`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace AmpConst

open scoped BigOperators
open QC.CircuitEnd QC.QFTPeak QC.AmpBridge QC.AmpGeneral

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ## 第 0 级：纤维划分（基数和 = Q，非空纤维数 = r） -/

/-- **纤维划分**：全体纤维的基数之和等于 `Q`（每个 `x < Q` 恰属于纤维 `a^x`）。 -/
theorem sum_card_fiber_eq_Q (a : (ZMod N)ˣ) (Q : ℕ) :
    ∑ j : ZMod N, (fiber a Q j).card = Q := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.range Q) (t := Finset.univ)
    (f := fun x : ℕ => ((a ^ x : (ZMod N)ˣ) : ZMod N)) (fun x _ => Finset.mem_univ _)
  simpa [fiber] using h.symm

/-- 空纤维的基数为 `0`，非空纤维的基数不超过 `⌊Q/r⌋ + 1`（`r = orderOf a`）。

不需要任何假设：由 `fiber_card_bounds` 与空纤维情形拼出。 -/
theorem fiber_card_le_div_add_one (a : (ZMod N)ˣ) (Q : ℕ) (j : ZMod N) :
    (fiber a Q j).card ≤ Q / orderOf a + 1 := by
  classical
  by_cases hne : (fiber a Q j).Nonempty
  · exact (fiber_card_bounds a Q j hne).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **非空纤维数 = `r`**：`r ≤ Q` 时，纤维非空的 `j : ZMod N` 恰为像集
`imageSet a r`，其基数为 `r = orderOf a`（`AmpBridge.card_imageSet`）。 -/
theorem card_nonempty_fibers (a : (ZMod N)ˣ) {Q : ℕ} (hrQ : orderOf a ≤ Q) :
    (Finset.univ.filter (fun j : ZMod N => (fiber a Q j).Nonempty)).card = orderOf a := by
  classical
  have hset : Finset.univ.filter (fun j : ZMod N => (fiber a Q j).Nonempty)
      = imageSet a (orderOf a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_imageSet]
    constructor
    · rintro ⟨x, hx⟩
      exact mem_imageSet.mp (mem_imageSet_of_fiber_mem a hx)
    · rintro ⟨m, hm, hmem⟩
      exact ⟨m, by rw [mem_fiber]; exact ⟨lt_of_lt_of_le hm hrQ, hmem⟩⟩
  rw [hset, card_imageSet]

/-- **一般情形的公共窗口（第 1 级核心）**：`r ∤ Q` 时存在长度 `⌊Q/r⌋ + 1` 的
非空纤维，从而所有纤维窗口的交严格小于 `angleWindow (Q/r) Q r`。

证明：设 `q = Q/r`。若 `q = 0`，则所有纤维基数 `≤ 1`，而 `Q > 0` 保证某纤维非空，
故其基数 `= 1 = q+1`。若 `q ≥ 1`，则 `r ≤ Q`，非空纤维数 `= r`；反设所有非空纤维
基数 `≤ q`，则 `Q = ∑_j card_j ≤ r·q = r·⌊Q/r⌋ ≤ Q`，故等号成立、`r ∣ Q`，矛盾。 -/
theorem fiber_exists_card_div_add_one (a : (ZMod N)ˣ) {Q : ℕ} (hQ : 0 < Q)
    (hnd : ¬ orderOf a ∣ Q) :
    ∃ j : ZMod N, (fiber a Q j).Nonempty ∧
      (fiber a Q j).card = Q / orderOf a + 1 := by
  classical
  by_cases hq0 : Q / orderOf a = 0
  · -- `q = 0`：所有纤维基数 ≤ 1，非空者恰为 1 = q+1
    have hex : ∃ j : ZMod N, (fiber a Q j).Nonempty := by
      refine ⟨((a ^ 0 : (ZMod N)ˣ) : ZMod N), ⟨0, ?_⟩⟩
      rw [mem_fiber]
      exact ⟨hQ, rfl⟩
    obtain ⟨j, hne⟩ := hex
    refine ⟨j, hne, ?_⟩
    have hle1 : (fiber a Q j).card ≤ 1 := by
      have h := fiber_card_le_div_add_one a Q j
      omega
    have hpos : 0 < (fiber a Q j).card := Finset.card_pos.mpr hne
    omega
  · -- `q ≥ 1`
    have hqpos : 0 < Q / orderOf a := Nat.pos_of_ne_zero hq0
    have hrQ : orderOf a ≤ Q := by
      have h1 : orderOf a * (Q / orderOf a) ≤ Q := Nat.mul_div_le Q (orderOf a)
      have h2 : orderOf a ≤ orderOf a * (Q / orderOf a) := by
        calc orderOf a = orderOf a * 1 := (mul_one (orderOf a)).symm
          _ ≤ orderOf a * (Q / orderOf a) := Nat.mul_le_mul_left _ hqpos
      exact le_trans h2 h1
    by_contra hno
    set s := Finset.univ.filter (fun j : ZMod N => (fiber a Q j).Nonempty) with hs
    have hcount : s.card = orderOf a := by
      rw [hs]
      exact card_nonempty_fibers a hrQ
    have hzeros : ∀ j : ZMod N, j ∉ s → (fiber a Q j).card = 0 := by
      intro j hj
      have hne : ¬ (fiber a Q j).Nonempty := by
        intro hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
    have hsum_s : ∑ j ∈ s, (fiber a Q j).card = Q := by
      have h1 : ∑ j ∈ s, (fiber a Q j).card = ∑ j : ZMod N, (fiber a Q j).card :=
        Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hzeros j hj)
      rw [h1, sum_card_fiber_eq_Q]
    have hall : ∀ j ∈ s, (fiber a Q j).card ≤ Q / orderOf a := by
      intro j hj
      have hjne : (fiber a Q j).Nonempty := (Finset.mem_filter.mp hj).2
      have hle := fiber_card_le_div_add_one a Q j
      have hne : (fiber a Q j).card ≠ Q / orderOf a + 1 :=
        fun hc => hno ⟨j, hjne, hc⟩
      omega
    have hle_sum : ∑ j ∈ s, (fiber a Q j).card ≤ ∑ j ∈ s, (Q / orderOf a) :=
      Finset.sum_le_sum hall
    have hright : ∑ j ∈ s, (Q / orderOf a) = orderOf a * (Q / orderOf a) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcount, Nat.cast_id]
    have hQle : Q ≤ orderOf a * (Q / orderOf a) := by
      have h := le_trans hle_sum (le_of_eq hright)
      rwa [hsum_s] at h
    have hQge : orderOf a * (Q / orderOf a) ≤ Q := Nat.mul_div_le Q (orderOf a)
    have heq : orderOf a * (Q / orderOf a) = Q := le_antisymm hQge hQle
    exact hnd ⟨Q / orderOf a, heq.symm⟩

/-! ## 第 1 级：窗口的单调性、公共窗口与交集精确等式 -/

/-- **第 1 级（窗口反单调）**：`A' ≤ A → angleWindow A Q r ⊆ angleWindow A' Q r`
（窗口随 `A` 减小而变大）。 -/
theorem angleWindow_antitone {A A' Q r : ℕ} (h : A' ≤ A) :
    angleWindow A Q r ⊆ angleWindow A' Q r := by
  intro k hk
  rw [mem_angleWindow] at hk ⊢
  refine ⟨hk.1, ?_⟩
  calc (A' : ℝ) * |angle Q r k| ≤ (A : ℝ) * |angle Q r k| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abs_nonneg _)
    _ ≤ Real.pi := hk.2

/-- **第 1 级（逐纤维窗口的公共部分，正确方向）**：若每个纤维长度
`A j ≤ A_max`，则 `k ∈ angleWindow A_max Q r` 蕴含 `k ∈ angleWindow (A j) Q r`
（对每个 `j`）。

**如实修正**：任务书写的是 `A_min ≤ A_j` 与 `k ∈ W(A_min)`——方向相反，
窗口反单调时由"大长度窗口中的点"才能推出"小长度窗口中的点"，
故正确的公共窗口是**最大**长度 `A_max = ⌊Q/r⌋+1` 的窗口。 -/
theorem mem_common_window {Q r Amax : ℕ} {A : ZMod N → ℕ} {k : ℕ}
    (hle : ∀ j, A j ≤ Amax) (hk : k ∈ angleWindow Amax Q r) :
    ∀ j, k ∈ angleWindow (A j) Q r :=
  fun j => angleWindow_antitone (hle j) hk

/-- **第 1 级（纤维窗口的公共部分）**：`k ∈ angleWindow (Q/r+1) Q r` 蕴含
`k` 属于每个纤维长度对应的窗口。 -/
theorem mem_fiber_window (a : (ZMod N)ˣ) {Q : ℕ} {k : ℕ}
    (hk : k ∈ angleWindow (Q / orderOf a + 1) Q (orderOf a)) (j : ZMod N) :
    k ∈ angleWindow (fiber a Q j).card Q (orderOf a) :=
  angleWindow_antitone (fiber_card_le_div_add_one a Q j) hk

/-- `r ∣ Q` 时每个纤维的基数 `≤ Q/r`（空纤维为 `0`）。 -/
theorem card_fiber_le_div_of_dvd (a : (ZMod N)ˣ) {Q : ℕ} (hQ : 0 < Q)
    (hdiv : orderOf a ∣ Q) (j : ZMod N) :
    (fiber a Q j).card ≤ Q / orderOf a := by
  classical
  by_cases hne : (fiber a Q j).Nonempty
  · rw [fiber_card_eq_of_dvd a j hdiv hne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

/-- **第 1 级（公共窗口 = 最大纤维长度的窗口，精确等式）**：
全体纤维窗口的交等于最大纤维长度的窗口。由 `fiber_card_eq_or_add_one`：
`r ∣ Q` 时所有非空纤维长 `Q/r`，交为 `angleWindow (Q/r) Q r`；
`r ∤ Q` 时存在长度 `Q/r + 1` 的纤维，交为 `angleWindow (Q/r + 1) Q r`。

**如实修正**：任务书的"交 = `angleWindow (Q/r) Q r`（或 `angleWindow A_min`）"
在一般情形（`r ∤ Q`）下**不成立**：交是更小的 `angleWindow (Q/r+1) Q r`。 -/
theorem common_window (a : (ZMod N)ˣ) {Q : ℕ} (hQ : 0 < Q) :
    (⋂ j : ZMod N, (angleWindow (fiber a Q j).card Q (orderOf a) : Set ℕ))
      = if orderOf a ∣ Q
        then (angleWindow (Q / orderOf a) Q (orderOf a) : Set ℕ)
        else (angleWindow (Q / orderOf a + 1) Q (orderOf a) : Set ℕ) := by
  classical
  by_cases hdiv : orderOf a ∣ Q
  · rw [if_pos hdiv]
    refine Set.Subset.antisymm ?_ ?_
    · -- 交 ⊆ W(Q/r)：取纤维 `j = 1`（它非空且基数为 `Q/r`）
      have hne1 : (fiber a Q (1 : ZMod N)).Nonempty :=
        ⟨0, by rw [mem_fiber]; exact ⟨hQ, by simp⟩⟩
      have hcard1 : (fiber a Q (1 : ZMod N)).card = Q / orderOf a :=
        fiber_card_eq_of_dvd a (1 : ZMod N) hdiv hne1
      have h := Set.iInter_subset (fun j : ZMod N =>
        (angleWindow (fiber a Q j).card Q (orderOf a) : Set ℕ)) (1 : ZMod N)
      simpa [hcard1] using h
    · -- W(Q/r) ⊆ 每个 W(card_j)
      refine Set.subset_iInter fun j => ?_
      exact angleWindow_antitone (card_fiber_le_div_of_dvd a hQ hdiv j)
  · rw [if_neg hdiv]
    refine Set.Subset.antisymm ?_ ?_
    · -- 交 ⊆ W(Q/r+1)：取长度 `Q/r+1` 的纤维
      obtain ⟨j0, _, hjcard⟩ := fiber_exists_card_div_add_one a hQ hdiv
      have h := Set.iInter_subset (fun j : ZMod N =>
        (angleWindow (fiber a Q j).card Q (orderOf a) : Set ℕ)) j0
      simpa [hjcard] using h
    · -- W(Q/r+1) ⊆ 每个 W(card_j)
      refine Set.subset_iInter fun j => ?_
      exact angleWindow_antitone (fiber_card_le_div_add_one a Q j)

/-! ## 第 2 级：逐纤维下界与 `measProb` 的求和下界 -/

/-- **第 2 级（逐纤维下界，精确长度形式）**：在公共窗口
`angleWindow (Q/r+1) Q r` 内，每个非空纤维上的质量
`‖qftAmpR (card_j) r Q k‖² ≥ 4·card_j/(π²Q)`。

由 `angleWindow_prob_ge`（取 `A = card_j`）与窗口反单调
（`k` 在最大长度的窗口中 ⟹ `k` 在每个纤维长度窗口中）得到。 -/
theorem fiber_prob_ge_card (a : (ZMod N)ˣ) {Q : ℕ} (hQ : 0 < Q)
    {j : ZMod N} (hne : (fiber a Q j).Nonempty) {k : ℕ}
    (hk : k ∈ angleWindow (Q / orderOf a + 1) Q (orderOf a)) :
    4 * ((fiber a Q j).card : ℝ) / (Real.pi ^ 2 * (Q : ℝ))
      ≤ ‖qftAmpR ((fiber a Q j).card) (orderOf a) Q k‖ ^ 2 :=
  angleWindow_prob_ge (Finset.card_pos.mpr hne) hQ (mem_fiber_window a hk j)

/-- **第 2 级（逐纤维下界，任务书常数形式）**：在公共窗口
`angleWindow (Q/r+1) Q r` 内，每个非空纤维上的质量
`‖qftAmpR (card_j) r Q k‖² ≥ 4·(Q/r)/(π²Q)`
（因 `card_j ≥ ⌊Q/r⌋`，`fiber_card_bounds`）。

**如实修正**：假设窗口为 `angleWindow (Q/r+1) Q r`（任务书写的
`angleWindow (Q/r) Q r` 方向不成立，见文件头说明）。 -/
theorem fiber_prob_ge (a : (ZMod N)ˣ) {Q : ℕ} (hQ : 0 < Q)
    {j : ZMod N} (hne : (fiber a Q j).Nonempty) {k : ℕ}
    (hk : k ∈ angleWindow (Q / orderOf a + 1) Q (orderOf a)) :
    4 * ((Q / orderOf a : ℕ) : ℝ) / (Real.pi ^ 2 * (Q : ℝ))
      ≤ ‖qftAmpR ((fiber a Q j).card) (orderOf a) Q k‖ ^ 2 := by
  have h1 := fiber_prob_ge_card a hQ hne hk
  have h2 : ((Q / orderOf a : ℕ) : ℝ) ≤ ((fiber a Q j).card : ℝ) := by
    exact_mod_cast (fiber_card_bounds a Q j hne).1
  have hden : (0 : ℝ) < Real.pi ^ 2 * (Q : ℝ) := by positivity
  calc 4 * ((Q / orderOf a : ℕ) : ℝ) / (Real.pi ^ 2 * (Q : ℝ))
      ≤ 4 * ((fiber a Q j).card : ℝ) / (Real.pi ^ 2 * (Q : ℝ)) := by
        apply div_le_div_of_nonneg_right _ hden.le
        linarith
    _ ≤ ‖qftAmpR ((fiber a Q j).card) (orderOf a) Q k‖ ^ 2 := h1

/-- **第 2 级（`measProb` 的逐点求和下界，`∑ card²` 形式）**：
在公共窗口 `angleWindow (Q/r+1) Q r` 内，
`(1/Q)·∑_j card_j·(4·card_j/(π²Q)) ≤ measProb ψ3' k`。

由 `measProb_eq_sum_fibers_qftAmpR`（精确分解）与逐纤维下界
`fiber_prob_ge_card` 逐项比较得到。 -/
theorem measProb_ge_sum_card_sq (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    {k : Fin (2 ^ n)}
    (hk : k.val ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)) :
    ((2 ^ n : ℕ) : ℝ)⁻¹ *
      (∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) *
        (4 * ((fiber a (2 ^ n) j).card : ℝ) /
          (Real.pi ^ 2 * ((2 ^ n : ℕ) : ℝ))))
      ≤ measProb n N (ψ3' n N a) k := by
  classical
  have hQ : 0 < 2 ^ n := by positivity
  rw [measProb_eq_sum_fibers_qftAmpR n N a k]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hne : (fiber a (2 ^ n) j).Nonempty
  · exact mul_le_mul_of_nonneg_left (fiber_prob_ge_card a hQ hne hk) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
    positivity

/-- **第 2 级（任务书字面常数形式的求和下界）**：
在公共窗口 `angleWindow (Q/r+1) Q r` 内，
`(1/Q)·∑_j card_j·(4·(Q/r)/(π²Q)) ≤ measProb ψ3' k`。

（任务书把该项写成 `∑_j card_j·(4(Q/r)/(π²Q))`；这正是
"逐纤维估计 + 求和"的直接结果。） -/
theorem measProb_ge_sum_card_const (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    {k : Fin (2 ^ n)}
    (hk : k.val ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)) :
    ((2 ^ n : ℕ) : ℝ)⁻¹ *
      (∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) *
        (4 * (((2 ^ n) / orderOf a : ℕ) : ℝ) /
          (Real.pi ^ 2 * ((2 ^ n : ℕ) : ℝ))))
      ≤ measProb n N (ψ3' n N a) k := by
  classical
  have hQ : 0 < 2 ^ n := by positivity
  rw [measProb_eq_sum_fibers_qftAmpR n N a k]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hne : (fiber a (2 ^ n) j).Nonempty
  · exact mul_le_mul_of_nonneg_left (fiber_prob_ge a hQ hne hk) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero]
    positivity

/-! ## 第 3 级：算术下界（`∑ card²`、逐点常数、窗口质量主定理） -/

/-- **第 3 级（纤维基数的平方和下界）**：`0 < r`、`2r ≤ Q`、非空纤维数 `= r` 时
`∑_j card_j² ≥ Q²/(4r)`。

证明：每个非空纤维 `card_j ≥ ⌊Q/r⌋ ≥ Q/(2r)`
（`fiber_card_bounds` 与 `Q ≥ 2r`），共 `r` 个非空纤维。 -/
theorem sum_card_sq_ge (a : (ZMod N)ˣ) {Q : ℕ}
    (hr : 0 < orderOf a) (hr2 : 2 * orderOf a ≤ Q)
    (hcount : (Finset.univ.filter (fun j : ZMod N => (fiber a Q j).Nonempty)).card
      = orderOf a) :
    (Q : ℝ) ^ 2 / (4 * (orderOf a : ℝ))
      ≤ ∑ j : ZMod N, ((fiber a Q j).card : ℝ) ^ 2 := by
  classical
  have hr' : (0 : ℝ) < (orderOf a : ℝ) := by exact_mod_cast hr
  set s := Finset.univ.filter (fun j : ZMod N => (fiber a Q j).Nonempty) with hs
  have hcount' : s.card = orderOf a := by
    rw [hs]
    exact hcount
  have hzeros : ∀ j : ZMod N, j ∉ s → ((fiber a Q j).card : ℝ) ^ 2 = 0 := by
    intro j hj
    have hne : ¬ (fiber a Q j).Nonempty := by
      intro hne
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty]
    simp
  have hsum_eq : ∑ j : ZMod N, ((fiber a Q j).card : ℝ) ^ 2
      = ∑ j ∈ s, ((fiber a Q j).card : ℝ) ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hzeros j hj)).symm
  -- 每个非空纤维基数 ≥ Q/(2r)
  have hQdiv : (Q : ℝ) / (2 * (orderOf a : ℝ)) ≤ ((Q / orderOf a : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) * (orderOf a : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hr2
    have h1 : (Q : ℝ) / (2 * (orderOf a : ℝ)) ≤ (Q : ℝ) / (orderOf a : ℝ) - 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (orderOf a : ℝ))]
      have heq : ((Q : ℝ) / (orderOf a : ℝ) - 1) * (2 * (orderOf a : ℝ))
          = 2 * (Q : ℝ) - 2 * (orderOf a : ℝ) := by
        field_simp
      rw [heq]
      linarith
    have h3 : (Q : ℝ) / (orderOf a : ℝ) - 1 < ((Q / orderOf a : ℕ) : ℝ) := by
      have hlt : Q < orderOf a * (Q / orderOf a + 1) := by
        have hdm := Nat.div_add_mod Q (orderOf a)
        have hmod := Nat.mod_lt Q hr
        calc Q = orderOf a * (Q / orderOf a) + Q % orderOf a := hdm.symm
          _ < orderOf a * (Q / orderOf a) + orderOf a := Nat.add_lt_add_left hmod _
          _ = orderOf a * (Q / orderOf a + 1) := by ring
      have hlt' : (Q : ℝ) < (orderOf a : ℝ) * (((Q / orderOf a : ℕ) : ℝ) + 1) := by
        exact_mod_cast hlt
      have hdiv : (Q : ℝ) / (orderOf a : ℝ) < ((Q / orderOf a : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hr']
        nlinarith [hlt']
      linarith
    linarith
  have hterm : ∀ j ∈ s, ((Q : ℝ) / (2 * (orderOf a : ℝ))) ^ 2
      ≤ ((fiber a Q j).card : ℝ) ^ 2 := by
    intro j hj
    have hne : (fiber a Q j).Nonempty := (Finset.mem_filter.mp hj).2
    have hcard_ge_q : Q / orderOf a ≤ (fiber a Q j).card :=
      (fiber_card_bounds a Q j hne).1
    have h1 : (Q : ℝ) / (2 * (orderOf a : ℝ)) ≤ ((fiber a Q j).card : ℝ) := by
      refine le_trans hQdiv ?_
      exact_mod_cast hcard_ge_q
    have hnonneg : (0 : ℝ) ≤ (Q : ℝ) / (2 * (orderOf a : ℝ)) := by positivity
    exact pow_le_pow_left₀ hnonneg h1 2
  have hsum_le : ∑ j ∈ s, ((Q : ℝ) / (2 * (orderOf a : ℝ))) ^ 2
      ≤ ∑ j ∈ s, ((fiber a Q j).card : ℝ) ^ 2 := Finset.sum_le_sum hterm
  have hconst : ∑ j ∈ s, ((Q : ℝ) / (2 * (orderOf a : ℝ))) ^ 2
      = (orderOf a : ℝ) * ((Q : ℝ) / (2 * (orderOf a : ℝ))) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, hcount']
  have hval : (orderOf a : ℝ) * ((Q : ℝ) / (2 * (orderOf a : ℝ))) ^ 2
      = (Q : ℝ) ^ 2 / (4 * (orderOf a : ℝ)) := by
    field_simp
    ring
  rw [hsum_eq]
  calc (Q : ℝ) ^ 2 / (4 * (orderOf a : ℝ))
      = (orderOf a : ℝ) * ((Q : ℝ) / (2 * (orderOf a : ℝ))) ^ 2 := hval.symm
    _ = ∑ j ∈ s, ((Q : ℝ) / (2 * (orderOf a : ℝ))) ^ 2 := hconst.symm
    _ ≤ ∑ j ∈ s, ((fiber a Q j).card : ℝ) ^ 2 := hsum_le

/-- **第 3 级（窗口内逐点常数下界）**：`0 < r`、`2r ≤ Q` 时，公共窗口
`angleWindow (Q/r+1) Q r` 内每点满足 `1/(π²r) ≤ measProb ψ3' k`。

组装：`measProb_ge_sum_card_sq` + `sum_card_sq_ge` + 纯代数恒等式
`(1/Q)·(4/(π²Q))·(Q²/(4r)) = 1/(π²r)`。 -/
theorem measProb_ge_inv_pi_sq_mul (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (hr2 : 2 * orderOf a ≤ 2 ^ n) {k : Fin (2 ^ n)}
    (hk : k.val ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)) :
    1 / (Real.pi ^ 2 * (orderOf a : ℝ)) ≤ measProb n N (ψ3' n N a) k := by
  have hrQ : orderOf a ≤ 2 ^ n := by omega
  have hcount : (Finset.univ.filter (fun j : ZMod N => (fiber a (2 ^ n) j).Nonempty)).card
      = orderOf a := card_nonempty_fibers a hrQ
  have hsq := sum_card_sq_ge (a := a) (Q := 2 ^ n) hr hr2 hcount
  have h1 := measProb_ge_sum_card_sq n N a hk
  have hsplit : (∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) *
        (4 * ((fiber a (2 ^ n) j).card : ℝ) /
          (Real.pi ^ 2 * ((2 ^ n : ℕ) : ℝ))))
      = (4 / (Real.pi ^ 2 * ((2 ^ n : ℕ) : ℝ))) *
          ∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit] at h1
  have hkey : 1 / (Real.pi ^ 2 * (orderOf a : ℝ))
      = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((4 / (Real.pi ^ 2 * ((2 ^ n : ℕ) : ℝ))) *
          (((2 ^ n : ℕ) : ℝ) ^ 2 / (4 * (orderOf a : ℝ)))) := by
    have hQ0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    have hr0 : (orderOf a : ℝ) ≠ 0 := by positivity
    have hπ0 : Real.pi ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hkey]
  refine le_trans ?_ h1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hsq

/-- **第 3 级（窗口质量常数下界，公共窗口版本）**：
`0 < r`、`2r ≤ Q` 时，公共窗口 `angleWindow (Q/r+1) Q r` 上的总 Born 质量
`≥ 1/(3π²)`。

证明：逐点 `≥ 1/(π²r)`（`measProb_ge_inv_pi_sq_mul`），窗口基数
`≥ Q/(2(⌊Q/r⌋+1)) ≥ r/3`（`angleWindow_card_ge` 与 `2r ≤ Q`）。 -/
theorem window_mass_ge_constant_sharp (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (hr2 : 2 * orderOf a ≤ 2 ^ n) :
    1 / (3 * Real.pi ^ 2)
      ≤ ∑ k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := by
  classical
  have hQ : 0 < 2 ^ n := by positivity
  have hrQ : orderOf a ≤ 2 ^ n := by omega
  set c : ℝ := 1 / (Real.pi ^ 2 * (orderOf a : ℝ)) with hc_def
  have hcpos : 0 < c := by rw [hc_def]; positivity
  have hpoint : ∀ k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a),
      c ≤ measProbNat n N (ψ3' n N a) k := by
    intro k hk
    have hklt : k < 2 ^ n := (mem_angleWindow.mp hk).1
    rw [measProbNat_of_lt n N (ψ3' n N a) hklt]
    exact measProb_ge_inv_pi_sq_mul n N a hr hr2 hk
  have hsum : ((angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)).card : ℝ) * c
      ≤ ∑ k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := by
    calc ((angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)).card : ℝ) * c
        = ∑ _k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a), c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a),
            measProbNat n N (ψ3' n N a) k := Finset.sum_le_sum hpoint
  -- 窗口基数下界：`r/3 ≤ |W|`
  have hcard : (orderOf a : ℝ) / 3
      ≤ ((angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)).card : ℝ) := by
    have hA0 : 0 < (2 ^ n) / orderOf a + 1 := Nat.succ_pos _
    have hbase := angleWindow_card_ge (A := (2 ^ n) / orderOf a + 1)
      (Q := 2 ^ n) (r := orderOf a) hA0 hQ
    have hr' : (0 : ℝ) < (orderOf a : ℝ) := by positivity
    have h2r : (2 : ℝ) * (orderOf a : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hr2
    -- `A0 ≤ 3Q/(2r)`
    have hAle : ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ)
        ≤ 3 * ((2 ^ n : ℕ) : ℝ) / (2 * (orderOf a : ℝ)) := by
      have h1 : ((((2 ^ n) / orderOf a : ℕ)) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) / (orderOf a : ℝ) :=
        Nat.cast_div_le
      have h3 : ((2 ^ n : ℕ) : ℝ) / (orderOf a : ℝ) + 1
          ≤ 3 * ((2 ^ n : ℕ) : ℝ) / (2 * (orderOf a : ℝ)) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (orderOf a : ℝ))]
        have heq : (((2 ^ n : ℕ) : ℝ) / (orderOf a : ℝ) + 1) * (2 * (orderOf a : ℝ))
            = 2 * ((2 ^ n : ℕ) : ℝ) + 2 * (orderOf a : ℝ) := by
          field_simp
        rw [heq]
        linarith
      calc ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ)
          = ((((2 ^ n) / orderOf a : ℕ)) : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
        _ ≤ ((2 ^ n : ℕ) : ℝ) / (orderOf a : ℝ) + 1 := by linarith [h1]
        _ ≤ 3 * ((2 ^ n : ℕ) : ℝ) / (2 * (orderOf a : ℝ)) := h3
    -- 由 `A0 ≤ 3Q/(2r)` 得 `r/3 ≤ Q/(2A0)`
    have hA2pos : (0 : ℝ) < 2 * ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ) := by positivity
    have hmul : ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ) * (2 * (orderOf a : ℝ))
        ≤ 3 * ((2 ^ n : ℕ) : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_right hAle
        (by positivity : (0 : ℝ) ≤ 2 * (orderOf a : ℝ))
      calc ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ) * (2 * (orderOf a : ℝ))
          ≤ (3 * ((2 ^ n : ℕ) : ℝ) / (2 * (orderOf a : ℝ))) * (2 * (orderOf a : ℝ)) := hstep
        _ = 3 * ((2 ^ n : ℕ) : ℝ) := by
            field_simp
    have hkey : (orderOf a : ℝ) / 3
        ≤ ((2 ^ n : ℕ) : ℝ) / (2 * ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ)) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
      rw [show ((2 ^ n : ℕ) : ℝ) / (2 * ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ)) * 3
          = 3 * ((2 ^ n : ℕ) : ℝ) / (2 * ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ)) by ring]
      rw [le_div_iff₀ hA2pos]
      have hgoal : (orderOf a : ℝ) * (2 * ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ))
          = ((((2 ^ n) / orderOf a + 1 : ℕ)) : ℝ) * (2 * (orderOf a : ℝ)) := by ring
      rw [hgoal]
      exact hmul
    exact le_trans hkey hbase
  have hconst : (1 : ℝ) / (3 * Real.pi ^ 2)
      = ((orderOf a : ℝ) / 3) * c := by
    rw [hc_def]
    have hr0 : (orderOf a : ℝ) ≠ 0 := by positivity
    have hπ0 : Real.pi ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hconst]
  calc ((orderOf a : ℝ) / 3) * c
      ≤ ((angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)).card : ℝ) * c := by
        exact mul_le_mul_of_nonneg_right hcard hcpos.le
    _ ≤ ∑ k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := hsum

/-- **第 3 级主定理（任务书字面形式）**：一般 `r`（不假设 `r ∣ Q`）下，设
`r = orderOf a`、`Q = 2^n`，且 `0 < r`、`2r ≤ Q`（保证纤维长度 ≥ 2、公共窗口非空）。
则在任务书给定的全窗口 `angleWindow (Q/r) Q r` 上，总 Born 质量
`≥ 1/(2π³)`（求和用 `measProbNat`：窗口内 `k < Q`，故由 `measProbNat_of_lt`
它就是 `measProb ψ3' ⟨k, ·⟩`）。

证明：`angleWindow (Q/r+1) Q r ⊆ angleWindow (Q/r) Q r`（反单调），
在较小的公共窗口上质量 `≥ 1/(3π²) ≥ 1/(2π³)`（`window_mass_ge_constant_sharp`）。 -/
theorem window_mass_ge_constant (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (hr2 : 2 * orderOf a ≤ 2 ^ n) :
    1 / (2 * Real.pi ^ 3)
      ≤ ∑ k ∈ angleWindow ((2 ^ n) / orderOf a) (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := by
  have hsharp := window_mass_ge_constant_sharp n N a hr hr2
  have hsub : angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a)
      ⊆ angleWindow ((2 ^ n) / orderOf a) (2 ^ n) (orderOf a) :=
    angleWindow_antitone (Nat.le_succ _)
  have hmono : ∑ k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a),
        measProbNat n N (ψ3' n N a) k
      ≤ ∑ k ∈ angleWindow ((2 ^ n) / orderOf a) (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => measProbNat_nonneg n N (ψ3' n N a) k)
  have hconst : (1 : ℝ) / (2 * Real.pi ^ 3) ≤ 1 / (3 * Real.pi ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [Real.pi_gt_three]
  exact le_trans hconst (le_trans hsharp hmono)

/-! ## 第 4 级：诚实边界（全窗口 ≠ `cfWindow`）与条件形式 -/

/-- **第 4 级（反例 1）**：`Q = 1024 = 2^10`、`r = 3` 时，
`cfWindow 1024 3` **不**含于角度型全窗口 `angleWindow 342 1024 3`
（`342 = ⌊1024/3⌋ + 1`）：`k = 341` 满足 `|341/1024 - 1/3| = 1/3072 < 1/18`，
故在 `cfWindow` 中；但 `(3·341) mod 1024 = 1023`，给出
`angle = 2π·1023/1024`，于是 `342·|angle| = 683π > π`。

说明"窗口分离（`cfWindow ⊆ 全窗口`）"**不是**自动的，必须作为显式假设。 -/
theorem cfWindow_not_subset_angleWindow :
    ¬ (ShorBridge.cfWindow 1024 3 ⊆ angleWindow 342 1024 3) := by
  intro hsub
  have hk : 341 ∈ ShorBridge.cfWindow 1024 3 := by
    rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
    refine ⟨by norm_num, 1, by norm_num, by norm_num, ?_⟩
    norm_num
  have hk' := hsub hk
  rw [mem_angleWindow] at hk'
  obtain ⟨-, hle⟩ := hk'
  have hang : angle 1024 3 341 = 2 * Real.pi * 1023 / 1024 := by
    unfold QFTPeak.angle
    norm_num
  rw [hang] at hle
  have habs : |2 * Real.pi * 1023 / 1024| = 2 * Real.pi * 1023 / 1024 := by
    rw [abs_of_nonneg]
    positivity
  rw [habs] at hle
  have hc : (1 : ℝ) < (342 : ℝ) * 2 * 1023 / 1024 := by norm_num
  have h2 : Real.pi < Real.pi * ((342 : ℝ) * 2 * 1023 / 1024) := by
    calc Real.pi = Real.pi * 1 := by ring
      _ < Real.pi * ((342 : ℝ) * 2 * 1023 / 1024) :=
          mul_lt_mul_of_pos_left hc Real.pi_pos
  nlinarith [hle, h2]

/-- **第 4 级（反例 2）**：`r ≥ 2` 时 `0` 属于全窗口 `angleWindow A Q r`
（`angle Q r 0 = 0`），但 `0 ∉ cfWindow Q r`（`ShorBridge` 中
`ShorWindowGeneral.zero_not_mem_cfWindow`）。

说明全窗口也**不**含于 `cfWindow`：全窗口与 `cfWindow` 是两类不同的集合，
全窗口上的质量下界不能直接（通过包含关系）转成 `cfWindow` 的质量下界。 -/
theorem fullwindow_not_subset_cfWindow (a : (ZMod N)ˣ) {Q : ℕ} (hQ : 0 < Q)
    (hr : 2 ≤ orderOf a) :
    ¬ (angleWindow (Q / orderOf a + 1) Q (orderOf a)
        ⊆ ShorBridge.cfWindow Q (orderOf a)) := by
  intro hsub
  have h0 : 0 ∈ angleWindow (Q / orderOf a + 1) Q (orderOf a) := by
    rw [mem_angleWindow]
    refine ⟨hQ, ?_⟩
    have hzero : angle Q (orderOf a) 0 = 0 := by
      unfold QFTPeak.angle
      simp
    rw [hzero, abs_zero, mul_zero]
    exact Real.pi_pos.le
  exact ShorWindowGeneral.zero_not_mem_cfWindow hQ hr (hsub h0)

/-- **第 4 级（条件形式）**：若**窗口分离假设**成立——即
(i) `cfWindow Q r` 含于全窗口 `angleWindow (Q/r+1) Q r`（每个互素类的窗口都在
全窗口内），(ii) `φ(r) ≤ |cfWindow Q r|`（互素类各给出 `cfWindow` 中一点；
`2r² ≤ Q` 时由 `ShorBridge.card_cfWindow_ge` 自动成立）——
则 `cfWindow` 上的 Born 质量
`≥ (φ(r)/r)·(1/π²) ≥ (φ(r)/r)·(全窗口下界常数 1/(3π²))`。

证明：`cfWindow ⊆ 全窗口` 使窗口内逐点质量 `≥ 1/(π²r)`，共至少 `φ(r)` 点。 -/
theorem cfWindow_mass_ge_phi_div_of_window_separation
    (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (hr2 : 2 * orderOf a ≤ 2 ^ n)
    (hsub : ShorBridge.cfWindow (2 ^ n) (orderOf a)
      ⊆ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a))
    (hcard : (orderOf a).totient ≤ (ShorBridge.cfWindow (2 ^ n) (orderOf a)).card) :
    ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / Real.pi ^ 2)
      ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := by
  classical
  have hcpos : (0 : ℝ) < 1 / (Real.pi ^ 2 * (orderOf a : ℝ)) := by positivity
  have hpoint : ∀ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
      1 / (Real.pi ^ 2 * (orderOf a : ℝ)) ≤ measProbNat n N (ψ3' n N a) k := by
    intro k hk
    have hkW : k ∈ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a) := hsub hk
    have hklt : k < 2 ^ n := mem_cfWindow_lt hk
    rw [measProbNat_of_lt n N (ψ3' n N a) hklt]
    exact measProb_ge_inv_pi_sq_mul n N a hr hr2 hkW
  have hsum : ((ShorBridge.cfWindow (2 ^ n) (orderOf a)).card : ℝ) *
        (1 / (Real.pi ^ 2 * (orderOf a : ℝ)))
      ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := by
    calc ((ShorBridge.cfWindow (2 ^ n) (orderOf a)).card : ℝ) *
          (1 / (Real.pi ^ 2 * (orderOf a : ℝ)))
        = ∑ _k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
            (1 / (Real.pi ^ 2 * (orderOf a : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
            measProbNat n N (ψ3' n N a) k := Finset.sum_le_sum hpoint
  have hcardR : ((orderOf a).totient : ℝ)
      ≤ ((ShorBridge.cfWindow (2 ^ n) (orderOf a)).card : ℝ) := by
    exact_mod_cast hcard
  calc ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / Real.pi ^ 2)
      = ((orderOf a).totient : ℝ) * (1 / (Real.pi ^ 2 * (orderOf a : ℝ))) := by
        have hr0 : (orderOf a : ℝ) ≠ 0 := by positivity
        have hπ0 : Real.pi ^ 2 ≠ 0 := by positivity
        field_simp
    _ ≤ ((ShorBridge.cfWindow (2 ^ n) (orderOf a)).card : ℝ) *
          (1 / (Real.pi ^ 2 * (orderOf a : ℝ))) :=
        mul_le_mul_of_nonneg_right hcardR hcpos.le
    _ ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := hsum

/-- **第 4 级（条件形式的全窗口常数版本）**：在窗口分离假设下，
`cfWindow` 质量 `≥ (φ(r)/r)·(1/(3π²))`，其中 `1/(3π²)` 正是本文件
`window_mass_ge_constant_sharp` 给出的全窗口质量下界常数。 -/
theorem cfWindow_mass_ge_phi_div_fullwindow_constant
    (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (hr2 : 2 * orderOf a ≤ 2 ^ n)
    (hsub : ShorBridge.cfWindow (2 ^ n) (orderOf a)
      ⊆ angleWindow ((2 ^ n) / orderOf a + 1) (2 ^ n) (orderOf a))
    (hcard : (orderOf a).totient ≤ (ShorBridge.cfWindow (2 ^ n) (orderOf a)).card) :
    ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / (3 * Real.pi ^ 2))
      ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := by
  have hmain := cfWindow_mass_ge_phi_div_of_window_separation n N a hr hr2 hsub hcard
  have hphi : (0 : ℝ) ≤ ((orderOf a).totient : ℝ) / (orderOf a : ℝ) := by positivity
  have hconst : (1 : ℝ) / (3 * Real.pi ^ 2) ≤ 1 / Real.pi ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [Real.pi_gt_three]
  calc ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / (3 * Real.pi ^ 2))
      ≤ ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / Real.pi ^ 2) :=
        mul_le_mul_of_nonneg_left hconst hphi
    _ ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
          measProbNat n N (ψ3' n N a) k := hmain

end

end AmpConst
end QC

/-! ## 公理审计（`#print axioms`） -/

/-! ### 第 0 级：纤维划分 -/
#print axioms QC.AmpConst.sum_card_fiber_eq_Q
#print axioms QC.AmpConst.fiber_card_le_div_add_one
#print axioms QC.AmpConst.card_nonempty_fibers
#print axioms QC.AmpConst.fiber_exists_card_div_add_one

/-! ### 第 1 级：窗口单调性与公共窗口 -/
#print axioms QC.AmpConst.angleWindow_antitone
#print axioms QC.AmpConst.mem_common_window
#print axioms QC.AmpConst.mem_fiber_window
#print axioms QC.AmpConst.common_window

/-! ### 第 2 级：逐纤维下界与 `measProb` 下界 -/
#print axioms QC.AmpConst.fiber_prob_ge_card
#print axioms QC.AmpConst.fiber_prob_ge
#print axioms QC.AmpConst.measProb_ge_sum_card_sq
#print axioms QC.AmpConst.measProb_ge_sum_card_const

/-! ### 第 3 级：算术下界与主定理 -/
#print axioms QC.AmpConst.sum_card_sq_ge
#print axioms QC.AmpConst.measProb_ge_inv_pi_sq_mul
#print axioms QC.AmpConst.window_mass_ge_constant_sharp
#print axioms QC.AmpConst.window_mass_ge_constant

/-! ### 第 4 级：诚实边界与条件形式 -/
#print axioms QC.AmpConst.cfWindow_not_subset_angleWindow
#print axioms QC.AmpConst.fullwindow_not_subset_cfWindow
#print axioms QC.AmpConst.cfWindow_mass_ge_phi_div_of_window_separation
#print axioms QC.AmpConst.cfWindow_mass_ge_phi_div_fullwindow_constant
