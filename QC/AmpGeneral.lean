/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.AmpBridge
import QC.CircuitEnd
import QC.QFTPeakGeneral

/-!
# QC, Part AmpGeneral: 振幅桥的一般情形（`r ∤ Q`）

`QC.AmpBridge` 在**理想情形** `r = orderOf a ∣ Q = 2^n` 下证明了振幅桥

`measProb n N (ψ3' n N a) k = Complex.normSq (qftAmpR (Q / r) r Q k)`。

本模块把它推广到**一般 `r`**（不假设 `r ∣ Q`）：给出纤维大小的精确界、
`measProb` 的精确分解公式，并如实说明"一般情形的峰值质量下界"还缺哪一步。
本文件只做**一般情形**的推广与分解，不重复理想情形主定理（后者由 `AmpBridge` 提供，
这里作为一致性检验引用）。

## 数学内容（机检分级）

设 `r = orderOf a`、`Q = 2^n`，**不再假设 `r ∣ Q`**。对 `j : ZMod N` 记
`fiber a Q j = {x < Q | a^x = j}`（`AmpBridge.fiber`）。

**第 0 级（纤维的起点与基本引理）**
* `fiberStart a Q j`：非空纤维的最小元（空纤维取 `0`）；
* `fiberStart_mem`、`fiberStart_le`：起点属于纤维且是最小元；
* `pow_add_mul_orderOf`：`a^(x + s·r) = a^x`（阶的性质）；
* `lt_orderOf_of_fiber_min`：纤维的最小元 `< r`（否则减去 `r` 得到更小的纤维元素）。

**第 1 级（一般纤维的等差数列结构与大小界）**
* `fiber_eq_residue_filter`：纤维 = `range Q` 中与纤维内任一元素模 `r` 同余的类；
* `fiber_eq_arith_general`：若 `x₀` 是非空纤维的最小元，则
  `fiber a Q j = {x₀ + t·r | t < card}`——一般情形下纤维仍是等差数列；
* `fiber_card_bounds`：非空纤维的基数满足
  `Q / r ≤ card` 且 `card ≤ Q / r + 1`（即 `⌊Q/r⌋ ≤ |fiber| ≤ ⌈Q/r⌉`）；
* `fiber_card_eq_or_add_one`：非空纤维大小只可能是 `⌊Q/r⌋` 或 `⌊Q/r⌋+1`。

**第 2 级（`measProb` 的精确分解公式，一般 `r`）**
* `fiber_sum_eq_general`：最小元 `x₀` 处
  `fiberSum j = ω_Q^{k·x₀} · qftInner (card j) r Q k`；
* `fiber_sum_norm_eq_general`：模平方与相因子无关；
* `measProb_eq_sum_fibers`：不假设 `r ∣ Q`，
  `measProb ψ3' k = (1/Q²) · ∑_j ‖fiberSum j‖²`；
* `measProb_eq_sum_dirichlet`：把每个 `fiberSum j` 的内层和记为长度 `card j ∈ {⌊Q/r⌋,⌈Q/r⌉}`
  的 Dirichlet 和，得到**精确分解**
  `measProb ψ3' k = (1/Q²) · ∑_j ‖qftInner (card j) r Q k‖²`；
* `normSq_qftInner_eq_card_mul` / `measProb_eq_sum_fibers_qftAmpR`：换算成
  `qftAmpR` 的归一化形式 `measProb = (1/Q) · ∑_j card j · ‖qftAmpR (card j) r Q k‖²`。

**第 3 级（与理想情形 `AmpBridge` 的一致性检验）**
* `measProb_eq_ampBridge_of_dvd`：`r ∣ Q` 时分解公式退化为 `AmpBridge` 的主定理
  `measProb = ‖qftAmpR (Q/r) r Q k‖²`；
* `fiber_card_eq_of_dvd`：`r ∣ Q` 时每个非空纤维大小精确等于 `Q/r`。

**第 4 级（峰值质量：条件形式与诚实边界）**
* `peak_mass_general_conditional`：把每点质量下界作为显式假设 `hpeak`，
  得窗口质量 `≥ |W|·c`（只做计数与代数组装）；
* `peak_mass_general_conditional_normSq`：题面字面形式
  `hpeak : c ≤ ‖measProb k‖²`（`0 ≤ c`）的版本（`measProb ∈ [0,1]`，故其平方不超过自身）；
* `windowMass_ge_of_pointwise`：一般 `r` 下把它接到真实 Born 窗口质量
  `windowMass`（`cfWindow` 窗口）上；
* `peak_mass_general_of_fiber_bounds`：把"逐纤维 Dirichlet 型下界"作为假设的**组装接口**。

## 关键如实说明（理想情形已闭合，一般情形缺哪一步）

* **理想情形 `r ∣ Q` 已经闭合**：`AmpBridge.measProb_ψ3'_eq_qftAmpR` 给出精确等式，
  配合 `QFTPeak.peak_prob_sum`/`total_prob_eq_one`（峰值质量）即可得到窗口质量下界。
  本文件的 `measProb_eq_ampBridge_of_dvd` 复核了这条一致性。
* **一般情形 `r ∤ Q` 的精确分解已经机检**（本文件第 2 级）：每个非空纤维的长度
  `A_j = card j` 只取 `⌊Q/r⌋` 或 `⌈Q/r⌉`（`fiber_card_bounds`），且
  `measProb = (1/Q)·∑_j A_j·‖qftAmpR A_j r Q k‖²`。
* **仍缺的一步（本文件不声称完成）**：一般 `r ∤ Q` 的**无条件**峰值质量下界还需要把
  `QFTPeakGeneral` 的逐长度 Dirichlet 估计**按纤维组装并取最坏情形**：
  对每个可能的纤维长度 `A_j` 分别使用 `QFTPeak.angleWindow_prob_ge`
  （在每个长度各自的窗口 `angleWindow A_j Q r` 上 `‖qftAmpR A_j r Q k‖² ≥ 4A_j/(π²Q)`），
  再取这些窗口的交（因 `A_j` 只有 `⌊Q/r⌋`、`⌈Q/r⌉` 两个取值，等价于取较大者
  `⌈Q/r⌉` 的窗口），最后还需一个纯算术下界 `∑_j A_j²`（即非空纤维个数与长度的计数）。
  `peak_mass_general_of_fiber_bounds` 机检了"给定逐纤维下界后如何组装"这一步，
  但**不**包含上述窗口取交与 `∑_j A_j²` 的算术下界，故一般情形的无条件峰值质量
  下界在本文件中**仍是显式假设**（见 `peak_mass_general_conditional` 的 `hpeak`）。
* 依赖条件：本模块只依赖 `QC.AmpBridge`、`QC.CircuitEnd`、`QC.QFTPeakGeneral`；
  未使用 `sorry`/`admit`/自造公理/`native_decide`，文末 `#print axioms` 显示主定理
  只依赖标准公理（`propext`、`Classical.choice`、`Quot.sound`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace AmpGeneral

open scoped BigOperators
open QC.CircuitEnd QC.QFTPeak QC.AmpBridge

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ## 第 0 级：纤维的起点（最小元）与基本引理 -/

/-- 非空纤维的最小元（起点）；空纤维取 `0`。 -/
def fiberStart (a : (ZMod N)ˣ) (Q : ℕ) (j : ZMod N) : ℕ :=
  if h : (fiber a Q j).Nonempty then (fiber a Q j).min' h else 0

/-- 非空时，纤维的起点属于该纤维。 -/
theorem fiberStart_mem {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N}
    (h : (fiber a Q j).Nonempty) : fiberStart a Q j ∈ fiber a Q j := by
  unfold fiberStart
  rw [dif_pos h]
  exact Finset.min'_mem _ h

/-- 非空时，纤维的起点是该纤维的最小元。 -/
theorem fiberStart_le {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N}
    (h : (fiber a Q j).Nonempty) {x : ℕ} (hx : x ∈ fiber a Q j) :
    fiberStart a Q j ≤ x := by
  unfold fiberStart
  rw [dif_pos h]
  exact Finset.min'_le _ x hx

/-- 非空纤维的起点落在 `range Q` 内。 -/
theorem fiberStart_lt_Q {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N}
    (h : (fiber a Q j).Nonempty) : fiberStart a Q j < Q :=
  (mem_fiber.mp (fiberStart_mem h)).1

/-- `a` 的幂在指数加上 `orderOf a` 后不变：`a^(x + s·r) = a^x`。 -/
theorem pow_add_mul_orderOf (a : (ZMod N)ˣ) (x s : ℕ) :
    a ^ (x + s * orderOf a) = a ^ x := by
  rw [pow_add]
  have h : a ^ (s * orderOf a) = 1 := by
    rw [pow_mul', pow_orderOf_eq_one, one_pow]
  rw [h, mul_one]

/-- **第 0 级**：纤维的最小元严格小于阶 `r = orderOf a`。

否则 `x₀ - r` 仍在 `range Q` 内且 `a^(x₀-r) = a^x₀`，与 `x₀` 的最小性矛盾。 -/
theorem lt_orderOf_of_fiber_min {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N} {x₀ : ℕ}
    (hx₀ : x₀ ∈ fiber a Q j) (hmin : ∀ y ∈ fiber a Q j, x₀ ≤ y) :
    x₀ < orderOf a := by
  have hrpos : 0 < orderOf a := orderOf_pos a
  by_contra hge
  rw [not_lt] at hge
  have hx₀pow : ((a ^ x₀ : (ZMod N)ˣ) : ZMod N) = j := (mem_fiber.mp hx₀).2
  have hltQ : x₀ < Q := (mem_fiber.mp hx₀).1
  -- `a^x₀ = a^(x₀ - r)`（因为 `a^r = 1`）
  have hpow : a ^ x₀ = a ^ (x₀ - orderOf a) := by
    have h1 : a ^ (x₀ - orderOf a) * a ^ orderOf a = a ^ x₀ := by
      rw [← pow_add, Nat.sub_add_cancel hge]
    rw [pow_orderOf_eq_one, mul_one] at h1
    exact h1.symm
  have hxsub : x₀ - orderOf a ∈ fiber a Q j := by
    rw [mem_fiber]
    refine ⟨by omega, ?_⟩
    rw [← hpow]
    exact hx₀pow
  have hle := hmin _ hxsub
  omega

/-- 非空纤维的起点是纤维的最小元，故 `< r`。 -/
theorem fiberStart_lt_orderOf {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N}
    (h : (fiber a Q j).Nonempty) : fiberStart a Q j < orderOf a :=
  lt_orderOf_of_fiber_min (fiberStart_mem h) (fun y hy => fiberStart_le h hy)

/-- 等差数列 `t ↦ x₀ + t·r` 在 `range T` 上单射（`r > 0`）。 -/
theorem arith_step_injOn (x₀ r T : ℕ) (hr : 0 < r) :
    Set.InjOn (fun t => x₀ + t * r) ↑(Finset.range T) := by
  intro p _ q _ hpq
  change x₀ + p * r = x₀ + q * r at hpq
  have h2 : p * r = q * r := by omega
  exact Nat.eq_of_mul_eq_mul_right hr h2

/-! ## 第 1 级：一般纤维的等差数列结构与大小界 -/

/-- **第 1 级（剩余类刻画）**：纤维等于 `range Q` 中与纤维内任一元素模 `r` 同余的类。 -/
theorem fiber_eq_residue_filter {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N} {x₀ : ℕ}
    (hx₀ : x₀ ∈ fiber a Q j) :
    fiber a Q j = (Finset.range Q).filter (fun y => y ≡ x₀ [MOD orderOf a]) := by
  classical
  have hx₀pow : ((a ^ x₀ : (ZMod N)ˣ) : ZMod N) = j := (mem_fiber.mp hx₀).2
  ext y
  rw [mem_fiber, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hyQ, hyj⟩
    exact ⟨hyQ, (pow_eq_iff_modEq a y x₀).mp (hyj.trans hx₀pow.symm)⟩
  · rintro ⟨hyQ, hmod⟩
    exact ⟨hyQ, ((pow_eq_iff_modEq a y x₀).mpr hmod).trans hx₀pow⟩

/-- **第 1 级（一般纤维 = 等差数列）**：若 `x₀` 是非空纤维的最小元，则纤维恰为
等差数列 `{x₀ + t·r | t < |fiber|}`，其中 `r = orderOf a`。

证明：纤维中每个元素模 `r` 同余于 `x₀`（`pow_eq_iff_modEq`）且不小于 `x₀`，
故可写成 `x₀ + (y/r)·r`；再证 `y/r < card`（对 `t ≤ y/r` 的项构造单射到纤维）。
反向包含由基数相等得到。 -/
theorem fiber_eq_arith_general {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N} {x₀ : ℕ}
    (hx₀ : x₀ ∈ fiber a Q j) (hmin : ∀ y ∈ fiber a Q j, x₀ ≤ y) :
    fiber a Q j = (Finset.range (fiber a Q j).card).image
      (fun t => x₀ + t * orderOf a) := by
  classical
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hx₀r : x₀ < orderOf a := lt_orderOf_of_fiber_min hx₀ hmin
  have hx₀pow : ((a ^ x₀ : (ZMod N)ˣ) : ZMod N) = j := (mem_fiber.mp hx₀).2
  -- 纤维 ⊆ 等差数列：每个 `y ∈ fiber` 形如 `x₀ + (y/r)·r`，且 `y/r < card`
  have hsub : fiber a Q j ⊆ (Finset.range (fiber a Q j).card).image
      (fun t => x₀ + t * orderOf a) := by
    intro y hy
    have hyQ : y < Q := (mem_fiber.mp hy).1
    have hyge : x₀ ≤ y := hmin y hy
    have hmod : y ≡ x₀ [MOD orderOf a] :=
      (pow_eq_iff_modEq a y x₀).mp ((mem_fiber.mp hy).2.trans hx₀pow.symm)
    have hmod' : y % orderOf a = x₀ := by
      have h : y % orderOf a = x₀ % orderOf a := hmod
      rwa [Nat.mod_eq_of_lt hx₀r] at h
    have hyform : y = x₀ + y / orderOf a * orderOf a := by
      have h := Nat.div_add_mod y (orderOf a)
      rw [hmod'] at h
      calc y = orderOf a * (y / orderOf a) + x₀ := h.symm
        _ = x₀ + orderOf a * (y / orderOf a) := Nat.add_comm _ _
        _ = x₀ + y / orderOf a * orderOf a := by rw [Nat.mul_comm]
    -- `range (y/r + 1)` 的像全在纤维中
    have hsmall : (Finset.range (y / orderOf a + 1)).image
        (fun t => x₀ + t * orderOf a) ⊆ fiber a Q j := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      rw [Finset.mem_range] at ht
      rw [mem_fiber]
      refine ⟨?_, ?_⟩
      · calc x₀ + t * orderOf a ≤ x₀ + y / orderOf a * orderOf a :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) x₀
          _ = y := hyform.symm
          _ < Q := hyQ
      · rw [pow_add_mul_orderOf, hx₀pow]
    have hcard := Finset.card_le_card hsmall
    rw [Finset.card_image_of_injOn
      (arith_step_injOn x₀ (orderOf a) (y / orderOf a + 1) hrpos), Finset.card_range] at hcard
    rw [Finset.mem_image]
    exact ⟨y / orderOf a, Finset.mem_range.mpr (by omega), hyform.symm⟩
  -- 等差数列的基数 = `card`
  have hcard2 : ((Finset.range (fiber a Q j).card).image
      (fun t => x₀ + t * orderOf a)).card = (fiber a Q j).card := by
    rw [Finset.card_image_of_injOn
      (arith_step_injOn x₀ (orderOf a) (fiber a Q j).card hrpos), Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard2])

/-- 用纤维起点表述的等差数列结构。 -/
theorem fiber_eq_arith_fiberStart {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N}
    (hne : (fiber a Q j).Nonempty) :
    fiber a Q j = (Finset.range (fiber a Q j).card).image
      (fun t => fiberStart a Q j + t * orderOf a) :=
  fiber_eq_arith_general (fiberStart_mem hne) (fun y hy => fiberStart_le hne hy)

/-- 等差数列的末项仍在 `range Q` 内（末项是纤维元素）。 -/
theorem fiberStart_add_card_sub_one_lt_Q {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N}
    (hne : (fiber a Q j).Nonempty) :
    fiberStart a Q j + ((fiber a Q j).card - 1) * orderOf a < Q := by
  classical
  set T := (fiber a Q j).card with hT
  have hx₀ : fiberStart a Q j ∈ fiber a Q j := fiberStart_mem hne
  have hmin : ∀ y ∈ fiber a Q j, fiberStart a Q j ≤ y := fun y hy => fiberStart_le hne hy
  have harith : fiber a Q j = (Finset.range T).image
      (fun t => fiberStart a Q j + t * orderOf a) := by
    have h := fiber_eq_arith_general hx₀ hmin
    rwa [← hT] at h
  have hcardpos : 0 < T := by rw [hT]; exact Finset.card_pos.mpr hne
  have hmem : fiberStart a Q j + (T - 1) * orderOf a ∈ fiber a Q j := by
    rw [harith]
    exact Finset.mem_image.mpr ⟨T - 1, Finset.mem_range.mpr (by omega), rfl⟩
  exact (mem_fiber.mp hmem).1

/-- 等差数列的"下一项"已经越过 `range Q` 的右端点。 -/
theorem Q_le_fiberStart_add_card {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N}
    (hne : (fiber a Q j).Nonempty) :
    Q ≤ fiberStart a Q j + (fiber a Q j).card * orderOf a := by
  classical
  set T := (fiber a Q j).card with hT
  by_contra h
  rw [not_le] at h
  have hx₀ : fiberStart a Q j ∈ fiber a Q j := fiberStart_mem hne
  have hmin : ∀ y ∈ fiber a Q j, fiberStart a Q j ≤ y := fun y hy => fiberStart_le hne hy
  have harith : fiber a Q j = (Finset.range T).image
      (fun t => fiberStart a Q j + t * orderOf a) := by
    have h' := fiber_eq_arith_general hx₀ hmin
    rwa [← hT] at h'
  have hx₀pow : ((a ^ fiberStart a Q j : (ZMod N)ˣ) : ZMod N) = j :=
    (mem_fiber.mp hx₀).2
  have hmem : fiberStart a Q j + T * orderOf a ∈ fiber a Q j := by
    rw [mem_fiber]
    refine ⟨h, ?_⟩
    rw [pow_add_mul_orderOf, hx₀pow]
  rw [harith] at hmem
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_range] at ht
  have hteq : t = T := by
    have h2 : t * orderOf a = T * orderOf a := by omega
    exact Nat.eq_of_mul_eq_mul_right (orderOf_pos a) h2
  omega

/-- **算术引理**：等差数列 `{x₀ + t·r | t < T}` 的末项在 `range Q` 内、下一项越界时，
长度 `T` 满足 `⌊Q/r⌋ ≤ T ≤ ⌊Q/r⌋ + 1`。 -/
theorem card_bounds_of_arith_prog {Q r x₀ T : ℕ} (hr : 0 < r) (hx₀r : x₀ < r)
    (hT : 0 < T) (hlast : x₀ + (T - 1) * r < Q) (hnext : Q ≤ x₀ + T * r) :
    Q / r ≤ T ∧ T ≤ Q / r + 1 := by
  constructor
  · rw [Nat.div_le_iff_le_mul hr]
    omega
  · have h1 : T - 1 ≤ Q / r := by
      rw [Nat.le_div_iff_mul_le hr]
      omega
    omega

/-- **算术引理（理想情形）**：若还 `r ∣ Q`，则长度恰为 `Q / r`。 -/
theorem arith_prog_card_eq_of_dvd {Q r x₀ T : ℕ} (hr : 0 < r) (hx₀r : x₀ < r)
    (hT : 0 < T) (hlast : x₀ + (T - 1) * r < Q) (hnext : Q ≤ x₀ + T * r)
    (hdiv : r ∣ Q) : T = Q / r := by
  have hbounds := card_bounds_of_arith_prog hr hx₀r hT hlast hnext
  refine le_antisymm ?_ hbounds.1
  by_contra hlt
  rw [not_le] at hlt
  have h1 : Q / r + 1 ≤ T := hlt
  have h2 : Q / r ≤ T - 1 := by omega
  have h3 : (Q / r) * r ≤ (T - 1) * r := Nat.mul_le_mul_right _ h2
  have h4 : (Q / r) * r = Q := Nat.div_mul_cancel hdiv
  omega

/-- **第 1 级（一般纤维大小的精确界）**：对任意 `j`，只要纤维非空，其基数满足
`⌊Q/r⌋ = Q / r ≤ |fiber|` 且 `|fiber| ≤ Q / r + 1 = ⌈Q/r⌉`，其中 `r = orderOf a`。

**不假设 `r ∣ Q`**；一般情形下不同纤维的大小可在 `⌊Q/r⌋` 与 `⌈Q/r⌉` 之间变化。 -/
theorem fiber_card_bounds (a : (ZMod N)ˣ) (Q : ℕ) (j : ZMod N)
    (hne : (fiber a Q j).Nonempty) :
    Q / orderOf a ≤ (fiber a Q j).card ∧ (fiber a Q j).card ≤ Q / orderOf a + 1 := by
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hx₀r : fiberStart a Q j < orderOf a := fiberStart_lt_orderOf hne
  have hcardpos : 0 < (fiber a Q j).card := Finset.card_pos.mpr hne
  exact card_bounds_of_arith_prog hrpos hx₀r hcardpos
    (fiberStart_add_card_sub_one_lt_Q hne) (Q_le_fiberStart_add_card hne)

/-- **第 1 级推论**：一般情形下非空纤维大小只能是 `⌊Q/r⌋` 或 `⌊Q/r⌋ + 1`。 -/
theorem fiber_card_eq_or_add_one (a : (ZMod N)ˣ) (Q : ℕ) (j : ZMod N)
    (hne : (fiber a Q j).Nonempty) :
    (fiber a Q j).card = Q / orderOf a ∨ (fiber a Q j).card = Q / orderOf a + 1 := by
  have h := fiber_card_bounds a Q j hne
  omega

/-! ## 第 2 级：`measProb` 的精确分解公式（一般 `r`） -/

/-- **第 2 级（一般纤维上的相位和）**：若 `x₀` 是非空纤维的最小元，则
`fiberSum j = ω_Q^{k·x₀} · qftInner (card j) r Q k`（不再假设 `r ∣ Q`）。 -/
theorem fiber_sum_eq_general (a : (ZMod N)ˣ) (Q k : ℕ) {j : ZMod N} {x₀ : ℕ}
    (hx₀ : x₀ ∈ fiber a Q j) (hmin : ∀ y ∈ fiber a Q j, x₀ ≤ y) :
    fiberSum a Q k j
      = omegaQ Q ^ (k * x₀) * qftInner (fiber a Q j).card (orderOf a) Q k := by
  classical
  set T := (fiber a Q j).card with hT
  have hrpos : 0 < orderOf a := orderOf_pos a
  have harith : fiber a Q j = (Finset.range T).image (fun t => x₀ + t * orderOf a) := by
    have h := fiber_eq_arith_general hx₀ hmin
    rwa [← hT] at h
  have hinj : Set.InjOn (fun t => x₀ + t * orderOf a) ↑(Finset.range T) :=
    arith_step_injOn x₀ (orderOf a) T hrpos
  calc fiberSum a Q k j
      = ∑ t ∈ Finset.range T,
          omegaQ Q ^ (k * (x₀ + t * orderOf a)) := by
        rw [fiberSum, harith, Finset.sum_image hinj]
    _ = ∑ t ∈ Finset.range T,
          omegaQ Q ^ (k * x₀) * omegaQ Q ^ (t * (orderOf a * k)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show k * (x₀ + t * orderOf a) = k * x₀ + t * (orderOf a * k) from by ring,
          pow_add]
    _ = omegaQ Q ^ (k * x₀) *
          ∑ t ∈ Finset.range T,
            omegaQ Q ^ (t * (orderOf a * k)) := by
        rw [Finset.mul_sum]
    _ = omegaQ Q ^ (k * x₀) * qftInner T (orderOf a) Q k := rfl

/-- 用纤维起点表述的第 2 级分解。 -/
theorem fiber_sum_eq_dirichlet (a : (ZMod N)ˣ) (Q k : ℕ) (j : ZMod N)
    (hne : (fiber a Q j).Nonempty) :
    fiberSum a Q k j
      = omegaQ Q ^ (k * fiberStart a Q j) *
          qftInner (fiber a Q j).card (orderOf a) Q k :=
  fiber_sum_eq_general a Q k (fiberStart_mem hne) (fun y hy => fiberStart_le hne hy)

/-- **第 2 级（模平方与相因子无关）**：`‖fiberSum j‖² = ‖qftInner (card j) r Q k‖²`，
一般 `r` 下依然成立。 -/
theorem fiber_sum_norm_eq_general (a : (ZMod N)ˣ) (Q k : ℕ) {j : ZMod N} {x₀ : ℕ}
    (hx₀ : x₀ ∈ fiber a Q j) (hmin : ∀ y ∈ fiber a Q j, x₀ ≤ y) :
    Complex.normSq (fiberSum a Q k j)
      = Complex.normSq (qftInner (fiber a Q j).card (orderOf a) Q k) := by
  rw [fiber_sum_eq_general a Q k hx₀ hmin, Complex.normSq_mul]
  have h1 : Complex.normSq (omegaQ Q ^ (k * x₀)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, norm_omegaQ, one_pow]
    norm_num
  rw [h1, one_mul]

/-- 用纤维起点表述的第 2 级模平方等式。 -/
theorem fiber_sum_norm_eq_dirichlet (a : (ZMod N)ˣ) (Q k : ℕ) (j : ZMod N)
    (hne : (fiber a Q j).Nonempty) :
    Complex.normSq (fiberSum a Q k j)
      = Complex.normSq (qftInner (fiber a Q j).card (orderOf a) Q k) :=
  fiber_sum_norm_eq_general a Q k (fiberStart_mem hne) (fun y hy => fiberStart_le hne hy)

/-- 空纤维上的相位和为 `0`。 -/
theorem fiberSum_eq_zero_of_empty {a : (ZMod N)ˣ} {Q k : ℕ} {j : ZMod N}
    (h : fiber a Q j = ∅) : fiberSum a Q k j = 0 := by
  rw [fiberSum, h]
  simp

/-- 长度为 `0` 的 Dirichlet 内层和为 `0`。 -/
theorem qftInner_zero (r Q k : ℕ) : qftInner 0 r Q k = 0 := by
  rw [qftInner]
  simp

/-- **第 2 级（`measProb` 按纤维求和，一般 `r`）**：
`measProb ψ3' k = (1/Q²) · ∑_j ‖fiberSum j‖²`，**不假设 `r ∣ Q`**。

证明只用 `ψ3'_apply`（前因子 `qftCoeff·hMat n 0 0` 与 `j` 无关、
模平方为 `(1/Q)²`）与 `sum_fin_ite_eq_fiberSum`，与理想情形无关。 -/
theorem measProb_eq_sum_fibers (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) :
    measProb n N (ψ3' n N a) k
      = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ j : ZMod N, Complex.normSq (fiberSum a (2 ^ n) k.val j) := by
  classical
  have hterm : ∀ j : ZMod N, ψ3' n N a (k, j)
      = (QFT.qftCoeff n * ShorCircuit.hMat n 0 0) * fiberSum a (2 ^ n) k.val j := by
    intro j
    rw [ψ3'_apply, sum_fin_ite_eq_fiberSum n a k.val j]
  unfold measProb
  simp only [hterm, Complex.normSq_mul]
  have hAB : Complex.normSq (QFT.qftCoeff n) * Complex.normSq (ShorCircuit.hMat n 0 0)
      = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ := by
    rw [← Complex.normSq_mul, normSq_qftCoeff_mul_hMat]
  rw [hAB, Finset.mul_sum]

/-- **第 2 级（精确分解公式，按纤维长度 `card j` 的 Dirichlet 和）**：
一般 `r` 下
`measProb ψ3' k = (1/Q²) · ∑_j ‖qftInner (card j) r Q k‖²`，
其中每个非空纤维的长度 `card j` 只取 `⌊Q/r⌋` 或 `⌊Q/r⌋+1`（`fiber_card_bounds`）。 -/
theorem measProb_eq_sum_dirichlet (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) :
    measProb n N (ψ3' n N a) k
      = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ j : ZMod N,
            Complex.normSq (qftInner ((fiber a (2 ^ n) j).card)
              (orderOf a) (2 ^ n) k.val) := by
  classical
  rw [measProb_eq_sum_fibers]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hne : (fiber a (2 ^ n) j).Nonempty
  · exact fiber_sum_norm_eq_dirichlet a (2 ^ n) k.val j hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [fiberSum, qftInner, hne]

/-- 内层和的模平方与 `qftAmpR` 质量的关系：
`‖qftInner A r Q k‖² = (A·Q)·‖qftAmpR A r Q k‖²`（`Q > 0`）。
这是把第 2 级分解写成 `QFTPeak` 的振幅归一化形式的关键换算。 -/
theorem normSq_qftInner_eq_card_mul (A r Q k : ℕ) (hQ : 0 < Q) :
    Complex.normSq (qftInner A r Q k)
      = (((A * Q : ℕ)) : ℝ) * ‖qftAmpR A r Q k‖ ^ 2 := by
  by_cases hA : A = 0
  · subst hA
    simp [qftInner, qftAmpR, qftAmp, normCoeff]
  · have hAQ : (((A * Q : ℕ)) : ℝ) ≠ 0 := by
      have h : A * Q ≠ 0 := mul_ne_zero hA (Nat.pos_iff_ne_zero.mp hQ)
      exact_mod_cast h
    have hmain := normSq_qftAmpR A r Q k
    rw [← Complex.normSq_eq_norm_sq, hmain]
    field_simp

/-- **第 2 级（`qftAmpR` 归一化形式的精确分解）**：一般 `r` 下
`measProb ψ3' k = (1/Q) · ∑_j card j · ‖qftAmpR (card j) r Q k‖²`。

这把第 2 级的 `qftInner` 分解写成 `QFTPeak` 的振幅归一化形式
（`QFTPeakGeneral` 的 `angleWindow_prob_ge` 等 Dirichlet 估计正作用在
`‖qftAmpR A r Q k‖²` 上），为第 4 级的逐纤维组装提供接口。 -/
theorem measProb_eq_sum_fibers_qftAmpR (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) :
    measProb n N (ψ3' n N a) k
      = ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ j : ZMod N, (((fiber a (2 ^ n) j).card : ℕ) : ℝ) *
            ‖qftAmpR ((fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n) k.val‖ ^ 2 := by
  have hQpos : 0 < 2 ^ n := by positivity
  calc measProb n N (ψ3' n N a) k
      = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ j : ZMod N,
            Complex.normSq (qftInner ((fiber a (2 ^ n) j).card)
              (orderOf a) (2 ^ n) k.val) :=
        measProb_eq_sum_dirichlet n N a k
    _ = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ j : ZMod N, (((fiber a (2 ^ n) j).card * 2 ^ n : ℕ) : ℝ) *
            ‖qftAmpR ((fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n) k.val‖ ^ 2 := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => normSq_qftInner_eq_card_mul _ _ _ _ hQpos
    _ = ((2 ^ n : ℕ) : ℝ)⁻¹ * ((2 ^ n : ℕ) : ℝ)⁻¹ *
          (((2 ^ n : ℕ) : ℝ) *
            ∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) *
              ‖qftAmpR ((fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n) k.val‖ ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
    _ = ((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) *
            ‖qftAmpR ((fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n) k.val‖ ^ 2 := by
        field_simp

/-! ## 第 3 级：与理想情形 `AmpBridge` 的一致性 -/

/-- **第 3 级（一致性）**：若 `orderOf a ∣ 2^n`（理想情形），本模块的分解退化为
`AmpBridge` 的主定理：`measProb ψ3' k = ‖qftAmpR (Q/r) r Q k‖²`。

这里直接引用 `AmpBridge.measProb_ψ3'_eq_qftAmpR`（`Complex.normSq` 形式）。 -/
theorem measProb_eq_ampBridge_of_dvd (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hdiv : orderOf a ∣ 2 ^ n) (k : Fin (2 ^ n)) :
    measProb n N (ψ3' n N a) k
      = Complex.normSq (qftAmpR (2 ^ n / orderOf a) (orderOf a) (2 ^ n) k.val) :=
  measProb_ψ3'_eq_qftAmpR n N a hdiv k

/-- **第 3 级（一致性，范数平方形式）**：理想情形下
`measProb ψ3' k = ‖qftAmpR (Q/r) r Q k‖²`。 -/
theorem measProb_eq_ampBridge_norm_sq_of_dvd (n : ℕ) (N : ℕ) [NeZero N]
    (a : (ZMod N)ˣ) (hdiv : orderOf a ∣ 2 ^ n) (k : Fin (2 ^ n)) :
    measProb n N (ψ3' n N a) k
      = ‖qftAmpR (2 ^ n / orderOf a) (orderOf a) (2 ^ n) k.val‖ ^ 2 := by
  rw [measProb_eq_ampBridge_of_dvd n N a hdiv k, Complex.normSq_eq_norm_sq]

/-- **第 3 级（理想情形的纤维大小）**：`r = orderOf a` 且 `r ∣ Q` 时，每个非空纤维
的基数精确等于 `Q / r`（一般情形下则只可能取 `⌊Q/r⌋` 或 `⌈Q/r⌉`）。 -/
theorem fiber_card_eq_of_dvd (a : (ZMod N)ˣ) {Q : ℕ} (j : ZMod N)
    (hdiv : orderOf a ∣ Q) (hne : (fiber a Q j).Nonempty) :
    (fiber a Q j).card = Q / orderOf a := by
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hx₀r : fiberStart a Q j < orderOf a := fiberStart_lt_orderOf hne
  have hx₀mem : fiberStart a Q j ∈ fiber a Q j := fiberStart_mem hne
  have hx₀pow : ((a ^ fiberStart a Q j : (ZMod N)ˣ) : ZMod N) = j :=
    (mem_fiber.mp hx₀mem).2
  rw [fiber_eq_arith a hdiv hx₀r hx₀pow,
    Finset.card_image_of_injOn
      (arith_step_injOn (fiberStart a Q j) (orderOf a) (Q / orderOf a) hrpos),
    Finset.card_range]

/-! ## 第 4 级：峰值质量的条件形式与诚实边界 -/

/-- 每个测量结果的边缘 Born 质量不超过 `1`。 -/
theorem measProb_le_one' (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) : measProb n N (ψ3' n N a) k ≤ 1 := by
  have hsum := measProb_sum_one' n N a
  have hle : measProb n N (ψ3' n N a) k
      ≤ ∑ k' : Fin (2 ^ n), measProb n N (ψ3' n N a) k' :=
    Finset.single_le_sum (f := fun k' => measProb n N (ψ3' n N a) k')
      (fun k' _ => measProb_nonneg n N (ψ3' n N a) k') (Finset.mem_univ k)
  rwa [hsum] at hle

/-- **第 4 级（条件形式：逐点质量下界 ⟹ 窗口质量下界）**：
给定有限窗口 `W` 上的逐点质量下界 `hpeak : ∀ k ∈ W, c ≤ measProb ψ3' k`，
窗口上的总 Born 质量至少为 `|W| · c`。

**注意**：一般 `r ∤ Q` 时，`hpeak` 本身（即"每个窗口点的质量下界"）的**无条件**版本
仍是未证假设——需要逐纤维 Dirichlet 估计的组装（见文件头说明与
`peak_mass_general_of_fiber_bounds`）。本定理只机检"逐点下界 → 窗口质量"的计数步骤。 -/
theorem peak_mass_general_conditional {n : ℕ} {N : ℕ} [NeZero N] (a : (ZMod N)ˣ)
    (W : Finset (Fin (2 ^ n))) {c : ℝ}
    (hpeak : ∀ k ∈ W, c ≤ measProb n N (ψ3' n N a) k) :
    (W.card : ℝ) * c ≤ ∑ k ∈ W, measProb n N (ψ3' n N a) k := by
  calc (W.card : ℝ) * c = ∑ _k ∈ W, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ W, measProb n N (ψ3' n N a) k := Finset.sum_le_sum hpeak

/-- **第 4 级（题面字面形式的条件版本）**：题面把逐点假设写成 `c ≤ ‖measProb k‖²`。
因为 `measProb k ∈ [0,1]`（`measProb_nonneg`、`measProb_le_one'`），
`‖measProb k‖² = (measProb k)² ≤ measProb k`，故在 `0 ≤ c` 下该假设仍蕴含窗口质量
`≥ |W| · c`。 -/
theorem peak_mass_general_conditional_normSq {n : ℕ} {N : ℕ} [NeZero N]
    (a : (ZMod N)ˣ) (W : Finset (Fin (2 ^ n))) {c : ℝ} (hc : 0 ≤ c)
    (hpeak : ∀ k ∈ W, c ≤ ‖measProb n N (ψ3' n N a) k‖ ^ 2) :
    (W.card : ℝ) * c ≤ ∑ k ∈ W, measProb n N (ψ3' n N a) k := by
  refine peak_mass_general_conditional a W (fun k hk => ?_)
  have h1 : ‖measProb n N (ψ3' n N a) k‖ ^ 2 = (measProb n N (ψ3' n N a) k) ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  have h2 := hpeak k hk
  rw [h1] at h2
  have hnonneg : 0 ≤ measProb n N (ψ3' n N a) k := measProb_nonneg n N _ k
  have hle1 : measProb n N (ψ3' n N a) k ≤ 1 := measProb_le_one' n N a k
  have hm : (measProb n N (ψ3' n N a) k) ^ 2 ≤ measProb n N (ψ3' n N a) k := by
    have h : measProb n N (ψ3' n N a) k * (measProb n N (ψ3' n N a) k - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hnonneg (by linarith)
    nlinarith
  linarith

/-- **第 4 级（接到真实 Born 窗口质量，一般 `r`）**：若在可恢复窗口
`cfWindow (2^n) r` 上每个测量点的质量从下方被 `c` 控制，则窗口的 Born 质量
`windowMass` 至少为 `|窗口| · c`。

这是把窗口质量下界问题**归约到逐点质量下界**的接口；一般 `r ∤ Q` 时逐点下界
（即 Dirichlet 估计的组装）仍是显式假设。 -/
theorem windowMass_ge_of_pointwise {n : ℕ} {N : ℕ} [NeZero N] (a : (ZMod N)ˣ)
    (r : ℕ) {c : ℝ}
    (hpeak : ∀ (k : ℕ) (hk : k ∈ ShorBridge.cfWindow (2 ^ n) r),
      c ≤ measProb n N (ψ3' n N a) ⟨k, mem_cfWindow_lt hk⟩) :
    ((ShorBridge.cfWindow (2 ^ n) r).card : ℝ) * c
      ≤ windowMass n N (ψ3' n N a) r := by
  unfold windowMass
  calc ((ShorBridge.cfWindow (2 ^ n) r).card : ℝ) * c
      = ∑ _k ∈ ShorBridge.cfWindow (2 ^ n) r, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ ShorBridge.cfWindow (2 ^ n) r, measProbNat n N (ψ3' n N a) k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [measProbNat_of_lt n N (ψ3' n N a) (mem_cfWindow_lt hk)]
        exact hpeak k hk

/-- **第 4 级（组装接口：逐纤维 Dirichlet 下界 ⟹ 窗口质量下界）**：
给定窗口 `W` 内每个 `k` 与每个纤维 `j` 的逐纤维下界
`c j ≤ ‖qftAmpR (card j) r Q k‖²`，则 `W` 上的 Born 质量至少为
`|W| · (1/Q) · ∑_j card j · c j`。

**这正是把 `QFTPeakGeneral` 的逐长度 Dirichlet 估计组装起来的接口**：
由 `fiber_card_bounds`，每个非空纤维的长度 `card j` 只取 `⌊Q/r⌋` 或 `⌊Q/r⌋+1`；
对每个长度 `A`，`QFTPeak.angleWindow_prob_ge` 在其窗口 `angleWindow A Q r` 上给出
`‖qftAmpR A r Q k‖² ≥ 4A/(π²Q)`。要在**同一个**窗口 `W` 上同时使用这些估计，
需要取各窗口的交并给出 `∑_j (card j)²` 的纯算术下界；该组装步骤本文件**未**完成
（见文件头"关键如实说明"），故本定理以显式假设 `hb` 的形式机检组装步骤本身。 -/
theorem peak_mass_general_of_fiber_bounds {n : ℕ} {N : ℕ} [NeZero N] (a : (ZMod N)ˣ)
    (W : Finset (Fin (2 ^ n))) {c : ZMod N → ℝ}
    (hb : ∀ k ∈ W, ∀ j : ZMod N,
      c j ≤ ‖qftAmpR ((fiber a (2 ^ n) j).card) (orderOf a) (2 ^ n) k.val‖ ^ 2) :
    (W.card : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹ *
        ∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) * c j)
      ≤ ∑ k ∈ W, measProb n N (ψ3' n N a) k := by
  have hpoint : ∀ k ∈ W, (((2 ^ n : ℕ) : ℝ)⁻¹ *
        ∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) * c j)
      ≤ measProb n N (ψ3' n N a) k := by
    intro k hk
    rw [measProb_eq_sum_fibers_qftAmpR n N a k]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hb k hk j) (by positivity)
  calc (W.card : ℝ) * (((2 ^ n : ℕ) : ℝ)⁻¹ *
        ∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) * c j)
      = ∑ _k ∈ W, (((2 ^ n : ℕ) : ℝ)⁻¹ *
          ∑ j : ZMod N, ((fiber a (2 ^ n) j).card : ℝ) * c j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ W, measProb n N (ψ3' n N a) k := Finset.sum_le_sum hpoint

end

end AmpGeneral
end QC

/-! ## 公理审计（`#print axioms`） -/

/-! ### 第 0 级：纤维的起点与基本引理 -/
#print axioms QC.AmpGeneral.fiberStart_mem
#print axioms QC.AmpGeneral.fiberStart_le
#print axioms QC.AmpGeneral.lt_orderOf_of_fiber_min
#print axioms QC.AmpGeneral.fiberStart_lt_orderOf

/-! ### 第 1 级：一般纤维的等差数列结构与大小界 -/
#print axioms QC.AmpGeneral.fiber_eq_residue_filter
#print axioms QC.AmpGeneral.fiber_eq_arith_general
#print axioms QC.AmpGeneral.card_bounds_of_arith_prog
#print axioms QC.AmpGeneral.fiber_card_bounds
#print axioms QC.AmpGeneral.fiber_card_eq_or_add_one

/-! ### 第 2 级：`measProb` 的精确分解 -/
#print axioms QC.AmpGeneral.fiber_sum_eq_general
#print axioms QC.AmpGeneral.fiber_sum_norm_eq_general
#print axioms QC.AmpGeneral.measProb_eq_sum_fibers
#print axioms QC.AmpGeneral.measProb_eq_sum_dirichlet
#print axioms QC.AmpGeneral.normSq_qftInner_eq_card_mul
#print axioms QC.AmpGeneral.measProb_eq_sum_fibers_qftAmpR

/-! ### 第 3 级：与理想情形的一致性 -/
#print axioms QC.AmpGeneral.measProb_eq_ampBridge_of_dvd
#print axioms QC.AmpGeneral.measProb_eq_ampBridge_norm_sq_of_dvd
#print axioms QC.AmpGeneral.fiber_card_eq_of_dvd

/-! ### 第 4 级：条件形式与诚实边界 -/
#print axioms QC.AmpGeneral.peak_mass_general_conditional
#print axioms QC.AmpGeneral.peak_mass_general_conditional_normSq
#print axioms QC.AmpGeneral.windowMass_ge_of_pointwise
#print axioms QC.AmpGeneral.peak_mass_general_of_fiber_bounds
