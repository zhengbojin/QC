/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorHalf
import QC.ShorWindow
import QC.ShorBridge
import QC.ShorOrder2
import QC.Count2

/-!
# QC.ShorCombine：把「好样本 ≥ 1/2」与「可恢复窗口质量 ≥ (2/π²)·φ(r)/r」组装成乘积概率定理

本模块把已机检的两个概率因子在同一乘积样本空间上严格计数地组装起来：

* `QC.ShorHalf.half_good_unconditional`：对 `N = p*q`（`p, q` 互不相同奇素数），
  随机 `a : (ZMod N)ˣ` 是 `GoodSample`（阶为偶数且半幂 ≠ ±1）的概率 `≥ 1/2`；
* `QC.ShorWindow.mass_cfWindow_ge_phi_div*`：可恢复窗口 `cfWindow Q r` 上的
  QFT 振幅质量 `≥ (2/π²)·(φ(r)/r)`（理想情形 `A·r = Q`，或一般标度下）。

## 分级内容

**第 1 级（乘积计数）**：
`card_product_filter`：`(S ×ˢ T)` 上满足 `Good x.1 ∧ Win x.2` 的元素个数等于
`#(S.filter Good) * #(T.filter Win)`（`Finset.filter_product` + `Finset.card_product`）；
`card_univ_product_filter`（全空间形式）与 `natCard_prod_subtype`（`Nat.card` 子类型形式），
以及抽象概率等式 `prob_prod_eq`。

**第 2 级（概率形式）**：记 `unitCard N = Nat.card ((ZMod N)ˣ)`（任务书中的 `A`）、
`goodCount N = #{a | GoodSample a}`、`winCount Q r = #(cfWindow Q r)`、
`successCount N Q r = #{(a,k) | k < Q, GoodSample a ∧ k ∈ cfWindow Q r}`。则**等号**成立：
`goodCount/A · winCount/Q = successCount/(A·Q)`（`prodProb_eq_mul`；`successCount_eq` 用第 1 级）。
这里 `Q` 是一般自然数，任务书中 `Q = 2^n` 的情形是取 `Q := 2^n` 的特例（`winCount`、`winMass`
与 `Q` 的关系只经由 `cfWindow Q r` 进入，故 `2^n` 形式无需额外定义）。
由于 `half_good_unconditional` 给 `goodCount/A ≥ 1/2`，而 `mass_cfWindow...` 给的是
**窗口上的 QFT 概率质量**（振幅平方和，而非 `winCount/Q`），本模块对两种"k 侧"概率
**分别**给出结论并如实区分：

* `goodProb_mul_winMass_ge_phi_div`：`φ(r)/(π² r) ≤ goodProb N · winMass A r Q`
  （`winMass A r Q = ∑_{k∈cfWindow Q r} ‖qftAmpR A r Q k‖²` 是 QFT 测量的窗口概率质量；
  这就是"好样本概率 × 窗口概率质量"的乘积下界）；
* 在理想情形（`A·r = Q`）、一般标度（`2r² ≤ Q`、`2A(r-1) ≤ Q`、`Q ≤ 2Ar`）与普适特化
  （`Q = 2r², A = r`）下的三个机检推论：`goodProb_mul_winMass_ge_phi_div_ideal /
  _scale / _sq`。

**注意（如实的接口说明）**：`winCount/Q` 是"`k` 均匀分布"下的概率，而
`mass_cfWindow...` 界的是 QFT 振幅质量 `winMass`；二者一般**不相等**（前者是计数测度，
后者是 QFT 测量分布），本模块不声称它们可以互相替换，而是把两个因子都写成显式的
`goodProb · winMass` 乘积（`winMass` 在理想情形恰为概率分布，见 `QFTPeak.total_prob_eq_one`）。

**第 3 级（端到端）**：

* `SuccessEvent N Q r (a,k) := GoodSample a ∧ k ∈ cfWindow Q r`；
* `successEvent_imp_recover`：成功事件蕴含测量误差窗口中的 `k` 可经连分数恢复出
  `s/r`（分母恰为 `r`）——用 `ShorBridge.recover_of_mem_cfWindow`；
* `successEvent_imp_nontrivial_factor`：成功事件蕴含存在非平凡因子
  （`1 < d < N` 且 `d ∣ N`）——用 `ShorOrder2.factor_from_even_order`；
* `successMassProb N A r Q := ∑_a (if GoodSample a then 1/|(ZMod N)ˣ| else 0) · winMass A r Q`
  是"`a` 均匀、`k` 按 QFT 振幅质量"的乘积概率空间上成功事件的质量；
  `successMassProb_eq`：它等于 `goodProb N · winMass A r Q`（Fubini/乘积分解）；
  `successMassProb_ge_phi_div_ideal / _scale / _sq`：`≥ φ(r)/(π² r)`；
* 任务书字面形式（`a, k` 都均匀）：`uniform_exists_factor_prob_eq_one` 与
  `uniform_exists_factor_prob_ge_phi_div` 机检"存在非平凡因子"的计数概率恒为 `1`
  （当 `N = p*q` 时该事件只依赖 `N`，不依赖随机性），故所要求的不等式成立；
  但**如实说明**：这个字面版本是平凡的，算法真正的随机成功事件是 `SuccessEvent`，
  其概率下界正是上面的 `successMassProb` 结论。均匀 `k` 下 `SuccessEvent` 的概率是
  `(goodCount/A)·(winCount/Q)`（第 2 级等号），它一般**不**由 `φ(r)/(π²r)` 下界
  （`winCount/Q` 与 QFT 质量 `winMass` 是不同测度）。

**接口说明（`r` 与 `a` 的阶）**：本模块按任务书以参数 `r` 陈述，`cfWindow Q r` 中的 `r`
被理解为 `a` 的真实阶（Shor 算法中 `r = orderOf a`）。把"`k ∈ cfWindow Q r`"这一事件与
"`orderOf a = r` 的样本类"联系起来（按阶分层做概率混合）属于额外的接口假设，本模块
**不形式化**；`successEvent_imp_recover` 只说明窗口成员经连分数恢复出的分母恰为参数 `r`，
而因子归约 `GoodSample a ⇒ ∃ d` 不需要该接口（见 `successEvent_imp_nontrivial_factor`）。
因此本模块的端到端下界是**逐 `r`（给定阶）** 的版本，这是任务书允许的参数化陈述。

所有证明仅使用 Mathlib 标准公理，无 `sorry` / `admit` / 自造 axiom / `native_decide`；
文件末 `#print axioms` 机检公理依赖只有 `propext`、`Classical.choice`、`Quot.sound`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC
namespace ShorCombine

open scoped BigOperators

noncomputable section

/-! ## 第 1 级：有限乘积上的严格计数 -/

/-- **第 1 级（乘积基数）**：`(S ×ˢ T).card = S.card * T.card`（即 `Finset.card_product`）。 -/
theorem card_product_eq {α β : Type*} (S : Finset α) (T : Finset β) :
    (S ×ˢ T).card = S.card * T.card :=
  Finset.card_product S T

/-- **第 1 级（乘积计数）**：`S ×ˢ T` 中满足 `Good x.1 ∧ Win x.2` 的元素个数等于
`#(S.filter Good) * #(T.filter Win)`。

由 `Finset.filter_product`（乘积的过滤 = 过滤的乘积）与 `Finset.card_product` 得到。 -/
theorem card_product_filter {α β : Type*} (S : Finset α) (T : Finset β)
    (Good : α → Prop) (Win : β → Prop) [DecidablePred Good] [DecidablePred Win] :
    ((S ×ˢ T).filter (fun x : α × β => Good x.1 ∧ Win x.2)).card
      = (S.filter Good).card * (T.filter Win).card := by
  rw [Finset.filter_product, Finset.card_product]

/-- **第 1 级（全空间形式）**：
`#{x ∈ univ ×ˢ univ | Good x.1 ∧ Win x.2} = #{x | Good x} * #{y | Win y}`。 -/
theorem card_univ_product_filter {α β : Type*} [Fintype α] [Fintype β]
    (Good : α → Prop) (Win : β → Prop) [DecidablePred Good] [DecidablePred Win] :
    ((Finset.univ : Finset (α × β)).filter (fun x => Good x.1 ∧ Win x.2)).card
      = (Finset.univ.filter Good).card * (Finset.univ.filter Win).card := by
  classical
  have h : (Finset.univ : Finset (α × β))
      = (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext x
    simp
  rw [h, Finset.filter_product, Finset.card_product]

/-- **第 1 级（子类型/`Nat.card` 形式）**：
`#{x : α × β | Good x.1 ∧ Win x.2} = #{a | Good a} * #{b | Win b}`。 -/
theorem natCard_prod_subtype {α β : Type*} [Fintype α] [Fintype β]
    (Good : α → Prop) (Win : β → Prop) [DecidablePred Good] [DecidablePred Win] :
    Nat.card {x : α × β // Good x.1 ∧ Win x.2}
      = Nat.card {a : α // Good a} * Nat.card {b : β // Win b} := by
  classical
  rw [ShorHalf.natCard_subtype_eq_filter_card (fun x : α × β => Good x.1 ∧ Win x.2),
    ShorHalf.natCard_subtype_eq_filter_card Good,
    ShorHalf.natCard_subtype_eq_filter_card Win]
  rw [show (Finset.univ : Finset (α × β))
      = (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) from by
    ext x
    simp]
  rw [Finset.filter_product, Finset.card_product]

/-- **第 1 级（抽象概率形式）**：在均匀乘积分布下，联合事件的概率等于两个边际概率之积。 -/
theorem prob_prod_eq {α β : Type*} [Fintype α] [Fintype β]
    (Good : α → Prop) (Win : β → Prop) [DecidablePred Good] [DecidablePred Win]
    (hα : 0 < Nat.card α) (hβ : 0 < Nat.card β) :
    (Nat.card {x : α × β // Good x.1 ∧ Win x.2} : ℚ)
        / ((Nat.card α : ℚ) * (Nat.card β : ℚ))
      = (Nat.card {a : α // Good a} : ℚ) / (Nat.card α : ℚ)
        * ((Nat.card {b : β // Win b} : ℚ) / (Nat.card β : ℚ)) := by
  rw [natCard_prod_subtype Good Win]
  have hα0 : (Nat.card α : ℚ) ≠ 0 := by exact_mod_cast hα.ne'
  have hβ0 : (Nat.card β : ℚ) ≠ 0 := by exact_mod_cast hβ.ne'
  push_cast
  field_simp

/-! ## 第 2 级：Shor 乘积样本空间上的计数与概率 -/

/-- 单位群的大小（任务书中的 `A`）：`Nat.card ((ZMod N)ˣ)`。 -/
def unitCard (N : ℕ) : ℕ := Nat.card ((ZMod N)ˣ)

/-- 单位群非空，故大小为正。 -/
theorem unitCard_pos (N : ℕ) : 0 < unitCard N := by
  unfold unitCard
  exact Nat.card_pos

/-- 好样本数：`#{a : (ZMod N)ˣ | GoodSample a}`。 -/
def goodCount (N : ℕ) [NeZero N] : ℕ :=
  Nat.card {a : (ZMod N)ˣ // ShorOrder2.GoodSample a}

/-- 好样本数的过滤基数形式。 -/
theorem goodCount_eq_filter_card (N : ℕ) [NeZero N] :
    goodCount N
      = (Finset.univ.filter (fun a : (ZMod N)ˣ => ShorOrder2.GoodSample a)).card := by
  unfold goodCount
  exact ShorHalf.natCard_subtype_eq_filter_card _

/-- 可恢复窗口的基数：`#(cfWindow Q r)`（任务书中的 `WinCount`）。 -/
def winCount (Q r : ℕ) : ℕ := (ShorBridge.cfWindow Q r).card

/-- 乘积样本空间 `(ZMod N)ˣ × {0,…,Q-1}` 上的成功事件计数。 -/
def successCount (N Q r : ℕ) [NeZero N] : ℕ :=
  (((Finset.univ : Finset (ZMod N)ˣ) ×ˢ Finset.range Q).filter
    (fun x : (ZMod N)ˣ × ℕ =>
      ShorOrder2.GoodSample x.1 ∧ x.2 ∈ ShorBridge.cfWindow Q r)).card

/-- 可恢复窗口含于测量空间 `{0,…,Q-1}`。 -/
theorem cfWindow_subset_range (Q r : ℕ) : ShorBridge.cfWindow Q r ⊆ Finset.range Q := by
  intro k hk
  rw [ShorBridge.cfWindow, Finset.mem_filter] at hk
  exact hk.1

/-- 在 `{0,…,Q-1}` 上过滤"属于可恢复窗口"得到的恰是 `cfWindow Q r`。 -/
theorem filter_range_mem_cfWindow (Q r : ℕ) :
    (Finset.range Q).filter (fun k => k ∈ ShorBridge.cfWindow Q r)
      = ShorBridge.cfWindow Q r := by
  ext k
  constructor
  · intro hk
    rw [Finset.mem_filter] at hk
    exact hk.2
  · intro hk
    rw [Finset.mem_filter]
    exact ⟨cfWindow_subset_range Q r hk, hk⟩

/-- **第 2 级（乘积计数，等号）**：
`#{成功对} = goodCount N * winCount Q r`。这是第 1 级 `card_product_filter` 在
Shor 乘积样本空间上的实例：`S = (ZMod N)ˣ`、`T = {0,…,Q-1}`、
`Good = GoodSample`、`Win = (· ∈ cfWindow Q r)`；第二因子的过滤恰为 `cfWindow`。 -/
theorem successCount_eq (N Q r : ℕ) [NeZero N] :
    successCount N Q r = goodCount N * winCount Q r := by
  classical
  have h : successCount N Q r =
      (((Finset.univ : Finset (ZMod N)ˣ) ×ˢ Finset.range Q).filter
        (fun x : (ZMod N)ˣ × ℕ =>
          ShorOrder2.GoodSample x.1 ∧ x.2 ∈ ShorBridge.cfWindow Q r)).card := rfl
  rw [h, card_product_filter, filter_range_mem_cfWindow]
  unfold winCount
  rw [goodCount_eq_filter_card]

/-- **第 2 级（乘积概率，等号）**：
`(goodCount/A) · (winCount/Q) = #{成功对}/(A·Q)`，其中 `A = unitCard N`。 -/
theorem prodProb_eq_mul (N Q r : ℕ) [NeZero N] (hQ : 0 < Q) :
    (successCount N Q r : ℚ) / ((unitCard N : ℚ) * (Q : ℚ))
      = (goodCount N : ℚ) / (unitCard N : ℚ) * ((winCount Q r : ℚ) / (Q : ℚ)) := by
  rw [successCount_eq]
  have hM0 : (unitCard N : ℚ) ≠ 0 := by
    have h := unitCard_pos N
    exact_mod_cast h.ne'
  have hQ0 : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
  field_simp
  push_cast
  ring

/-- **第 2 级（乘积概率不等式）**：`(goodCount/A)·(winCount/Q) ≤ #{成功对}/(A·Q)`。
（由上面的等号得到；任务书要求的不等号成立。） -/
theorem prodProb_le_count (N Q r : ℕ) [NeZero N] (hQ : 0 < Q) :
    (goodCount N : ℚ) / (unitCard N : ℚ) * ((winCount Q r : ℚ) / (Q : ℚ))
      ≤ (successCount N Q r : ℚ) / ((unitCard N : ℚ) * (Q : ℚ)) := by
  rw [prodProb_eq_mul N Q r hQ]

/-- 好样本概率（`a` 均匀）：`GoodCount / |(ZMod N)ˣ|`。 -/
def goodProb (N : ℕ) [NeZero N] : ℝ := (goodCount N : ℝ) / (unitCard N : ℝ)

/-- 可恢复窗口上的 QFT 振幅**概率质量** `∑_{k∈cfWindow Q r} ‖qftAmpR A r Q k‖²`
（`Complex.normSq` 即 `‖·‖²`）。 -/
def winMass (A r Q : ℕ) : ℝ :=
  ∑ k ∈ ShorBridge.cfWindow Q r, Complex.normSq (QFTPeak.qftAmpR A r Q k)

/-- **第 2 级（好样本无条件概率 ≥ 1/2，实数形式）**：
由 `QC.ShorHalf.half_good_unconditional`（有理数形式）提升到实数。 -/
theorem goodProb_ge_half {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    (1 : ℝ) / 2 ≤ goodProb (p * q) := by
  unfold goodProb goodCount unitCard
  have h := ShorHalf.half_good_unconditional hp hq hpq hp2 hq2 (p := p) (q := q)
  have h' := Rat.cast_le (K := ℝ).mpr h
  push_cast at h'
  exact h'

/-- **第 2 级（乘积下界，一般假设形式）**：若窗口上的 QFT 质量至少为
`(2/π²)·(φ(r)/r)`，则"好样本概率 × 窗口质量"至少为 `(1/2)·(2/π²)·(φ(r)/r)`。 -/
theorem goodProb_mul_winMass_ge {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hmass : 2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ)) ≤ winMass A r Q) :
    (1 / 2 : ℝ) * (2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ)))
      ≤ goodProb (p * q) * winMass A r Q := by
  have hg := goodProb_ge_half hp hq hpq hp2 hq2 (p := p) (q := q)
  have hc : (0 : ℝ) ≤ 2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ)) := by positivity
  have hb : (0 : ℝ) ≤ goodProb (p * q) := le_trans (by norm_num) hg
  exact mul_le_mul hg hmass hc hb

/-- **第 2 级（最终乘积下界）**：
`φ(r)/(π²·r) ≤ goodProb N · winMass A r Q`，其中 `(1/2)·(2/π²)·(φ(r)/r) = φ(r)/(π² r)`。 -/
theorem goodProb_mul_winMass_ge_phi_div {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hr : 0 < r)
    (hmass : 2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ)) ≤ winMass A r Q) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ goodProb (p * q) * winMass A r Q := by
  have h := goodProb_mul_winMass_ge hp hq hpq hp2 hq2 (A := A) (Q := Q) (r := r) hmass
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : (1 / 2 : ℝ) * (2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ)))
      = (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ)) := by
    field_simp
  rwa [heq] at h

/-- **第 2 级（理想情形 `A·r = Q`）**：`φ(r)/(π²·r) ≤ goodProb N · winMass A r Q`，
其中窗口质量下界来自 `QC.ShorWindow.mass_cfWindow_ge_phi_div_scaled`。 -/
theorem goodProb_mul_winMass_ge_phi_div_ideal {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r) (hAr : A * r = Q) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ goodProb (p * q) * winMass A r Q := by
  refine goodProb_mul_winMass_ge_phi_div hp hq hpq hp2 hq2 hr ?_
  simpa only [winMass] using ShorWindow.mass_cfWindow_ge_phi_div_scaled hA hr hAr

/-- **第 2 级（一般标度）**：在 `0 < A, 0 < Q, 0 < r`、`2r² ≤ Q`、`2A(r-1) ≤ Q`、
`Q ≤ 2Ar` 下，`φ(r)/(π²·r) ≤ goodProb N · winMass A r Q`
（窗口质量下界来自 `QC.ShorWindow.mass_cfWindow_ge_phi_div_of_scale`）。 -/
theorem goodProb_mul_winMass_ge_phi_div_scale {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hQ : 0 < Q) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) (hhi : 2 * A * (r - 1) ≤ Q)
    (hlo : Q ≤ 2 * A * r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ goodProb (p * q) * winMass A r Q := by
  refine goodProb_mul_winMass_ge_phi_div hp hq hpq hp2 hq2 hr ?_
  simpa only [winMass] using
    ShorWindow.mass_cfWindow_ge_phi_div_of_scale hA hQ hr h2r2 hhi hlo

/-- **第 2 级（普适特化 `Q = 2r², A = r`）**：对每个 `r ≥ 1`，
`φ(r)/(π²·r) ≤ goodProb N · winMass r r (2r²)`
（窗口质量下界来自 `QC.ShorWindow.mass_cfWindow_ge_phi_div_sq`）。 -/
theorem goodProb_mul_winMass_ge_phi_div_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {r : ℕ}
    (hr : 0 < r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ goodProb (p * q) * winMass r r (2 * r ^ 2) := by
  refine goodProb_mul_winMass_ge_phi_div hp hq hpq hp2 hq2 hr ?_
  simpa only [winMass] using ShorWindow.mass_cfWindow_ge_phi_div_sq r hr

/-! ## 第 3 级：端到端成功事件 -/

/-- 存在非平凡真因子的事件（只依赖 `N`，与随机样本无关）。 -/
def HasNontrivialFactor (N : ℕ) : Prop := ∃ d, 1 < d ∧ d < N ∧ d ∣ N

/-- `HasNontrivialFactor` 的古典可判定性（用于有限过滤/计数）。 -/
noncomputable instance instDecidableHasNontrivialFactor (N : ℕ) :
    Decidable (HasNontrivialFactor N) :=
  Classical.dec _

/-- `N = p*q`（`p, q` 为 `> 2` 的素数）必有非平凡真因子（取 `d = p`）。 -/
theorem hasNontrivialFactor_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) : HasNontrivialFactor (p * q) := by
  refine ⟨p, by omega, ?_, Nat.dvd_mul_right p q⟩
  calc p = p * 1 := (Nat.mul_one p).symm
    _ < p * q := Nat.mul_lt_mul_of_pos_left (by omega : 1 < q) hp.pos

/-- **第 3 级（成功事件）**：`a` 是好样本，且测量值 `k` 落在阶 `r` 的可恢复窗口内。 -/
def SuccessEvent (N : ℕ) [NeZero N] (Q r : ℕ) (x : (ZMod N)ˣ × ℕ) : Prop :=
  ShorOrder2.GoodSample x.1 ∧ x.2 ∈ ShorBridge.cfWindow Q r

/-- **第 3 级（窗口 ⇒ 可恢复）**：成功事件中的测量值 `k` 可经连分数恢复出
分母恰为 `r` 的收敛项 `s/r`（`QC.ShorBridge.recover_of_mem_cfWindow`）。 -/
theorem successEvent_imp_recover {N Q r : ℕ} [NeZero N] {x : (ZMod N)ˣ × ℕ}
    (hx : SuccessEvent N Q r x) :
    ∃ s : ℕ, s < r ∧ Nat.Coprime s r ∧ ∃ m : ℕ,
      ((s : ℚ) / (r : ℚ)) = ((x.2 : ℝ) / (Q : ℝ)).convergent m ∧
        ((s : ℚ) / (r : ℚ)).den = r := by
  exact ShorBridge.recover_of_mem_cfWindow hx.2

/-- **第 3 级（成功事件 ⇒ 非平凡因子）**：若 `a` 是好样本（阶为偶数、半幂 ≠ ±1），
则由 `QC.ShorOrder2.factor_from_even_order` 得到 `N` 的非平凡真因子。

注意：这一步只用到成功事件的第一个分量 `GoodSample a`；窗口分量 `k ∈ cfWindow Q r`
（以及上面的连分数恢复）用于保证"测量值能恢复出阶 `r`"这一步，它与因子归约
`GoodSample ⇒ 因子` 是成功事件的两个独立组成部分。 -/
theorem successEvent_imp_nontrivial_factor {N Q r : ℕ} [NeZero N] (hN : 1 < N)
    {x : (ZMod N)ˣ × ℕ} (hx : SuccessEvent N Q r x) :
    ∃ d, 1 < d ∧ d < N ∧ d ∣ N := by
  obtain ⟨hg, -⟩ := hx
  exact ShorOrder2.factor_from_even_order hN x.1 rfl hg.1 hg.2.1 hg.2.2

/-- **第 3 级（乘积概率空间上的成功事件质量）**：
`∑_a (if GoodSample a then 1/|(ZMod N)ˣ| else 0) · winMass A r Q`，
即"`a` 均匀、`k` 按 QFT 振幅质量（并只计窗口部分）"时成功事件的质量。 -/
def successMassProb (N : ℕ) [NeZero N] (A r Q : ℕ) : ℝ :=
  ∑ a : (ZMod N)ˣ,
    (if ShorOrder2.GoodSample a then (unitCard N : ℝ)⁻¹ else 0) * winMass A r Q

/-- **第 3 级（乘积概率分解）**：
`successMassProb = goodProb N · winMass A r Q`（对 `a` 求和后因子 `winMass` 提出）。 -/
theorem successMassProb_eq (N : ℕ) [NeZero N] (A r Q : ℕ) :
    successMassProb N A r Q = goodProb N * winMass A r Q := by
  classical
  unfold successMassProb goodProb
  have h1 : ∀ a : (ZMod N)ˣ,
      (if ShorOrder2.GoodSample a then (unitCard N : ℝ)⁻¹ else 0) * winMass A r Q
        = if ShorOrder2.GoodSample a then ((unitCard N : ℝ)⁻¹ * winMass A r Q) else 0 := by
    intro a
    split <;> simp
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, goodCount_eq_filter_card]
  unfold unitCard
  have hM : (Nat.card ((ZMod N)ˣ) : ℝ) ≠ 0 := by
    have h := unitCard_pos N
    unfold unitCard at h
    exact_mod_cast h.ne'
  field_simp

/-- **第 3 级（端到端，理想情形）**：在理想标度 `A·r = Q` 下，
成功事件在乘积概率空间上的质量至少为 `φ(r)/(π²·r)`。 -/
theorem successMassProb_ge_phi_div_ideal {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r) (hAr : A * r = Q) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ successMassProb (p * q) A r Q := by
  rw [successMassProb_eq]
  exact goodProb_mul_winMass_ge_phi_div_ideal hp hq hpq hp2 hq2 hA hr hAr

/-- **第 3 级（端到端，一般标度）**：在
`0 < A, 0 < Q, 0 < r`、`2r² ≤ Q`、`2A(r-1) ≤ Q`、`Q ≤ 2Ar` 下，
成功事件的质量至少为 `φ(r)/(π²·r)`。 -/
theorem successMassProb_ge_phi_div_scale {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hQ : 0 < Q) (hr : 0 < r)
    (h2r2 : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) (hhi : 2 * A * (r - 1) ≤ Q)
    (hlo : Q ≤ 2 * A * r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ successMassProb (p * q) A r Q := by
  rw [successMassProb_eq]
  exact goodProb_mul_winMass_ge_phi_div_scale hp hq hpq hp2 hq2 hA hQ hr h2r2 hhi hlo

/-- **第 3 级（端到端，普适特化）**：取 `Q = 2r²`、`A = r`，对每个阶 `r ≥ 1`，
成功事件质量至少为 `φ(r)/(π²·r)`。 -/
theorem successMassProb_ge_phi_div_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {r : ℕ}
    (hr : 0 < r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ successMassProb (p * q) r r (2 * r ^ 2) := by
  rw [successMassProb_eq]
  exact goodProb_mul_winMass_ge_phi_div_sq hp hq hpq hp2 hq2 hr

/-- **第 3 级（端到端合成，理想情形）**：一条定理同时给出
1) 成功事件在乘积概率空间上的质量 `≥ φ(r)/(π²·r)`；
2) 成功事件（`GoodSample a ∧ k ∈ cfWindow Q r`）蕴含 `N = p*q` 存在非平凡真因子。

即"好样本 + 窗口可恢复 + 偶阶半幂 ≠ ±1"这条链的端到端结论：随机样本落入成功事件的
概率至少为 `φ(r)/(π² r)`，而一旦落入，`factor_from_even_order` 给出非平凡因子。 -/
theorem end_to_end_success_ideal {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] {A Q r : ℕ}
    (hA : 0 < A) (hr : 0 < r) (hAr : A * r = Q) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ)) ≤ successMassProb (p * q) A r Q ∧
      (∀ x : (ZMod (p * q))ˣ × ℕ,
        SuccessEvent (p * q) Q r x → HasNontrivialFactor (p * q)) := by
  constructor
  · exact successMassProb_ge_phi_div_ideal hp hq hpq hp2 hq2 hA hr hAr
  · intro x hx
    have hN : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
    exact successEvent_imp_nontrivial_factor hN hx

/-! ### 第 3 级：任务书字面形式（`a, k` 都均匀）的如实报告 -/

/-- **第 3 级（字面形式的概率，恒为 1）**：在均匀乘积样本空间
`(ZMod (p*q))ˣ × Fin Q`（`Q > 0`）上，"存在非平凡因子"事件的计数概率恒为 `1`，
因为该事件只依赖 `N = p*q`、与随机样本 `(a,k)` 无关（`p` 本身就是因子）。 -/
theorem uniform_exists_factor_prob_eq_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] (Q : ℕ) (hQ : 0 < Q) :
    ((Finset.univ.filter (fun _x : (ZMod (p * q))ˣ × Fin Q =>
        HasNontrivialFactor (p * q))).card : ℝ)
      / ((unitCard (p * q) : ℝ) * (Q : ℝ)) = 1 := by
  classical
  have hall : ∀ x ∈ (Finset.univ : Finset ((ZMod (p * q))ˣ × Fin Q)),
      HasNontrivialFactor (p * q) := by
    intro x _
    exact hasNontrivialFactor_mul_primes hp hq hp2 hq2
  rw [Finset.filter_true_of_mem hall, Finset.card_univ]
  have hcard : Fintype.card ((ZMod (p * q))ˣ × Fin Q) = unitCard (p * q) * Q := by
    rw [Fintype.card_prod, Fintype.card_fin]
    unfold unitCard
    rw [Nat.card_eq_fintype_card]
  rw [hcard, Nat.cast_mul]
  have hMQ : ((unitCard (p * q) : ℝ) * (Q : ℝ)) ≠ 0 := by
    have h1 : (0 : ℝ) < (unitCard (p * q) : ℝ) := by
      exact_mod_cast unitCard_pos (p * q)
    have h2 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    exact (mul_pos h1 h2).ne'
  exact div_self hMQ

/-- **第 3 级（任务书字面形式的最终不等式）**：
在均匀乘积样本空间上，`Pr[∃ d, 1<d<N, d∣N] ≥ φ(r)/(π² r)`。

**如实说明**：这个陈述为真但**平凡**：`N = p*q` 的因子存在性与随机性无关，概率恒为 `1`
（见 `uniform_exists_factor_prob_eq_one`），只要 `φ(r)/(π² r) ≤ 1`。算法真正的随机
成功事件是 `SuccessEvent`（`GoodSample a ∧ k ∈ cfWindow Q r`），其概率下界为
`successMassProb_ge_phi_div_ideal / _scale / _sq`；在均匀 `k` 下 `SuccessEvent` 的概率是
`(goodCount/A)·(winCount/Q)`（第 2 级等号），而窗口上的 QFT 质量 `winMass` 与计数测度
`winCount/Q` 不是同一个测度，故本模块不声称二者可互换。 -/
theorem uniform_exists_factor_prob_ge_phi_div {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (Q : ℕ) (hQ : 0 < Q) (r : ℕ) (hr : 0 < r) :
    (r.totient : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      ≤ ((Finset.univ.filter (fun _x : (ZMod (p * q))ˣ × Fin Q =>
          HasNontrivialFactor (p * q))).card : ℝ)
        / ((unitCard (p * q) : ℝ) * (Q : ℝ)) := by
  rw [uniform_exists_factor_prob_eq_one (p := p) (q := q) hp hq hp2 hq2 (Q := Q) hQ]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hφ : (r.totient : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.totient_le r
  have hπ2 : (2 : ℝ) ≤ Real.pi ^ 2 := by
    have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < Real.pi ^ 2 * (r : ℝ))]
  have hle : (r : ℝ) ≤ Real.pi ^ 2 * (r : ℝ) := by nlinarith [hπ2, hrpos]
  linarith [hφ, hle]

/-! ## 公理依赖检查（`#print axioms`） -/

#print axioms card_product_eq
#print axioms card_product_filter
#print axioms card_univ_product_filter
#print axioms natCard_prod_subtype
#print axioms prob_prod_eq
#print axioms successCount_eq
#print axioms prodProb_eq_mul
#print axioms prodProb_le_count
#print axioms goodProb_ge_half
#print axioms goodProb_mul_winMass_ge
#print axioms goodProb_mul_winMass_ge_phi_div
#print axioms goodProb_mul_winMass_ge_phi_div_ideal
#print axioms goodProb_mul_winMass_ge_phi_div_scale
#print axioms goodProb_mul_winMass_ge_phi_div_sq
#print axioms successEvent_imp_recover
#print axioms successEvent_imp_nontrivial_factor
#print axioms successMassProb_eq
#print axioms successMassProb_ge_phi_div_ideal
#print axioms successMassProb_ge_phi_div_scale
#print axioms successMassProb_ge_phi_div_sq
#print axioms hasNontrivialFactor_mul_primes
#print axioms end_to_end_success_ideal
#print axioms uniform_exists_factor_prob_eq_one
#print axioms uniform_exists_factor_prob_ge_phi_div

end

end ShorCombine
end QC
