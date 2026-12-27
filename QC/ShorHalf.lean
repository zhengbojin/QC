/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorOrder2

/-!
# Shor：随机 `a` 给出好样本的概率至少 1/2（数论部分）

设 `N = p * q`，其中 `p, q` 为互不相同奇素数。本模块形式化 Shor 算法数论部分中
"随机取 `a : (ZMod N)ˣ`，其阶为偶数且 `a^(r/2) ≠ ±1` 的概率至少为 `1/2`"。

## 分级内容

* 第 1 级（CRT 结构）：`crt`：`ZMod (p*q) ≃+* ZMod p × ZMod q`；
  `crtUnits`：`(ZMod (p*q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ`。
* 第 2 级（阶的 lcm 公式）：`crtUnits_orderOf`：`orderOf u = lcm (orderOf u.1) (orderOf u.2)`。
* 第 3 级（2-adic 判定）：记 `r_p = orderOf u.1`、`r_q = orderOf u.2`，
  `v2` 为 2-adic 赋值。`goodSample_iff`：`GoodSample a ↔ v2 r_p ≠ v2 r_q`；
  `good_of_v2_ne`、`bad_of_v2_eq`。
* 第 4 级（计数与无条件版本）：`card_layer_le`：在阶为偶数的有限循环群中，
  2-adic 赋值恰为 `k` 的元素至多占一半；由此得到 `half_good_nat_card`
  与 `half_good_unconditional`：好样本至少占一半（无条件）。

所有证明仅使用 Mathlib 标准公理，无 `sorry` / `admit` / 自造 axiom / `native_decide`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false

namespace QC
namespace ShorHalf

open scoped Classical

/-! ## 第 0 节：`ℕ` 上的 2-adic 赋值 -/

/-- `v2 n`：`n` 的 2-adic 赋值（即 `n` 的素因子分解中 `2` 的指数）。 -/
def v2 (n : ℕ) : ℕ := n.factorization 2

/-- `2 ^ k ∣ n ↔ k ≤ v2 n`（`n ≠ 0`）。 -/
theorem v2_two_pow_dvd_iff {n k : ℕ} (hn : n ≠ 0) : 2 ^ k ∣ n ↔ k ≤ v2 n :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn

/-- 由 `a ∣ n` 得 `v2 a ≤ v2 n`。 -/
theorem v2_le_of_dvd {a n : ℕ} (ha : a ≠ 0) (hn : n ≠ 0) (h : a ∣ n) : v2 a ≤ v2 n := by
  have h2 : 2 ^ v2 a ∣ a := (v2_two_pow_dvd_iff ha).mpr le_rfl
  exact (v2_two_pow_dvd_iff hn).mp (h2.trans h)

/-- `n` 的奇数部分：`n / 2 ^ v2 n`。 -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ v2 n

/-- 奇数部分乘回 2 的幂得到原数（`n ≠ 0`）。 -/
theorem pow_v2_mul_oddPart {n : ℕ} (_hn : n ≠ 0) : 2 ^ v2 n * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

/-- 奇数部分是奇数（`n ≠ 0`）。 -/
theorem not_two_dvd_oddPart {n : ℕ} (hn : n ≠ 0) : ¬ 2 ∣ oddPart n :=
  Nat.not_dvd_ordCompl Nat.prime_two hn

/-- 奇数部分的 2-adic 赋值为 `0`（`n ≠ 0`）。 -/
theorem v2_oddPart_eq_zero {n : ℕ} (hn : n ≠ 0) : v2 (oddPart n) = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_oddPart hn)

/-- `v2 (2 * a) = v2 a + 1`（`a ≠ 0`）。 -/
theorem v2_two_mul {a : ℕ} (ha : a ≠ 0) : v2 (2 * a) = v2 a + 1 := by
  show (2 * a).factorization 2 = a.factorization 2 + 1
  rw [Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) ha,
    Nat.Prime.factorization Nat.prime_two, Finsupp.add_apply, Finsupp.single_eq_same]
  omega

/-- `v2 (lcm a b) = max (v2 a) (v2 b)`（`a, b ≠ 0`）。 -/
theorem v2_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : v2 (a.lcm b) = max (v2 a) (v2 b) := by
  show (a.lcm b).factorization 2 = max (a.factorization 2) (b.factorization 2)
  rw [Nat.factorization_lcm ha hb]
  exact Finsupp.sup_apply _ _ 2

/-- **`dvd_half_iff`**：若 `l` 为偶数、`a > 0` 且 `a ∣ l`，则
`a ∣ l / 2 ↔ v2 a < v2 l`。 -/
theorem dvd_half_iff {a l : ℕ} (hl : 2 ∣ l) (hl0 : l ≠ 0) (ha0 : 0 < a) (hal : a ∣ l) :
    a ∣ l / 2 ↔ v2 a < v2 l := by
  have ha0' : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha0
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have h2a0 : 2 * a ≠ 0 := by positivity
  have hfac_a : a.factorization ≤ l.factorization :=
    (Nat.factorization_le_iff_dvd ha0' hl0).mpr hal
  -- `2 * a` 的素因子分解在第 `2` 个分量上恰比 `a` 多 `1`
  have h2afac : (2 * a).factorization 2 = a.factorization 2 + 1 := by
    rw [Nat.factorization_mul h2 ha0', Nat.Prime.factorization Nat.prime_two,
      Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  -- `2 * a ∣ l` 的判别（利用素因子分解逐点比较）
  have h2a_dvd_iff : 2 * a ∣ l ↔ v2 a + 1 ≤ v2 l := by
    rw [← Nat.factorization_le_iff_dvd h2a0 hl0, Finsupp.le_def]
    constructor
    · intro h
      have h2' := h 2
      rw [h2afac] at h2'
      simpa [v2] using h2'
    · intro h p
      by_cases hp : p = 2
      · subst hp
        rw [h2afac]
        simpa [v2] using h
      · have hsingle : Finsupp.single (2 : ℕ) 1 p = 0 :=
          Finsupp.single_eq_of_ne hp
        have hleft : (2 * a).factorization p = a.factorization p := by
          rw [Nat.factorization_mul h2 ha0', Nat.Prime.factorization Nat.prime_two,
            Finsupp.add_apply, hsingle, zero_add]
        rw [hleft]
        exact hfac_a p
  obtain ⟨m, hm⟩ := hl
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hl0 hm
  have hl2 : l / 2 = m := by rw [hm, Nat.mul_div_right m (by norm_num : 0 < 2)]
  rw [hl2]
  have h2am : 2 * a ∣ l ↔ a ∣ m := by
    rw [hm]
    exact Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)
  rw [← h2am]
  exact h2a_dvd_iff.trans (by omega)

/-! ## 第 1 级：CRT 结构 -/

section CRT

variable {p q : ℕ}

/-- 第 1 级：中国剩余定理给出的**环同构** `ZMod (p * q) ≃+* ZMod p × ZMod q`。 -/
noncomputable def crt (h : p.Coprime q) : ZMod (p * q) ≃+* ZMod p × ZMod q :=
  ZMod.chineseRemainder h

/-- 第 1 级：中国剩余定理诱导的**单位群同构**
`(ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ`。 -/
noncomputable def crtUnits (h : p.Coprime q) :
    (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (crt h).toMulEquiv).trans MulEquiv.prodUnits

/-- 单位 `u` 在 `crt` 下的像与 `crtUnits` 的两个分量一致。 -/
theorem crtUnits_val (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    crt h (u : ZMod (p * q)) =
      (((crtUnits h u).1 : ZMod p), ((crtUnits h u).2 : ZMod q)) := by
  simp [crtUnits, crt, MulEquiv.prodUnits, Units.mapEquiv]

/-- `crtUnits` 保持幂运算（逐分量形式）。 -/
theorem crtUnits_pow (h : p.Coprime q) (u : (ZMod (p * q))ˣ) (k : ℕ) :
    crt h (((u ^ k : (ZMod (p * q))ˣ) : ZMod (p * q))) =
      ((((crtUnits h u).1 ^ k : (ZMod p)ˣ) : ZMod p),
        (((crtUnits h u).2 ^ k : (ZMod q)ˣ) : ZMod q)) := by
  have hmap : crtUnits h (u ^ k) = (crtUnits h u) ^ k := map_pow (crtUnits h) u k
  rw [crtUnits_val h (u ^ k), hmap, Prod.pow_fst, Prod.pow_snd]

/-- `crt` 把 `-1` 送到 `(-1, -1)`。 -/
theorem crt_neg_one (h : p.Coprime q) :
    crt h (-1 : ZMod (p * q)) = ((-1 : ZMod p), (-1 : ZMod q)) := by
  have h1 : crt h (-1 : ZMod (p * q)) = (-1 : ZMod p × ZMod q) := by
    have := (crt h).map_neg (1 : ZMod (p * q))
    simp
  rw [h1]
  ext <;> simp

/-- 单位 `-1` 在 `crtUnits` 下的像：两个分量都是 `-1`。 -/
theorem crtUnits_neg_one (h : p.Coprime q) :
    crtUnits h (-1 : (ZMod (p * q))ˣ) = ((-1 : (ZMod p)ˣ), (-1 : (ZMod q)ˣ)) := by
  ext <;> simp [crtUnits, crt, MulEquiv.prodUnits, Units.mapEquiv]

end CRT

/-! ## 第 2 级：阶的 lcm 公式 -/

section OrderOf

variable {p q : ℕ}

/-- 第 2 级：`orderOf` 在单位群乘积上等于两个分量的阶的最小公倍数。 -/
theorem crtUnits_orderOf (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    orderOf (crtUnits h u) =
      (orderOf (crtUnits h u).1).lcm (orderOf (crtUnits h u).2) :=
  Prod.orderOf _

/-- 同构保持元素的阶：`orderOf u = orderOf (crtUnits u)`。 -/
theorem orderOf_eq_crtUnits (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    orderOf u = orderOf (crtUnits h u) :=
  (orderOf_injective (crtUnits h).toMonoidHom (crtUnits h).injective u).symm

/-- 由第 2 级得到：`orderOf u = lcm (orderOf u.1) (orderOf u.2)`。 -/
theorem orderOf_eq_lcm (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    orderOf u = (orderOf (crtUnits h u).1).lcm (orderOf (crtUnits h u).2) := by
  rw [orderOf_eq_crtUnits h u, crtUnits_orderOf h u]

end OrderOf

/-! ## 第 3 级：2-adic 判定 -/

/-- 第 3 级关键命题（**好样本的 2-adic 刻画**）：对 `N = p * q`（`p, q` 奇素数，
`p ≠ q`），`a : (ZMod N)ˣ` 是好样本当且仅当其两个 CRT 分量的阶的 2-adic 赋值不同。

直观：`r = lcm r_p r_q`；`a^(r/2)` 的两个分量各自平方为 `1`，故各为 `±1`；
`r_p`（或 `r_q`）的 2-adic 赋值达到最大者对应分量为 `-1`，另一个为 `1`。
故 `a^(r/2) = -1` 当且仅当两个 2-adic 赋值相等；`r` 为奇数亦当且仅当两者都等于 `0`。 -/
theorem goodSample_iff {p q : ℕ} (h : p.Coprime q) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] (u : (ZMod (p * q))ˣ) :
    QC.ShorOrder2.GoodSample u ↔
      v2 (orderOf (crtUnits h u).1) ≠ v2 (orderOf (crtUnits h u).2) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (2 < p) := ⟨hp2⟩
  haveI : Fact (2 < q) := ⟨hq2⟩
  -- 记 `r = orderOf u`，`r_p, r_q` 为两个分量的阶
  have hdiv1 : orderOf (crtUnits h u).1 ∣ orderOf u := by
    rw [orderOf_eq_lcm h u]; exact Nat.dvd_lcm_left _ _
  have hdiv2 : orderOf (crtUnits h u).2 ∣ orderOf u := by
    rw [orderOf_eq_lcm h u]; exact Nat.dvd_lcm_right _ _
  have hr0 : orderOf u ≠ 0 := (orderOf_pos u).ne'
  have hmax : v2 (orderOf u) =
      max (v2 (orderOf (crtUnits h u).1)) (v2 (orderOf (crtUnits h u).2)) := by
    rw [orderOf_eq_lcm h u]
    exact v2_lcm (orderOf_pos _).ne' (orderOf_pos _).ne'
  -- `x`：`a^(r/2)` 在 `ZMod N` 中的值；`xp, xq`：其两个 CRT 分量
  set x : ZMod (p * q) := ((u ^ (orderOf u / 2) : (ZMod (p * q))ˣ) : ZMod (p * q)) with hx
  set xp : ZMod p := (((crtUnits h u).1 ^ (orderOf u / 2) : (ZMod p)ˣ) : ZMod p) with hxp
  set xq : ZMod q := (((crtUnits h u).2 ^ (orderOf u / 2) : (ZMod q)ˣ) : ZMod q) with hxq
  have hx_crt : crt h x = (xp, xq) := by
    rw [hx, hxp, hxq]
    exact crtUnits_pow h u (orderOf u / 2)
  -- `xp = 1` 与 `r_p ∣ r/2` 等价（无需 `r` 偶）
  have hxp_one_iff : xp = 1 ↔ orderOf (crtUnits h u).1 ∣ orderOf u / 2 := by
    rw [hxp, orderOf_dvd_iff_pow_eq_one]
    exact Units.val_eq_one
  have hxq_one_iff : xq = 1 ↔ orderOf (crtUnits h u).2 ∣ orderOf u / 2 := by
    rw [hxq, orderOf_dvd_iff_pow_eq_one]
    exact Units.val_eq_one
  -- `x = 1` 的判定：两个分量都整除 `r/2`
  have hx_one : x = 1 ↔ (orderOf (crtUnits h u).1 ∣ orderOf u / 2 ∧
      orderOf (crtUnits h u).2 ∣ orderOf u / 2) := by
    constructor
    · intro hx1
      have hcrt : crt h x = crt h 1 := by rw [hx1]
      rw [hx_crt, map_one] at hcrt
      have hpair : xp = 1 ∧ xq = 1 := by simpa using hcrt
      exact ⟨hxp_one_iff.mp hpair.1, hxq_one_iff.mp hpair.2⟩
    · rintro ⟨hd1, hd2⟩
      have h1 : xp = 1 := hxp_one_iff.mpr hd1
      have h2 : xq = 1 := hxq_one_iff.mpr hd2
      apply (crt h).injective
      rw [hx_crt, map_one, h1, h2]
      rfl
  -- `x = -1` 的判定（需要 `r` 偶）：两个分量都不整除 `r/2`
  have hx_neg_one (hre : Even (orderOf u)) :
      x = -1 ↔ (¬ orderOf (crtUnits h u).1 ∣ orderOf u / 2 ∧
        ¬ orderOf (crtUnits h u).2 ∣ orderOf u / 2) := by
    -- 两个分量平方为 `1`，故各为 `±1`
    have hxp_sq : xp ^ 2 = 1 := by
      rw [hxp]
      have hpow : ((crtUnits h u).1 ^ (orderOf u / 2) : (ZMod p)ˣ) ^ 2 = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel hre.two_dvd]
        exact orderOf_dvd_iff_pow_eq_one.mp hdiv1
      exact (Units.val_pow_eq_pow_val _ 2).symm.trans (by rw [hpow]; rfl)
    have hxq_sq : xq ^ 2 = 1 := by
      rw [hxq]
      have hpow : ((crtUnits h u).2 ^ (orderOf u / 2) : (ZMod q)ˣ) ^ 2 = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel hre.two_dvd]
        exact orderOf_dvd_iff_pow_eq_one.mp hdiv2
      exact (Units.val_pow_eq_pow_val _ 2).symm.trans (by rw [hpow]; rfl)
    have hp_ne : (1 : ZMod p) ≠ -1 := Ne.symm ZMod.neg_one_ne_one
    have hq_ne : (1 : ZMod q) ≠ -1 := Ne.symm ZMod.neg_one_ne_one
    constructor
    · intro hx1
      have hcrt : crt h x = crt h (-1) := by rw [hx1]
      rw [hx_crt, crt_neg_one] at hcrt
      have hpair : xp = -1 ∧ xq = -1 := by simpa using hcrt
      constructor
      · intro hd1
        have h1 : xp = 1 := hxp_one_iff.mpr hd1
        rw [h1] at hpair
        exact hp_ne hpair.1
      · intro hd2
        have h2 : xq = 1 := hxq_one_iff.mpr hd2
        rw [h2] at hpair
        exact hq_ne hpair.2
    · rintro ⟨hnd1, hnd2⟩
      have h1 : xp = -1 :=
        (sq_eq_one_iff.mp hxp_sq).resolve_left (fun hv => hnd1 (hxp_one_iff.mp hv))
      have h2 : xq = -1 :=
        (sq_eq_one_iff.mp hxq_sq).resolve_left (fun hv => hnd2 (hxq_one_iff.mp hv))
      apply (crt h).injective
      rw [hx_crt, crt_neg_one, h1, h2]
  constructor
  · -- 好样本 ⟹ 两个分量阶的 2-adic 赋值不同
    intro hg
    rw [QC.ShorOrder2.GoodSample] at hg
    obtain ⟨hre, -, hx2⟩ := hg
    intro hne
    have hnd1 : ¬ orderOf (crtUnits h u).1 ∣ orderOf u / 2 := by
      intro hd1
      have hlt1 : v2 (orderOf (crtUnits h u).1) < v2 (orderOf u) :=
        (dvd_half_iff hre.two_dvd hr0 (orderOf_pos _) hdiv1).mp hd1
      rw [hmax, hne, max_self] at hlt1
      exact absurd hlt1 (lt_irrefl _)
    have hnd2 : ¬ orderOf (crtUnits h u).2 ∣ orderOf u / 2 := by
      intro hd2
      have hlt2 : v2 (orderOf (crtUnits h u).2) < v2 (orderOf u) :=
        (dvd_half_iff hre.two_dvd hr0 (orderOf_pos _) hdiv2).mp hd2
      rw [hmax, hne, max_self] at hlt2
      exact absurd hlt2 (lt_irrefl _)
    have hxm : x = -1 := (hx_neg_one hre).mpr ⟨hnd1, hnd2⟩
    exact hx2 (hx ▸ hxm)
  · -- 两个分量阶的 2-adic 赋值不同 ⟹ 好样本
    intro hne
    -- `r` 为偶数
    have hmax0 : v2 (orderOf u) ≠ 0 := by
      rw [hmax]
      intro h0
      have h01 : v2 (orderOf (crtUnits h u).1) = 0 := by
        have := h0; rw [Nat.max_eq_zero_iff] at this; exact this.1
      have h02 : v2 (orderOf (crtUnits h u).2) = 0 := by
        have := h0; rw [Nat.max_eq_zero_iff] at this; exact this.2
      exact hne (h01.trans h02.symm)
    have h2dvd : 2 ∣ orderOf u := by
      rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hr0]
      exact Nat.one_le_iff_ne_zero.mpr hmax0
    have hre : Even (orderOf u) := even_iff_two_dvd.mpr h2dvd
    -- `x ≠ 1`
    have hx_ne_one : x ≠ 1 := by
      intro hx1
      rw [hx_one] at hx1
      have hlt1 : v2 (orderOf (crtUnits h u).1) < v2 (orderOf u) :=
        (dvd_half_iff h2dvd hr0 (orderOf_pos _) hdiv1).mp hx1.1
      have hlt2 : v2 (orderOf (crtUnits h u).2) < v2 (orderOf u) :=
        (dvd_half_iff h2dvd hr0 (orderOf_pos _) hdiv2).mp hx1.2
      rw [hmax] at hlt1 hlt2
      rcases max_cases (v2 (orderOf (crtUnits h u).1)) (v2 (orderOf (crtUnits h u).2)) with
        ⟨hm, -⟩ | ⟨hm, -⟩
      · rw [hm] at hlt1; exact absurd hlt1 (lt_irrefl _)
      · rw [hm] at hlt2; exact absurd hlt2 (lt_irrefl _)
    -- `x ≠ -1`
    have hx_ne_neg : x ≠ -1 := by
      intro hxm
      rw [hx_neg_one hre] at hxm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmaxeq : v2 (orderOf u) = v2 (orderOf (crtUnits h u).2) := by
          rw [hmax]; exact max_eq_right (le_of_lt hlt)
        have hd1 : orderOf (crtUnits h u).1 ∣ orderOf u / 2 :=
          (dvd_half_iff h2dvd hr0 (orderOf_pos _) hdiv1).mpr (by rw [hmaxeq]; exact hlt)
        exact hxm.1 hd1
      · have hmaxeq : v2 (orderOf u) = v2 (orderOf (crtUnits h u).1) := by
          rw [hmax]; exact max_eq_left (le_of_lt hgt)
        have hd2 : orderOf (crtUnits h u).2 ∣ orderOf u / 2 :=
          (dvd_half_iff h2dvd hr0 (orderOf_pos _) hdiv2).mpr (by rw [hmaxeq]; exact hgt)
        exact hxm.2 hd2
    rw [QC.ShorOrder2.GoodSample]
    exact ⟨hre, fun hv => hx_ne_one (hx.symm ▸ hv), fun hv => hx_ne_neg (hx.symm ▸ hv)⟩

/-- 第 3 级：2-adic 赋值不同则必为好样本。 -/
theorem good_of_v2_ne {p q : ℕ} (h : p.Coprime q) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] (u : (ZMod (p * q))ˣ)
    (hne : v2 (orderOf (crtUnits h u).1) ≠ v2 (orderOf (crtUnits h u).2)) :
    QC.ShorOrder2.GoodSample u :=
  (goodSample_iff h hp hq hp2 hq2 u).mpr hne

/-- 第 3 级：两个分量阶的 2-adic 赋值相等则为坏样本。 -/
theorem bad_of_v2_eq {p q : ℕ} (h : p.Coprime q) (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] (u : (ZMod (p * q))ˣ)
    (he : v2 (orderOf (crtUnits h u).1) = v2 (orderOf (crtUnits h u).2)) :
    ¬ QC.ShorOrder2.GoodSample u :=
  fun hg => (goodSample_iff h hp hq hp2 hq2 u).mp hg he

/-! ## 第 4 级：循环群中按 2-adic 赋值分层的计数 -/

/-- 有限类型上子类型的基数等于过滤后的 `Finset` 基数。 -/
theorem natCard_subtype_eq_filter_card {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    Nat.card {x : α // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype P

/-- 幂映射的核（作为子类型）的基数等于满足 `x ^ d = 1` 的元素的 `Finset` 基数。 -/
theorem natCard_ker_eq_filter_card {G : Type*} [CommGroup G] [Fintype G] (d : ℕ) :
    Nat.card ↥(powMonoidHom d : G →* G).ker =
      (Finset.univ.filter (fun x : G => x ^ d = 1)).card := by
  rw [Nat.card_eq_fintype_card]
  have h := Fintype.card_subtype (fun x : G => (powMonoidHom d : G →* G) x = 1)
  simpa [MonoidHom.mem_ker, powMonoidHom_apply] using h

/-- `(2^a).gcd (2^b) = 2^(min a b)`。 -/
theorem gcd_two_pow (a b : ℕ) : (2 ^ a).gcd (2 ^ b) = 2 ^ min a b := by
  rcases le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow 2 h)]
  · rw [Nat.min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 h)]

/-- **第 4 级核心计数引理**：设 `G` 是阶为偶数的有限循环群，则对任意 `k`，
`G` 中满足 `v2 (orderOf x) = k` 的元素至多占一半。

证明：设 `n = |G|`、`n = 2^e * m`（`m` 奇）。对任意 `j`，集合
`{x : v2 (orderOf x) ≤ j} = ker(· ^ (2^j * m))` 是一个核，其基数由
`IsCyclic.card_powMonoidHom_ker` 给出为 `gcd(n, 2^j * m) = 2^(min e j) * m`。
因此 `v2 = k` 这一层的基数为相邻两层之差，即 `2^(k-1) * m ≤ 2^(e-1) * m = n/2`
（`k = 0` 时该层为 `m ≤ n/2`）。 -/
theorem card_layer_le {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    (h2 : 2 ∣ Fintype.card G) (k : ℕ) :
    Nat.card {x : G // v2 (orderOf x) = k} ≤ Nat.card G / 2 := by
  classical
  set n := Nat.card G with hn
  have hn0 : n ≠ 0 := Nat.card_pos.ne'
  set e := v2 n with he
  set m := oddPart n with hm
  have hmul : 2 ^ e * m = n := pow_v2_mul_oddPart hn0
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact hn0 hmul.symm
  have hmfac2 : m.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_oddPart hn0)
  have he1 : 1 ≤ e := by
    have h : 2 ∣ n := by
      rw [hn, Nat.card_eq_fintype_card]
      exact h2
    rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0] at h
    exact h
  have hfac_pow : ∀ j : ℕ, (2 ^ j).factorization = Finsupp.single (2 : ℕ) j := fun j =>
    Nat.Prime.factorization_pow Nat.prime_two
  have hfac_mul : ∀ j : ℕ,
      (2 ^ j * m).factorization = Finsupp.single (2 : ℕ) j + m.factorization := by
    intro j
    rw [Nat.factorization_mul (by positivity : (2 : ℕ) ^ j ≠ 0) hm0, hfac_pow j]
  have hfac2 : ∀ j : ℕ, (2 ^ j * m).factorization 2 = j := by
    intro j
    rw [hfac_mul j, Finsupp.add_apply, Finsupp.single_eq_same, hmfac2, add_zero]
  -- `v2 (orderOf x) ≤ j ↔ x ^ (2^j * m) = 1`
  have hlayer : ∀ (x : G) (j : ℕ), v2 (orderOf x) ≤ j ↔ x ^ (2 ^ j * m) = 1 := by
    intro x j
    constructor
    · intro hle
      have hordvd : orderOf x ∣ n := by
        rw [hn]
        exact orderOf_dvd_natCard x
      have hordfac : (orderOf x).factorization ≤ n.factorization :=
        (Nat.factorization_le_iff_dvd (orderOf_pos x).ne' hn0).mpr hordvd
      have hn_split : n.factorization = Finsupp.single (2 : ℕ) e + m.factorization := by
        conv_lhs => rw [← hmul]
        rw [Nat.factorization_mul (by positivity : (2 : ℕ) ^ e ≠ 0) hm0, hfac_pow e]
      have hfac_le : (orderOf x).factorization ≤ (2 ^ j * m).factorization := by
        rw [hfac_mul j, Finsupp.le_def]
        intro p
        rw [Finsupp.add_apply]
        by_cases hp : p = 2
        · subst hp
          rw [Finsupp.single_eq_same, hmfac2, add_zero]
          exact hle
        · rw [Finsupp.single_eq_of_ne hp, zero_add]
          have := (Finsupp.le_def.mp hordfac) p
          rw [hn_split, Finsupp.add_apply, Finsupp.single_eq_of_ne hp, zero_add] at this
          exact this
      exact orderOf_dvd_iff_pow_eq_one.mp
        ((Nat.factorization_le_iff_dvd (orderOf_pos x).ne'
          (by positivity : 2 ^ j * m ≠ 0)).mp hfac_le)
    · intro hx
      have hdvd : orderOf x ∣ 2 ^ j * m := orderOf_dvd_iff_pow_eq_one.mpr hx
      have hle := v2_le_of_dvd (orderOf_pos x).ne' (by positivity : 2 ^ j * m ≠ 0) hdvd
      have hle' : v2 (orderOf x) ≤ (2 ^ j * m).factorization 2 := hle
      rwa [hfac2 j] at hle'
  -- `≤ j` 层的基数
  have hcardA : ∀ j : ℕ, Nat.card {x : G // v2 (orderOf x) ≤ j} = 2 ^ min e j * m := by
    intro j
    have hset : (Finset.univ.filter (fun x : G => v2 (orderOf x) ≤ j)) =
        (Finset.univ.filter (fun x : G => x ^ (2 ^ j * m) = 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlayer x j
    rw [natCard_subtype_eq_filter_card (fun x : G => v2 (orderOf x) ≤ j), hset,
      ← natCard_ker_eq_filter_card (G := G) (2 ^ j * m),
      IsCyclic.card_powMonoidHom_ker G (2 ^ j * m), ← hn, ← hmul,
      Nat.gcd_mul_right, gcd_two_pow]
  -- 相邻层之差
  have hdiff : ∀ j : ℕ,
      Nat.card {x : G // v2 (orderOf x) = j + 1} =
        (2 ^ min e (j + 1) * m) - (2 ^ min e j * m) := by
    intro j
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x : G => v2 (orderOf x) ≤ j + 1))
      (p := fun x => v2 (orderOf x) ≤ j)
    have h1 : (Finset.univ.filter (fun x : G => v2 (orderOf x) ≤ j + 1)).filter
        (fun x => v2 (orderOf x) ≤ j) =
        Finset.univ.filter (fun x : G => v2 (orderOf x) ≤ j) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have h2' : (Finset.univ.filter (fun x : G => v2 (orderOf x) ≤ j + 1)).filter
        (fun x => ¬ v2 (orderOf x) ≤ j) =
        Finset.univ.filter (fun x : G => v2 (orderOf x) = j + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [h1, h2'] at hsplit
    rw [← natCard_subtype_eq_filter_card (fun x : G => v2 (orderOf x) = j + 1),
      ← natCard_subtype_eq_filter_card (fun x : G => v2 (orderOf x) ≤ j + 1),
      ← natCard_subtype_eq_filter_card (fun x : G => v2 (orderOf x) ≤ j)] at hsplit
    rw [hcardA (j + 1), hcardA j] at hsplit
    omega
  have hn2 : n / 2 = 2 ^ (e - 1) * m := by
    rw [← hmul]
    have h2e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 from (Nat.sub_add_cancel he1).symm]
      rw [pow_succ, mul_comm]
    rw [h2e, mul_assoc]
    exact Nat.mul_div_right _ (by norm_num : 0 < 2)
  rcases k with _ | j
  · -- `k = 0`
    have hf0 : Nat.card {x : G // v2 (orderOf x) = 0} =
        Nat.card {x : G // v2 (orderOf x) ≤ 0} := by
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight (fun x => by omega)
    rw [hf0, hcardA 0, hn2, Nat.min_eq_right (Nat.zero_le e), pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left m (by positivity : 0 < 2 ^ (e - 1))
  · -- `k = j + 1`
    rw [hdiff j, hn2]
    by_cases hle : j + 1 ≤ e
    · rw [Nat.min_eq_right hle, Nat.min_eq_right (le_trans (Nat.le_succ j) hle)]
      have h2pow : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by
        rw [pow_succ]
        ring
      rw [h2pow]
      have hsub : 2 * (2 ^ j * m) - 2 ^ j * m = 2 ^ j * m := by omega
      rw [hsub]
      exact Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have hje : e ≤ j := by omega
      rw [Nat.min_eq_left (by omega : e ≤ j + 1), Nat.min_eq_left hje]
      simp

/-! ## 第 4 级：无条件版本（好样本至少占一半） -/

/-- 第 4 级：`N = p * q`（`p, q` 为互不相同奇素数）时，好样本至少占一半
（`ℕ` 形式：`2 * 好样本数 ≥ 总数`）。

证明：`(ZMod N)ˣ ≅ (ZMod p)ˣ × (ZMod q)ˣ`，坏样本为两个分量阶的 2-adic 赋值相等者。
按第一个分量分组，每组的大小由 `card_layer_le` 界定为 `≤ |(ZMod q)ˣ| / 2`，
故坏样本总数 `≤ (p-1)(q-1)/2 = |(ZMod N)ˣ|/2`。 -/
theorem half_good_nat_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    2 * Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} ≥
      Nat.card ((ZMod (p * q))ˣ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  haveI : NeZero q := ⟨hq.pos.ne'⟩
  haveI hcycp : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
  haveI hcycq : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  -- 两个单位群的基数
  have hcardp : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  have hcardq : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
  -- `q - 1` 为偶数（`q` 为奇素数）
  have hq1 : 2 ∣ Fintype.card (ZMod q)ˣ := by
    have hcq : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [Fintype.card_units, ZMod.card]
    rw [hcq]
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  have hq1Nat : 2 ∣ Nat.card (ZMod q)ˣ := by
    rwa [Nat.card_eq_fintype_card]
  -- 坏样本数
  set bad := Nat.card {u : (ZMod p)ˣ × (ZMod q)ˣ //
    v2 (orderOf u.1) = v2 (orderOf u.2)} with hbad
  have hbad_le : bad ≤ Nat.card (ZMod p)ˣ * (Nat.card (ZMod q)ˣ / 2) := by
    have hsigma : bad = ∑ x : (ZMod p)ˣ,
        Nat.card {y : (ZMod q)ˣ // v2 (orderOf x) = v2 (orderOf y)} := by
      rw [hbad]
      have e : {u : (ZMod p)ˣ × (ZMod q)ˣ // v2 (orderOf u.1) = v2 (orderOf u.2)} ≃
          Σ x : (ZMod p)ˣ, {y : (ZMod q)ˣ // v2 (orderOf x) = v2 (orderOf y)} :=
        { toFun := fun u => ⟨u.1.1, u.1.2, u.2⟩
          invFun := fun s => ⟨(s.1, s.2.1), s.2.2⟩
          left_inv := fun u => rfl
          right_inv := fun s => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro x _
      rw [Nat.card_eq_fintype_card]
    calc bad = ∑ x : (ZMod p)ˣ,
          Nat.card {y : (ZMod q)ˣ // v2 (orderOf x) = v2 (orderOf y)} := hsigma
      _ ≤ ∑ _x : (ZMod p)ˣ, Nat.card (ZMod q)ˣ / 2 := by
          apply Finset.sum_le_sum
          intro x _
          calc Nat.card {y : (ZMod q)ˣ // v2 (orderOf x) = v2 (orderOf y)}
              = Nat.card {y : (ZMod q)ˣ // v2 (orderOf y) = v2 (orderOf x)} :=
                Nat.card_congr (Equiv.subtypeEquivRight (fun y => eq_comm))
            _ ≤ Nat.card (ZMod q)ˣ / 2 := card_layer_le (G := (ZMod q)ˣ) hq1 (v2 (orderOf x))
      _ = Nat.card (ZMod p)ˣ * (Nat.card (ZMod q)ˣ / 2) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          congr 1
          rw [Nat.card_eq_fintype_card]
  -- 总基数
  have htotal : Nat.card ((ZMod (p * q))ˣ) = Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) :=
    Nat.card_congr (crtUnits hcop).toEquiv
  have hprod : Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) =
      Nat.card (ZMod p)ˣ * Nat.card (ZMod q)ˣ := Nat.card_prod _ _
  have htotal_even : 2 ∣ Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) := by
    rw [hprod]
    exact dvd_mul_of_dvd_right hq1Nat _
  have hNq : Nat.card (ZMod q)ˣ = 2 * (Nat.card (ZMod q)ˣ / 2) :=
    (Nat.mul_div_cancel' hq1Nat).symm
  -- 坏样本 ≤ 总基数 / 2
  have hbadtotal : bad ≤ Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) / 2 := by
    rw [hprod]
    calc bad ≤ Nat.card (ZMod p)ˣ * (Nat.card (ZMod q)ˣ / 2) := hbad_le
      _ = Nat.card (ZMod p)ˣ * Nat.card (ZMod q)ˣ / 2 := by
          have h1 : Nat.card (ZMod p)ˣ * Nat.card (ZMod q)ˣ =
              2 * (Nat.card (ZMod p)ˣ * (Nat.card (ZMod q)ˣ / 2)) := by
            conv_lhs => rw [hNq]
            ring
          rw [h1, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  -- 好样本数 = 总基数 - 坏样本数
  have hgood : Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} =
      Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) - bad := by
    have hg : Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} =
        Nat.card {u : (ZMod p)ˣ × (ZMod q)ˣ //
          v2 (orderOf u.1) ≠ v2 (orderOf u.2)} := by
      apply Nat.card_congr
      exact (crtUnits hcop).toEquiv.subtypeEquiv
        (fun a => goodSample_iff hcop hp hq hp2 hq2 a)
    have hsplit : Nat.card {u : (ZMod p)ˣ × (ZMod q)ˣ //
          v2 (orderOf u.1) ≠ v2 (orderOf u.2)} + bad =
        Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ((ZMod p)ˣ × (ZMod q)ˣ)))
        (p := fun u => v2 (orderOf u.1) = v2 (orderOf u.2))
      simp only [Finset.card_univ] at h
      have hne : (Finset.univ.filter (fun u : (ZMod p)ˣ × (ZMod q)ˣ =>
            v2 (orderOf u.1) ≠ v2 (orderOf u.2))) =
          (Finset.univ.filter (fun u : (ZMod p)ˣ × (ZMod q)ˣ =>
            ¬ v2 (orderOf u.1) = v2 (orderOf u.2))) := by
        apply Finset.filter_congr
        intro u _
        exact Iff.rfl
      rw [hbad,
        natCard_subtype_eq_filter_card (fun u : (ZMod p)ˣ × (ZMod q)ˣ =>
          v2 (orderOf u.1) ≠ v2 (orderOf u.2)),
        natCard_subtype_eq_filter_card (fun u : (ZMod p)ˣ × (ZMod q)ˣ =>
          v2 (orderOf u.1) = v2 (orderOf u.2)),
        Nat.card_eq_fintype_card, hne]
      omega
    rw [hg]
    omega
  -- 组装：`total - bad ≥ total/2`
  have hhalf : Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) / 2 ≤
      Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} := by
    rw [hgood]
    calc Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) / 2
        = Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) -
            Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) / 2 := by
          have h2 : Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) =
              2 * (Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) / 2) :=
            (Nat.mul_div_cancel' htotal_even).symm
          omega
      _ ≤ Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) - bad := Nat.sub_le_sub_left hbadtotal _
  have h2m : Nat.card ((ZMod p)ˣ × (ZMod q)ˣ) ≤
      2 * Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} := by
    have := Nat.mul_le_mul_left 2 hhalf
    rwa [Nat.mul_div_cancel' htotal_even] at this
  rwa [htotal]

/-- 第 4 级（**无条件版本**）：`N = p * q`（`p, q` 为互不相同奇素数）时，
随机取 `a : (ZMod N)ˣ` 是好样本的概率至少 `1/2`。 -/
theorem half_good_unconditional {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    (Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} : ℚ) /
      (Nat.card ((ZMod (p * q))ˣ) : ℚ) ≥ 1 / 2 := by
  have h := half_good_nat_card hp hq hpq hp2 hq2 (p := p) (q := q)
  have hpos : (0 : ℚ) < (Nat.card ((ZMod (p * q))ˣ) : ℚ) := by
    have h0 : 0 < Nat.card ((ZMod (p * q))ˣ) := Nat.card_pos
    exact_mod_cast h0
  rw [ge_iff_le, le_div_iff₀ hpos]
  have h2 : (Nat.card ((ZMod (p * q))ˣ) : ℚ) ≤
      2 * (Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} : ℚ) := by
    exact_mod_cast h
  linarith

/-- 第 4 级（**无条件版本，奇素数表述**）：若 `p, q` 为互不相同的奇素数，
`N = p * q`，则随机取 `a : (ZMod N)ˣ` 是好样本的概率至少 `1/2`。 -/
theorem half_good_unconditional_odd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpodd : p ≠ 2) (hqodd : q ≠ 2) [NeZero (p * q)] :
    (Nat.card {a : (ZMod (p * q))ˣ // QC.ShorOrder2.GoodSample a} : ℚ) /
      (Nat.card ((ZMod (p * q))ˣ) : ℚ) ≥ 1 / 2 := by
  have hp2 : 2 < p := by
    have := hp.two_le
    omega
  have hq2 : 2 < q := by
    have := hq.two_le
    omega
  exact half_good_unconditional hp hq hpq hp2 hq2

end ShorHalf
end QC
