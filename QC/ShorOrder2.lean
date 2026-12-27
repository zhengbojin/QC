/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Miller

/-!
# Shor 求阶归约：从阶到非平凡因子（数论部分）

本模块形式化 Shor 算法经典后处理的**数论核心**：设 `N > 1`、`a` 是 `ZMod N` 中的可逆元
（即 `a : (ZMod N)ˣ`），`r = orderOf a` 为 `a` 的乘法阶。若 `r` 为偶数，令

  `x = a ^ (r / 2)  (在 ZMod N 中)`

则 `x ^ 2 = 1`，即 `x` 是 `1` 的一个平方根。若 `x ≠ ±1`（模 `N` 意义下），
则 `gcd (x.val - 1) N` 是 `N` 的一个非平凡真因子。

## 分级内容

* 第 1 级（阶的基本性质）：`orderOf_pos`、`pow_orderOf_eq_one`、`dvd_of_pow_eq_one`；
* 第 2 级（平方根）：`x_sq`、`half_pow_ne_one`（阶的最小性）、`x_ne_one`；
  其中 `x ≠ -1` 不能由阶的偶性推出（如 `N = 3`、`a = -1`），作为情形假设显式给出；
* 第 3 级（因子）：`val_sq_sub_one_dvd`（`N ∣ x.val ^ 2 - 1`）、
  `not_dvd_val_sub_one`、`not_dvd_val_add_one`、`nontrivial_factor_of_sq_eq_one`，
  以及总定理 **`factor_from_even_order`**；
* 第 4 级（概率，显式假设形式）：`GoodSample`、`half_good_of_half_bad`、
  `factor_of_half_good` —— 把"随机 `a` 以至少 `1/2` 概率满足 `a^(r/2) ≠ ±1`"
  表述为显式的计数假设，并在该假设下机检因子归约。

所有证明仅使用 Mathlib 标准公理，无 `sorry` / `admit` / 自造 axiom / `native_decide`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
-- 本模块统一在 `[NeZero N]` 下陈述（与任务规范一致）；个别引理的证明用不到该假设。
set_option linter.unusedSectionVars false

namespace QC
namespace ShorOrder2

variable {N : ℕ} [NeZero N]

/-! ## 第 1 级：阶的基本性质 -/

/-- **第 1 级**：群元素的乘法阶为正（`(ZMod N)ˣ` 有限）。 -/
theorem orderOf_pos (a : (ZMod N)ˣ) : 0 < orderOf a :=
  _root_.orderOf_pos a

/-- **第 1 级**：`a ^ orderOf a = 1`（Mathlib 的 `pow_orderOf_eq_one`）。 -/
theorem pow_orderOf_eq_one (a : (ZMod N)ˣ) : a ^ orderOf a = 1 :=
  _root_.pow_orderOf_eq_one a

/-- **第 1 级**：`a ^ m = 1 ⟹ orderOf a ∣ m`（Mathlib 的 `orderOf_dvd_iff_pow_eq_one`）。 -/
theorem dvd_of_pow_eq_one (a : (ZMod N)ˣ) {m : ℕ} (hm : a ^ m = 1) : orderOf a ∣ m :=
  _root_.orderOf_dvd_of_pow_eq_one hm

/-! ## 第 2 级：平方根 `x = a ^ (r / 2)` -/

/-- **第 2 级**（`x_sq`）：偶数阶时 `x = a ^ (r / 2) : ZMod N` 满足 `x ^ 2 = 1`。

由 `r = orderOf a`、`Even r` 得 `r / 2 + r / 2 = r`，故
`x ^ 2 = a ^ (r / 2 * 2) = a ^ r = 1`。 -/
theorem x_sq (a : (ZMod N)ˣ) {r : ℕ} (hr : r = orderOf a) (he : Even r) :
    ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ^ 2 = 1 := by
  have h2 : r / 2 * 2 = r := Nat.div_mul_cancel he.two_dvd
  have hu : (a ^ (r / 2) : (ZMod N)ˣ) ^ 2 = 1 := by
    rw [← pow_mul, h2, hr]
    exact _root_.pow_orderOf_eq_one a
  have := congrArg (fun u : (ZMod N)ˣ => (u : ZMod N)) hu
  simpa using this

/-- **第 2 级**（阶的最小性）：偶数阶时 `a ^ (r / 2) ≠ 1`（在单位群中）。

由 `r / 2 < r = orderOf a` 与 `r / 2 ≠ 0`，套用 `pow_ne_one_of_lt_orderOf`。 -/
theorem half_pow_ne_one (a : (ZMod N)ˣ) {r : ℕ} (hr : r = orderOf a) (he : Even r) :
    a ^ (r / 2) ≠ 1 := by
  rw [hr] at he ⊢
  have hrpos : 0 < orderOf a := _root_.orderOf_pos a
  have hlt : orderOf a / 2 < orderOf a := Nat.div_lt_self hrpos (by norm_num)
  have hne0 : orderOf a / 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := he
    have hk2 : orderOf a = 2 * k := by rw [hk, Nat.two_mul]
    have hdiv : orderOf a / 2 = k := by rw [hk2, Nat.mul_div_right k (by norm_num)]
    rw [hdiv]
    omega
  exact _root_.pow_ne_one_of_lt_orderOf hne0 hlt

/-- **第 2 级**（`x_ne_one`）：偶数阶时 `x = a ^ (r / 2) : ZMod N` 不等于 `1`。 -/
theorem x_ne_one (a : (ZMod N)ˣ) {r : ℕ} (hr : r = orderOf a) (he : Even r) :
    ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ 1 := by
  intro h
  exact half_pow_ne_one a hr he (Units.ext (by simpa using h))

/-! ## 第 3 级：从非平凡平方根到非平凡因子 -/

/-- 若 `x ^ 2 = 1` 且 `N > 1`，则 `x ≠ 0`（在 `ZMod N` 中）。 -/
theorem ne_zero_of_sq_eq_one {x : ZMod N} (hN : 1 < N) (hx : x ^ 2 = 1) : x ≠ 0 := by
  rintro rfl
  have h : (0 : ZMod N) = 1 := by
    have h' := hx
    rw [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at h'
    exact h'
  have h01 : ((0 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by simpa using h
  have hmod : (0 : ℕ) ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff 0 1 N).mp h01
  have hdvd : N ∣ 1 := by
    have := (Nat.modEq_iff_dvd' (n := N) (a := 0) (b := 1) (by omega)).mp hmod
    simpa using this
  have hN1 : N = 1 := Nat.dvd_one.mp hdvd
  omega

/-- **第 3 级**：平方根 `x` 的 `ℕ` 代表元 `xv = x.val` 满足 `N ∣ xv ^ 2 - 1`。

由 `ZMod.natCast_zmod_val` 有 `(x.val : ZMod N) = x`，故 `(x.val ^ 2 : ZMod N) = 1`，
即 `x.val ^ 2 ≡ 1 [MOD N]`；再由 `1 ≤ x.val ^ 2`（因为 `x ^ 2 = 1` 排除 `x = 0`）
与 `Nat.modEq_iff_dvd'` 得 `N ∣ x.val ^ 2 - 1`。 -/
theorem val_sq_sub_one_dvd {x : ZMod N} (hN : 1 < N) (hx : x ^ 2 = 1) :
    N ∣ x.val ^ 2 - 1 := by
  have hcast : ((x.val ^ 2 : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, hx]
    simp
  have hmod : x.val ^ 2 ≡ 1 [MOD N] := (ZMod.natCast_eq_natCast_iff (x.val ^ 2) 1 N).mp hcast
  have hxne : x ≠ 0 := ne_zero_of_sq_eq_one hN hx
  have hvpos : 0 < x.val := ZMod.val_pos.mpr hxne
  have hge : 1 ≤ x.val ^ 2 := by
    have h1 : 1 ≤ x.val := by omega
    calc 1 = 1 ^ 2 := (one_pow 2).symm
      _ ≤ x.val ^ 2 := Nat.pow_le_pow_left h1 2
  exact (Nat.modEq_iff_dvd' (n := N) (a := 1) (b := x.val ^ 2) hge).mp hmod.symm

/-- **第 3 级**：若 `x ^ 2 = 1` 且 `x ≠ 1`，则 `N ∤ x.val - 1`。

因为 `x.val - 1 < N`，而正倍数至少为 `N`；若 `x.val - 1 = 0` 则由
`ZMod.val_eq_one` 得 `x = 1`，矛盾。 -/
theorem not_dvd_val_sub_one {x : ZMod N} (hN : 1 < N) (hx : x ^ 2 = 1) (hne : x ≠ 1) :
    ¬ N ∣ x.val - 1 := by
  have hxne : x ≠ 0 := ne_zero_of_sq_eq_one hN hx
  have hvpos : 0 < x.val := ZMod.val_pos.mpr hxne
  intro h
  have hlt : x.val - 1 < N := lt_of_le_of_lt (Nat.sub_le x.val 1) (ZMod.val_lt x)
  rcases Nat.eq_zero_or_pos (x.val - 1) with h0 | hpos
  · have hval : x.val = 1 := by omega
    exact hne ((ZMod.val_eq_one hN x).mp hval)
  · have hNle : N ≤ x.val - 1 := Nat.le_of_dvd hpos h
    exact absurd hNle (not_le_of_gt hlt)

/-- **第 3 级**：若 `x ≠ -1`，则 `N ∤ x.val + 1`。

因为 `x.val + 1 ≤ N`，正倍数至少为 `N`，故 `x.val + 1 = N`，即
`x.val = N - 1`，从而 `x = -1`，矛盾。 -/
theorem not_dvd_val_add_one {x : ZMod N} (hne : x ≠ -1) : ¬ N ∣ x.val + 1 := by
  intro h
  have hpos : 0 < x.val + 1 := Nat.succ_pos x.val
  have hle : x.val + 1 ≤ N := by
    have := ZMod.val_lt x
    omega
  have hNle : N ≤ x.val + 1 := Nat.le_of_dvd hpos h
  have heq : x.val + 1 = N := le_antisymm hle hNle
  have h1N : 1 ≤ N := by omega
  have hval : x.val = N - 1 := by omega
  apply hne
  have hneg : ((N - 1 : ℕ) : ZMod N) = -1 := by
    rw [Nat.cast_sub h1N, ZMod.natCast_self]
    simp
  rw [← ZMod.natCast_zmod_val x, hval]
  exact hneg

/-- **第 3 级**：非平凡平方根给出非平凡因子。

若 `x ^ 2 = 1`（在 `ZMod N` 中）、`x ≠ 1`、`x ≠ -1`，则存在 `d` 满足
`1 < d < N` 且 `d ∣ N`；取 `d = gcd (x.val - 1) N`。 -/
theorem nontrivial_factor_of_sq_eq_one {x : ZMod N} (hN : 1 < N) (hx : x ^ 2 = 1)
    (h1 : x ≠ 1) (h2 : x ≠ -1) : ∃ d, 1 < d ∧ d < N ∧ d ∣ N := by
  have hsq : N ∣ x.val ^ 2 - 1 := val_sq_sub_one_dvd hN hx
  have hsub : ¬ N ∣ x.val - 1 := not_dvd_val_sub_one hN hx h1
  have hadd : ¬ N ∣ x.val + 1 := not_dvd_val_add_one h2
  obtain ⟨ha, hb, hc⟩ := Miller.miller_split hN hsq hsub hadd
  exact ⟨Nat.gcd (x.val - 1) N, ha, hb, hc⟩

/-- **第 3 级（总定理）**：`factor_from_even_order`。

设 `1 < N`，`a : (ZMod N)ˣ`，`r = orderOf a` 为偶数，且 `x = a ^ (r / 2)`
在 `ZMod N` 中既不是 `1` 也不是 `-1`；则存在 `N` 的非平凡真因子 `d`。

注意 `a ^ (r / 2) ≠ -1` 是独立的情形假设：由阶的偶性只能推出 `x ^ 2 = 1`
与 `x ≠ 1`；`x = -1` 的情形（如 `N = 3`、`a = -1`）不会给出因子。 -/
theorem factor_from_even_order (hN : 1 < N) (a : (ZMod N)ˣ) {r : ℕ}
    (hr : r = orderOf a) (he : Even r)
    (hne1 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ 1)
    (hne2 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ -1) :
    ∃ d, 1 < d ∧ d < N ∧ d ∣ N :=
  nontrivial_factor_of_sq_eq_one hN (x_sq a hr he) hne1 hne2

/-! ## 第 4 级：概率陈述（显式假设形式）

由阶的偶性与最小性只能得到 `x ≠ 1`；`x ≠ ±1` 的**概率**下界（对随机 `a`，
当 `N` 为两个不同奇素数之积时通常为 `≥ 1/2`）依赖 `(ZMod N)ˣ` 的分解结构，
本模块不展开。这里给出可机检的**显式假设形式**：

* `GoodSample a`：`a` 的阶为偶数且 `a ^ (orderOf a / 2) ≠ ±1`；
* `half_good_of_half_bad`：坏样本至多占一半时，好样本至少占一半（计数）；
* `factor_of_half_good`：若样本空间 `S` 中至少一半元素是好的（这正是"成功概率
  至少 `1/2`"的显式假设），则 `N` 有非平凡因子。
-/

/-- **第 4 级**："好样本"谓词：阶为偶数且半幂不等于 `±1`。 -/
def GoodSample (a : (ZMod N)ˣ) : Prop :=
  Even (orderOf a) ∧ ((a ^ (orderOf a / 2) : (ZMod N)ˣ) : ZMod N) ≠ 1 ∧
    ((a ^ (orderOf a / 2) : (ZMod N)ˣ) : ZMod N) ≠ -1

/-- `GoodSample` 的可判定性（用于 `Finset.filter`）。 -/
noncomputable instance instDecidableGoodSample (a : (ZMod N)ˣ) : Decidable (GoodSample a) :=
  inferInstanceAs (Decidable (Even (orderOf a) ∧
    ((a ^ (orderOf a / 2) : (ZMod N)ˣ) : ZMod N) ≠ 1 ∧
    ((a ^ (orderOf a / 2) : (ZMod N)ˣ) : ZMod N) ≠ -1))

/-- **第 4 级**（计数）：若有限样本集 `S` 中的"坏"元素至多占一半，则"好"元素至少占一半。 -/
theorem half_good_of_half_bad {α : Type*} [DecidableEq α] (S : Finset α) (bad : α → Prop)
    [DecidablePred bad] (hbad : 2 * (S.filter bad).card ≤ S.card) :
    S.card ≤ 2 * (S.filter (fun a => ¬ bad a)).card := by
  have hsplit : (S.filter bad).card + (S.filter (fun a => ¬ bad a)).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) bad
  omega

/-- **第 4 级**（概率形式，显式假设）：若 `(ZMod N)ˣ` 的非空有限样本集 `S` 中至少一半
元素是"好样本"（`GoodSample`，即 `a^(orderOf a / 2) ≠ ±1`），则存在 `N` 的非平凡真因子。

这是"随机 `a` 成功概率至少 `1/2`"这一数论/群论事实的显式假设形式：该事实本身
（需要 `(ZMod N)ˣ` 的结构与计数）不在本模块中证明，作为 `hhalf` 假设给出。 -/
theorem factor_of_half_good (hN : 1 < N) (S : Finset (ZMod N)ˣ) (hS : S.Nonempty)
    (hhalf : S.card ≤ 2 * (S.filter (fun a => GoodSample a)).card) :
    ∃ d, 1 < d ∧ d < N ∧ d ∣ N := by
  classical
  have hpos : 0 < (S.filter (fun a => GoodSample a)).card := by
    by_contra h
    have h0 : (S.filter (fun a => GoodSample a)).card = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hhalf
    have hSpos : 0 < S.card := Finset.card_pos.mpr hS
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨-, he, h1, h2⟩ := Finset.mem_filter.mp ha
  exact factor_from_even_order hN a rfl he h1 h2

end ShorOrder2
end QC
