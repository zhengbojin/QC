/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorOrder
import QC.Count6

/-!
# 桥接：最近的整数、连分数误差窗口与计数用 `goodSet`

计数链（`Count.goodSet`/`card_goodSet_ge`）用的是**模 `r` 余数类**：
$$k<2^n,\qquad k\bmod r=s,\quad \gcd(s,r)=1 .$$
而连分数恢复（`ShorRecover.recover_order`）需要的是**误差窗口**：
$$\left|\frac{k}{Q}-\frac{s}{r}\right|<\frac{1}{2r^2}.$$
（测量本身只保证近似 `|k/Q - s/r| ≤ 1/(2Q)`，由 `r² < Q` 可推出上面的严格窗口。）
本文件把这两件事之间的缺口逐级补上，并**如实报告**它们并不是同一类集合。

## 第 1 级：最近的整数

* `nearestK`：`(s * Q + r / 2) / r`，即 `s * Q / r` 的四舍五入；
* `nearestK_lt`：`s < r ≤ Q` 时 `nearestK Q r s < Q`（落在测量空间内）；
* `nearestK_error`：`|nearestK/Q - s/r| ≤ 1/(2Q)`（四舍五入的标准误差界）；
* `nearestK_error_sharp`：该 `≤` 是尖锐的（`r = 6, Q = 9, s = 1` 取等），
  因此 `recover_order` 原文的严格假设不能由它直接提供；
* `nearestK_error'`：若 `2r² ≤ Q` 则误差 `< 1/(2r²)`；
* `nearestK_convergent`：于是 `s/r` 是 `nearestK/Q` 的某个连分数收敛项，且分母恰为 `r`；
* `recover_of_le`：`recover_order` 的假设可放宽为 `≤`（多出的严格性由 `2r² < 2^{n+1}` 提供），
  `nearestK_recover_order` 把最近整数定理接到 `recover_order` 的假设形式（结论完全相同）。

## 第 2 级：计数（`nearestK` 互不相同）

* `nearestK_lt_imp_ne`/`nearestK_injective`：`r ≤ Q` 时 `nearestK Q r` 在互素余数类上单射
  （证明只用整除/余数算术：若两个像相同则 `(s'-s)Q` 是 `< r` 的余数之差，与 `Q ≥ r` 矛盾）；
* `card_image_nearestK`：像集恰有 `φ(r) = r.totient` 个元素。

## 第 3 级：窗口集合，以及**不可桥接**的真实结论

* `cfWindow`：误差窗口集合 `{k | ∃ s<r, coprime s r, |k/Q - s/r| < 1/(2r²)}`；
* `image_nearestK_subset_cfWindow`：`nearestK` 的像含于窗口；
* `card_cfWindow_ge`：`φ(r) ≤ |cfWindow|`；
* `recover_of_mem_cfWindow`：窗口里每个 `k` 都能用连分数恢复出分母为 `r` 的收敛项；
* `exists_recovery_window`：**正确的桥接定理**——存在 `φ(r)` 个 `k<Q`，每个都可恢复；
* 与 `goodSet` 的关系（**不同类**，机检反例）：
  - `goodSet_not_subset_window`：余数类成员不必满足误差界（`goodSet ⊄ cfWindow`）；
  - `window_not_subset_goodSet`：窗口成员不必落在互素余数类中（`cfWindow ⊄ goodSet`）；
  - `nearestK_mod_ne`：最近的整数不必 `≡ s (mod r)`；
  - `cfWindow_self_eq_residueSet_self`：在退化标度 `Q = r` 时两者恰好相同。

因此「用 `goodSet` 的计数下界直接喂给连分数恢复」是**不成立**的（两个集合互不包含）；
正确的桥接是：计数给出的 `φ(r)` 个互素类对应 `φ(r)` 个**互不相同**的最近整数 `k`，
它们全部落在连分数误差窗口内，因此可恢复。两个集合代表不同的好事件，
`ShorBridge` 不声称二者相等，也不声称其概率下界可以互相替换。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorBridge

open Count

/-! ## 第 1 级：最近的整数 -/

/-- 最近的整数：把 `s * Q / r` 四舍五入到整数，即 `(s * Q + r / 2) / r`。 -/
def nearestK (Q r s : Nat) : Nat := (s * Q + r / 2) / r

/-- **最近的整数落在测量空间内**：`s < r ≤ Q` 时 `nearestK Q r s < Q`。 -/
theorem nearestK_lt {Q r s : Nat} (hr : 0 < r) (hs : s < r) (hrQ : r ≤ Q) :
    nearestK Q r s < Q := by
  rw [nearestK, Nat.div_lt_iff_lt_mul hr]
  have hr2 : r / 2 < Q := calc
    r / 2 < r := Nat.div_lt_self hr (by norm_num)
    _ ≤ Q := hrQ
  have hs1 : s ≤ r - 1 := Nat.le_sub_one_of_lt hs
  have h1 : s * Q ≤ (r - 1) * Q := Nat.mul_le_mul_right Q hs1
  have h2 : (r - 1) * Q + Q = r * Q := by
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel (Nat.one_le_of_lt hr)
    calc (r - 1) * Q + Q = (r - 1) * Q + 1 * Q := by rw [one_mul]
      _ = ((r - 1) + 1) * Q := by rw [Nat.add_mul]
      _ = r * Q := by rw [hr1]
  have hlt : s * Q + r / 2 < r * Q := by
    have := Nat.add_lt_add_of_le_of_lt h1 hr2
    rwa [h2] at this
  simpa [Nat.mul_comm] using hlt

/-- **四舍五入的标准误差界**：`|nearestK Q r s / Q - s / r| ≤ 1/(2Q)`。 -/
theorem nearestK_error {Q r s : Nat} (hQ : 0 < Q) (hr : 0 < r) :
    |(nearestK Q r s : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)| ≤ 1 / (2 * (Q : ℝ)) := by
  have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  set t : Nat := (s * Q + r / 2) % r with ht
  -- 除法恒等式：`r * k + t = s * Q + r/2`
  have hN : r * nearestK Q r s + t = s * Q + r / 2 := by
    unfold nearestK
    rw [ht]
    exact Nat.div_add_mod (s * Q + r / 2) r
  have htlt : t < r := by
    rw [ht]
    exact Nat.mod_lt _ hr
  -- 实数的关键恒等式：`k * r - s * Q = r/2 - t`
  have hcast : (r : ℝ) * (nearestK Q r s : ℝ) + (t : ℝ)
      = (s : ℝ) * (Q : ℝ) + ((r / 2 : Nat) : ℝ) := by
    exact_mod_cast hN
  have hkey : (nearestK Q r s : ℝ) * (r : ℝ) - (s : ℝ) * (Q : ℝ)
      = ((r / 2 : Nat) : ℝ) - (t : ℝ) := by
    linarith
  -- 误差恒等式
  have heq : (nearestK Q r s : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)
      = (((r / 2 : Nat) : ℝ) - (t : ℝ)) / ((Q : ℝ) * (r : ℝ)) := by
    rw [div_sub_div _ _ hQ'.ne' hr'.ne']
    congr 1
    linarith
  -- 数值界：`|r/2 - t| ≤ r/2`
  have hmle : ((r / 2 : Nat) : ℝ) ≤ (r : ℝ) / 2 := Nat.cast_div_le
  have hr2m : r ≤ 2 * (r / 2) + 1 := by
    have h := Nat.div_add_mod r 2
    have hmod : r % 2 < 2 := Nat.mod_lt r (by norm_num)
    omega
  have ht2m : t ≤ 2 * (r / 2) := by omega
  have ht2m' : (t : ℝ) ≤ 2 * ((r / 2 : Nat) : ℝ) := by exact_mod_cast ht2m
  have hnum : |((r / 2 : Nat) : ℝ) - (t : ℝ)| ≤ (r : ℝ) / 2 := by
    have h1 : ((r / 2 : Nat) : ℝ) - (t : ℝ) ≤ ((r / 2 : Nat) : ℝ) := by
      have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      linarith
    have h2 : (t : ℝ) - ((r / 2 : Nat) : ℝ) ≤ ((r / 2 : Nat) : ℝ) := by linarith
    have h3 : |((r / 2 : Nat) : ℝ) - (t : ℝ)| ≤ ((r / 2 : Nat) : ℝ) := by
      rw [abs_sub_le_iff]
      exact ⟨h1, h2⟩
    linarith
  have hQr : (0 : ℝ) < (Q : ℝ) * (r : ℝ) := mul_pos hQ' hr'
  calc |(nearestK Q r s : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)|
      = |((r / 2 : Nat) : ℝ) - (t : ℝ)| / ((Q : ℝ) * (r : ℝ)) := by
        rw [heq, abs_div, abs_of_pos hQr]
    _ ≤ ((r : ℝ) / 2) / ((Q : ℝ) * (r : ℝ)) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hQr)
    _ = 1 / (2 * (Q : ℝ)) := by
        have hQ0 : (Q : ℝ) ≠ 0 := hQ'.ne'
        have hr0 : (r : ℝ) ≠ 0 := hr'.ne'
        field_simp

/-- **误差 < 1/(2r²)**：若 `2r² ≤ Q`，则四舍五入误差严格小于 `1/(2r²)`。 -/
theorem nearestK_error' {Q r s : Nat} (hr : 0 < r) (h : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) :
    |(nearestK Q r s : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2) := by
  have hQ : 0 < Q := by
    have h0 : (0 : ℝ) < (Q : ℝ) := lt_of_lt_of_le (by positivity) h
    exact_mod_cast h0
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hle := nearestK_error (Q := Q) (r := r) (s := s) hQ hr
  have hstep : (1 : ℝ) / (2 * (Q : ℝ)) ≤ 1 / (2 * (2 * (r : ℝ) ^ 2)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hstep2 : (1 : ℝ) / (2 * (2 * (r : ℝ) ^ 2)) < 1 / (2 * (r : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  linarith

/-- **四舍五入误差界是尖锐的**：`r = 6, Q = 9, s = 1` 时
`nearestK 9 6 1 = 2`，误差 `|2/9 - 1/6| = 1/18 = 1/(2Q)` 取等。
这正是不能把 `nearestK_error` 的 `≤` 直接改成 `<` 的原因。 -/
theorem nearestK_error_sharp :
    ∃ (Q r s : Nat), 0 < Q ∧ 0 < r ∧ r ≤ Q ∧ Nat.Coprime s r ∧
      |(nearestK Q r s : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)| = 1 / (2 * (Q : ℝ)) := by
  refine ⟨9, 6, 1, by norm_num, by norm_num, by norm_num, by decide, ?_⟩
  norm_num [nearestK]

/-- **连分数恢复（比 Legendre 定理的包装多一个分母结论）**：
`2r² ≤ Q`、`Nat.Coprime s r` 时，`s/r` 是 `nearestK Q r s / Q` 的某个收敛项，且最简分母为 `r`。 -/
theorem nearestK_convergent {Q r s : Nat} (hr : 0 < r) (hcop : Nat.Coprime s r)
    (h : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) :
    ∃ m : Nat, ((s : ℚ) / (r : ℚ)) = ((nearestK Q r s : ℝ) / (Q : ℝ)).convergent m ∧
      ((s : ℚ) / (r : ℚ)).den = r := by
  obtain ⟨m, hm⟩ := ShorRecover.legendre_of_close (ξ := (nearestK Q r s : ℝ) / (Q : ℝ))
    (q := (s : ℚ) / (r : ℚ)) (M := r) hr (ShorRecover.den_div_le hr) (by
      simpa [Rat.cast_div] using nearestK_error' hr h)
  exact ⟨m, hm, ShorRecover.den_div_eq hr hcop⟩

/-- **`recover_order` 假设的放宽**：把严格误差假设换成 `≤` 也够
（严格性由 `2r² < 2^{n+1}` 提供）。这是 `ShorRecover.recover_order` 的弱假设版本。 -/
theorem recover_of_le {n k s r : Nat} (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hr2 : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (h : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| ≤ 1 / (2 : ℝ) ^ (n + 1)) :
    ∃ m : Nat, ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (2 : ℝ) ^ n).convergent m ∧
      ((s : ℚ) / (r : ℚ)).den = r := by
  have hpos : (0 : ℝ) < 2 * (r : ℝ) ^ 2 := by positivity
  have hlt : 1 / (2 : ℝ) ^ (n + 1) < 1 / (2 * (r : ℝ) ^ 2) :=
    one_div_lt_one_div_of_lt hpos hr2
  have hstrict : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2) :=
    lt_of_le_of_lt h hlt
  obtain ⟨m, hm⟩ := ShorRecover.legendre_of_close (ξ := (k : ℝ) / (2 : ℝ) ^ n)
    (q := (s : ℚ) / (r : ℚ)) (M := r) hr (ShorRecover.den_div_le hr) (by
      simpa [Rat.cast_div] using hstrict)
  exact ⟨m, hm, ShorRecover.den_div_eq hr hcop⟩

/-- **第 1 级目标（接到 `recover_order` 的假设形式）**：若 `Q = 2^n` 且 `2r² < 2^{n+1}`，
则 `s/r` 是 `nearestK (2^n) r s / 2^n` 的收敛项，且最简分母为 `r`。

注：`recover_order` 原文要求误差 `< 1/2^{n+1}`（严格），而四舍五入只给 `≤`
（`nearestK_error_sharp` 机检了等号可以成立：`r = 6, Q = 9, s = 1`，误差恰为 `1/(2Q)`）。
因此这里用 `recover_of_le` 的 `≤` 版本：严格性由 `2r² < 2^{n+1}` 提供，结论与
`recover_order` 完全相同，而假设更弱。（在 `Q = 2^n`、`r ≤ Q` 的特殊情形等号是否仍能取到，
本文件未作机检；`≤` 版本不依赖这一点。） -/
theorem nearestK_recover_order {n r s : Nat} (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hr2 : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1)) :
    ∃ m : Nat, ((s : ℚ) / (r : ℚ)) =
        (((nearestK (2 ^ n) r s : ℕ) : ℝ) / (2 : ℝ) ^ n).convergent m ∧
      ((s : ℚ) / (r : ℚ)).den = r := by
  apply recover_of_le hr hcop hr2
  have h := nearestK_error (Q := 2 ^ n) (r := r) (s := s) (by positivity) hr
  have h2 : (1 : ℝ) / (2 * (2 : ℝ) ^ n) = 1 / (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    ring
  rw [← h2]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

/-! ## 第 2 级：计数（最近的整数互不相同） -/

/-- 与 `r` 互素的余数类代表（`s < r`）。 -/
def coprimeResidues (r : Nat) : Finset Nat :=
  (Finset.range r).filter (fun s => Nat.Coprime s r)

/-- 互素余数类的个数是 `φ(r)`。 -/
theorem card_coprimeResidues (r : Nat) : (coprimeResidues r).card = r.totient :=
  Count.card_coprime_eq_totient r

/-- **核心算术引理**：`s < s'` 时 `nearestK Q r s ≠ nearestK Q r s'`（`r ≤ Q`）。

证明只用余数算术：若两个像相同，设 `t, t'` 为两个带余除法的余数，则
`t' = (s' - s) * Q + t`；但 `t' < r ≤ Q ≤ (s' - s) * Q`，矛盾。 -/
theorem nearestK_lt_imp_ne {Q r s s' : Nat} (hr : 0 < r) (hrQ : r ≤ Q) (hss' : s < s') :
    nearestK Q r s ≠ nearestK Q r s' := by
  intro heq
  set t : Nat := (s * Q + r / 2) % r with ht
  set t' : Nat := (s' * Q + r / 2) % r with ht'
  have e1 : r * nearestK Q r s + t = s * Q + r / 2 := by
    unfold nearestK
    rw [ht]
    exact Nat.div_add_mod (s * Q + r / 2) r
  have e2 : r * nearestK Q r s + t' = s' * Q + r / 2 := by
    rw [heq]
    unfold nearestK
    rw [ht']
    exact Nat.div_add_mod (s' * Q + r / 2) r
  have htlt : t' < r := by
    rw [ht']
    exact Nat.mod_lt _ hr
  have hsplit : s' * Q = (s' - s) * Q + s * Q := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hss')]
  have ht'eq : t' = (s' - s) * Q + t := by
    have hcancel : r * nearestK Q r s + t'
        = r * nearestK Q r s + ((s' - s) * Q + t) := by
      calc r * nearestK Q r s + t' = s' * Q + r / 2 := e2
        _ = ((s' - s) * Q + s * Q) + r / 2 := by rw [hsplit]
        _ = (s' - s) * Q + (s * Q + r / 2) := by ring
        _ = (s' - s) * Q + (r * nearestK Q r s + t) := by rw [e1]
        _ = r * nearestK Q r s + ((s' - s) * Q + t) := by ring
    exact Nat.add_left_cancel hcancel
  have hge : r ≤ (s' - s) * Q := by
    have h1 : 1 ≤ s' - s := Nat.sub_pos_of_lt hss'
    have h2 : Q ≤ (s' - s) * Q := by
      simpa using Nat.mul_le_mul_right Q h1
    omega
  omega

/-- **单射**：`r ≤ Q` 时 `nearestK Q r` 在互不相同的 `s` 上取互不相同的值。 -/
theorem nearestK_injective {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q) {s s' : Nat}
    (hne : s ≠ s') : nearestK Q r s ≠ nearestK Q r s' := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact nearestK_lt_imp_ne hr hrQ h
  · exact Ne.symm (nearestK_lt_imp_ne hr hrQ h)

/-- **`φ(r)` 个互不相同的候选 `k`**：`nearestK` 在互素余数类上的像集大小恰为 `φ(r)`。 -/
theorem card_image_nearestK {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q) :
    ((coprimeResidues r).image (nearestK Q r)).card = r.totient := by
  have hinj : Set.InjOn (nearestK Q r) ↑(coprimeResidues r) := by
    intro s _ s' _ h
    by_contra hne
    exact nearestK_injective hr hrQ hne h
  rw [Finset.card_image_of_injOn hinj]
  exact card_coprimeResidues r

/-! ## 第 3 级：连分数误差窗口集合，以及与 `goodSet` 的关系 -/

/-- 两个不同的自然数（作为实数）至少相差 `1`。 -/
theorem one_le_abs_nat_sub {a b : Nat} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have h1 : 1 ≤ b - a := Nat.sub_pos_of_lt hlt
    have h2 : (1 : ℝ) ≤ ((b - a : Nat) : ℝ) := by exact_mod_cast h1
    have h3 : ((b - a : Nat) : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
    have hpos : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      rw [← h3]
      positivity
    calc (1 : ℝ) ≤ ((b - a : Nat) : ℝ) := h2
      _ = (b : ℝ) - (a : ℝ) := h3
      _ = |(b : ℝ) - (a : ℝ)| := (abs_of_nonneg hpos).symm
      _ = |(a : ℝ) - (b : ℝ)| := by rw [abs_sub_comm]
  · have h1 : 1 ≤ a - b := Nat.sub_pos_of_lt hlt
    have h2 : (1 : ℝ) ≤ ((a - b : Nat) : ℝ) := by exact_mod_cast h1
    have h3 : ((a - b : Nat) : ℝ) = (a : ℝ) - (b : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
    calc (1 : ℝ) ≤ ((a - b : Nat) : ℝ) := h2
      _ = (a : ℝ) - (b : ℝ) := h3
      _ = |(a : ℝ) - (b : ℝ)| := (abs_of_nonneg (by rw [← h3]; positivity)).symm

/-- 连分数误差窗口集合：`k < Q`，且与某个互素分数 `s/r` 的误差 `< 1/(2r²)`。 -/
noncomputable def cfWindow (Q r : Nat) : Finset Nat := by
  classical
  exact (Finset.range Q).filter (fun k => ∃ s, s < r ∧ Nat.Coprime s r ∧
    |(k : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)| < 1 / (2 * (r : ℝ) ^ 2))

/-- **`nearestK` 的像落在连分数窗口内**。 -/
theorem image_nearestK_subset_cfWindow {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q)
    (hW : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) :
    (coprimeResidues r).image (nearestK Q r) ⊆ cfWindow Q r := by
  intro k hk
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hsr, hcop⟩ := Finset.mem_filter.mp hs
  have hsr' : s < r := Finset.mem_range.mp hsr
  rw [cfWindow, Finset.mem_filter, Finset.mem_range]
  exact ⟨nearestK_lt hr hsr' hrQ, s, hsr', hcop, nearestK_error' hr hW⟩

/-- **窗口集合的基数下界**：`2r² ≤ Q` 时 `φ(r) ≤ |cfWindow Q r|`。 -/
theorem card_cfWindow_ge {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q)
    (hW : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) : r.totient ≤ (cfWindow Q r).card := by
  rw [← card_image_nearestK hr hrQ]
  exact Finset.card_le_card (image_nearestK_subset_cfWindow hr hrQ hW)

/-- **窗口里的每个 `k` 都可恢复**：存在互素的 `s < r`，使 `s/r` 是 `k/Q` 的收敛项，
且最简分母恰为 `r`。 -/
theorem recover_of_mem_cfWindow {Q r k : Nat} (hk : k ∈ cfWindow Q r) :
    ∃ s : Nat, s < r ∧ Nat.Coprime s r ∧ ∃ m : Nat,
      ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (Q : ℝ)).convergent m ∧
        ((s : ℚ) / (r : ℚ)).den = r := by
  rw [cfWindow, Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨_hkQ, s, hs, hcop, herr⟩ := hk
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le s) hs
  obtain ⟨m, hm⟩ := ShorRecover.legendre_of_close (ξ := (k : ℝ) / (Q : ℝ))
    (q := (s : ℚ) / (r : ℚ)) (M := r) hr (ShorRecover.den_div_le hr) (by
      simpa [Rat.cast_div] using herr)
  exact ⟨s, hs, hcop, m, hm, ShorRecover.den_div_eq hr hcop⟩

/-- **桥接定理（正确形式）**：存在一个 `φ(r)` 元集合 `W ⊆ {0,…,Q-1}`，
其中每个 `k` 都能经连分数恢复出分母为 `r` 的收敛项。

即：计数论证给出的 `φ(r)` 个互素类，恰好对应 `φ(r)` 个**互不相同**、**都可恢复**的
测量值 `k`——这是把「计数」与「连分数恢复」正确连接起来的地方。 -/
theorem exists_recovery_window {Q r : Nat} (hr : 0 < r) (hrQ : r ≤ Q)
    (hW : 2 * (r : ℝ) ^ 2 ≤ (Q : ℝ)) :
    ∃ W : Finset Nat, W ⊆ Finset.range Q ∧ r.totient ≤ W.card ∧
      ∀ k ∈ W, ∃ s : Nat, s < r ∧ Nat.Coprime s r ∧
        ∃ m : Nat, ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (Q : ℝ)).convergent m ∧
          ((s : ℚ) / (r : ℚ)).den = r := by
  refine ⟨(coprimeResidues r).image (nearestK Q r), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨s, hs, hks⟩ := Finset.mem_image.mp hk
    have hsr : s < r := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    rw [Finset.mem_range, ← hks]
    exact nearestK_lt hr hsr hrQ
  · exact (card_image_nearestK hr hrQ).ge
  · intro k hk
    exact recover_of_mem_cfWindow (image_nearestK_subset_cfWindow hr hrQ hW hk)

/-! ### 与计数用的 `goodSet` 的关系：不是同一类集合（机检反例） -/

/-- 模 `r` 余数类的 `ℕ` 版本（`Count.goodSet` 的对应物，不限制在 `Fin (2^n)` 中）。 -/
def residueSet (Q r : Nat) : Finset Nat :=
  (Finset.range Q).filter (fun k => ∃ s, s < r ∧ Nat.Coprime s r ∧ k % r = s)

/-- `Count.goodSet` 的像就是余数类集合。 -/
theorem image_goodSet_eq_residueSet (n r : Nat) :
    (Count.goodSet n r).image Fin.val = residueSet (2 ^ n) r := by
  ext k
  rw [Finset.mem_image, residueSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k', hk', rfl⟩
    rw [Count.goodSet, Finset.mem_filter] at hk'
    exact ⟨k'.isLt, hk'.2⟩
  · rintro ⟨hkQ, h⟩
    exact ⟨⟨k, hkQ⟩, by
      rw [Count.goodSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- `goodSet` 的大小等于余数类集合的大小。 -/
theorem card_goodSet_eq_residueSet (n r : Nat) :
    (Count.goodSet n r).card = (residueSet (2 ^ n) r).card := by
  rw [← image_goodSet_eq_residueSet]
  exact (Finset.card_image_of_injective _ Fin.val_injective).symm

/-- **反例 1（余数类 ↛ 窗口）**：`k = 1 ∈ goodSet 4 3`，但
`|1/16 - 1/3| = 13/48 > 1/18 = 1/(2·3²)`，故 `1 ∉ cfWindow 16 3`。

即：余数类成员不必然满足连分数恢复所需的误差界。 -/
theorem goodSet_not_subset_window :
    ∃ (n r : Nat) (k : Fin (2 ^ n)), k ∈ Count.goodSet n r ∧ k.val ∉ cfWindow (2 ^ n) r := by
  refine ⟨4, 3, ⟨1, by norm_num⟩, ?_, ?_⟩
  · rw [Count.goodSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, 1, by norm_num, by decide, by norm_num⟩
  · rw [cfWindow, Finset.mem_filter, Finset.mem_range]
    rintro ⟨-, s, hs, hcop, herr⟩
    interval_cases s
    · simp [Nat.coprime_zero_left] at hcop
    · norm_num at herr
    · norm_num at herr

/-- **反例 2（窗口 ↛ 余数类）**：`k = 42 ∈ cfWindow 128 3`
（`|42/128 - 1/3| = 1/192 < 1/18`），但 `42 % 3 = 0`，`gcd(0,3) = 3`，
故 `42 ∉ residueSet 128 3`，即 `42 ∉ goodSet 7 3`。

即：最近的整数（可恢复的测量值）不必然落在互素余数类中。 -/
theorem window_not_subset_goodSet :
    ∃ (n r : Nat) (k : Fin (2 ^ n)), k.val ∈ cfWindow (2 ^ n) r ∧ k ∉ Count.goodSet n r := by
  refine ⟨7, 3, ⟨42, by norm_num⟩, ?_, ?_⟩
  · rw [cfWindow, Finset.mem_filter, Finset.mem_range]
    refine ⟨by norm_num, 1, by norm_num, by decide, ?_⟩
    norm_num
  · rw [Count.goodSet, Finset.mem_filter]
    rintro ⟨-, s, hs, hcop, hmod⟩
    interval_cases s
    · simp [Nat.coprime_zero_left] at hcop
    · norm_num at hmod
    · norm_num at hmod

/-- **反例 3（最近的整数 ↛ 原来的余数类）**：`Q = 16, r = 3, s = 1` 时
`nearestK 16 3 1 = 5`，而 `5 % 3 = 2 ≠ 1`。 -/
theorem nearestK_mod_ne :
    ∃ (Q r s : Nat), s < r ∧ Nat.Coprime s r ∧ nearestK Q r s % r ≠ s := by
  refine ⟨16, 3, 1, by norm_num, by decide, ?_⟩
  norm_num [nearestK]

/-- **正确的退化关系**：测量空间恰为 `Q = r` 时，两者相同
（此时 `k % r = k`，且窗口宽度 `< 1/(2r²)` 只容得下同一个整数）。 -/
theorem cfWindow_self_eq_residueSet_self (r : Nat) : cfWindow r r = residueSet r r := by
  ext k
  constructor
  · intro hk
    rw [cfWindow, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkr, s, hsr, hcop, herr⟩ := hk
    rw [residueSet, Finset.mem_filter, Finset.mem_range, Nat.mod_eq_of_lt hkr]
    refine ⟨hkr, s, hsr, hcop, ?_⟩
    -- 误差 < 1/(2r²) 且 `k, s < r` 推出 `k = s`
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le k) hkr
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    by_contra hne
    have hge : (1 : ℝ) ≤ |(k : ℝ) - (s : ℝ)| := one_le_abs_nat_sub hne
    have hge' : (1 : ℝ) / (r : ℝ) ≤ |(k : ℝ) / (r : ℝ) - (s : ℝ) / (r : ℝ)| := by
      rw [← sub_div, abs_div, abs_of_pos hr']
      exact div_le_div_of_nonneg_right hge (le_of_lt hr')
    have hlt' : 1 / (2 * (r : ℝ) ^ 2) < 1 / (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
        have h1 : 1 ≤ r := hr
        exact_mod_cast h1
      apply one_div_lt_one_div_of_lt hr'
      nlinarith
    linarith
  · intro hk
    rw [residueSet, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkr, s, hsr, hcop, hmod⟩ := hk
    rw [cfWindow, Finset.mem_filter, Finset.mem_range]
    have hks : k = s := by
      rw [Nat.mod_eq_of_lt hkr] at hmod
      exact hmod
    refine ⟨hkr, s, hsr, hcop, ?_⟩
    have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le s) hsr
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    rw [hks]
    simp only [sub_self, abs_zero]
    exact one_div_pos.mpr (by positivity)

end ShorBridge
end QC
