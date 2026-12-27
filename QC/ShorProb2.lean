/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorProb
import QC.Count6

/-!
# 概率链收口：$P\ \ge\ \varphi(r)/(4r)$

由 C3（$\varphi(r)\lfloor 2^n/r\rfloor\le\lvert\mathrm{good}\rvert$）与除法桥
（`div_cast_ge`），在 $2r\le 2^n$ 下得到

$$\frac{\varphi(r)}{4r}\ \le\ \frac{\lvert\mathrm{good}\rvert}{2^n}.$$

配合 $\varphi(r)/r>\xi/\log\log r$ 即 $P\ge\xi/(4\log\log r)$。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorProb

open Count

/-- **概率收口**：$\dfrac{\varphi(r)}{4r}\le\dfrac{\lvert\mathrm{good}\rvert}{2^n}$（$2r\le2^n$）。 -/
theorem prob_ge_phi_over_4r {n r : Nat} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    (r.totient : ℝ) / (4 * r) ≤ ((goodSet n r).card : ℝ) / (2 : ℝ) ^ n := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  -- C3 的实数形式
  have h1 : (r.totient : ℝ) * (((2 ^ n / r : Nat)) : ℝ) ≤ ((goodSet n r).card : ℝ) := by
    exact_mod_cast card_goodSet_ge (n := n) (r := r) hr
  -- 除法桥
  have h2 : (2 : ℝ) ^ n / (r : ℝ) - 1 ≤ (((2 ^ n / r : Nat)) : ℝ) := by
    have h := div_cast_ge (n := 2 ^ n) hr
    push_cast at h
    exact h
  -- y = 2^n/r ≥ 2
  have hy : (2 : ℝ) ≤ (2 : ℝ) ^ n / (r : ℝ) := by
    rw [le_div_iff₀ hrR]
    have h := hn
    have hc : ((2 * r : Nat) : ℝ) ≤ ((2 ^ n : Nat) : ℝ) := by exact_mod_cast h
    push_cast at hc
    linarith
  have h3 : (2 : ℝ) ^ n / (r : ℝ) / 2 ≤ (2 : ℝ) ^ n / (r : ℝ) - 1 := by linarith
  have h4 : (2 : ℝ) ^ n / (r : ℝ) / 2 ≤ (((2 ^ n / r : Nat)) : ℝ) := le_trans h3 h2
  have h5 : (r.totient : ℝ) * ((2 : ℝ) ^ n / (r : ℝ) / 2) ≤ ((goodSet n r).card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg r.totient)
    linarith
  rw [le_div_iff₀ hpow]
  have hL : (r.totient : ℝ) / (4 * (r : ℝ)) * (2 : ℝ) ^ n ≤
      (r.totient : ℝ) * ((2 : ℝ) ^ n / (r : ℝ) / 2) := by
    have hφ : (0 : ℝ) ≤ (r.totient : ℝ) := Nat.cast_nonneg _
    field_simp [hrR.ne']
    nlinarith
  linarith

end ShorProb
end QC
