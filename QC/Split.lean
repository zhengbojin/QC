/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

/-!
# gcd 分裂引理：非平凡平方根给出非平凡因子

Shor 的经典后处理：若有 $x^2\equiv 1\pmod N$ 且 $x\not\equiv\pm1\pmod N$，
则 $\gcd(x-1,N)$ 是 $N$ 的非平凡真因子。

本模块机检其抽象形式（避免 ℕ 减法，直接以乘积陈述）：

* `gcd_nontrivial_factor`：若 $N>1$、$N\mid a b$、$N\nmid a$、$N\nmid b$，
  则 $1<\gcd(a,N)<N$ 且 $\gcd(a,N)\mid N$。

取 $a=x-1$、$b=x+1$（此时 $ab=x^2-1$）即得经典形式。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Split

/-- **gcd 分裂引理**。 -/
theorem gcd_nontrivial_factor {N a b : Nat} (hN : 1 < N) (hmul : N ∣ a * b)
    (ha : ¬ N ∣ a) (hb : ¬ N ∣ b) :
    1 < Nat.gcd a N ∧ Nat.gcd a N < N ∧ Nat.gcd a N ∣ N := by
  have hNpos : 0 < N := Nat.lt_trans Nat.zero_lt_one hN
  have hone : 1 ≤ Nat.gcd a N := Nat.gcd_pos_of_pos_right a hNpos
  have hdvd : Nat.gcd a N ∣ N := Nat.gcd_dvd_right a N
  refine ⟨?_, ?_, hdvd⟩
  · -- 非平凡：gcd = 1 时 a 与 N 互素，故 N ∣ b，矛盾
    rcases Nat.eq_or_lt_of_le hone with h | h
    · have hcop : Nat.Coprime a N := (Nat.coprime_iff_gcd_eq_one).mpr h.symm
      have hb' : N ∣ b := by
        first
          | exact hcop.symm.dvd_of_dvd_mul_left hmul
          | exact hcop.dvd_of_dvd_mul_right hmul
      exact absurd hb' hb
    · exact h
  · -- 真因子：gcd = N 时 N ∣ a，矛盾
    refine Nat.lt_of_le_of_ne (Nat.le_of_dvd hNpos hdvd) ?_
    intro hgN
    have hNdvd : N ∣ a := by
      rw [← hgN]
      exact Nat.gcd_dvd_left a N
    exact absurd hNdvd ha

end Split
end QC
