/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorDens

/-!
# 恢复阶：收敛项分母恰为 $r$

`ShorRecover.recover_convergent` 给出 $\frac{s}{r}$ 是连分数收敛项；取其**分母**即得阶 $r$。
所需的最后一块是：

* `den_div_eq`：`Nat.Coprime s r` 且 `r > 0` 时 `((s:ℚ)/(r:ℚ)).den = r`。

证明用已核实的 API：`Rat.divInt_eq_div`、`Rat.den_divInt`
（`(divInt a b).den = b.natAbs / b.gcd a`）、`Int.gcd_natCast_natCast`、`Int.natAbs_natCast`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorRecover

/-- **收敛项分母 = 阶**：`Nat.Coprime s r`、`r > 0` 时 `((s:ℚ)/(r:ℚ)).den = r`。 -/
theorem den_div_eq {s r : Nat} (hr : 0 < r) (hcop : Nat.Coprime s r) :
    ((s : ℚ) / (r : ℚ)).den = r := by
  have hdiv : (s : ℚ) / (r : ℚ) = Rat.divInt (s : ℤ) (r : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    ring
  rw [hdiv, Rat.den_divInt]
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  rw [if_neg hrZ]
  have hgcd : ((r : ℤ)).gcd ((s : ℤ)) = 1 := by
    rw [Int.gcd_natCast_natCast]
    have := (Nat.coprime_iff_gcd_eq_one).mp hcop.symm
    exact_mod_cast this
  rw [hgcd, Int.natAbs_natCast, Nat.div_one]


/-- **Shor 恢复阶（总定理）**：误差、规模、互素条件下，收敛项给出且其分母恰为 $r$
    ——即从测量值 $k$ 恢复出阶 $r$。 -/
theorem recover_order {n k s r : Nat} (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hr2 : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (h : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1)) :
    ∃ m : Nat, ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (2 : ℝ) ^ n).convergent m ∧
      ((s : ℚ) / (r : ℚ)).den = r := by
  have hden : ((s : ℚ) / (r : ℚ)).den ≤ r := le_of_eq (den_div_eq hr hcop)
  obtain ⟨m, hm⟩ := recover_convergent hr hr2 hden h
  exact ⟨m, hm, den_div_eq hr hcop⟩

end ShorRecover
end QC
