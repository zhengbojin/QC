/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorRecover2

/-!
# 分母界：`q.den ≤ r`

补 `recover_convergent` 的分母假设。核心是 Mathlib 的

`Rat.den_dvd : (Rat.divInt a b).den ∣ b`

即最简分母整除原分母。本模块机检其直接推论：

* `den_divInt_le`：`b > 0` 时 `(Rat.divInt a b).den ≤ b.natAbs`；
* `den_div_le`：`(s : ℚ) / (r : ℚ)`（`r > 0`）的分母 `≤ r`。

后者正是 `recover_convergent` 所需的 `hden`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorRecover

/-- `b > 0` 时，`Rat.divInt a b` 的最简分母不超过 `b`。 -/
theorem den_divInt_le {a b : ℤ} (hb : 0 < b) : (Rat.divInt a b).den ≤ b.natAbs := by
  have hdvd : ((Rat.divInt a b).den : ℤ) ∣ b := Rat.den_dvd a b
  have hle : ((Rat.divInt a b).den : ℤ) ≤ b := Int.le_of_dvd hb hdvd
  have hb' : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (le_of_lt hb)
  have : ((Rat.divInt a b).den : ℤ) ≤ (b.natAbs : ℤ) := by rwa [hb']
  exact_mod_cast this

/-- `(s : ℚ) / (r : ℚ)`（`r > 0`）的最简分母 `≤ r`。 -/
theorem den_div_le {s r : ℕ} (hr : 0 < r) : ((s : ℚ) / (r : ℚ)).den ≤ r := by
  have hrZ : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr
  have hdiv : (s : ℚ) / (r : ℚ) = Rat.divInt (s : ℤ) (r : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    ring
  rw [hdiv]
  have := den_divInt_le (a := (s : ℤ)) (b := (r : ℤ)) hrZ
  simpa using this

end ShorRecover
end QC
