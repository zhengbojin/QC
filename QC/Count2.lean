/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Count

/-!
# good 集合计数 C2：互素类数 = $\varphi(r)$

* `card_coprime_eq_totient`：`#{s < r : Coprime s r} = φ(r)`（用 `Nat.totient_eq_card_coprime`）；
* `totient_pos`：`r > 0` 时 `0 < φ(r)`（用 `Nat.totient_pos`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Count

/-- 互素的 $s<r$ 的个数等于 $\varphi(r)$。 -/
theorem card_coprime_eq_totient (r : Nat) :
    ((Finset.range r).filter (fun s => Nat.Coprime s r)).card = r.totient := by
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext s
  simp [Nat.coprime_comm]

/-- `r > 0` 时 $\varphi(r) > 0$。 -/
theorem totient_pos {r : Nat} (hr : 0 < r) : 0 < r.totient :=
  Nat.totient_pos.mpr hr

end Count
end QC
