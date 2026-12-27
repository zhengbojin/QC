/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Count2

/-!
# good 集合计数 C3 的前置：模相等 + 同余类单值

* `mod_eq_of_lt`：$s,s'<r$ 且 $s\bmod r=s'\bmod r$ $\Rightarrow$ $s=s'$
  ——这是"不同互素类的代表不重合"的关键，C3 的单射证明直接用。
* `add_mul_mod`：$(s+t r)\bmod r=s\bmod r$（`Nat.add_mul_mod_self_right` 的别名）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Count

/-- 同余类内的值唯一：$s,s'<r$ 且模 $r$ 同余，则 $s=s'$。 -/
theorem mod_eq_of_lt {r s s' : Nat} (hs : s < r) (hs' : s' < r)
    (h : s % r = s' % r) : s = s' := by
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs'] at h

/-- $(s + t r)\bmod r = s\bmod r$。 -/
theorem add_mul_mod (s t r : Nat) : (s + t * r) % r = s % r :=
  Nat.add_mul_mod_self_right s t r

end Count
end QC
