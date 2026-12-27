/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Count3

/-!
# C3 的第二个前置：不同模类的类集互不相交

`cls n r s = {k : Fin (2^n) | k % r = s}`。若 `s ≠ s'` 且都 `< r`，则 `cls s` 与 `cls s'`
不相交——这是把 $\varphi(r)$ 个类的大小相加（`Finset.card_biUnion`）所必需的性质。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Count

/-- 模 $r$ 余 $s$ 的类集（在 `Fin (2^n)` 内）。 -/
def cls (n r s : Nat) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter (fun k : Fin (2 ^ n) => k.val % r = s)

/-- 不同的类集互不相交（$s,s'<r$、$s\ne s'$）。 -/
theorem disjoint_cls {n r s s' : Nat} (hs : s < r) (hs' : s' < r) (hne : s ≠ s') :
    Disjoint (cls n r s) (cls n r s') := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
  exact hne (hk.symm.trans hk')

/-- 类集的大小：`card (cls n r s) = #{k < 2^n : k % r = s}`（定义展开）。 -/
theorem cls_eq (n r s : Nat) :
    cls n r s = Finset.univ.filter (fun k : Fin (2 ^ n) => k.val % r = s) := rfl

end Count
end QC
