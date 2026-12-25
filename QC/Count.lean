/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

/-!
# good 集合计数 C1：模类的代表数

固定 $s<r$，模 $r$ 余 $s$ 的 $k\in\mathrm{Fin}(2^n)$ 至少有 $\lfloor 2^n/r\rfloor$ 个。
构造单射 $t\mapsto s+t\cdot r$（$t<\lfloor 2^n/r\rfloor$）。

用到的已核实 API：`Nat.div_mul_le_self`、`Nat.sub_mul`、`Nat.mul_right_cancel`、
`Nat.add_mul_mod_self_right`、`Nat.mod_eq_of_lt`、`Finset.card_image_of_injective`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Count

/-- 模 $r$ 余 $s$ 的 $k<2^n$ 的个数 $\ge \lfloor 2^n/r\rfloor$（$0\le s<r$）。 -/
theorem card_class_ge {r s n : Nat} (hr : 0 < r) (hs : s < r) :
    (Finset.univ.filter (fun k : Fin (2 ^ n) => k.val % r = s)).card ≥ 2 ^ n / r := by
  set m := 2 ^ n / r with hm
  have hmul : m * r ≤ 2 ^ n := by
    have h := Nat.div_mul_le_self (2 ^ n) r
    simpa [hm] using h
  let f : Fin m → Fin (2 ^ n) := fun t =>
    ⟨s + t.val * r, by
      have ht : t.val < m := t.isLt
      have hsucc : t.val + 1 ≤ m := Nat.succ_le_of_lt ht
      have h1 : (t.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r hsucc
      have h2 : (t.val + 1) * r = t.val * r + r := by ring
      have h3 : s + t.val * r < (t.val + 1) * r := by
        rw [h2]; omega
      have h4 : (t.val + 1) * r ≤ 2 ^ n := le_trans h1 hmul
      omega⟩
  have hinj : Function.Injective f := by
    intro a b h
    have hv : s + a.val * r = s + b.val * r := congrArg Fin.val h
    have ha : a.val * r = b.val * r := Nat.add_left_cancel hv
    have hab : a.val = b.val := Nat.mul_right_cancel hr ha
    exact Fin.ext hab
  have hsub : Finset.image f Finset.univ ⊆
      Finset.univ.filter (fun k : Fin (2 ^ n) => k.val % r = s) := by
    intro k hk
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  calc (Finset.univ.filter (fun k : Fin (2 ^ n) => k.val % r = s)).card
      ≥ (Finset.image f Finset.univ).card := Finset.card_le_card hsub
    _ = (Finset.univ : Finset (Fin m)).card := Finset.card_image_of_injective _ hinj
    _ = m := by simp
    _ = 2 ^ n / r := hm

end Count
end QC
