/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Split

/-!
# Miller 分裂：非平凡平方根给出因子

Shor 后处理的最后一步：若 $x^2\equiv1\pmod N$ 但 $x\not\equiv\pm1$，则 $\gcd(x-1,N)$
是 $N$ 的非平凡真因子。

* `sub_one_mul_add_one`：$\mathbb N$ 中的代数恒等式 $(x-1)(x+1)=x^2-1$（用 `Nat.sq_sub_sq`）；
* **`miller_split`**：由 $N\mid x^2-1$ 得 $N\mid(x-1)(x+1)$，再套 `Split.gcd_nontrivial_factor`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Miller

/-- $\mathbb N$ 中：$(x-1)(x+1)=x^2-1$。 -/
theorem sub_one_mul_add_one (x : Nat) : (x - 1) * (x + 1) = x ^ 2 - 1 := by
  have h := Nat.sq_sub_sq x 1
  rw [one_pow, mul_comm] at h
  exact h.symm

/-- **Miller 分裂**：$N\mid x^2-1$、$N\nmid x\pm1$ $\Rightarrow$ $\gcd(x-1,N)$ 是 $N$ 的非平凡真因子。 -/
theorem miller_split {N x : Nat} (hN : 1 < N) (hsq : N ∣ x ^ 2 - 1)
    (ha : ¬ N ∣ x - 1) (hb : ¬ N ∣ x + 1) :
    1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N ∧ Nat.gcd (x - 1) N ∣ N := by
  have hmul : N ∣ (x - 1) * (x + 1) := by
    rw [sub_one_mul_add_one x]
    exact hsq
  exact Split.gcd_nontrivial_factor hN hmul ha hb

end Miller
end QC
