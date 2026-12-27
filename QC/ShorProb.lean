/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Count6

/-!
# 概率链的最后一块算术：ℕ 除法与实数除法的桥

要把 $\varphi(r)\lfloor 2^n/r\rfloor\le\lvert\mathrm{good}\rvert$ 变成关于 $1/2^n$ 的概率下界，
需要 $\lfloor 2^n/r\rfloor\ge 2^n/r-1$（实数形式）。本模块机检这条桥：

* `div_cast_ge`：$(n : \mathbb R)/r - 1 \le (n/r : \mathbb N)$——由除法算法 `Nat.div_add_mod`
  与 `Nat.mod_lt` 得到。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorProb

/-- ℕ 除法与实数除法的桥：$\lfloor n/r\rfloor \ge n/r-1$（实数形式）。 -/
theorem div_cast_ge {n r : Nat} (hr : 0 < r) :
    (n : ℝ) / (r : ℝ) - 1 ≤ ((n / r : Nat) : ℝ) := by
  have h := Nat.div_add_mod n r
  have hmod : ((n % r : Nat) : ℝ) < (r : ℝ) := by
    exact_mod_cast Nat.mod_lt n hr
  have hcast : (r : ℝ) * ((n / r : Nat) : ℝ) + ((n % r : Nat) : ℝ) = (n : ℝ) := by
    exact_mod_cast h
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hlt : (n : ℝ) < (((n / r : Nat) : ℝ) + 1) * (r : ℝ) := by
    nlinarith
  have hdiv : (n : ℝ) / (r : ℝ) < ((n / r : Nat) : ℝ) + 1 := by
    rw [div_lt_iff₀ hr']
    linarith
  linarith

end ShorProb
end QC
