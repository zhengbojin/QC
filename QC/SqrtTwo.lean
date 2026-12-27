/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

set_option autoImplicit false

namespace QC
namespace SqrtTwo

/-- `√2` 不是有理数（Mathlib 的 `irrational_sqrt_two`）。 -/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := irrational_sqrt_two

/-- ℚ 对加法封闭。 -/
theorem rat_closed_add (a b : ℚ) : ∃ c : ℚ, c = a + b := ⟨a + b, rfl⟩

/-- ℚ 对乘法封闭。 -/
theorem rat_closed_mul (a b : ℚ) : ∃ c : ℚ, c = a * b := ⟨a * b, rfl⟩

/-- ℚ 对减法封闭。 -/
theorem rat_closed_sub (a b : ℚ) : ∃ c : ℚ, c = a - b := ⟨a - b, rfl⟩

/-- ℚ 对除法封闭（除数非零）。 -/
theorem rat_closed_div (a b : ℚ) (hb : b ≠ 0) : ∃ c : ℚ, c = a / b := ⟨a / b, rfl⟩

/-- **无有理数的平方为 2**（`√2 ∉ ℚ`）：有限次有理运算永远留在 ℚ。 -/
theorem no_rational_sqrt_two (q : ℚ) : (q : ℝ) ^ 2 ≠ 2 := by
  intro h
  have h2 : (q : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := by
    rw [h, Real.sq_sqrt (by norm_num)]
  have hq : (q : ℝ) = Real.sqrt 2 ∨ (q : ℝ) = -Real.sqrt 2 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp h2
  rcases hq with h1 | h1
  · exact irrational_sqrt_two ⟨q, h1⟩
  · have h2' : (((-q : ℚ) : ℝ)) = Real.sqrt 2 := by
      have hcast : ((-q : ℚ) : ℝ) = -(q : ℝ) := by push_cast; ring
      rw [hcast, h1]; ring
    exact irrational_sqrt_two ⟨-q, h2'⟩

end SqrtTwo
end QC
