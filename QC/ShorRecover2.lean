/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorRecover

/-!
# Shor 恢复步：误差条件 + 分母界 $\Rightarrow$ 连分数收敛项

用已核实的 Mathlib API（`lt_div_iff₀`、`one_div_lt_one_div_of_lt`、`Rat.cast_div`、
`mul_lt_mul_of_pos_left`）把 Shor 的误差条件接到 Legendre 定理：

* 误差：$\left|\dfrac{k}{2^n}-\dfrac{s}{r}\right|<\dfrac{1}{2^{n+1}}$；
* 规模：$2r^2<2^{n+1}$（即 $r^2<2^n$）；
* 分母界：$\left(\dfrac{s}{r}\right)_{\mathbb Q}.\mathrm{den}\le r$。

结论：$\dfrac{s}{r}$ 是 $\dfrac{k}{2^n}$ 的某个连分数收敛项。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorRecover

/-- **Shor 恢复步（连分数）**。 -/
theorem recover_convergent {n k s r : Nat} (hr : 0 < r)
    (hr2 : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (hden : ((s : ℚ) / (r : ℚ)).den ≤ r)
    (h : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1)) :
    ∃ m : Nat, ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (2 : ℝ) ^ n).convergent m := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 2 * (r : ℝ) ^ 2 := by positivity
  -- 严格不等式：1/2^{n+1} < 1/(2r²)
  have hlt : 1 / (2 : ℝ) ^ (n + 1) < 1 / (2 * (r : ℝ) ^ 2) :=
    one_div_lt_one_div_of_lt hpos hr2
  apply legendre_of_close (ξ := (k : ℝ) / (2 : ℝ) ^ n)
    (q := (s : ℚ) / (r : ℚ)) (M := r) hr hden
  rw [Rat.cast_div]
  push_cast
  exact lt_trans h hlt

end ShorRecover
end QC
