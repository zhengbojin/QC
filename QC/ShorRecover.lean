/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorBound

/-!
# Legendre 定理的包装：误差界给出连分数收敛项

Mathlib 已提供 Legendre 定理：

`Real.exists_rat_eq_convergent : |ξ - q| < 1/(2 * q.den^2) → ∃ n, q = ξ.convergent n`。

Shor 的恢复步需要的形式是：**误差 < 1/(2M²) 且分母 ≤ M**（取 `M = r`，即待求的阶）。
本模块机检这个包装：

* `legendre_of_close`：若 `q.den ≤ M` 且 `|ξ - q| < 1/(2 M²)`，则 `q` 是 `ξ` 的某个收敛项。

剩余一步（下一模块）：对 `q = s/r`（`Nat.Coprime s r`）证明 `q.den ≤ r`，
并代入 Shor 的误差 `1/2^{n+1}` 与 `r² < 2^n`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorRecover

open Real

/-- **Legendre 包装**：`q.den ≤ M` 且 `|ξ - q| < 1/(2M²)`，则 `q` 是 `ξ` 的收敛项。 -/
theorem legendre_of_close {ξ : ℝ} {q : ℚ} {M : ℕ} (hM : 0 < M)
    (hden : q.den ≤ M) (h : |ξ - (q : ℝ)| < 1 / (2 * (M : ℝ) ^ 2)) :
    ∃ m : ℕ, q = ξ.convergent m := by
  apply Real.exists_rat_eq_convergent
  have hqden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hden' : (q.den : ℝ) ≤ (M : ℝ) := by exact_mod_cast hden
  have hsq : (q.den : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
  have hle : 1 / (2 * (M : ℝ) ^ 2) ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by
    gcongr
  linarith

end ShorRecover
end QC
