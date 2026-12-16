/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Shor

/-!
# Shor 成功概率下界：从"good 集合足够大"到"成功概率 $\ge 1/C$"

`QC/Shor.lean` 给出成功概率 $=|\mathrm{good}|/2^n$。本模块补上**概率下界**这一步：

* 若数论部分能保证 $|\mathrm{good}|\ge 2^n/C$（$C>0$），
  则一次选择的成功概率 $\ge 1/C$——机检定理 `shor_success_ge`。

这样"分解 $\in\mathbf{BQP}$"的概率基础就分成两块：

1. 数论输入（连分数 + gcd 正确性，给出 $|\mathrm{good}|\ge 2^n/C$）——**尚未机检**，
   是需要单独形式化的数论部分；
2. 概率转换（本模块，已机检）：$|\mathrm{good}|\ge 2^n/C\Rightarrow$ 成功概率 $\ge 1/C$。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorBound

open Quantum ArbN Shor

/-- 纯算术：若 `2^n / C ≤ c`，则 `1 / C ≤ c / 2^n`。 -/
theorem bound_arith {n : Nat} {C c : ℝ} (hC : 0 < C)
    (h : (2 : ℝ) ^ n / C ≤ c) : (1 : ℝ) / C ≤ c / (2 : ℝ) ^ n := by
  have hpos : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hinv : 0 < ((2 : ℝ) ^ n)⁻¹ := inv_pos.mpr hpos
  have h' : (2 : ℝ) ^ n * C⁻¹ * ((2 : ℝ) ^ n)⁻¹ ≤ c * ((2 : ℝ) ^ n)⁻¹ :=
    mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv] using h) (le_of_lt hinv)
  have e : (2 : ℝ) ^ n * C⁻¹ * ((2 : ℝ) ^ n)⁻¹ = C⁻¹ := by
    field_simp [hC.ne', hpos.ne']
  rw [e] at h'
  simpa [div_eq_mul_inv] using h'

/-- **Shor 成功概率下界**：若 `|good| ≥ 2^n / C`，则成功概率 $\ge 1/C$。 -/
theorem shor_success_ge {n : Nat} (S : ShorOneChoice n) {C : ℝ} (hC : 0 < C)
    (h : (2 : ℝ) ^ n / C ≤ (successCount n S.good : ℝ)) :
    (1 : ℝ) / C ≤ Shor.successProb S := by
  have := bound_arith (n := n) hC h
  simpa [Shor.successProb] using this

end ShorBound
end QC
