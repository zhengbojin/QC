/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Elem
import QC.RatKernel

/-!
# QC, Part 9: 轴 A 实例之二 —— ℤ/4 的 QFT 字符正交（在 ℚ(i) 上）

`QC.Fourier` 已给出 ℚ 上的 ℤ/2 实例（`geomSum_neg_one_two`，即 Hadamard 行正交）。
本文件给出下一个实例：**ℤ/4 上的 QFT 字符正交**，取值域取 `Elem 2 ⊇ ℚ(i)`，
第 4 次单位根 `i` 就是虚部生成元本身。

对 ℤ/4 的四个字符（`χ_k(j) = i^{k·j}`），机检其和：

* `χ₁ = (1, i, −1, −i)`：`Σ = 0`（非主字符正交，`chi1_sum_zero`）；
* `χ₂ = (1, −1, 1, −1)`：`Σ = 0`（`chi2_sum_zero`）；
* `χ₃ = (1, −i, −1, i)`：`Σ = 0`（`chi3_sum_zero`）；
* `χ₀ = (1, 1, 1, 1)`：`Σ = 4·1`（主字符和为群阶，`chi0_sum_four`）。

这正是 4 维 QFT 矩阵的酉性（行正交）在 ℚ(i) 上的具体形式——
轴 A "可折叠性"从 ℤ/2 推进到 ℤ/4。所需算术（`1+(−1)=0`、`(−1)+1=0`、`1+1=2`、
`2+1=3`、`3+1=4`）全部由 `QC.RatKernel` 提供；更高的分圆域 ℚ(ζ_n)（n ≥ 5）
需要真正的分圆域构造，仍超出无 Mathlib 家规范围。
-/

set_option autoImplicit false

namespace QC
namespace QFT4

open Elem

/-- 非主字符 `χ₁ = (1, i, -1, -i)` 的和为零。 -/
theorem chi1_sum_zero :
    Elem.add (Elem.add (Elem.add (1 : Elem 2) (ii : Elem 2)) (Elem.neg 1))
      (Elem.neg (ii : Elem 2)) = 0 := by
  simp [Elem.add, Elem.neg]

/-- 非主字符 `χ₂ = (1, -1, 1, -1)` 的和为零。 -/
theorem chi2_sum_zero :
    Elem.add (Elem.add (Elem.add (1 : Elem 2) (Elem.neg 1)) 1) (Elem.neg 1) = 0 := by
  simp [Elem.add, Elem.neg]

/-- 非主字符 `χ₃ = (1, -i, -1, i)` 的和为零。 -/
theorem chi3_sum_zero :
    Elem.add (Elem.add (Elem.add (1 : Elem 2) (Elem.neg (ii : Elem 2))) (Elem.neg 1))
      (ii : Elem 2) = 0 := by
  simp [Elem.add, Elem.neg]

/-- 主字符 `χ₀ = (1, 1, 1, 1)` 的和为群阶的像 `4·1`。 -/
theorem chi0_sum_four :
    Elem.add (Elem.add (Elem.add (1 : Elem 2) 1) 1) 1 = (⟨4, 0, 0, 0⟩ : Elem 2) := by
  simp [Elem.add]

end QFT4
end QC
