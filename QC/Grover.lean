/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

/-!
# Grover 振幅放大的机制：两次反射的复合 = 旋转

Grover 迭代 `G = R_s · R_t`（先 oracle 反射 `R_t`，再扩散反射 `R_s`）在二维不变子空间
`span{|t⊥⟩, |t⟩}` 上是**转角 `2θ` 的旋转**，其中 `sin θ = 1/√N`。本模块机检：

* `refl`：关于单位向量的反射 `R_u = 2uuᵀ − I`（四元组结构表示 2×2 实矩阵）；
* `refl_orthogonal` / `refl_involution`：反射是正交对合；
* `oracle_reflection`：关于 `|t⊥⟩` 的反射 = `diag(1,−1)`（Z 门）；
* **`grover_step_rotation`**：`G = (c²−s², −2sc; 2sc, c²−s²)`——旋转 `2θ`；
* `grover_half`：`c = s = 1/√2` 时一步把振幅翻转到目标（`2θ = π/2`）。

这解释了 Grover 的平方级加速机制：每步把态旋转 `2θ`，不是折叠（阿贝尔结构），是**振幅放大**这一
A 之外的第三类机制。本文件只在二维实矩阵（`M2R`）上机检反射/旋转公式；n-qubit 门级实现不在形式化
范围内（扩散反射一般需多控 Z，n≥3 时非 Clifford，B 只按代价计入）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Grover

/-- 2×2 实矩阵（以四个入口表示）。 -/
structure M2R where
  a00 : ℝ
  a01 : ℝ
  a10 : ℝ
  a11 : ℝ

/-- 矩阵乘法。 -/
def mul (A B : M2R) : M2R :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10, A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10, A.a10 * B.a01 + A.a11 * B.a11⟩

/-- 单位矩阵。 -/
def idM : M2R := ⟨1, 0, 0, 1⟩

/-- 转置。 -/
def transpose (A : M2R) : M2R := ⟨A.a00, A.a10, A.a01, A.a11⟩

/-- 关于单位向量 `u = (u₁, u₂)` 的反射：`R_u = 2 u uᵀ − I`。 -/
def refl (u : ℝ × ℝ) : M2R :=
  ⟨2 * u.1 * u.1 - 1, 2 * u.1 * u.2, 2 * u.2 * u.1, 2 * u.2 * u.2 - 1⟩

/-- 反射是正交的：`R_uᵀ R_u = I`（`u` 为单位向量），按四个入口陈述。 -/
theorem refl_orthogonal (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    (mul (transpose (refl u)) (refl u)).a00 = 1 ∧
    (mul (transpose (refl u)) (refl u)).a01 = 0 ∧
    (mul (transpose (refl u)) (refl u)).a10 = 0 ∧
    (mul (transpose (refl u)) (refl u)).a11 = 1 := by
  simp only [mul, transpose, refl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring_nf; nlinarith [hu]
  · ring_nf; linear_combination (4 * u.1 * u.2) * hu
  · ring_nf; linear_combination (4 * u.2 * u.1) * hu
  · ring_nf; nlinarith [hu]

/-- 反射是对合：`R_u R_u = I`，按四个入口陈述。 -/
theorem refl_involution (u : ℝ × ℝ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) :
    (mul (refl u) (refl u)).a00 = 1 ∧
    (mul (refl u) (refl u)).a01 = 0 ∧
    (mul (refl u) (refl u)).a10 = 0 ∧
    (mul (refl u) (refl u)).a11 = 1 := by
  simp only [mul, refl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring_nf; nlinarith [hu]
  · ring_nf; linear_combination (4 * u.1 * u.2) * hu
  · ring_nf; linear_combination (4 * u.2 * u.1) * hu
  · ring_nf; nlinarith [hu]

/-- 关于 `|t⊥⟩ = (1,0)` 的反射是 `diag(1,−1)`（oracle 反射 / Z 门）。 -/
theorem oracle_reflection :
    (refl (1, 0)).a00 = 1 ∧ (refl (1, 0)).a01 = 0 ∧
    (refl (1, 0)).a10 = 0 ∧ (refl (1, 0)).a11 = -1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [refl]

/-- Grover 迭代：`G = R_s · R_t`，其中 `|s⟩ = (c, s)`（`c² + s² = 1`）。 -/
noncomputable def groverStep (c s : ℝ) : M2R := mul (refl (c, s)) (refl (1, 0))

/-- **Grover 迭代是转角 `2θ` 的旋转**：四个入口为 `(c²−s², −2sc; 2sc, c²−s²)`。 -/
theorem grover_step_rotation (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (groverStep c s).a00 = c ^ 2 - s ^ 2 ∧
    (groverStep c s).a01 = -(2 * s * c) ∧
    (groverStep c s).a10 = 2 * s * c ∧
    (groverStep c s).a11 = c ^ 2 - s ^ 2 := by
  simp only [groverStep, mul, refl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h
  · ring
  · ring
  · linear_combination (-1) * h

/-- 特例：`c = s = 1/√2`（单目标）时，一步 Grover 即把振幅翻转到目标
    （`2θ = π/2` 的旋转：`(c²−s², 2sc) = (0, 1)`）。 -/
theorem grover_half :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      (groverStep c s).a00 = 0 ∧ (groverStep c s).a01 = -1 ∧
      (groverStep c s).a10 = 1 ∧ (groverStep c s).a11 = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, h2]; norm_num
  have hunit : (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
    rw [hc]; norm_num
  have hsc : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [← sq]; exact hc
  obtain ⟨h00, h01, h10, h11⟩ :=
    grover_step_rotation (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) hunit
  refine ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2, hunit, ?_, ?_, ?_, ?_⟩
  · rw [h00]; nlinarith [hc]
  · rw [h01]; nlinarith [hc, hsc]
  · rw [h10]; nlinarith [hc, hsc]
  · rw [h11]; nlinarith [hc]

end Grover
end QC
