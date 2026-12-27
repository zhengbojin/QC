/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Tensor

/-!
# $H^{\otimes n}$ 的第一步：两比特 Hadamard 产生均匀叠加

`QC/Tensor.lean` 给出了张量积与纠缠；本模块把**门**作用到两比特态上，并机检均匀叠加的门级来源：

* `applyFirst` / `applySecond`：单比特门作用在第一/第二个量子比特；
* `kronApply`：张量积门 `(A ⊗ B)ψ`；
* `h_mul_h`：`h·h = 1/2`（$h=1/\sqrt2$）；
* **`H_tensor_H_ket00`**：$H\otimes H\,|00\rangle$ 的四个振幅都是 $h^2=1/2$——均匀叠加；
* `uniform_two_qubit_normalized`：该态归一化。

这正是"一次选择"的量子实现（`QC/QuantumChoice.lean`）的门级来源：
$n$ 个 Hadamard 给出 $2^n$ 个等幅候选，随后一次测量完成选择。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Quantum

open Complex

/-- 单比特门作用在第一个量子比特上：`(U ⊗ I)ψ (i,j) = Σ_a U i a · ψ a j`。 -/
def applyFirst (U : M2) (ψ : V4) : V4 := fun i j => ∑ a : Fin 2, U i a * ψ a j

/-- 单比特门作用在第二个量子比特上：`(I ⊗ U)ψ (i,j) = Σ_b ψ i b · U j b`。 -/
def applySecond (U : M2) (ψ : V4) : V4 := fun i j => ∑ b : Fin 2, ψ i b * U j b

/-- 张量积门：先作用第一比特，再作用第二比特。 -/
def kronApply (A B : M2) (ψ : V4) : V4 := applySecond B (applyFirst A ψ)

/-- `h·h = 1/2`（$h = 1/\sqrt2$）。 -/
theorem h_mul_h : h * h = (1 / 2 : ℂ) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    nlinarith [h2]
  rw [h, ← Complex.ofReal_mul, hr]
  norm_num

/-- 两比特零态：`|00⟩`。 -/
def ket00 : V4 := tensor ket0 ket0

/-- **两个 Hadamard 产生均匀叠加**：$H\otimes H\,|00\rangle$ 的四个振幅都是 $1/2$。 -/
theorem H_tensor_H_ket00 : kronApply H H ket00 = fun _ _ => (1 / 2 : ℂ) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [kronApply, applyFirst, applySecond, ket00, tensor, ket0, H, h_mul_h,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

/-- 两比特均匀叠加态归一化。 -/
theorem uniform_two_qubit_normalized :
    normSqVec4 (fun _ _ => (1 / 2 : ℂ)) = 1 := by
  simp only [normSqVec4, Fin.sum_univ_two, Complex.normSq_ofReal]
  norm_num

end Quantum
end QC
