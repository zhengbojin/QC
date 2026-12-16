/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QuantumMechanics

/-!
# 多比特张量结构：张量积与纠缠（Bell 态机检）

双轴理论的两条轴（折叠、资源）都以"多比特"为前提：`bqp_mech_char` 已说明单比特模型
没有非平凡内容，Shor/Grover 的机制解释也都需要张量结构。本模块给出其机制层核心：

* `V4`：双比特振幅，以 `Fin 2 → Fin 2 → ℂ` 表示（四个入口即 `|00⟩,|01⟩,|10⟩,|11⟩`）；
* `tensor`：张量积（外积）`(v ⊗ w) i j = v i * w j`；
* `tensor_normSq`：**模平方可乘** `‖v ⊗ w‖² = ‖v‖²·‖w‖²`，故归一化态的张量积归一化；
* `bell`：Bell 态 `Φ⁺ = (|00⟩+|11⟩)/√2`；
* **`bell_not_product`**：Bell 态**不是**任何乘积态——纠缠的机检见证。

结论：纠缠不是第三条轴，而是机制层的事实；两轴（折叠、资源）仍然是解释框架。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

namespace QC
namespace Quantum

open Complex
open scoped Matrix

/-- 双比特振幅：`Fin 2 → Fin 2 → ℂ`（四个入口即 `|00⟩,|01⟩,|10⟩,|11⟩`）。 -/
abbrev V4 : Type := Fin 2 → Fin 2 → ℂ

/-- 双比特模平方和。 -/
def normSqVec4 (x : V4) : ℝ := ∑ i, ∑ j, Complex.normSq (x i j)

/-- 双比特归一化态。 -/
def Normalized4 (x : V4) : Prop := normSqVec4 x = 1

/-- 张量积（外积）：`(v ⊗ w) i j = v i * w j`。 -/
def tensor (v w : V) : V4 := fun i j => v i * w j

/-- 张量积的模平方可乘：`‖v ⊗ w‖² = ‖v‖² · ‖w‖²`。 -/
theorem tensor_normSq (v w : V) :
    normSqVec4 (tensor v w) = normSqVec v * normSqVec w := by
  simp only [normSqVec4, normSqVec, tensor, Fin.sum_univ_two, Complex.normSq_mul]
  ring

/-- 归一化态的张量积归一化。 -/
theorem tensor_normalized (v w : V) (hv : Normalized v) (hw : Normalized w) :
    Normalized4 (tensor v w) := by
  simp only [Normalized4, Normalized] at *
  rw [tensor_normSq, hv, hw, mul_one]

/-- `h = 1/√2 ≠ 0`。 -/
theorem h_ne_zero : h ≠ 0 := by
  intro hz
  have hns := normSq_h
  rw [hz, Complex.normSq_zero] at hns
  norm_num at hns

/-- Bell 态 `Φ⁺ = (|00⟩ + |11⟩)/√2`。 -/
noncomputable def bell : V4 :=
  fun i j => if i = 0 ∧ j = 0 then h else if i = 1 ∧ j = 1 then h else 0

@[simp] theorem bell_00 : bell 0 0 = h := by simp [bell]

@[simp] theorem bell_01 : bell 0 1 = 0 := by simp [bell]

@[simp] theorem bell_10 : bell 1 0 = 0 := by simp [bell]

@[simp] theorem bell_11 : bell 1 1 = h := by simp [bell]

/-- Bell 态归一化。 -/
theorem bell_normalized : Normalized4 bell := by
  simp only [Normalized4, normSqVec4, Fin.sum_univ_two, bell_00, bell_01, bell_10,
    bell_11, Complex.normSq_zero, add_zero]
  rw [normSq_h]
  norm_num

/-- **纠缠的机检见证**：Bell 态不是任何乘积态 `v ⊗ w`。 -/
theorem bell_not_product :
    ¬ ∃ v w : V, Normalized v ∧ Normalized w ∧ bell = tensor v w := by
  rintro ⟨v, w, -, -, heq⟩
  have h00 : h = v 0 * w 0 := by
    have := congrArg (fun M : V4 => M 0 0) heq
    simpa [bell, tensor] using this
  have h01 : 0 = v 0 * w 1 := by
    have := congrArg (fun M : V4 => M 0 1) heq
    simpa [bell, tensor] using this
  have h10 : 0 = v 1 * w 0 := by
    have := congrArg (fun M : V4 => M 1 0) heq
    simpa [bell, tensor] using this
  have h11 : h = v 1 * w 1 := by
    have := congrArg (fun M : V4 => M 1 1) heq
    simpa [bell, tensor] using this
  have hv0 : v 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h00
    exact h_ne_zero h00
  have hw0 : w 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h00
    exact h_ne_zero h00
  have hw1 : w 1 = 0 := (mul_eq_zero.mp h01.symm).resolve_left hv0
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h10.symm).resolve_right hw0
  rw [hv1, hw1, zero_mul] at h11
  exact h_ne_zero h11

end Quantum
end QC
