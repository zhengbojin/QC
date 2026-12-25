/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QuantumMechanics
import QC.Clifford

/-!
# 量子电路与采样：从具体机制到 BQP 类

用 `QuantumMechanics` 的门与采样、`Clifford` 的 Clifford 判据，形式化：

* `Circuit`：门序列；`circuitMatrix`：电路矩阵；`run`：电路作用在态上；
* `run_preserves_normalized`：幺正电路保归一化；
* `acceptProb` / `rejectProb`：Born 采样（测量得到 0 / 1），两者之和为 1；
* `BQP_mech`：单量子比特有界误差量子类（接受 ≥ 2/3、拒绝 ≤ 1/3）；
* `bqp_mech_id`、`bqp_mech_neg`：恒等与否定属于 `BQP_mech`；
* **`bqp_mech_char`**：`BQP_mech` 恰好包含这两个非常值布尔函数——常值函数**不在**其中
  （幺正性行和为 1，迫使两个输入的接受概率互补）。这精确说明：一量子比特模型
  **没有非平凡的复杂度内容**，有意义的 BQP 必须建立在多比特张量结构之上；
* `cliffordCircuit_pauli`：Clifford 电路共轭保 Pauli 结构（Gottesman–Knill 稳定子核心）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace QC
namespace Quantum

open Complex
open scoped Matrix

/-- 量子电路：门（幺正矩阵）序列，按列出的顺序作用。 -/
abbrev Circuit : Type := List M2

/-- 电路作用：从状态开始依次应用每个门。 -/
def run : Circuit → V → V
  | [], v => v
  | U :: C, v => run C (apply U v)

/-- 电路矩阵（按作用顺序的乘积）。 -/
def circuitMatrix : Circuit → M2
  | [] => 1
  | U :: C => circuitMatrix C * U

theorem run_eq_mulVec (C : Circuit) (v : V) :
    run C v = (circuitMatrix C).mulVec v := by
  induction C generalizing v with
  | nil => simp [run, circuitMatrix]
  | cons U Cs ih =>
      simp only [run, circuitMatrix, apply]
      rw [ih]
      rw [Matrix.mulVec_mulVec]

/-- 幺正矩阵的乘积仍幺正。 -/
theorem Unitary.mul {A B : M2} (hA : Unitary A) (hB : Unitary B) :
    Unitary (A * B) := by
  simp only [Unitary] at *
  rw [star_mul]
  have e : star B * star A * (A * B) = star B * (star A * A) * B := by
    simp [mul_assoc]
  rw [e, hA, Matrix.mul_one, hB]

theorem circuitMatrix_unitary (C : Circuit) (hC : ∀ U ∈ C, Unitary U) :
    Unitary (circuitMatrix C) := by
  induction C with
  | nil => simp [circuitMatrix, Unitary, Matrix.one_mul]
  | cons U Cs ih =>
      have hU : Unitary U := hC U (by simp)
      have hCs : ∀ W ∈ Cs, Unitary W := fun W hW => hC W (by simp [hW])
      exact Unitary.mul (ih hCs) hU

/-- 幺正电路保持归一化。 -/
theorem run_preserves_normalized (C : Circuit) (hC : ∀ U ∈ C, Unitary U)
    (v : V) (hv : Normalized v) : Normalized (run C v) := by
  rw [run_eq_mulVec]
  have hW : Unitary (circuitMatrix C) := circuitMatrix_unitary C hC
  have : (circuitMatrix C).mulVec v = apply (circuitMatrix C) v := rfl
  rw [this]
  exact normalized_preserved (circuitMatrix C) hW v hv

/-- 接受概率：测量得到结果 `0`。 -/
def acceptProb (v : V) : ℝ := prob v 0

/-- 拒绝概率：测量得到结果 `1`。 -/
def rejectProb (v : V) : ℝ := prob v 1

/-- 归一化态：接受与拒绝概率之和为 1。 -/
theorem acceptProb_add_reject (v : V) (hv : Normalized v) :
    acceptProb v + rejectProb v = 1 := by
  simpa [acceptProb, rejectProb] using prob_sum v hv

/-- 输入态编码（`false ↦ |0⟩`，`true ↦ |1⟩`）。 -/
def inputState (b : Bool) : V := if b then ket1 else ket0

/-- 单量子比特有界误差量子类。 -/
def BQP_mech (L : Bool → Bool) : Prop :=
  ∃ C : Circuit, (∀ U ∈ C, Unitary U) ∧
    ∀ b : Bool,
      (L b = true → acceptProb (run C (inputState b)) ≥ (2 / 3 : ℝ)) ∧
      (L b = false → acceptProb (run C (inputState b)) ≤ (1 / 3 : ℝ))

/-! ## 行和恒等：幺正矩阵第 0 行的模平方和 -/

/-- 幺正矩阵的转置共轭也是右逆（有限维 Dedekind 有限性）。 -/
theorem Unitary.mul_star (U : M2) (hU : Unitary U) : U * star U = 1 :=
  Matrix.mul_eq_one_comm.mp hU

/-- 幺正矩阵第 0 行的模平方和：`|W₀₀|² + |W₀₁|² = 1`。 -/
theorem row_norm_sq (W : M2) (hW : Unitary W) :
    Complex.normSq (W 0 0) + Complex.normSq (W 0 1) = 1 := by
  have h := Unitary.mul_star W hW
  have h00 : (W * star W) 0 0 = 1 := by rw [h]; simp [Matrix.one_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have e0 : W 0 0 * star W 0 0 = ↑(Complex.normSq (W 0 0)) := by
    simpa [Matrix.star_apply] using Complex.mul_conj (W 0 0)
  have e1 : W 0 1 * star W 1 0 = ↑(Complex.normSq (W 0 1)) := by
    simpa [Matrix.star_apply] using Complex.mul_conj (W 0 1)
  rw [e0, e1, ← Complex.ofReal_add] at h00
  exact Complex.ofReal_injective h00

/-! ## 基本成员性 -/

theorem run_X_ket1 : run [X] ket1 = ket0 := by
  ext i <;> fin_cases i <;>
    simp [run, apply, X, ket0, ket1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem run_X_ket0 : run [X] ket0 = ket1 := by
  ext i <;> fin_cases i <;>
    simp [run, apply, X, ket0, ket1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem acceptProb_ket0 : acceptProb ket0 = 1 := by
  simp [acceptProb, prob, ket0, Complex.normSq_apply]

theorem acceptProb_ket1 : acceptProb ket1 = 0 := by
  simp [acceptProb, prob, ket1, Complex.normSq_apply]

theorem bqp_mech_id : BQP_mech (fun b => b) := by
  refine ⟨[X], ?_, ?_⟩
  · intro U hU
    simp at hU
    subst hU
    exact X_unitary
  · intro b
    cases b
    · constructor
      · intro h
        cases h
      · intro _
        have e : acceptProb (run [X] (inputState false)) = 0 := by
          rw [show inputState false = ket0 from rfl, run_X_ket0, acceptProb_ket1]
        rw [e]; norm_num
    · constructor
      · intro _
        have e : acceptProb (run [X] (inputState true)) = 1 := by
          rw [show inputState true = ket1 from rfl, run_X_ket1, acceptProb_ket0]
        rw [e]; norm_num
      · intro h
        cases h

theorem bqp_mech_neg : BQP_mech (fun b => !b) := by
  refine ⟨[], ?_, ?_⟩
  · intro U hU
    simp at hU
  · intro b
    cases b
    · constructor
      · intro _
        have e : acceptProb (run [] (inputState false)) = 1 := by
          rw [show inputState false = ket0 from rfl, run, acceptProb_ket0]
        rw [e]; norm_num
      · intro h
        cases h
    · constructor
      · intro h
        cases h
      · intro _
        have e : acceptProb (run [] (inputState true)) = 0 := by
          rw [show inputState true = ket1 from rfl, run, acceptProb_ket1]
        rw [e]; norm_num

/-! ## 一比特模型的精确刻画 -/

/-- 电路在输入 `b` 上的接受概率 = 电路矩阵第 0 行的入口模平方。 -/
theorem acceptProb_run_input (C : Circuit) (b : Bool) :
    acceptProb (run C (inputState b)) =
      (if b then Complex.normSq ((circuitMatrix C) 0 1)
       else Complex.normSq ((circuitMatrix C) 0 0)) := by
  rw [run_eq_mulVec]
  cases b
  · simp only [inputState, Bool.false_eq_true, if_false]
    simp only [acceptProb, prob, Matrix.mulVec, dotProduct, ket0, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_one, mul_zero, add_zero]
  · simp only [inputState, if_true]
    simp only [acceptProb, prob, Matrix.mulVec, dotProduct, ket1, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      mul_one, mul_zero, zero_add]

/-- **一比特 BQP 类的精确刻画**：`BQP_mech` 恰好是 `{恒等, 否定}`。 -/
theorem bqp_mech_char (L : Bool → Bool) (hL : BQP_mech L) :
    L = id ∨ L = fun b => !b := by
  obtain ⟨C, hC, hbound⟩ := hL
  have hW : Unitary (circuitMatrix C) := circuitMatrix_unitary C hC
  have hf : acceptProb (run C (inputState false)) =
      Complex.normSq ((circuitMatrix C) 0 0) := by
    rw [acceptProb_run_input]; simp
  have ht : acceptProb (run C (inputState true)) =
      Complex.normSq ((circuitMatrix C) 0 1) := by
    rw [acceptProb_run_input]; simp
  have hrow : acceptProb (run C (inputState false)) +
      acceptProb (run C (inputState true)) = 1 := by
    rw [hf, ht]
    exact row_norm_sq _ hW
  cases htb : L true <;> cases hfb : L false
  · -- (false, false)：两输入都 ≤ 1/3，行和 ≤ 2/3 矛盾
    exfalso
    have h1 : acceptProb (run C (inputState true)) ≤ (1 / 3 : ℝ) :=
      (hbound true).2 htb
    have h2 : acceptProb (run C (inputState false)) ≤ (1 / 3 : ℝ) :=
      (hbound false).2 hfb
    linarith
  · -- (false, true)：否定
    right
    funext b
    cases b <;> simp [htb, hfb]
  · -- (true, false)：恒等
    left
    funext b
    cases b <;> simp [htb, hfb]
  · -- (true, true)：两输入都 ≥ 2/3，行和 ≥ 4/3 矛盾
    exfalso
    have h1 : acceptProb (run C (inputState true)) ≥ (2 / 3 : ℝ) :=
      (hbound true).1 htb
    have h2 : acceptProb (run C (inputState false)) ≥ (2 / 3 : ℝ) :=
      (hbound false).1 hfb
    linarith

/-- 相位集对乘法封闭。 -/
lemma phase4_mul {a b : ℂ} (ha : Phase4 a) (hb : Phase4 b) : Phase4 (a * b) := by
  have hI : Complex.I * Complex.I = -(1 : ℂ) := Complex.I_mul_I
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inl (by rw [hI]))
  · exact Or.inl (by rw [mul_neg, hI]; ring)
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inr (Or.inl (by ring)))
  · exact Or.inl (by rw [neg_mul, hI]; ring)
  · exact Or.inr (Or.inl (by rw [show -(Complex.I) * -Complex.I = Complex.I * Complex.I by ring, hI]))
/-! ## Clifford 电路的稳定子核心 -/

/-- Clifford 电路共轭保 Pauli 结构：对每个 Pauli `P`，`W P W†` 仍是相位乘 Pauli。 -/
theorem cliffordCircuit_pauli (C : Circuit) (hC : ∀ U ∈ C, IsClifford U) :
    ∀ P : M2, Pauli4 P → ∃ c : ℂ, Phase4 c ∧ ∃ P' : M2, Pauli4 P' ∧
      circuitMatrix C * P * star (circuitMatrix C) = c • P' := by
  induction C with
  | nil =>
      intro P hP
      refine ⟨1, Or.inl rfl, P, hP, ?_⟩
      simp [circuitMatrix, Matrix.one_mul]
  | cons U Cs ih =>
      intro P hP
      have hCs : ∀ W ∈ Cs, IsClifford W := fun W hW => hC W (by simp [hW])
      have hU : IsClifford U := hC U (by simp)
      obtain ⟨c, hc, P', hP', heq⟩ := hU.2 P hP
      obtain ⟨c', hc', P'', hP'', heq'⟩ := ih hCs P' hP'
      refine ⟨c * c', ?_, P'', hP'', ?_⟩
      · exact phase4_mul hc hc'
      · simp only [circuitMatrix]
        calc circuitMatrix Cs * U * P * star (circuitMatrix Cs * U)
            = circuitMatrix Cs * (U * P * star U) * star (circuitMatrix Cs) := by
                rw [star_mul]; simp [mul_assoc]
          _ = circuitMatrix Cs * (c • P') * star (circuitMatrix Cs) := by rw [heq]
          _ = c • (circuitMatrix Cs * P' * star (circuitMatrix Cs)) := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
          _ = c • (c' • P'') := by rw [heq']
          _ = (c * c') • P'' := by rw [smul_smul]

end Quantum
end QC
