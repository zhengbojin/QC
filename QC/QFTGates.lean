/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFT
import QC.TensorGate
import QC.ShorCircuit

/-!
# S2b（门级 QFT）第一块：QFT 矩阵的显式门序列分解

`QC/QFT.lean` 把 QFT 定义成矩阵 `qftMatrix n`（`(F_n)_{ij} = ω_n^{i·j}/√(2^n)`，`ω_n = exp(2πi/2^n)`）
并机检其酉性；`QC/TensorGate.lean` 给出单比特门在联合基上的作用与 `h·h = 1/2`；
`QC/ShorCircuit.lean` 给出 `H^{⊗n}` 的矩阵 `hMat` 以及 `Matrix.reindex` 工具链。
本文件把这些原料组装成**门级的 QFT**：把 `qftMatrix n` 分解成显式的 Hadamard、
受控相位与置换（交换）门的乘积。

## 本文件的成果（S2b 的第一块）

* **第 1 级（`n = 1`，严格）**：
  `H2` 是 `1/√2` 归一化的 Hadamard 门（`(H2)_{ij} = h·(-1)^{ij}`，`h = 1/√2`），
  `H2_eq_H` 机检它就是 `QC.Quantum.H`；`omega_one`（`ω₁ = -1`）、`qftCoeff_one`
  （`qftCoeff 1 = 1/√2`）；
  **`qft_one_eq_H2`**：`qftMatrix 1 = H2`（逐项机检：一比特 QFT 就是一个 Hadamard 门）。
* **第 2 级（`n = 2`，显式分解）**：在联合基 `Fin 2 × Fin 2`（第一位 = 高位比特）上定义
  * `CR θ`：受控相位门（`|11⟩` 上乘 `e^{iθ}`，其余基态为 1）；
  * `SWAP`：两比特交换门（联合基上的置换矩阵，`Perm.permMatrix`）；
  * `Hfirst = H ⊗ 1`，`Hsecond = 1 ⊗ H`：分别作用在第一个（高位）/第二个（低位）比特上的 Hadamard。
  通过规范同构 `e2 : Fin 2 × Fin 2 ≃ Fin 4`（`finProdFinEquiv`，`(a,b) ↦ b + 2a`）机检
  **`qft_two_decomp`**：
  `qftMatrix 2 = reindex e2 ( SWAP · (1 ⊗ H) · CR(π/2) · (H ⊗ 1) )`，
  即标准两比特 QFT 电路（电路顺序：先 `H`（高位）、再受控相位、再 `H`（低位），最后 `SWAP`）。
  其等价的"联合基"形式 `qft_two_decomp_joint` 不经 `reindex`，16 个矩阵元全部逐项机检。
* **第 3 级（一般 `n` 的递归结构：陈述 + 小 `n` 实例）**：
  * `bitRevAux` / `revMat`：`n` 位比特反序（标准电路末尾 SWAP 的置换矩阵）；
  * `stepH`、`stepPhase`、`stepQFT`：递归一步中的 Hadamard、`n` 个受控相位门之积、
    低 `n` 位上的递归块 `1 ⊗ QFT_n`；
  * `QFTRecursion n`：递归分解断言
    `QFT_{n+1} = R_{n+1} · ((1 ⊗ QFT_n) · D_{n+1} · (H ⊗ 1))`
    （`R_{n+1}` 为比特反序置换，`D_{n+1}` 为受控相位门之积）；
  * **`qftRecursion_zero`**（`qftMatrix 1 = H`，即第 1 级）与
    **`qftRecursion_one`**（`qftMatrix 2` 的两比特分解，即第 2 级）两个实例机检通过；
    一般情形（`qftMatrix 3` 及以上）**未证**。

## 尚未完成的部分（如实说明）

* **一般 `n` 的递归分解仍未证明**：本文件只机检了 `n = 1, 2`（即 `qftMatrix 1, 2`）的实例，
  `QFTRecursion n` 对一般 `n` 只是**陈述**（一个 `Prop`），没有证明；
  证明它需要对 `n` 归纳并逐项比较 `2^{n+1} × 2^{n+1}` 个矩阵元，
  还要把比特反序置换与指标分解对齐，工作量远超本块预算。
* **"门序列 → 矩阵"的编译器仍未做**：本文件只给出"矩阵 = 具体门矩阵的乘积"，
  还没有把门序列（`List Gate` 之类的语法对象）编译成矩阵、也没有反向的电路提取。
* **与 `UniformInterface` 的关系**：本文件提供的是**门级语义**的原料
  （每个基本门的矩阵、张量/联合基上的作用、小规模 QFT 的精确分解、以及一般 `n` 递归结构的陈述），
  是接口层中 "decode"（把电路描述解码成 QFT 矩阵）所需的语义基础；
  但接口里的 `decode` 本身仍未实现，本文件不涉及 `UniformInterface` 的定义。

全部已证定理机检通过，无 `sorry`/`admit`/自造公理/`native_decide`；文末附 `#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

namespace QC
namespace QFTGates

open scoped Matrix Kronecker BigOperators ComplexConjugate
open QC.QFT

noncomputable section

/-! ## 第 1 级：`n = 1` 时 QFT 就是一个 Hadamard 门 -/

/-- `1/√2` 归一化的 Hadamard 门：`(H2)_{ij} = h·(-1)^{ij}`，`h = 1/√2`。
（这是 `QC.Quantum.H` 的显式形式；见 `H2_eq_H`。） -/
def H2 : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Quantum.h * (-1 : ℂ) ^ (i.val * j.val)

/-- `H2` 就是 `QC.Quantum.H`（`!![h, h; h, -h]`）。 -/
theorem H2_eq_H : H2 = Quantum.H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H2, Quantum.H, Quantum.h, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]

/-- `ω₁ = exp(iπ) = -1`。 -/
theorem omega_one : omega 1 = -1 := by
  have h2 : omega 1 ^ 2 = 1 := by
    simpa using omega_pow_card 1
  have hne : omega 1 ≠ 1 := (omega_isPrimitiveRoot 1).ne_one (by norm_num)
  have hfac : (omega 1 - 1) * (omega 1 + 1) = 0 := by
    rw [show (omega 1 - 1) * (omega 1 + 1) = omega 1 ^ 2 - 1 by ring, h2]
    ring
  rcases mul_eq_zero.mp hfac with h | h
  · exact absurd (sub_eq_zero.mp h) hne
  · exact add_eq_zero_iff_eq_neg.mp h

/-- `((π/2 : ℝ) : ℂ) = π/2`（实数除法与复数的强制转换相容）。 -/
theorem ofReal_pi_div_two : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by
  rw [Complex.ofReal_div]
  norm_num

/-- `exp(iπ/2) = i`（以 `↑(π/2)` 的形式表述）。 -/
theorem exp_pi_div_two : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
  rw [ofReal_pi_div_two]
  exact Complex.exp_pi_div_two_mul_I

/-- `exp(iπ/2) = i`（以 `π·i·(1/2)` 的形式表述，供受控相位门的专用角度使用）。 -/
theorem exp_pi_mul_I_half : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 / 2)) = Complex.I := by
  rw [show (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

/-- `ω₂ = exp(iπ/2) = i`。 -/
theorem omega_two : omega 2 = Complex.I := by
  have hreal : (2 * Real.pi / ((2 : ℝ) ^ 2)) = Real.pi / 2 := by
    rw [show ((2 : ℝ) ^ 2) = 4 by norm_num,
      div_eq_div_iff (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [omega_eq, hreal, exp_pi_div_two]

/-- `(√2)⁻¹ = √2/2`（实数恒等式）。 -/
theorem sqrt_two_inv_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  have hp : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [inv_eq_one_div, div_eq_div_iff hp.ne' (by norm_num)]
  norm_num

/-- `qftCoeff 0 = 1`（零比特 QFT 的归一化系数）。 -/
theorem qftCoeff_zero : qftCoeff 0 = 1 := by
  unfold qftCoeff
  norm_num

/-- `qftCoeff 1 = 1/√2 = h`。 -/
theorem qftCoeff_one : qftCoeff 1 = Quantum.h := by
  have h1 : qftCoeff 1 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    unfold qftCoeff
    norm_num
  rw [h1, sqrt_two_inv_eq]
  unfold Quantum.h
  rfl

/-- `qftCoeff 2 = 1/2`。 -/
theorem qftCoeff_two : qftCoeff 2 = (1 / 2 : ℂ) := by
  unfold qftCoeff
  norm_num

/-- **第 1 级**：`qftMatrix 1 = H2`，即一比特 QFT 就是 Hadamard 门。 -/
theorem qft_one_eq_H2 : qftMatrix 1 = H2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qftMatrix, H2, qftCoeff_one, omega_one]

/-! ## 第 2 级：`n = 2` 的显式门分解 -/

/-- `Fin 4` 与两比特联合基 `Fin 2 × Fin 2` 的规范同构：
`(a, b) ↦ b + 2a`，即第一位是**高位**比特，第二位是**低位**比特。 -/
def e2 : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- 受控相位门：当且仅当两位都是 `1` 时乘上相位 `e^{iθ}`，其余基态不变。 -/
def CR (θ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun i => if i.1 = 1 ∧ i.2 = 1 then Complex.exp ((θ : ℂ) * Complex.I) else 1

/-- 两比特交换门：联合基上的置换矩阵（交换两个比特）。 -/
def SWAP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Perm.permMatrix (Equiv.prodComm (Fin 2) (Fin 2))

/-- 第一个（高位）比特上的 Hadamard：`H ⊗ 1`。 -/
def Hfirst : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  H2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- 第二个（低位）比特上的 Hadamard：`1 ⊗ H`。 -/
def Hsecond : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H2

/-- `i^2 = -1`。 -/
theorem I_pow_two : Complex.I ^ 2 = -1 := Complex.I_sq

/-- `i^3 = -i`。 -/
theorem I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, I_pow_two]
  ring

/-- `i^5 = i`。 -/
theorem I_pow_five : Complex.I ^ 5 = Complex.I := by
  rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_add, Complex.I_pow_four, one_mul, pow_one]

/-- `i^6 = -1`。 -/
theorem I_pow_six : Complex.I ^ 6 = -1 := by
  rw [show (6 : ℕ) = 4 + 2 by norm_num, pow_add, Complex.I_pow_four, one_mul, I_pow_two]

/-- `i^7 = -i`。 -/
theorem I_pow_seven : Complex.I ^ 7 = -Complex.I := by
  rw [show (7 : ℕ) = 4 + 3 by norm_num, pow_add, Complex.I_pow_four, one_mul, I_pow_three]

/-- `i^8 = 1`。 -/
theorem I_pow_eight : Complex.I ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, Complex.I_pow_four, mul_one]

/-- `i^9 = i`。 -/
theorem I_pow_nine : Complex.I ^ 9 = Complex.I := by
  rw [show (9 : ℕ) = 8 + 1 by norm_num, pow_add, I_pow_eight, one_mul, pow_one]

/-- `h·i·h = (1/2)·i`（两个 Hadamard 系数夹一个相位）。 -/
theorem h_I_h : Quantum.h * Complex.I * Quantum.h = (1 / 2 : ℂ) * Complex.I := by
  linear_combination Complex.I * Quantum.h_sq

/-- `qftMatrix 2` 的逐项公式：`(F_4)_{ij} = (1/2)·i^{ij}`。 -/
theorem qftMatrix_two_apply (i j : Fin 4) :
    qftMatrix 2 i j = (1 / 2 : ℂ) * Complex.I ^ (i.val * j.val) := by
  simp [qftMatrix, qftCoeff_two, omega_two]

/-- **第 2 级（联合基形式）**：`reindex e2.symm (qftMatrix 2)` 等于显式门序列
`SWAP · (1 ⊗ H) · CR(π/2) · (H ⊗ 1)` 的乘积。 -/
theorem qft_two_decomp_joint :
    (Matrix.reindex e2.symm e2.symm) (qftMatrix 2)
      = SWAP * Hsecond * CR (Real.pi / 2) * Hfirst := by
  ext i j
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [qftMatrix_two_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Perm.permMatrix, Equiv.prodComm_apply,
      Hfirst, Hsecond, H2, CR, SWAP, e2, finProdFinEquiv,
      Quantum.h_sq, h_I_h, I_pow_two, I_pow_three, Complex.I_pow_four, I_pow_five, I_pow_six,
      I_pow_seven, I_pow_eight, I_pow_nine, exp_pi_div_two]

/-- `reindex e e` 与 `reindex e.symm e.symm` 互逆（矩阵版）。 -/
theorem reindex_reindex_cancel (M : Matrix (Fin 4) (Fin 4) ℂ) :
    (Matrix.reindex e2 e2) ((Matrix.reindex e2.symm e2.symm) M) = M := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- **第 2 级（主定理，`Fin 4` 形式）**：`qftMatrix 2` 分解为
`SWAP · (1 ⊗ H) · CR(π/2) · (H ⊗ 1)`
（电路顺序：先 `H`（高位）、再受控相位、再 `H`（低位），最后 `SWAP`）。 -/
theorem qft_two_decomp :
    qftMatrix 2
      = (Matrix.reindex e2 e2) (SWAP * Hsecond * CR (Real.pi / 2) * Hfirst) := by
  have h := congrArg (Matrix.reindex e2 e2) qft_two_decomp_joint
  rw [reindex_reindex_cancel] at h
  exact h

/-- `H2` 是酉矩阵（与 `QC.Quantum.H_unitary` 一致）。 -/
theorem H2_unitary : star H2 * H2 = 1 := by
  rw [H2_eq_H]
  exact Quantum.H_unitary

/-! ## 第 3 级：一般 `n` 的递归分解（陈述 + 小 `n` 实例） -/

/-- `n` 位比特反序（自然数版本）：`bitRevAux n x` 是 `x` 的 `n` 位二进制表示的倒序。 -/
def bitRevAux : (n : ℕ) → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (x % 2) * 2 ^ n + bitRevAux n (x / 2)

/-- 比特反序把 `n` 位二进制数映成 `n` 位二进制数。 -/
theorem bitRevAux_lt : ∀ (n x : ℕ), x < 2 ^ n → bitRevAux n x < 2 ^ n
  | 0, x, _ => by simp [bitRevAux]
  | n + 1, x, hx => by
      rw [bitRevAux]
      have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      have hdiv : x / 2 < 2 ^ n := by
        rw [hpow] at hx
        omega
      have hih : bitRevAux n (x / 2) < 2 ^ n := bitRevAux_lt n (x / 2) hdiv
      rw [hpow]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> omega

/-- `n` 位比特反序置换矩阵：`(R_n)_{ij} = 1` 当且仅当 `i` 是 `j` 的比特反序。 -/
def revMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun i j => if i.val = bitRevAux n j.val then 1 else 0

/-- 递归一步的联合基同构：最高位 + 低 `n` 位，`(a, b) ↦ b + 2^n·a`。
（指标类型 `Fin (2 * 2^n)` 与 `Fin (2^(n+1))` 只差自然数的乘法交换。） -/
def eStep (n : ℕ) : Fin 2 × Fin (2 ^ n) ≃ Fin (2 * 2 ^ n) := finProdFinEquiv

/-- 递归一步的 Hadamard（作用在最高位）：`H ⊗ 1`。 -/
def stepH (n : ℕ) : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  H2 ⊗ₖ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)

/-- 递归一步的 `n` 个受控相位门之积（对角矩阵）：低 `n` 位的第 `r` 位为 `1` 时，
最高位的 `|1⟩` 分量乘上 `e^{iπ/2^{n-r}}`（与 `e^{2πi/2^{n+1-r}}` 相同）。 -/
def stepPhase (n : ℕ) : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun i =>
    if i.1 = 0 then 1
    else ∏ r : Fin n,
      Complex.exp ((((Real.pi * (((i.2.val / 2 ^ r.val) % 2 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (n - r.val)) : ℝ) : ℂ) * Complex.I)

/-- 递归块：低 `n` 位上作用 `qftMatrix n`，最高位不动（`1 ⊗ QFT_n`）。 -/
def stepQFT (n : ℕ) : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ qftMatrix n

/-- `2 * 2^n = 2^(n+1)`。 -/
theorem two_mul_pow (n : ℕ) : 2 * 2 ^ n = 2 ^ (n + 1) := by
  rw [pow_succ, Nat.mul_comm]

/-- 递归一步的目标矩阵：把 `qftMatrix (n+1)` 的指标类型写成 `Fin (2 * 2^n)`。 -/
def qftMatrixNext (n : ℕ) : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  fun i j => qftCoeff (n + 1) * omega (n + 1) ^ (i.val * j.val)

/-- `qftMatrix (n+1)` 与 `qftMatrixNext n` 只差指标类型上的自然数重写 `2 * 2^n = 2^(n+1)`。 -/
theorem qftMatrix_succ_apply (n : ℕ) (i j : Fin (2 ^ (n + 1))) :
    qftMatrix (n + 1) i j
      = qftMatrixNext n ⟨i.val, by rw [two_mul_pow]; exact i.isLt⟩
          ⟨j.val, by rw [two_mul_pow]; exact j.isLt⟩ := rfl

/-- 递归一步的比特反序置换矩阵（指标类型 `Fin (2 * 2^n)`）：`(n+1)` 位比特反序。 -/
def revMatNext (n : ℕ) : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  fun i j => if i.val = bitRevAux (n + 1) j.val then 1 else 0

/-- **一般 `n` 的递归分解断言**（标准 QFT 电路）：
`QFT_{n+1} = R_{n+1} · ((1 ⊗ QFT_n) · D_{n+1} · (H ⊗ 1))`，
其中 `R_{n+1}` 是比特反序置换（电路末尾的 SWAP），
`D_{n+1} = ∏_{r<n} exp(2πi·bit_r/2^{n+1-r})` 是 `n` 个受控相位门之积。 -/
def QFTRecursion (n : ℕ) : Prop :=
  qftMatrixNext n
    = revMatNext n * (Matrix.reindex (eStep n) (eStep n)) (stepQFT n * stepPhase n * stepH n)

/-- **第 3 级，`n = 1` 的实例**：`qftMatrix 1 = H`（等价于第 1 级的 `qft_one_eq_H2`）。 -/
theorem qftRecursion_zero : QFTRecursion 0 := by
  unfold QFTRecursion
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qftMatrixNext, qftCoeff_one, qftCoeff_zero, omega_one, H2, revMatNext, bitRevAux,
      stepQFT, stepPhase, stepH, eStep, finProdFinEquiv, qftMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.divNat,
      Fin.modNat, Fin.prod_univ_one, Quantum.h, Quantum.h_sq]

/-- **第 3 级，`n = 2` 的实例**：`qftMatrix 2` 的两比特分解，由第 2 级定理推出。 -/
theorem qftRecursion_one : QFTRecursion 1 := by
  unfold QFTRecursion
  have heStep : eStep 1 = e2 := rfl
  have hrev : revMatNext 1 = (Matrix.reindex e2 e2) SWAP := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [revMatNext, bitRevAux, SWAP, Perm.permMatrix, e2, finProdFinEquiv,
        Equiv.prodComm_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Fin.divNat,
        Fin.modNat]
  have hstepQFT : stepQFT 1 = Hsecond := by
    unfold stepQFT Hsecond
    rw [qft_one_eq_H2]
  have hstepH : stepH 1 = Hfirst := rfl
  have hphase : stepPhase 1 = CR (Real.pi / 2) := by
    unfold stepPhase CR
    rw [Matrix.diagonal_eq_diagonal_iff]
    intro i
    obtain ⟨a, b⟩ := i
    fin_cases a <;> fin_cases b <;>
      simp [Fin.prod_univ_one, Complex.exp_zero]
  rw [heStep, hrev, hphase, hstepQFT, hstepH, show qftMatrixNext 1 = qftMatrix 2 from rfl]
  rw [qft_two_decomp, ← QC.ShorCircuit.reindex_mul e2]
  congr 1
  simp only [Matrix.mul_assoc]

end

end QFTGates
end QC

/-! ## 公理审计 -/

#print axioms QC.QFTGates.qft_one_eq_H2
#print axioms QC.QFTGates.qft_two_decomp_joint
#print axioms QC.QFTGates.qft_two_decomp
#print axioms QC.QFTGates.bitRevAux_lt
#print axioms QC.QFTGates.qftRecursion_zero
#print axioms QC.QFTGates.qftRecursion_one
