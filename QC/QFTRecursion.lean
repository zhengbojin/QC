/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFTGates
import QC.UniformInterface

/-!
# 路线图 E1 第一步：QFT 递归分解的机检

`QC/QFTGates.lean` 把一般 `n` 的 QFT 递归分解写成命题

  `QFTRecursion n : QFT_{n+1} = R_{n+1} · (1 ⊗ QFT_n) · D_{n+1} · (H ⊗ 1)`

并只机检了 `n = 0, 1`（`qftRecursion_zero`、`qftRecursion_one`）。本文件是路线图 E1
"均匀电路族"的 QFT 部分：把这条陈述推进到**完整的真假判定**，并对症给出对所有 `n`
成立的修正版。

## 核心结论（如实报告）

1. **字面命题 `QFTRecursion n` 对 `n ≥ 2` 为假**，并非证明困难：
   `qftRecursion_iff_le_one : QFTRecursion n ↔ n ≤ 1`。
   反例取矩阵元 `(2^n, 1)`：左端为 `-qftCoeff (n+1)`，右端为 `qftCoeff (n+1) · ω_n`；
   相等会迫使 `ω_n = -1`，与 `ω_n` 是 `2^n` 次本原单位根（`n ≥ 2`）矛盾。
   因此**不存在** `theorem qftRecursion_all : ∀ n, QFTRecursion n`；本文件不伪造它。
   字面命题成立范围恰为 `n ≤ 1`（即 `qftRecursion_zero`、`qftRecursion_one` 两例）。

2. **缺陷诊断**：`stepQFT n = 1 ⊗ qftMatrix n` 把**已经带末尾 SWAP 的完整** `QFT_n`
   放进低 `n` 位；外层 `revMatNext n` 只是把新最高位放到末尾（比特反序）的位置。
   标准电路递归要求低块是**未反序**的 `U_n = R_n F_n`，即把 `stepQFT n` 换成
   `stepQFTStd n = 1 ⊗ (revMat n * qftMatrix n)`。修正后：

   * `qftRecursion_std_all (n) : QFTRecursionStd n`，即
     `QFT_{n+1} = R_{n+1} · (1 ⊗ (R_n F_n)) · D_{n+1} · (H ⊗ 1)` 对**所有** `n` 成立；
   * 若坚持保留 `stepQFT n = 1 ⊗ F_n`，则只需把末尾置换从比特反序 `revMatNext`
     换成**循环移位** `rotMatNext`：`qftRecursion_rot_all (n) : QFTRecursionRot n`
     对所有 `n` 成立。两者由 `R_{n+1} ∘ (1 ⊗ R_n) = rot` 等价（见 `stepProduct_rotRight`
     与 `stepProduct_std_rev` 的逐元计算）。

## 分级内容

**第 1 级（结构引理，全部机检）**
* `bitRevAux`：`bitRevAux_lt`（引自 `QFTGates`）、`bitRevAux_split`、
  `bitRevAux_involutive`（反序是对合）、`bitRevAux_injective_on`（互异/置换性）、
  `bitRevAux_msb`（最高位反序到最低位）；`bitRevFin`、`bitRevNext` 为对应的 `Equiv`；
  `revMat`、`revMatNext` 是置换矩阵，并有乘法公式 `revMat_mul_apply`、`revMatNext_mul_apply`。
* `eStep` 兼容性：`eStep_symm_fst`、`eStep_symm_snd` 及其值公式
  `eStep_symm_fst_val`、`eStep_symm_snd_val`（联合基坐标由除/模 `2^n` 给出）。
* 门矩阵等式：`stepH_apply`、`stepQFT_apply`、`stepPhase_apply_self`、
  `stepPhase_apply_of_ne`、`stepPhase_self_omega`；
  相位乘积恒等式 `phase_prod_eq`（用二进制位展开 `sum_bits_mul_pow_two`、
  `sum_bits_div_pow_two` 机检）。
* 联合基乘积逐元公式 `stepProduct_apply`：`(stepQFT · stepPhase · stepH)` 的每个矩阵元
  都化为 `h·coeff_n·(-1)^{ac}·ω_n^{bd}·(a=0?1:ω_{n+1}^d)`。

**第 2 级（主定理）**
* **字面陈述的完整判定**：`qftRecursion_iff_le_one`；
  `qftRecursion_false_of_two_le`、`qftRecursion_two_false`（`n = 2` 的具体反例）。
* **对所有 `n` 成立的修正递推**：`qftRecursion_std_all`、`qftRecursion_rot_all`；
  逐元核心是 `stepProduct_std_rev`、`stepProduct_rotRight` 与统一代数引理
  `qft_entry_algebra`。所有 `n`（含 `n = 0, 1`）统一处理，无按 `n` 分情况的大爆炸。

**第 3 级（与均匀电路族的衔接：接口/陈述）**
* 固定矩阵层递归程序 `qftStep`、`qftStep'`：从 `n` 位 QFT 块生成 `n+1` 位块；
  `qftRecRun_eq_qftMatrix` 机检从 `qftMatrix 0` 迭代该程序恰生成整个 QFT 族；
  `isQFTRecursive_iff` 机检"满足 QFT 递归 ↔ 等于 QFT 族"。
* `qftFamily` 作为 `QC.UniformIface.GenCircuitFamily`；
  `QFTUniformityObligation D` 记录仍开放的编译器义务：对**固定**解码器 `D` 构造
  `UniformWitness D qftFamily`（即多项式时间门表编译器）。`not_QFTUniformityObligation_zero`
  机检该义务对零解码器非平凡。本文件**没有**构造该解码器/均匀性见证。

## 尚未完成 / 诚实边界

* 字面 `QFTRecursion` 对 `n ≥ 2` 为假，不能作为定理；`qftRecursion_all` 不存在。
* 修正版在**矩阵层**对任意 `n` 成立；但"递归程序 → 门序列（`List Gate` 等语法对象）→
  矩阵"的编译器、以及多项式时间解码器/`UniformWitness` 仍未构造（见 `QFTUniformityObligation`）。
* 本文件只新增 `QC/QFTRecursion.lean`，不改 `lakefile.toml`、`QC.lean`、`Main.lean`
  或 `QC/QFTGates.lean`；不 commit。
* 全部定理机检通过，无 `sorry`/`admit`/自造公理/`native_decide`；exit 0；文末附
  `#print axioms` 审计（均只依赖 `propext`、`Classical.choice`、`Quot.sound`）。

**技术备注（命名空间遮蔽）**：`QC.UniformInterface` 的依赖会把 `one_mul`、`mul_one`、
`mul_zero`、`zero_mul`、`add_zero`、`zero_add` 等引理注册在 `QC` 命名空间下
（`QC/Basic.lean`）。在 `QC.QFTRec` 内，这些名字会遮蔽 Mathlib 根命名空间的同名引理，
故本文件相应处使用 `_root_.one_mul`、`_root_.mul_one`、`MulZeroClass.mul_zero` 等
完全限定名。这只影响名字解析，不影响任何定理内容。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace QC
namespace QFTRec

open scoped Matrix Kronecker BigOperators ComplexConjugate
open QC.QFT
open QC.QFTGates

noncomputable section

/-! ## 第 1 级：`bitRevAux` 的分解、对合与置换性 -/

theorem bitRevAux_split : ∀ (n a b : ℕ), a < 2 → b < 2 ^ n →
    bitRevAux (n + 1) (a * 2 ^ n + b) = a + 2 * bitRevAux n b
  | 0, a, b, ha, hb => by
      have hb0 : b = 0 := by omega
      subst hb0
      simp [bitRevAux]
      omega
  | n + 1, a, b, ha, hb => by
      have hb' : b / 2 < 2 ^ n := by
        rw [pow_succ] at hb
        omega
      have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      have hmod : (a * 2 ^ (n + 1) + b) % 2 = b % 2 := by
        rw [hpow]
        rw [show a * (2 ^ n * 2) + b = b + 2 * (a * 2 ^ n) by ring_nf]
        rw [Nat.add_mul_mod_self_left]
      have hdiv : (a * 2 ^ (n + 1) + b) / 2 = a * 2 ^ n + b / 2 := by
        rw [hpow]
        rw [show a * (2 ^ n * 2) + b = b + 2 * (a * 2 ^ n) by ring_nf]
        rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
        omega
      rw [bitRevAux, hmod, hdiv]
      rw [bitRevAux_split n a (b / 2) ha hb']
      rw [show bitRevAux (n + 1) b = (b % 2) * 2 ^ n + bitRevAux n (b / 2) from by
        rw [bitRevAux]]
      rw [hpow]
      ring_nf

theorem bitRevAux_involutive : ∀ (n x : ℕ), x < 2 ^ n → bitRevAux n (bitRevAux n x) = x
  | 0, x, hx => by
      have hx0 : x = 0 := by omega
      subst hx0
      simp [bitRevAux]
  | n + 1, x, hx => by
      have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      set a := x / 2 ^ n with ha_def
      set b := x % 2 ^ n with hb_def
      have hx' : x < 2 ^ n * 2 := by rw [← hpow]; exact hx
      have ha : a < 2 := by
        rw [ha_def, Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ n)]
        rw [mul_comm]
        exact hx'
      have hb : b < 2 ^ n := Nat.mod_lt x (by positivity)
      have hx_eq : x = a * 2 ^ n + b := by
        have h := Nat.div_add_mod x (2 ^ n)
        rw [mul_comm (2 ^ n) (x / 2 ^ n)] at h
        rw [ha_def, hb_def]
        omega
      have hsplit := bitRevAux_split n a b ha hb
      rw [← hx_eq] at hsplit
      rw [hsplit]
      have hmod : (a + 2 * bitRevAux n b) % 2 = a := by
        have hb0 : a % 2 = a := Nat.mod_eq_of_lt ha
        rw [Nat.add_mul_mod_self_left]
        exact hb0
      have hdiv : (a + 2 * bitRevAux n b) / 2 = bitRevAux n b := by
        rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
        have : a / 2 = 0 := by omega
        rw [this]
        simp
      rw [bitRevAux, hmod, hdiv]
      rw [bitRevAux_involutive n b hb]
      rw [hx_eq]

/-! ## bitRevAux: injectivity and permutation matrices -/

theorem bitRevAux_injective_on {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : bitRevAux n x = bitRevAux n y) : x = y := by
  have := congrArg (bitRevAux n) h
  rwa [bitRevAux_involutive n x hx, bitRevAux_involutive n y hy] at this

/-- `n`-bit reversal as an involution on `Fin (2^n)`. -/
def bitRevFin (n : ℕ) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitRevAux n x.val, bitRevAux_lt n x.val x.isLt⟩
  invFun x := ⟨bitRevAux n x.val, bitRevAux_lt n x.val x.isLt⟩
  left_inv x := by ext; exact bitRevAux_involutive n x.val x.isLt
  right_inv x := by ext; exact bitRevAux_involutive n x.val x.isLt

theorem bitRevAux_succ_val_lt (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    x.val < 2 ^ (n + 1) :=
  lt_of_lt_of_eq x.isLt (two_mul_pow n)

theorem bitRevAux_succ_lt (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    bitRevAux (n + 1) x.val < 2 * 2 ^ n := by
  have h := bitRevAux_lt (n + 1) x.val (bitRevAux_succ_val_lt n x)
  exact lt_of_lt_of_eq h (two_mul_pow n).symm

/-- `(n+1)`-bit reversal as an involution on `Fin (2 * 2^n)`. -/
def bitRevNext (n : ℕ) : Fin (2 * 2 ^ n) ≃ Fin (2 * 2 ^ n) where
  toFun x := ⟨bitRevAux (n + 1) x.val, bitRevAux_succ_lt n x⟩
  invFun x := ⟨bitRevAux (n + 1) x.val, bitRevAux_succ_lt n x⟩
  left_inv x := by
    ext
    exact bitRevAux_involutive (n + 1) x.val (bitRevAux_succ_val_lt n x)
  right_inv x := by
    ext
    exact bitRevAux_involutive (n + 1) x.val (bitRevAux_succ_val_lt n x)

theorem revMat_eq_permMatrix (n : ℕ) :
    revMat n = QC.Perm.permMatrix (bitRevFin n) := by
  ext i j
  simp [revMat, QC.Perm.permMatrix, bitRevFin, Fin.ext_iff]

theorem revMatNext_eq_permMatrix (n : ℕ) :
    revMatNext n = QC.Perm.permMatrix (bitRevNext n) := by
  ext i j
  simp [revMatNext, QC.Perm.permMatrix, bitRevNext, Fin.ext_iff]

/-- A permutation matrix times a matrix: `(P_σ B)_{ij} = B_{σ⁻¹(i),j}`. -/
theorem permMatrix_mul_apply {m : Type} [Fintype m] [DecidableEq m] (σ : m ≃ m)
    (B : Matrix m m ℂ) (i j : m) :
    (QC.Perm.permMatrix σ * B) i j = B (σ.symm i) j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · have h : QC.Perm.permMatrix σ i (σ.symm i) = 1 := by
      simp [QC.Perm.permMatrix]
    rw [h, _root_.one_mul]
  · intro k _ hk
    have hne : ¬ (i = σ k) := by
      intro h
      apply hk
      calc k = σ.symm (σ k) := (Equiv.symm_apply_apply σ k).symm
        _ = σ.symm i := by rw [h]
    simp [QC.Perm.permMatrix, hne]
  · intro h
    exact absurd (Finset.mem_univ (σ.symm i)) h

/-- `(revMat n * B)_{ij} = B_{rev_n(i), j}`. -/
theorem revMat_mul_apply (n : ℕ) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ n)) :
    (revMat n * B) i j = B (bitRevFin n i) j := by
  rw [revMat_eq_permMatrix, permMatrix_mul_apply]
  rfl

/-- `(revMatNext n * B)_{ij} = B_{rev_{n+1}(i), j}`. -/
theorem revMatNext_mul_apply (n : ℕ)
    (B : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ) (i j : Fin (2 * 2 ^ n)) :
    (revMatNext n * B) i j = B (bitRevNext n i) j := by
  rw [revMatNext_eq_permMatrix, permMatrix_mul_apply]
  rfl

/-! ## `eStep` inverse components -/

theorem eStep_symm_fst (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm x).1 = x.divNat := rfl

theorem eStep_symm_snd (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm x).2 = x.modNat := rfl

theorem eStep_symm_fst_val (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm x).1.val = x.val / 2 ^ n := rfl

theorem eStep_symm_snd_val (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm x).2.val = x.val % 2 ^ n := rfl

/-! ## Gate entry formulas -/

theorem stepH_apply (n : ℕ) (a c : Fin 2) (b d : Fin (2 ^ n)) :
    stepH n (a, b) (c, d) = if b = d then H2 a c else 0 := by
  simp [stepH, Matrix.kronecker_apply, Matrix.one_apply]

theorem stepQFT_apply (n : ℕ) (a c : Fin 2) (b d : Fin (2 ^ n)) :
    stepQFT n (a, b) (c, d) = if a = c then qftMatrix n b d else 0 := by
  simp [stepQFT, Matrix.kronecker_apply, Matrix.one_apply]

theorem stepPhase_apply_self (n : ℕ) (a : Fin 2) (b : Fin (2 ^ n)) :
    stepPhase n (a, b) (a, b)
      = if a = 0 then 1
        else ∏ r : Fin n,
          Complex.exp ((((Real.pi * (((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ)) /
            ((2 : ℝ) ^ (n - r.val)) : ℝ) : ℂ) * Complex.I) := by
  simp [stepPhase, Matrix.diagonal_apply]

theorem stepPhase_apply_of_ne (n : ℕ) (p q : Fin 2 × Fin (2 ^ n)) (h : p ≠ q) :
    stepPhase n p q = 0 := by
  simp [stepPhase, Matrix.diagonal_apply, h]

/-! ## 二进制位展开 -/

theorem sum_bits_mul_pow_two : ∀ (n : ℕ) (b : Fin (2 ^ n)),
    ∑ r : Fin n, ((b.val / 2 ^ r.val) % 2) * 2 ^ r.val = b.val
  | 0, b => by
      have hb : b.val = 0 := by have := b.isLt; norm_num at this; omega
      simp [hb]
  | n + 1, b => by
      rw [Fin.sum_univ_succ]
      have h0 : ((b.val / 2 ^ (0 : Fin (n + 1)).val) % 2) * 2 ^ (0 : Fin (n + 1)).val
          = b.val % 2 := by simp
      rw [h0]
      have hsucc : ∀ i : Fin n,
          ((b.val / 2 ^ i.succ.val) % 2) * 2 ^ i.succ.val
            = 2 * ((((b.val / 2) / 2 ^ i.val) % 2) * 2 ^ i.val) := by
        intro i
        have h1 : (2 : ℕ) ^ (i.val + 1) = 2 * 2 ^ i.val := by
          rw [pow_succ, Nat.mul_comm]
        simp only [Fin.val_succ]
        rw [h1]
        rw [show b.val / (2 * 2 ^ i.val) = (b.val / 2) / 2 ^ i.val from by
          rw [Nat.div_div_eq_div_mul]]
        ring_nf
      rw [Finset.sum_congr rfl (fun i _ => hsucc i)]
      rw [← Finset.mul_sum]
      have hb2 : b.val / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        exact lt_of_lt_of_eq b.isLt (pow_succ 2 n).symm
      have hih := sum_bits_mul_pow_two n ⟨b.val / 2, hb2⟩
      simp only at hih
      rw [hih]
      exact Nat.mod_add_div b.val 2

theorem sum_bits_div_pow_two (n : ℕ) (b : Fin (2 ^ n)) :
    ∑ r : Fin n, (((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (n - r.val))
      = (b.val : ℝ) / ((2 : ℝ) ^ n) := by
  have hterm : ∀ r : Fin n,
      (((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (n - r.val))
        = ((((b.val / 2 ^ r.val) % 2) * 2 ^ r.val : ℕ) : ℝ) / ((2 : ℝ) ^ n) := by
    intro r
    have hpow : (2 : ℝ) ^ (n - r.val) * (2 : ℝ) ^ r.val = (2 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt r.isLt)]
    push_cast
    rw [← hpow]
    field_simp
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  rw [← Finset.sum_div]
  have hnat := sum_bits_mul_pow_two n b
  have hreal : (∑ r : Fin n, ((((b.val / 2 ^ r.val) % 2) * 2 ^ r.val : ℕ) : ℝ))
      = (b.val : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hnat
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h
  rw [hreal]

/-! ## 相位乘积与联合基乘积逐元公式 -/

theorem omega_succ_sq (n : ℕ) : omega n = omega (n + 1) ^ 2 := by
  unfold omega
  rw [pow_two, ← Complex.exp_add]
  congr 1
  rw [pow_succ]
  field_simp
  ring_nf

theorem omega_pow_half (n : ℕ) : omega (n + 1) ^ (2 ^ n) = -1 := by
  rw [omega_eq, ← Complex.exp_nat_mul]
  have hexp : ((2 ^ n : ℕ) : ℂ) *
      ((((2 * Real.pi / ((2 : ℝ) ^ (n + 1)) : ℝ)) : ℂ) * Complex.I)
      = (Real.pi : ℂ) * Complex.I := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [hexp, Complex.exp_pi_mul_I]

theorem phase_prod_eq (n : ℕ) (b : Fin (2 ^ n)) :
    (∏ r : Fin n,
      Complex.exp ((((Real.pi * (((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (n - r.val)) : ℝ) : ℂ) * Complex.I))
      = omega (n + 1) ^ b.val := by
  rw [← Complex.exp_sum]
  rw [omega, ← Complex.exp_nat_mul]
  congr 1
  have hsum : (∑ r : Fin n,
      ((((Real.pi * (((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ)) /
        ((2 : ℝ) ^ (n - r.val)) : ℝ) : ℂ) * Complex.I))
      = (((Real.pi * (b.val : ℝ)) / ((2 : ℝ) ^ n) : ℝ) : ℂ) * Complex.I := by
    have h1 : ∀ r : Fin n,
        ((((Real.pi * (((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ)) /
          ((2 : ℝ) ^ (n - r.val)) : ℝ) : ℂ) * Complex.I)
          = ((Real.pi : ℂ) * Complex.I) *
              (((((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ) /
                ((2 : ℝ) ^ (n - r.val)) : ℝ) : ℂ) := by
      intro r
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl (fun r _ => h1 r)]
    rw [← Finset.mul_sum]
    have hsum2 : (∑ r : Fin n,
        (((((b.val / 2 ^ r.val) % 2 : ℕ) : ℝ) /
          ((2 : ℝ) ^ (n - r.val)) : ℝ) : ℂ))
        = (((b.val : ℝ) / ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      rw [sum_bits_div_pow_two n b]
    rw [hsum2]
    push_cast
    ring_nf
  rw [hsum]
  have htarget : (b.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ (n + 1))
      = (((Real.pi * (b.val : ℝ)) / ((2 : ℝ) ^ n) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [htarget]

theorem stepPhase_self_omega (n : ℕ) (a : Fin 2) (b : Fin (2 ^ n)) :
    stepPhase n (a, b) (a, b) = if a = 0 then 1 else omega (n + 1) ^ b.val := by
  rw [stepPhase_apply_self]
  split_ifs with h
  · rfl
  · exact phase_prod_eq n b

theorem stepQFT_mul_stepPhase_apply (n : ℕ) (a c : Fin 2) (b d : Fin (2 ^ n)) :
    (stepQFT n * stepPhase n) (a, b) (c, d)
      = (if a = c then qftMatrix n b d else 0)
          * (if c = 0 then 1 else omega (n + 1) ^ d.val) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (c, d)]
  · rw [stepQFT_apply, stepPhase_self_omega]
  · intro p _ hp
    rw [stepPhase_apply_of_ne n p (c, d) hp, MulZeroClass.mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem stepProduct_apply (n : ℕ) (a c : Fin 2) (b d : Fin (2 ^ n)) :
    (stepQFT n * stepPhase n * stepH n) (a, b) (c, d)
      = Quantum.h * qftCoeff n * ((-1 : ℂ) ^ (a.val * c.val))
          * omega n ^ (b.val * d.val)
          * (if a = 0 then 1 else omega (n + 1) ^ d.val) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (a, d)]
  · rw [stepQFT_mul_stepPhase_apply, stepH_apply]
    simp only [if_true, if_pos rfl]
    simp only [qftMatrix, H2]
    ring_nf
  · intro p _ hp
    obtain ⟨e, f⟩ := p
    rw [stepQFT_mul_stepPhase_apply, stepH_apply]
    by_cases hf : f = d
    · subst hf
      have hne : e ≠ a := by
        intro h
        apply hp
        ext <;> simp [h]
      have hne' : a ≠ e := fun h => hne h.symm
      simp [hne']
    · simp [hf]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## Coefficient and power identities -/

theorem h_mul_qftCoeff (n : ℕ) : Quantum.h * qftCoeff n = qftCoeff (n + 1) := by
  have hh : Quantum.h = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [Quantum.h, ← sqrt_two_inv_eq, Complex.ofReal_inv]
  rw [hh]
  unfold qftCoeff
  rw [← mul_inv]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  rw [pow_succ]
  ring_nf

theorem neg_one_pow_eq_omega_pow (n : ℕ) (a c : Fin 2) :
    (-1 : ℂ) ^ (a.val * c.val) = omega (n + 1) ^ (a.val * c.val * 2 ^ n) := by
  rw [show a.val * c.val * 2 ^ n = 2 ^ n * (a.val * c.val) by ring_nf]
  conv_rhs => rw [pow_mul]
  rw [omega_pow_half n]

theorem if_fin2_eq_omega_pow (n : ℕ) (a : Fin 2) (d : ℕ) :
    (if a = 0 then (1 : ℂ) else omega (n + 1) ^ d) = omega (n + 1) ^ (a.val * d) := by
  fin_cases a <;> simp

theorem omega_n_pow_eq (n m : ℕ) :
    omega n ^ m = omega (n + 1) ^ (2 * m) := by
  rw [omega_succ_sq n, ← pow_mul]

theorem omega_pow_two_mul_pow (n : ℕ) :
    omega (n + 1) ^ (2 * 2 ^ n) = 1 := by
  rw [two_mul_pow]
  exact omega_pow_card (n + 1)

/-! ## Cyclic bit rotation on `n+1` bits -/

/-- Right cyclic rotation of an `(n+1)`-bit index: `(i_n, i_{n-1}, …, i_0) ↦ (i_0, i_n, …, i_1)`.
Written through `eStep`, so its `eStep`-coordinates are `(i % 2, i / 2)`. -/
def rotRightNext (n : ℕ) (x : Fin (2 * 2 ^ n)) : Fin (2 * 2 ^ n) :=
  eStep n (⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩,
    ⟨x.val / 2, by
      rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
      exact lt_of_lt_of_eq x.isLt (Nat.mul_comm 2 (2 ^ n))⟩)

theorem eStep_symm_rotRightNext (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    (eStep n).symm (rotRightNext n x)
      = (⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩,
          ⟨x.val / 2, by
            rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
            exact lt_of_lt_of_eq x.isLt (Nat.mul_comm 2 (2 ^ n))⟩) := by
  unfold rotRightNext
  exact Equiv.symm_apply_apply (eStep n) _

theorem eStep_symm_rotRightNext_fst_val (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm (rotRightNext n x)).1.val = x.val % 2 := by
  rw [eStep_symm_rotRightNext]

theorem eStep_symm_rotRightNext_snd_val (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm (rotRightNext n x)).2.val = x.val / 2 := by
  rw [eStep_symm_rotRightNext]

/-- The row-pushforward permutation matrix of `rotRightNext`:
`(rotMatNext n)_{ij} = 1` iff `j = rotRightNext n i`. -/
def rotMatNext (n : ℕ) : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  fun i j => if j = rotRightNext n i then 1 else 0

theorem rotMatNext_mul_apply (n : ℕ)
    (B : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ) (i j : Fin (2 * 2 ^ n)) :
    (rotMatNext n * B) i j = B (rotRightNext n i) j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (rotRightNext n i)]
  · simp [rotMatNext]
  · intro k _ hk
    simp [rotMatNext, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The shared algebra behind both corrected recursions: a product of a Hadamard factor,
a low-block QFT entry, a controlled phase and (in one of the two indices) a quadratic
factor equals the `(n+1)`-bit QFT entry.  The only input is the index splitting
`i = a₀ + 2 b₀`, `j = c₀·2^n + d₀`. -/
theorem qft_entry_algebra (n : ℕ) (i j : Fin (2 * 2 ^ n))
    (a0 : Fin 2) (b0 : Fin (2 ^ n)) (c0 : Fin 2) (d0 : Fin (2 ^ n))
    (hi : i.val = a0.val + 2 * b0.val)
    (hj : j.val = c0.val * 2 ^ n + d0.val) :
    Quantum.h * qftCoeff n * ((-1 : ℂ) ^ (a0.val * c0.val))
        * omega n ^ (b0.val * d0.val)
        * (if a0 = 0 then 1 else omega (n + 1) ^ d0.val)
      = qftCoeff (n + 1) * omega (n + 1) ^ (i.val * j.val) := by
  rw [h_mul_qftCoeff n, neg_one_pow_eq_omega_pow n a0 c0,
    omega_n_pow_eq n (b0.val * d0.val), if_fin2_eq_omega_pow n a0 d0.val]
  simp only [mul_assoc]
  rw [← pow_add, ← pow_add]
  have h_exp : i.val * j.val
      = a0.val * c0.val * 2 ^ n + 2 * (b0.val * d0.val) + a0.val * d0.val
        + b0.val * c0.val * (2 * 2 ^ n) := by
    rw [hi, hj]; ring_nf
  have h_pow : omega (n + 1) ^ (i.val * j.val)
      = omega (n + 1) ^ (a0.val * c0.val * 2 ^ n + 2 * (b0.val * d0.val) + a0.val * d0.val) := by
    rw [h_exp, show a0.val * c0.val * 2 ^ n + 2 * (b0.val * d0.val) + a0.val * d0.val
          + b0.val * c0.val * (2 * 2 ^ n)
        = (a0.val * c0.val * 2 ^ n + 2 * (b0.val * d0.val) + a0.val * d0.val)
          + (2 * 2 ^ n) * (b0.val * c0.val) by ring_nf,
      pow_add, pow_mul, omega_pow_two_mul_pow n, one_pow, _root_.mul_one]
  rw [h_pow]
  have h_exp2 : a0.val * (c0.val * 2 ^ n) + (2 * (b0.val * d0.val) + a0.val * d0.val)
      = a0.val * c0.val * 2 ^ n + 2 * (b0.val * d0.val) + a0.val * d0.val := by ring_nf
  rw [h_exp2]

/-! ## 循环移位版本的逐元计算 -/

theorem stepProduct_rotRight (n : ℕ) (i j : Fin (2 * 2 ^ n)) :
    (stepQFT n * stepPhase n * stepH n)
        ((eStep n).symm (rotRightNext n i)) ((eStep n).symm j)
      = qftCoeff (n + 1) * omega (n + 1) ^ (i.val * j.val) := by
  change (stepQFT n * stepPhase n * stepH n)
      (((eStep n).symm (rotRightNext n i)).1, ((eStep n).symm (rotRightNext n i)).2)
      (((eStep n).symm j).1, ((eStep n).symm j).2)
    = qftCoeff (n + 1) * omega (n + 1) ^ (i.val * j.val)
  rw [stepProduct_apply]
  set a := ((eStep n).symm (rotRightNext n i)).1
  set b := ((eStep n).symm (rotRightNext n i)).2
  set c := ((eStep n).symm j).1
  set d := ((eStep n).symm j).2
  have ha : a.val = i.val % 2 := eStep_symm_rotRightNext_fst_val n i
  have hb : b.val = i.val / 2 := eStep_symm_rotRightNext_snd_val n i
  have hc : c.val = j.val / 2 ^ n := eStep_symm_fst_val n j
  have hd : d.val = j.val % 2 ^ n := eStep_symm_snd_val n j
  let a0 : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩
  let b0 : Fin (2 ^ n) := ⟨i.val / 2, by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    exact lt_of_lt_of_eq i.isLt (Nat.mul_comm 2 (2 ^ n))⟩
  have ha0 : a = a0 := by ext; exact ha
  have hb0 : b = b0 := by ext; exact hb
  rw [ha0, hb0]
  have hi : i.val = a0.val + 2 * b0.val := by
    simp only [a0, b0, Fin.val_mk]
    exact (Nat.mod_add_div i.val 2).symm
  have hj : j.val = c.val * 2 ^ n + d.val := by
    rw [hc, hd]
    have h := Nat.div_add_mod j.val (2 ^ n)
    rw [Nat.mul_comm (2 ^ n) (j.val / 2 ^ n)] at h
    exact h.symm
  exact qft_entry_algebra n i j a0 b0 c d hi hj

/-! ## The corrected recursive block `1 ⊗ (R_n F_n)` -/

/-- `(n+1)`-bit reverse, written as `eStep` applied to `(i % 2, rev_n (i / 2))`. -/
theorem bitRevNext_eq_eStep (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    bitRevNext n x
      = eStep n (⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩,
          ⟨bitRevAux n (x.val / 2), bitRevAux_lt n (x.val / 2) (by
            rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
            exact lt_of_lt_of_eq x.isLt (Nat.mul_comm 2 (2 ^ n)))⟩) := by
  apply Fin.ext
  simp [bitRevNext, eStep, finProdFinEquiv, bitRevAux, Nat.mul_comm, Nat.add_comm]

/-- The `eStep`-coordinates of `rev_{n+1}(i)`: high bit `i % 2`, low block `rev_n (i / 2)`. -/
theorem eStep_symm_bitRevNext (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    (eStep n).symm (bitRevNext n x)
      = (⟨x.val % 2, Nat.mod_lt _ (by norm_num)⟩,
          ⟨bitRevAux n (x.val / 2), bitRevAux_lt n (x.val / 2) (by
            rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
            exact lt_of_lt_of_eq x.isLt (Nat.mul_comm 2 (2 ^ n)))⟩) := by
  rw [bitRevNext_eq_eStep, Equiv.symm_apply_apply]

theorem eStep_symm_bitRevNext_fst_val (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm (bitRevNext n x)).1.val = x.val % 2 := by
  rw [eStep_symm_bitRevNext]

theorem eStep_symm_bitRevNext_snd_val (n : ℕ) (x : Fin (2 * 2 ^ n)) :
    ((eStep n).symm (bitRevNext n x)).2.val = bitRevAux n (x.val / 2) := by
  rw [eStep_symm_bitRevNext]

/-- The corrected recursive block: the low `n` qubits carry the *un-reversed* QFT block
`R_n · F_n` (equivalently, the circuit before its final SWAPs). -/
def stepQFTStd (n : ℕ) : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (revMat n * qftMatrix n)

theorem stepQFTStd_apply (n : ℕ) (a c : Fin 2) (b d : Fin (2 ^ n)) :
    stepQFTStd n (a, b) (c, d)
      = if a = c then (revMat n * qftMatrix n) b d else 0 := by
  simp [stepQFTStd, Matrix.kronecker_apply, Matrix.one_apply]

theorem stepQFTStd_mul_stepPhase_apply (n : ℕ) (a c : Fin 2) (b d : Fin (2 ^ n)) :
    (stepQFTStd n * stepPhase n) (a, b) (c, d)
      = (if a = c then (revMat n * qftMatrix n) b d else 0)
          * (if c = 0 then 1 else omega (n + 1) ^ d.val) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (c, d)]
  · rw [stepQFTStd_apply, stepPhase_self_omega]
  · intro p _ hp
    rw [stepPhase_apply_of_ne n p (c, d) hp, MulZeroClass.mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem revMat_mul_apply_val (n : ℕ) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (b d : Fin (2 ^ n)) :
    (revMat n * B) b d = B ⟨bitRevAux n b.val, bitRevAux_lt n b.val b.isLt⟩ d := by
  rw [revMat_mul_apply]
  rfl

theorem stepProductStd_apply (n : ℕ) (a c : Fin 2) (b d : Fin (2 ^ n)) :
    (stepQFTStd n * stepPhase n * stepH n) (a, b) (c, d)
      = Quantum.h * qftCoeff n * ((-1 : ℂ) ^ (a.val * c.val))
          * omega n ^ ((bitRevAux n b.val) * d.val)
          * (if a = 0 then 1 else omega (n + 1) ^ d.val) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (a, d)]
  · rw [stepQFTStd_mul_stepPhase_apply, stepH_apply]
    simp only [if_true, if_pos rfl]
    rw [revMat_mul_apply_val]
    simp only [qftMatrix, H2]
    ring_nf
  · intro p _ hp
    obtain ⟨e, f⟩ := p
    rw [stepQFTStd_mul_stepPhase_apply, stepH_apply]
    by_cases hf : f = d
    · subst hf
      have hne : e ≠ a := by
        intro h
        apply hp
        ext <;> simp [h]
      have hne' : a ≠ e := fun h => hne h.symm
      simp [hne']
    · simp [hf]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Entrywise form of the standard recursion:
the `rev_{n+1}`-permuted `(I ⊗ (R_n F_n)) D (H ⊗ I)` entry is the `(n+1)`-bit QFT entry. -/
theorem stepProduct_std_rev (n : ℕ) (i j : Fin (2 * 2 ^ n)) :
    (stepQFTStd n * stepPhase n * stepH n)
        ((eStep n).symm (bitRevNext n i)) ((eStep n).symm j)
      = qftCoeff (n + 1) * omega (n + 1) ^ (i.val * j.val) := by
  change (stepQFTStd n * stepPhase n * stepH n)
      (((eStep n).symm (bitRevNext n i)).1, ((eStep n).symm (bitRevNext n i)).2)
      (((eStep n).symm j).1, ((eStep n).symm j).2)
    = qftCoeff (n + 1) * omega (n + 1) ^ (i.val * j.val)
  rw [stepProductStd_apply]
  set a := ((eStep n).symm (bitRevNext n i)).1
  set b := ((eStep n).symm (bitRevNext n i)).2
  set c := ((eStep n).symm j).1
  set d := ((eStep n).symm j).2
  have ha : a.val = i.val % 2 := eStep_symm_bitRevNext_fst_val n i
  have hb : b.val = bitRevAux n (i.val / 2) := eStep_symm_bitRevNext_snd_val n i
  have hc : c.val = j.val / 2 ^ n := eStep_symm_fst_val n j
  have hd : d.val = j.val % 2 ^ n := eStep_symm_snd_val n j
  have hb2 : i.val / 2 < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
    exact lt_of_lt_of_eq i.isLt (Nat.mul_comm 2 (2 ^ n))
  let b0 : Fin (2 ^ n) := ⟨i.val / 2, hb2⟩
  have hbrev : bitRevAux n b.val = b0.val := by
    rw [hb]
    exact bitRevAux_involutive n (i.val / 2) hb2
  rw [hbrev]
  have hi : i.val = a.val + 2 * b0.val := by
    rw [ha]; exact (Nat.mod_add_div i.val 2).symm
  have hj : j.val = c.val * 2 ^ n + d.val := by
    rw [hc, hd]
    have h := Nat.div_add_mod j.val (2 ^ n)
    rw [Nat.mul_comm (2 ^ n) (j.val / 2 ^ n)] at h
    exact h.symm
  exact qft_entry_algebra n i j a b0 c d hi hj

/-! ## 第 2 级（主定理）：修正后的递归分解对任意 `n` 成立 -/

/-- 标准电路修正版递归命题：低 `n` 位使用未反序块 `R_n F_n`。 -/
def QFTRecursionStd (n : ℕ) : Prop :=
  qftMatrixNext n
    = revMatNext n * (Matrix.reindex (eStep n) (eStep n))
        (stepQFTStd n * stepPhase n * stepH n)

/-- 只改末尾置换的修正版递归命题：保留 `stepQFT = 1 ⊗ F_n`，末尾置换换成循环移位。 -/
def QFTRecursionRot (n : ℕ) : Prop :=
  qftMatrixNext n
    = rotMatNext n * (Matrix.reindex (eStep n) (eStep n))
        (stepQFT n * stepPhase n * stepH n)

/-- **标准电路修正版的矩阵等式**（对所有 `n`）。 -/
theorem qftRecursion_std_eq (n : ℕ) :
    qftMatrixNext n
      = revMatNext n * (Matrix.reindex (eStep n) (eStep n))
          (stepQFTStd n * stepPhase n * stepH n) := by
  ext i j
  rw [revMatNext_mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [qftMatrixNext]
  exact (stepProduct_std_rev n i j).symm

/-- **循环移位修正版的矩阵等式**（对所有 `n`）。 -/
theorem qftRecursion_rot_eq (n : ℕ) :
    qftMatrixNext n
      = rotMatNext n * (Matrix.reindex (eStep n) (eStep n))
          (stepQFT n * stepPhase n * stepH n) := by
  ext i j
  rw [rotMatNext_mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [qftMatrixNext]
  exact (stepProduct_rotRight n i j).symm

/-- **第 2 级主定理（标准电路修正版）**：对任意 `n`，
`QFT_{n+1} = R_{n+1} · (1 ⊗ (R_n F_n)) · D_{n+1} · (H ⊗ 1)`。 -/
theorem qftRecursion_std_all (n : ℕ) : QFTRecursionStd n :=
  qftRecursion_std_eq n

/-- **第 2 级主定理（循环移位修正版）**：保留 `stepQFT = 1 ⊗ F_n`，把末尾置换换成
循环移位 `rotMatNext`，递归对任意 `n` 成立。 -/
theorem qftRecursion_rot_all (n : ℕ) : QFTRecursionRot n :=
  qftRecursion_rot_eq n


/-! ## Refuting the literal `QFTRecursion` for `n ≥ 2` -/

theorem qftCoeff_ne_zero (n : ℕ) : qftCoeff n ≠ 0 := by
  unfold qftCoeff
  apply inv_ne_zero
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ))).ne'

theorem omega_ne_neg_one {n : ℕ} (hn : 2 ≤ n) : omega n ≠ -1 := by
  intro h
  have h2 : omega n ^ 2 = 1 := by rw [h]; norm_num
  have hdvd : 2 ^ n ∣ 2 := (omega_isPrimitiveRoot n).pow_eq_one_iff_dvd 2 |>.mp h2
  have hle : 2 ^ n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

/-- The most significant bit of an `(n+1)`-bit index is the least significant bit after reversal. -/
theorem bitRevAux_msb : ∀ (n : ℕ), bitRevAux (n + 1) (2 ^ n) = 1
  | 0 => by simp [bitRevAux]
  | n + 1 => by
      rw [bitRevAux]
      have hmod : (2 : ℕ) ^ (n + 1) % 2 = 0 := by
        rw [pow_succ]
        exact Nat.mul_mod_left (2 ^ n) 2
      have hdiv : (2 : ℕ) ^ (n + 1) / 2 = 2 ^ n := by
        rw [pow_succ]
        exact Nat.mul_div_left (2 ^ n) (by norm_num : 0 < 2)
      rw [hmod, hdiv, MulZeroClass.zero_mul, _root_.zero_add]
      exact bitRevAux_msb n

theorem one_div_two_pow (n : ℕ) (hn : 1 ≤ n) : 1 / 2 ^ n = 0 := by
  apply Nat.div_eq_of_lt
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem one_mod_two_pow (n : ℕ) (hn : 1 ≤ n) : 1 % 2 ^ n = 1 := by
  apply Nat.mod_eq_of_lt
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  omega

theorem qftRecursion_false_of_two_le (n : ℕ) (hn : 2 ≤ n) : ¬ QFTRecursion n := by
  intro hrec
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h1n : 1 ≤ n := by omega
  have hpowpos : 0 < 2 ^ n := by positivity
  have hxlt : 2 ^ n < 2 * 2 ^ n := by omega
  have h1 : 1 < 2 * 2 ^ n := by omega
  have h1n' : 1 < 2 ^ n := by omega
  let x : Fin (2 * 2 ^ n) := ⟨2 ^ n, hxlt⟩
  let j1 : Fin (2 * 2 ^ n) := ⟨1, h1⟩
  let oneN : Fin (2 ^ n) := ⟨1, h1n'⟩
  have he1 : (eStep n).symm j1 = (0, oneN) := by
    apply Prod.ext
    · apply Fin.ext
      rw [eStep_symm_fst_val]
      simp only [j1, Fin.val_mk]
      exact one_div_two_pow n h1n
    · apply Fin.ext
      rw [eStep_symm_snd_val]
      simp only [j1, oneN, Fin.val_mk]
      exact one_mod_two_pow n h1n
  have hx : bitRevNext n x = j1 := by
    apply Fin.ext
    simp only [bitRevNext, x, j1, Fin.val_mk]
    exact bitRevAux_msb n
  have hR : (revMatNext n * (Matrix.reindex (eStep n) (eStep n))
        (stepQFT n * stepPhase n * stepH n)) x j1
      = qftCoeff (n + 1) * omega n := by
    rw [revMatNext_mul_apply, hx]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [he1]
    rw [stepProduct_apply]
    simp only [Fin.val_zero, Nat.zero_mul, pow_zero, _root_.one_mul, if_true, _root_.mul_one,
      oneN, Fin.val_mk, pow_one]
    rw [h_mul_qftCoeff n]
  have hL : qftMatrixNext n x j1 = qftCoeff (n + 1) * (-1) := by
    simp only [qftMatrixNext, x, j1, Fin.val_mk, Nat.mul_one]
    rw [omega_pow_half n]
  have heq : qftCoeff (n + 1) * (-1) = qftCoeff (n + 1) * omega n := by
    rw [← hL, ← hR]
    exact congrArg (fun M : Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ => M x j1) hrec
  have hneg : (-1 : ℂ) = omega n :=
    mul_left_cancel₀ (qftCoeff_ne_zero (n + 1)) heq
  exact omega_ne_neg_one hn hneg.symm

/-- The smallest counterexample to the literal recursion: `QFTRecursion 2` is false. -/
theorem qftRecursion_two_false : ¬ QFTRecursion 2 :=
  qftRecursion_false_of_two_le 2 (by norm_num)

theorem qftRecursion_iff_le_one (n : ℕ) : QFTRecursion n ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hnot
    have hn : 2 ≤ n := by omega
    exact qftRecursion_false_of_two_le n hn h
  · intro hn
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with rfl | rfl
    · exact qftRecursion_zero
    · exact qftRecursion_one

/-! ## Level 3: a fixed matrix-level recursive program for QFT -/

/-- The fixed matrix-level recursive step: from an `n`-qubit QFT block `M`, build the
`(n+1)`-qubit block by (i) Hadamard on the new high qubit, (ii) controlled phases from
the lower qubits, (iii) the un-reversed `n`-qubit block `R_n · M` on the low qubits,
and (iv) the `(n+1)`-bit reversal.  All ingredients except `M` are fixed. -/
def qftStep (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 * 2 ^ n)) (Fin (2 * 2 ^ n)) ℂ :=
  revMatNext n * (Matrix.reindex (eStep n) (eStep n))
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (revMat n * M)) * stepPhase n * stepH n)

theorem qftStep_qftMatrix (n : ℕ) :
    qftStep n (qftMatrix n) = qftMatrixNext n := by
  unfold qftStep
  change revMatNext n * (Matrix.reindex (eStep n) (eStep n))
    (stepQFTStd n * stepPhase n * stepH n) = qftMatrixNext n
  exact (qftRecursion_std_eq n).symm

/-- The same step, with the index type converted to `Fin (2^(n+1))`. -/
def qftStep' (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  (Matrix.reindex (finCongr (two_mul_pow n)) (finCongr (two_mul_pow n))) (qftStep n M)

theorem qftStep'_qftMatrix (n : ℕ) :
    qftStep' n (qftMatrix n) = qftMatrix (n + 1) := by
  unfold qftStep'
  rw [qftStep_qftMatrix]
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, qftMatrix_succ_apply n i j]
  congr 1

/-- **The matrix-level recursive program**: start with the `1 × 1` QFT and iterate `qftStep'`. -/
def qftRecRun : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => qftMatrix 0
  | n + 1 => qftStep' n (qftRecRun n)

/-- **Main theorem of the recursive-program interface**: the run of the fixed recursive
program is exactly the QFT family, for every `n`. -/
theorem qftRecRun_eq_qftMatrix : ∀ n : ℕ, qftRecRun n = qftMatrix n
  | 0 => rfl
  | n + 1 => by
      change qftStep' n (qftRecRun n) = qftMatrix (n + 1)
      rw [qftRecRun_eq_qftMatrix n, qftStep'_qftMatrix n]

/-- A family is generated by the QFT recursion when it starts at `qftMatrix 0` and every
size `n+1` is obtained from size `n` by the fixed step `qftStep'`. -/
def IsQFTRecursive (F : ∀ n : ℕ, Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  F 0 = qftMatrix 0 ∧ ∀ n : ℕ, F (n + 1) = qftStep' n (F n)

/-- The families generated by the QFT recursion are exactly the QFT family itself. -/
theorem eq_qftMatrix_of_recursive (F : ∀ n : ℕ, Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (h0 : F 0 = qftMatrix 0) (hstep : ∀ n : ℕ, F (n + 1) = qftStep' n (F n)) :
    ∀ n : ℕ, F n = qftMatrix n
  | 0 => h0
  | n + 1 => by
      rw [hstep n, eq_qftMatrix_of_recursive F h0 hstep n, qftStep'_qftMatrix n]

theorem isQFTRecursive_iff (F : ∀ n : ℕ, Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    IsQFTRecursive F ↔ F = qftMatrix := by
  constructor
  · intro h
    funext n
    exact eq_qftMatrix_of_recursive F h.1 h.2 n
  · intro hF
    constructor
    · rw [hF]
    · intro n
      rw [hF]
      exact (qftStep'_qftMatrix n).symm

/-! ## Interface to `QC.UniformInterface` -/

/-- The QFT circuit family as an abstract circuit family. -/
def qftFamily : QC.UniformIface.GenCircuitFamily (fun n : ℕ => Fin (2 ^ n)) :=
  fun n => qftMatrix n

/-- **E1 接口义务**: for a *fixed* decoder `D` (a compiler emitting size-`n` circuit codes),
`D` realises the QFT family uniformly.  Matrix-level recursion provides the recursive
description (`qftRecRun_eq_qftMatrix`); building a polynomial-time decoder/compiler is
this remaining obligation, not discharged in this file. -/
def QFTUniformityObligation (D : QC.UniformIface.Decoder (fun n : ℕ => Fin (2 ^ n))) : Prop :=
  Nonempty (QC.UniformIface.UniformWitness D qftFamily)

/-- Non-vacuity check: the zero decoder does not satisfy the QFT uniformity obligation,
since `qftMatrix 0 = 1` is not the zero matrix. -/
theorem not_QFTUniformityObligation_zero :
    ¬ QFTUniformityObligation (fun (_ : ℕ) (_ : ℕ) => 0) := by
  rintro ⟨W⟩
  have h := W.correct 0
  have hq0 : qftFamily 0 = 1 := by
    change qftMatrix 0 = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qftMatrix, qftCoeff_zero, omega, Complex.exp_two_pi_mul_I]
  rw [hq0] at h
  have h00 := congrArg (fun M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ => M 0 0) h
  simp at h00

end

end QFTRec
end QC

/-! ## 公理审计 -/

#print axioms QC.QFTRec.bitRevAux_involutive
#print axioms QC.QFTRec.bitRevAux_injective_on
#print axioms QC.QFTRec.revMatNext_mul_apply
#print axioms QC.QFTRec.stepProduct_apply
#print axioms QC.QFTRec.qft_entry_algebra
#print axioms QC.QFTRec.stepProduct_rotRight
#print axioms QC.QFTRec.stepProduct_std_rev
#print axioms QC.QFTRec.qftRecursion_rot_all
#print axioms QC.QFTRec.qftRecursion_std_all
#print axioms QC.QFTRec.qftRecursion_false_of_two_le
#print axioms QC.QFTRec.qftRecursion_two_false
#print axioms QC.QFTRec.qftRecursion_iff_le_one
#print axioms QC.QFTRec.qftRecRun_eq_qftMatrix
#print axioms QC.QFTRec.isQFTRecursive_iff
#print axioms QC.QFTRec.not_QFTUniformityObligation_zero

