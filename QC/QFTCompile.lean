/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFTRecursion
import QC.UniformInterface

/-!
# 路线图 E1 编译器步骤：矩阵层 QFT 递归 → 门序列

`QC/QFTRecursion.lean` 已在**矩阵层**证明了标准电路修正版递归对任意 `n` 成立：

  `qftMatrixNext n = revMatNext n · (1 ⊗ (revMat n * qftMatrix n)) · stepPhase n · stepH n`
  （`qftRecursion_std_all`，逐元核心为 `stepProduct_std_rev`）。

本文件把它**编译成语法门序列** `List (QOp n)`，证明求值恰为 `qftMatrix n`，并给出多项式门数界。
这是路线图 E1 中"矩阵层递归 → 编译器"的那一步；它不是完整的均匀性/多项式时间编译器
（见文末"与均匀性接口的剩余差距"）。

## 门集与求值（第 1 级）

`QOp n` 是作用在 `n` 比特上的操作：
* `hadamardTop`：最高位上的 Hadamard 门；
* `ctrlPhase j k`：最高位控制、作用于低 `n` 位第 `j` 位的受控相位门，角度参数为 `k`
  （相位 `exp(π·i·bit_j(b)/2^k)`）；
* `lift op`：把低位（`n` 位）上的操作 `op` 提升到 `n+1` 位（张量嵌入 `1 ⊗ op`）；
* `bitRev`：比特反序置换；
* `identity`：恒等操作（辅助构造子，编译器不产生它；用于 `QOp 0` 与解码回退）。

每个 `QOp n` 有 `n` 比特矩阵解释 `eval : QOp n → Matrix (Fin (2^n)) (Fin (2^n)) ℂ`。
`evalList` 求值一个门序列。**顺序约定**：`compileQFT n` 按**矩阵乘积顺序**列出因子（最左因子在
矩阵乘积最左端、对态的作用最后发生）；即
`evalList n [g₁, g₂, …, g_k] = eval g₁ * eval g₂ * ⋯ * eval g_k`。
因此“电路时间顺序”是列表的逆序。本文件所有递归等式都按矩阵乘积顺序书写，与
`qftRecursion_std_all` 的乘法顺序一致；两种顺序的差别只是把列表反转，不改门数。

## 编译与求值定理（第 2 级）

令 `U_n = R_n F_n`（`R_n` 为比特反序，`F_n = qftMatrix n`）。由 `qftRecursion_std_all` 与
`R_{n+1}² = 1` 得

  `U_{n+1} = (1 ⊗ U_n) · D_{n+1} · (H ⊗ 1)`，

于是 `compileU` 递归为：`compileU 0 = []`，
`compileU (n+1) = (liftList (compileU n) ++ compilePhase n) ++ [hadamardTop]`；
最后 `compileQFT 0 = []`，`compileQFT (n+1) = bitRev :: compileU (n+1)`（即 `F = R · U`）。

机检主定理：
* `evalList_compileU : evalList n (compileU n) = revMat n * qftMatrix n`（对所有 `n`）；
* **`eval_compile` / `eval_compileQFT` : `evalList n (compile n) = qftMatrix n`（对所有 `n`）**；
* `eval_compile_eq_qftRecRun : evalList n (compile n) = qftRecRun n`（与矩阵层递归程序一致）。

这里没有按 `n` 分情况的大爆炸：归纳步只用 `qftRecursion_std_all` 与基本矩阵恒等式。
第 2 级因此对**任意** `n` 完整成立，而非仅 `n ≤ 3`。

## 门数界（第 3 级）

`compileU n` 的长度满足 `L(0) = 0`、`L(n+1) = L(n) + n + 1`，故 `L(n) = n(n+1)/2`；
`compileQFT n` 在其上再加 1 个 `bitRev`（`n ≥ 1`）。本文件机检：
* `compile_length_le : (compile n).length ≤ n * n + n`；
* `two_mul_length_compileU : 2 * (compileU n).length = n * (n+1)`（精确门数 `n(n+1)/2`）；
* `two_mul_length_compileQFT_succ : 2 * (compileQFT (m+1)).length = (m+1)(m+2) + 2`；
* `compile_length_le_sharp : 2 * (compile n).length ≤ n * (n+1) + 2`（`n ≥ 1` 时由上一行取等）；
* `compile_length_poly : CBTMPoly.IsPolynomial (fun n => (compile n).length)`。

即门数为 `O(n²)`（精确地，`n(n+1)/2 + 1` 对 `n ≥ 1`）。注意：这是**门数**界，不是编码数值的界
（见第 4 级）。

## 编码、解码与均匀性接口（第 4 级）

* `encodeOp`、`encodeList` 把门/门序列编码成自然数；`encodeList_injective` /
  `encodeOps_injective` 机检单射性（用 `Nat.pair` 与长度标签）。
* `decodeOp`、`decodeList`（结构化递归，燃料为编码值）给出**可计算的语法解码**；
  `decodeList_encodeList`、`decodeOp_encodeOp` 机检解码是编码的左逆。
* `decodeQFT n c := evalList n (decodeList n c)` 是 `Decoder (fun n => Fin (2^n))` 的一个具体实现；
  **`decodeQFT_descQFT` : `decodeQFT n (descQFT n) = qftFamily n`**，其中
  `descQFT n := encodeList n (compileQFT n)`。结合 `eval_compile` 即 `decode (desc n) = qftMatrix n`
  （`decodeQFT_descQFT_qftMatrix`、`descQFT_eq_encode_compile`）。
* `qft_uniform_witness_conditional`：**在显式假设**编码值有某个多项式上界 `poly`
  （`IsPolynomial poly` 且 `descQFT n ≤ poly n`）下，`UniformWitness` 义务成立：
  `Nonempty (UniformWitness decodeQFT qftFamily)`。
* `qft_uniform_witness_conditional_general`（以及 `qft_uniformity_obligation_conditional_general`）：
  对**任意**解码器 `D` 与编码 `enc`，若 `D n (enc n l) = evalList n l` 对所有门序列成立，
  且 `enc n (compileQFT n)` 有多项式上界，则 `UniformWitness D qftFamily` 成立。
  这把“可计算编码/解码器接口”写成显式假设 `hdecode`、`hbounded`。
* `qft_uniformity_obligation_iff_data`：`QFTUniformityObligation D` 的显式数据形式。
* `qft_uniform_witness_seed`：若解码器允许直接从 `n` 计算（不读编码），则
  `UniformWitness` 可**无条件**构造（`desc n = n`、`poly n = n`）。

## 与均匀性接口的剩余差距（诚实标注）

1. **编码数值的多项式界不可由上述单射编码得到。** 完整门表含 `Θ(n²)` 个门、每个门有
   `Θ(n)` 或更多的选择，单射编码的数值必然随 `n` 指数增长；因此
   `UniformWitness.bounded`（要求 `desc n ≤ poly n`，`poly` 为多项式）**不能**用
   `descQFT` 满足。`qft_uniform_witness_conditional` 把这个界作为显式假设；这是接口形状与
   真实门表编码之间的张力，不是本文件能消解的。
2. **编译器/解码器的运行时间未与图灵机连接。** `compileQFT` 与 `decodeList` 是可计算的语法
   对象，但本文件没有把它们实现为统一图灵机、也没有证明编译/解码的**时间**是 `n` 的多项式。
   `QFTUniformityObligation`（在 `QC/QFTRecursion.lean` 中定义）对固定解码器 `D` 仍要求一个
   满足 `bounded` 的编码与 `correct`；本文件给出的是 `correct` 一侧的构造、门数界与条件版
   `UniformWitness`，并对 `decodeQFT` 未证明任何多项式时间界。
3. `qft_uniform_witness_seed` 表明若把解码器选成“从 `n` 直接算 `qftMatrix n`”，接口见证是
   平凡的；这正说明仅靠 `UniformWitness` 的形状不足以表达"真实多项式时间编译器"，真正的
   内容仍是第 2 条。

## 机检状态

全部定理机检通过，无 `sorry`/`admit`/自造公理/`native_decide`；exit 0；文末附
`#print axioms` 审计（均只依赖 `propext`、`Classical.choice`、`Quot.sound`）。
本文件只新增 `QC/QFTCompile.lean`，不改 `lakefile.toml`、`QC.lean`、`Main.lean` 或其他模块；
不 commit。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace QC
namespace QFTCompile

open scoped Matrix Kronecker BigOperators ComplexConjugate
open QC.QFT
open QC.QFTGates
open QC.QFTRec

noncomputable section

/-! ## 第 1 级：操作类型与矩阵语义 -/

/-- `QOp n`：作用在 `n` 个量子比特上的语法操作。

* `identity n`：恒等（辅助；编译器不产生）；
* `hadamardTop n`：最高位 Hadamard；
* `ctrlPhase n j k`：最高位控制、作用于低位第 `j` 位、角度参数 `k` 的受控相位门；
* `lift n op`：低位 `op : QOp n` 的张量提升 `1 ⊗ op`；
* `bitRev n`：`(n+1)` 位比特反序。 -/
inductive QOp : ℕ → Type
  | identity (n : ℕ) : QOp n
  | hadamardTop (n : ℕ) : QOp (n + 1)
  | ctrlPhase (n : ℕ) (j : Fin n) (k : ℕ) : QOp (n + 1)
  | lift (n : ℕ) (op : QOp n) : QOp (n + 1)
  | bitRev (n : ℕ) : QOp (n + 1)

/-- 受控相位门在最高位 `a`、低位 `b` 上的对角元：最高位为 `1` 时，若低位第 `j` 位为 `1`，
乘上相位 `exp(π·i/2^k)`；否则为 `1`。 -/
def ctrlPhaseEntry (m : ℕ) (j : Fin m) (k : ℕ) (i : Fin 2 × Fin (2 ^ m)) : ℂ :=
  if i.1 = 0 then 1
  else Complex.exp ((((Real.pi * (((i.2.val / 2 ^ j.val) % 2 : ℕ) : ℝ)) /
    ((2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)

/-- 受控相位门的矩阵（联合基 `Fin 2 × Fin (2^m)` 上的对角矩阵）。 -/
def ctrlPhaseMat (m : ℕ) (j : Fin m) (k : ℕ) :
    Matrix (Fin 2 × Fin (2 ^ m)) (Fin 2 × Fin (2 ^ m)) ℂ :=
  Matrix.diagonal (ctrlPhaseEntry m j k)

/-- 递归一步的指标同构：最高位 + 低 `m` 位 → `Fin (2^(m+1))`。 -/
def nextEquiv (m : ℕ) : Fin 2 × Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) :=
  (eStep m).trans (finCongr (two_mul_pow m))

/-- 操作的 `n` 比特矩阵语义。

* `hadamardTop`、`ctrlPhase`、`lift` 都先写在联合基 `Fin 2 × Fin (2^m)` 上，再经
  `nextEquiv m` 重整为 `Fin (2^(m+1))` 上的矩阵；
* `bitRev` 解释为 `(m+1)` 位比特反序矩阵；
* `identity` 解释为单位矩阵。 -/
def eval : (n : ℕ) → QOp n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, .identity _ => 1
  | m + 1, .identity _ => 1
  | m + 1, .hadamardTop _ => Matrix.reindex (nextEquiv m) (nextEquiv m) (stepH m)
  | m + 1, .ctrlPhase _ j k => Matrix.reindex (nextEquiv m) (nextEquiv m) (ctrlPhaseMat m j k)
  | m + 1, .lift _ op =>
      Matrix.reindex (nextEquiv m) (nextEquiv m)
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ eval m op)
  | m + 1, .bitRev _ => revMat (m + 1)

/-- 把低位操作列表逐项提升到高一维。 -/
def liftList (m : ℕ) (l : List (QOp m)) : List (QOp (m + 1)) :=
  l.map (fun op => QOp.lift m op)

/-- 递归一步的受控相位门列表：对每个低位比特 `j` 一个 `ctrlPhase`，角度参数取 `m - j`，
使相位为 `exp(π·i·bit_j(b)/2^{m-j}) = exp(2πi·bit_j(b)/2^{m+1-j})`。 -/
def compilePhase (m : ℕ) : List (QOp (m + 1)) :=
  (List.finRange m).map (fun j => QOp.ctrlPhase m j (m - j.val))

/-- 未反序块 `U_n = R_n F_n` 的门序列（矩阵乘积顺序）。

* `U_0 = 1`：空序列；
* `U_{m+1} = (1 ⊗ U_m) · D_{m+1} · (H ⊗ 1)`：先（在矩阵乘积最右端）`H`，再 `D`，再提升的 `U_m`。 -/
def compileU : (n : ℕ) → List (QOp n)
  | 0 => []
  | m + 1 => (liftList m (compileU m) ++ compilePhase m) ++ [QOp.hadamardTop m]

/-- QFT 的门序列（矩阵乘积顺序）：`F_{m+1} = R_{m+1} · U_{m+1}`，故在最左端放 `bitRev`。 -/
def compileQFT : (n : ℕ) → List (QOp n)
  | 0 => []
  | m + 1 => QOp.bitRev m :: compileU (m + 1)

/-- 主编译器的别名（规格中的 `compile`）。 -/
abbrev compile : (n : ℕ) → List (QOp n) := compileQFT

/-- 门序列求值（**矩阵乘积顺序**）：`[g₁, …, g_k] ↦ eval g₁ * ⋯ * eval g_k`。 -/
def evalList (n : ℕ) : List (QOp n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | op :: rest => eval n op * evalList n rest

/-- 一般矩阵列表的乘积（矩阵乘积顺序），用于把 `evalList` 的计算提升到重排后的矩阵列表。 -/
def matProd {ι : Type} [Fintype ι] [DecidableEq ι] :
    List (Matrix ι ι ℂ) → Matrix ι ι ℂ
  | [] => 1
  | A :: rest => A * matProd rest

/-! ## 基础求值引理 -/

theorem evalList_nil (n : ℕ) : evalList n [] = 1 := rfl

theorem evalList_cons (n : ℕ) (op : QOp n) (rest : List (QOp n)) :
    evalList n (op :: rest) = eval n op * evalList n rest := rfl

/-- 求值把列表连接变成矩阵乘法（顺序与列表一致）。 -/
theorem evalList_append (n : ℕ) (l₁ l₂ : List (QOp n)) :
    evalList n (l₁ ++ l₂) = evalList n l₁ * evalList n l₂ := by
  induction l₁ with
  | nil => simp [evalList]
  | cons op rest ih => simp [evalList, ih, Matrix.mul_assoc]

theorem evalList_singleton (n : ℕ) (op : QOp n) : evalList n [op] = eval n op := by
  simp [evalList]

theorem evalList_eq_matProd (n : ℕ) (l : List (QOp n)) :
    evalList n l = matProd (l.map (eval n)) := by
  induction l with
  | nil => rfl
  | cons op rest ih => simp [evalList, matProd, ih]

theorem reindex_matProd {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (l : List (Matrix ι ι ℂ)) :
    (Matrix.reindex e e) (matProd l)
      = matProd (l.map (fun A => (Matrix.reindex e e) A)) := by
  induction l with
  | nil => simp [matProd, QC.ShorCircuit.reindex_one]
  | cons A rest ih =>
      change (Matrix.reindex e e) (A * matProd rest)
        = (Matrix.reindex e e) A * matProd (List.map (fun A => (Matrix.reindex e e) A) rest)
      rw [QC.ShorCircuit.reindex_mul, ih]

/-- 对角矩阵列表的乘积 = 逐点乘积的对角矩阵。 -/
theorem matProd_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : List (ι → ℂ)) :
    matProd (l.map Matrix.diagonal) = Matrix.diagonal (fun i => (l.map (fun f => f i)).prod) := by
  induction l with
  | nil =>
      ext i j
      simp [matProd, Matrix.one_apply, Matrix.diagonal_apply]
  | cons f rest ih =>
      simp [matProd, ih, Matrix.diagonal_mul_diagonal]

/-! ## `1 ⊗ -` 的基本计算 -/

theorem one_kronecker_one' (m : ℕ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) = 1 := by
  simpa using (Matrix.one_kronecker_one (α := ℂ) (m := Fin 2) (n := Fin (2 ^ m)))

theorem one_kronecker_mul' (m : ℕ)
    (A B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (A * B)
      = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ A) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B) := by
  simpa using (Matrix.mul_kronecker_mul (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (1 : Matrix (Fin 2) (Fin 2) ℂ) A B)

/-! ## 受控相位列表的求值 -/

/-- `stepPhase m` 恰是 `m` 个受控相位门矩阵的乘积（每个低位比特一个）。 -/
theorem stepPhase_eq_matProd (m : ℕ) :
    stepPhase m
      = matProd ((List.finRange m).map (fun j : Fin m => ctrlPhaseMat m j (m - j.val))) := by
  rw [show (List.finRange m).map (fun j : Fin m => ctrlPhaseMat m j (m - j.val))
      = ((List.finRange m).map (fun j : Fin m => ctrlPhaseEntry m j (m - j.val))).map
          Matrix.diagonal from by
        rw [List.map_map]; rfl]
  rw [matProd_diagonal]
  unfold stepPhase
  rw [Matrix.diagonal_eq_diagonal_iff]
  intro i
  rw [show (List.map (fun f : Fin 2 × Fin (2 ^ m) → ℂ => f i)
        ((List.finRange m).map (fun j : Fin m => ctrlPhaseEntry m j (m - j.val))))
      = (List.finRange m).map (fun j : Fin m => ctrlPhaseEntry m j (m - j.val) i) from by
        rw [List.map_map]; rfl]
  rw [← Fin.prod_univ_def]
  by_cases h : i.1 = 0
  · have hprod : (∏ j : Fin m, ctrlPhaseEntry m j (m - j.val) i) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      simp [ctrlPhaseEntry, h]
    simp [stepPhase, h, hprod]
  · simp [stepPhase, h, ctrlPhaseEntry]

/-- `compilePhase` 的求值：等于重排后的 `stepPhase`。 -/
theorem evalList_compilePhase (m : ℕ) :
    evalList (m + 1) (compilePhase m)
      = (Matrix.reindex (nextEquiv m) (nextEquiv m)) (stepPhase m) := by
  unfold compilePhase
  rw [evalList_eq_matProd, List.map_map]
  have hmap : ((List.finRange m).map
        ((eval (m + 1)) ∘ (fun j : Fin m => QOp.ctrlPhase m j (m - j.val))))
      = (List.finRange m).map (fun j : Fin m =>
          (Matrix.reindex (nextEquiv m) (nextEquiv m)) (ctrlPhaseMat m j (m - j.val))) := by
    apply List.map_congr_left
    intro j _
    rfl
  rw [hmap]
  have hmap2 : (List.finRange m).map (fun j : Fin m =>
        (Matrix.reindex (nextEquiv m) (nextEquiv m)) (ctrlPhaseMat m j (m - j.val)))
      = ((List.finRange m).map (fun j : Fin m => ctrlPhaseMat m j (m - j.val))).map
          (fun A => (Matrix.reindex (nextEquiv m) (nextEquiv m)) A) := by
    rw [List.map_map]; rfl
  rw [hmap2, ← reindex_matProd, ← stepPhase_eq_matProd]

/-! ## 提升列表的求值 -/

/-- 提升后的门序列求值 = `1 ⊗` 提升前的求值（重排到 `Fin (2^(m+1))`）。 -/
theorem evalList_liftList (m : ℕ) (l : List (QOp m)) :
    evalList (m + 1) (liftList m l)
      = (Matrix.reindex (nextEquiv m) (nextEquiv m))
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ evalList m l) := by
  induction l with
  | nil =>
      simp [liftList, evalList, one_kronecker_one', QC.ShorCircuit.reindex_one]
  | cons op rest ih =>
      have hlift : liftList m (op :: rest) = QOp.lift m op :: liftList m rest := rfl
      rw [hlift, evalList, evalList, ih]
      rw [show eval (m + 1) (QOp.lift m op)
            = (Matrix.reindex (nextEquiv m) (nextEquiv m))
                ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ eval m op) from rfl]
      rw [← QC.ShorCircuit.reindex_mul, ← one_kronecker_mul']

/-! ## 比特反序与递归一步的代数 -/

theorem revMat_zero : revMat 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [revMat, bitRevAux]

theorem qftMatrix_zero : qftMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qftMatrix, qftCoeff_zero, omega, Complex.exp_two_pi_mul_I]

/-- 比特反序置换是对合：`R_n · R_n = 1`。 -/
theorem revMat_mul_self (n : ℕ) : revMat n * revMat n = 1 := by
  ext i j
  rw [revMat_mul_apply]
  have hval : (bitRevFin n i).val = bitRevAux n i.val := rfl
  simp only [revMat, hval]
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : bitRevAux n i.val ≠ bitRevAux n j.val := by
      intro h
      exact hij (Fin.ext (bitRevAux_injective_on i.isLt j.isLt h))
    simp [hij, hne]

/-- `(n+1)` 位比特反序置换是对合：`R_{n+1} · R_{n+1} = 1`。 -/
theorem revMatNext_mul_self (m : ℕ) : revMatNext m * revMatNext m = 1 := by
  ext i j
  rw [QFTRec.revMatNext_mul_apply]
  have hval : (bitRevNext m i).val = bitRevAux (m + 1) i.val := rfl
  simp only [revMatNext, hval]
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : bitRevAux (m + 1) i.val ≠ bitRevAux (m + 1) j.val := by
      intro h
      apply hij
      apply Fin.ext
      exact bitRevAux_injective_on (n := m + 1)
        (by rw [← two_mul_pow]; exact i.isLt)
        (by rw [← two_mul_pow]; exact j.isLt) h
    simp [hij, hne]

/-- 重排的交换图：先经 `eStep` 再经 `finCongr`，等于直接经 `nextEquiv`。 -/
theorem reindex_nextEquiv (m : ℕ)
    (M : Matrix (Fin 2 × Fin (2 ^ m)) (Fin 2 × Fin (2 ^ m)) ℂ) :
    (Matrix.reindex (nextEquiv m) (nextEquiv m)) M
      = (Matrix.reindex (finCongr (two_mul_pow m)) (finCongr (two_mul_pow m)))
          ((Matrix.reindex (eStep m) (eStep m)) M) := by
  ext i j
  simp [Matrix.reindex_apply, nextEquiv]

/-- `(m+1)` 位比特反序矩阵是 `revMatNext m` 经 `finCongr` 重排。 -/
theorem revMat_succ_eq_reindex (m : ℕ) :
    revMat (m + 1)
      = (Matrix.reindex (finCongr (two_mul_pow m)) (finCongr (two_mul_pow m)))
          (revMatNext m) := by
  ext i j
  simp [revMat, revMatNext, Matrix.reindex_apply]

/-- `qftMatrix (m+1)` 是 `qftMatrixNext m` 经 `finCongr` 重排。 -/
theorem qftMatrix_succ_eq_reindex (m : ℕ) :
    qftMatrix (m + 1)
      = (Matrix.reindex (finCongr (two_mul_pow m)) (finCongr (two_mul_pow m)))
          (qftMatrixNext m) := by
  ext i j
  simp [qftMatrix, qftMatrixNext, Matrix.reindex_apply]

/-- 由矩阵层递归与 `R_{n+1}² = 1` 得到的“去掉最左 `revMatNext`”形式：
`reindex (stepQFTStd · stepPhase · stepH) = revMatNext · qftMatrixNext`。 -/
theorem reindex_stepProduct_eq (m : ℕ) :
    (Matrix.reindex (eStep m) (eStep m)) (stepQFTStd m * stepPhase m * stepH m)
      = revMatNext m * qftMatrixNext m := by
  rw [qftRecursion_std_eq m, ← Matrix.mul_assoc, revMatNext_mul_self, Matrix.one_mul]

/-! ## 第 2 级：编译器的求值定理 -/

/-- 未反序块 `compileU` 的求值：恰为 `U_n = R_n F_n`。 -/
theorem evalList_compileU : ∀ n : ℕ,
    evalList n (compileU n) = revMat n * qftMatrix n
  | 0 => by
      simp [compileU, evalList, revMat_zero, qftMatrix_zero]
  | m + 1 => by
      have hIH := evalList_compileU m
      rw [compileU, evalList_append, evalList_append, evalList_liftList,
        evalList_compilePhase, evalList_singleton]
      rw [show eval (m + 1) (QOp.hadamardTop m)
            = (Matrix.reindex (nextEquiv m) (nextEquiv m)) (stepH m) from rfl]
      rw [hIH]
      change ((Matrix.reindex (nextEquiv m) (nextEquiv m)) (stepQFTStd m))
          * ((Matrix.reindex (nextEquiv m) (nextEquiv m)) (stepPhase m))
          * ((Matrix.reindex (nextEquiv m) (nextEquiv m)) (stepH m))
        = revMat (m + 1) * qftMatrix (m + 1)
      rw [← QC.ShorCircuit.reindex_mul, ← QC.ShorCircuit.reindex_mul]
      rw [reindex_nextEquiv, reindex_stepProduct_eq]
      rw [QC.ShorCircuit.reindex_mul, ← revMat_succ_eq_reindex, ← qftMatrix_succ_eq_reindex]

/-- **第 2 级主定理（QFT 名）**：`compileQFT n` 的求值恰为 `qftMatrix n`，对所有 `n` 成立。 -/
theorem eval_compileQFT : ∀ n : ℕ, evalList n (compileQFT n) = qftMatrix n
  | 0 => by
      simp [compileQFT, evalList, qftMatrix_zero]
  | m + 1 => by
      rw [compileQFT]
      change eval (m + 1) (QOp.bitRev m) * evalList (m + 1) (compileU (m + 1))
        = qftMatrix (m + 1)
      rw [show eval (m + 1) (QOp.bitRev m) = revMat (m + 1) from rfl, evalList_compileU]
      rw [← Matrix.mul_assoc, revMat_mul_self, Matrix.one_mul]

/-- **第 2 级主定理**：`evalList (compile n) = qftMatrix n`，对所有 `n` 成立。 -/
theorem eval_compile : ∀ n : ℕ, evalList n (compile n) = qftMatrix n :=
  eval_compileQFT

/-- 编译器输出与 `QC/QFTRecursion.lean` 的矩阵层递归程序 `qftRecRun` 一致。 -/
theorem eval_compile_eq_qftRecRun (n : ℕ) :
    evalList n (compile n) = qftRecRun n := by
  rw [eval_compile, qftRecRun_eq_qftMatrix]

/-! ## 第 3 级：门数的多项式界 -/

theorem length_liftList (m : ℕ) (l : List (QOp m)) :
    (liftList m l).length = l.length := by
  simp [liftList]

theorem length_compilePhase (m : ℕ) : (compilePhase m).length = m := by
  simp [compilePhase]

/-- `compileU n` 的门数满足更粗的 `n²` 界。 -/
theorem length_compileU_le : ∀ n : ℕ, (compileU n).length ≤ n * n
  | 0 => by simp [compileU]
  | m + 1 => by
      have ih := length_compileU_le m
      have hlen : (compileU (m + 1)).length = (compileU m).length + m + 1 := by
        simp [compileU, liftList, compilePhase, List.length_append, List.length_map,
          List.length_finRange]
        omega
      rw [hlen]
      calc (compileU m).length + m + 1 ≤ m * m + m + 1 := by omega
        _ ≤ (m + 1) * (m + 1) := by nlinarith

/-- **门数界**：`compileQFT n` 的长度不超过 `n * n + n`（即 `O(n²)`）。 -/
theorem compileQFT_length_le : ∀ n : ℕ, (compileQFT n).length ≤ n * n + n
  | 0 => by simp [compileQFT]
  | m + 1 => by
      have hlen : (compileQFT (m + 1)).length = (compileU (m + 1)).length + 1 := by
        simp [compileQFT]
      have hU := length_compileU_le (m + 1)
      rw [hlen]
      calc (compileU (m + 1)).length + 1 ≤ (m + 1) * (m + 1) + 1 := by omega
        _ ≤ (m + 1) * (m + 1) + (m + 1) := by omega

/-- **门数界（`compile` 版本）**：`(compile n).length ≤ n * n + n`。 -/
theorem compile_length_le (n : ℕ) : (compile n).length ≤ n * n + n :=
  compileQFT_length_le n

/-- `compileU n` 的精确门数：`2 * length = n * (n+1)`，即 `n(n+1)/2`。 -/
theorem two_mul_length_compileU : ∀ n : ℕ, 2 * (compileU n).length = n * (n + 1)
  | 0 => by simp [compileU]
  | m + 1 => by
      have hlen : (compileU (m + 1)).length = (compileU m).length + m + 1 := by
        simp [compileU, liftList, compilePhase, List.length_append, List.length_map,
          List.length_finRange]
        omega
      rw [hlen]
      have h2 : 2 * ((compileU m).length + m + 1)
          = 2 * (compileU m).length + 2 * m + 2 := by ring
      rw [h2, two_mul_length_compileU m]
      ring

/-- 非零尺寸的精确门数：`2 * (compileQFT (m+1)).length = (m+1)(m+2) + 2`，
即门数恰为 `(m+1)(m+2)/2 + 1`。 -/
theorem two_mul_length_compileQFT_succ (m : ℕ) :
    2 * (compileQFT (m + 1)).length = (m + 1) * ((m + 1) + 1) + 2 := by
  have hlen : (compileQFT (m + 1)).length = (compileU (m + 1)).length + 1 := by
    simp [compileQFT]
  calc 2 * (compileQFT (m + 1)).length
      = 2 * ((compileU (m + 1)).length + 1) := by rw [hlen]
    _ = 2 * (compileU (m + 1)).length + 2 := by ring
    _ = (m + 1) * ((m + 1) + 1) + 2 := by rw [two_mul_length_compileU (m + 1)]

/-- 更紧的 QFT 门数界：`2 * (compile n).length ≤ n * (n+1) + 2`（`n ≥ 1` 时取等，
即门数恰为 `n(n+1)/2 + 1`）。 -/
theorem compile_length_le_sharp (n : ℕ) :
    2 * (compile n).length ≤ n * (n + 1) + 2 := by
  cases n with
  | zero => simp [compile, compileQFT]
  | succ m => simpa [compile] using le_of_eq (two_mul_length_compileQFT_succ m)

/-- 恒等函数是多项式（次数 1、系数 1）。 -/
theorem isPolynomial_id : CBTMPoly.IsPolynomial (fun n : ℕ => n) := by
  refine ⟨1, 1, ?_⟩
  intro n
  simp

/-- `n ↦ n * n + n` 是多项式。 -/
theorem isPolynomial_sq_add_id : CBTMPoly.IsPolynomial (fun n : ℕ => n * n + n) := by
  have h := CBTMPoly.isPolynomial_add
    (CBTMPoly.isPolynomial_mul isPolynomial_id isPolynomial_id) isPolynomial_id
  simpa using h

/-- **门数的多项式性**：`fun n => (compile n).length` 被多项式控制。 -/
theorem compile_length_poly : CBTMPoly.IsPolynomial (fun n : ℕ => (compile n).length) :=
  CBTMPoly.isPolynomial_of_le compile_length_le isPolynomial_sq_add_id

/-! ## 第 4 级：编码、解码与均匀性接口 -/

/-- 操作编码（带构造子标签）：`identity ↦ 0`、`hadamardTop ↦ 1`、
`ctrlPhase j k ↦ 2 ↦ (j,k)`、`lift op ↦ 3 ↦ code op`、`bitRev ↦ 4`。 -/
def encodeOp : (n : ℕ) → QOp n → ℕ
  | _, .identity _ => Nat.pair 0 0
  | _, .hadamardTop _ => Nat.pair 1 0
  | _, .ctrlPhase _ j k => Nat.pair 2 (Nat.pair j.val k)
  | _, .lift m op => Nat.pair 3 (encodeOp m op)
  | _, .bitRev _ => Nat.pair 4 0

/-- 门序列编码：`[] ↦ 0`，`op :: rest ↦ pair (code op + 1) (code rest) + 1`。 -/
def encodeList (n : ℕ) : List (QOp n) → ℕ
  | [] => 0
  | op :: rest => Nat.pair (encodeOp n op + 1) (encodeList n rest) + 1

/-- 规格中的抽象编码名。 -/
abbrev encodeOps (n : ℕ) : List (QOp n) → ℕ := encodeList n

/-- `encodeOp` 对固定尺寸单射。 -/
theorem encodeOp_injective : ∀ n : ℕ, Function.Injective (encodeOp n) := by
  intro n
  induction n with
  | zero =>
      intro op₁ op₂ h
      cases op₁ with
      | identity _ =>
          cases op₂ with
          | identity _ => rfl
  | succ m ih =>
      intro op₁ op₂
      cases op₁ with
      | identity _ =>
          cases op₂ with
          | identity _ => intro _; rfl
          | hadamardTop _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | ctrlPhase _ _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | lift _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | bitRev _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
      | hadamardTop _ =>
          cases op₂ with
          | identity _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | hadamardTop _ => intro _; rfl
          | ctrlPhase _ _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | lift _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | bitRev _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
      | ctrlPhase _ j k =>
          cases op₂ with
          | identity _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | hadamardTop _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | ctrlPhase _ j' k' =>
              intro h
              simp [encodeOp, Nat.pair_eq_pair] at h
              obtain ⟨hj, hk⟩ := h
              subst hk
              congr 1
              exact Fin.ext hj
          | lift _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | bitRev _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
      | lift _ a =>
          cases op₂ with
          | identity _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | hadamardTop _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | ctrlPhase _ _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | lift _ b =>
              intro h
              simp [encodeOp, Nat.pair_eq_pair] at h
              congr 1
              exact ih h
          | bitRev _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
      | bitRev _ =>
          cases op₂ with
          | identity _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | hadamardTop _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | ctrlPhase _ _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | lift _ _ => intro h; simp [encodeOp, Nat.pair_eq_pair] at h
          | bitRev _ => intro _; rfl

/-- `encodeList` 单射（对每个固定尺寸 `n`）。 -/
theorem encodeList_injective (n : ℕ) : Function.Injective (encodeList n) := by
  intro l₁
  induction l₁ with
  | nil =>
      intro l₂ h
      cases l₂ with
      | nil => rfl
      | cons op rest =>
          have hh : (0 : ℕ) = Nat.pair (encodeOp n op + 1) (encodeList n rest) + 1 := h
          omega
  | cons op rest ih =>
      intro l₂ h
      cases l₂ with
      | nil =>
          have hh : Nat.pair (encodeOp n op + 1) (encodeList n rest) + 1 = (0 : ℕ) := h
          omega
      | cons op' rest' =>
          have h' : Nat.pair (encodeOp n op + 1) (encodeList n rest) + 1
              = Nat.pair (encodeOp n op' + 1) (encodeList n rest') + 1 := h
          have hpair : Nat.pair (encodeOp n op + 1) (encodeList n rest)
              = Nat.pair (encodeOp n op' + 1) (encodeList n rest') := Nat.succ.inj h'
          obtain ⟨hop, hrest⟩ := Nat.pair_eq_pair.mp hpair
          have hop' : op = op' := encodeOp_injective n (by omega)
          have hrest' : rest = rest' := ih hrest
          rw [hop', hrest']

/-- `encodeOps` 单射。 -/
theorem encodeOps_injective (n : ℕ) : Function.Injective (encodeOps n) :=
  encodeList_injective n

/-- 操作解码（与 `encodeOp` 互逆；对非法编码回退到 `identity`，对 `n = 0` 亦回退）。 -/
def decodeOp : (n : ℕ) → ℕ → QOp n
  | 0, _ => QOp.identity 0
  | m + 1, c =>
      let p := Nat.unpair c
      match p.1 with
      | 0 => QOp.identity (m + 1)
      | 1 => QOp.hadamardTop m
      | 2 =>
          let q := Nat.unpair p.2
          if h : q.1 < m then QOp.ctrlPhase m ⟨q.1, h⟩ q.2
          else QOp.identity (m + 1)
      | 3 => QOp.lift m (decodeOp m p.2)
      | 4 => QOp.bitRev m
      | _ => QOp.identity (m + 1)

/-- 列表解码的燃料版本：每次消耗一个编码层（先减 1 去掉非空标记，再取 `Nat.unpair` 的
右分量），故对燃料结构化递归。 -/
def decodeListAux (n : ℕ) : ℕ → ℕ → List (QOp n)
  | 0, _ => []
  | k + 1, c =>
      if c = 0 then []
      else
        let p := Nat.unpair (c - 1)
        decodeOp n (p.1 - 1) :: decodeListAux n k p.2

/-- 列表解码：以编码值本身为燃料（编码值不小于列表长度，见 `length_le_encodeList`）。 -/
def decodeList (n : ℕ) (c : ℕ) : List (QOp n) :=
  decodeListAux n c c

/-- 操作解码是操作编码的左逆。 -/
theorem decodeOp_encodeOp : ∀ (n : ℕ) (op : QOp n),
    decodeOp n (encodeOp n op) = op
  | 0, .identity _ => rfl
  | m + 1, .identity _ => by
      simp [encodeOp, decodeOp, Nat.unpair_pair]
  | m + 1, .hadamardTop _ => by
      simp [encodeOp, decodeOp, Nat.unpair_pair]
  | m + 1, .ctrlPhase _ j k => by
      have hlt : j.val < m := j.isLt
      simp only [encodeOp, decodeOp, Nat.unpair_pair, dif_pos hlt]
  | m + 1, .lift _ op => by
      simp [encodeOp, decodeOp, Nat.unpair_pair, decodeOp_encodeOp m op]
  | m + 1, .bitRev _ => by
      simp [encodeOp, decodeOp, Nat.unpair_pair]

/-- 编码值不小于列表长度（作为解码燃料的正确性）。 -/
theorem length_le_encodeList (n : ℕ) : ∀ l : List (QOp n),
    l.length ≤ encodeList n l
  | [] => by simp [encodeList]
  | op :: rest => by
      have ih := length_le_encodeList n rest
      simp only [List.length_cons, encodeList]
      have hle := Nat.right_le_pair (encodeOp n op + 1) (encodeList n rest)
      omega

/-- 燃料足够的列表解码是列表编码的左逆。 -/
theorem decodeListAux_encodeList (n : ℕ) :
    ∀ (l : List (QOp n)) (fuel : ℕ), l.length ≤ fuel →
      decodeListAux n fuel (encodeList n l) = l
  | [], 0, _ => rfl
  | [], k + 1, _ => by
      simp [encodeList, decodeListAux]
  | op :: rest, 0, h => by
      simp only [List.length_cons] at h
      omega
  | op :: rest, k + 1, h => by
      have hk : rest.length ≤ k := by
        simp only [List.length_cons] at h
        omega
      have hc : encodeList n (op :: rest) ≠ 0 := by
        simp [encodeList]
      have hpred : encodeList n (op :: rest) - 1
          = Nat.pair (encodeOp n op + 1) (encodeList n rest) := by
        simp [encodeList]
      change (if encodeList n (op :: rest) = 0 then []
        else let p := Nat.unpair (encodeList n (op :: rest) - 1)
          decodeOp n (p.1 - 1) :: decodeListAux n k p.2) = op :: rest
      rw [if_neg hc, hpred]
      simp [Nat.unpair_pair, decodeOp_encodeOp, decodeListAux_encodeList n rest k hk]

/-- 列表解码是列表编码的左逆。 -/
theorem decodeList_encodeList (n : ℕ) (l : List (QOp n)) :
    decodeList n (encodeList n l) = l :=
  decodeListAux_encodeList n l (encodeList n l) (length_le_encodeList n l)

/-- 由编码 + 求值得到的固定解码器。 -/
def decodeQFT (n : ℕ) (c : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  evalList n (decodeList n c)

/-- 编码列表的解码求值：先解码再求值 = 直接求值。 -/
theorem decodeQFT_encode (n : ℕ) (l : List (QOp n)) :
    decodeQFT n (encodeList n l) = evalList n l := by
  simp [decodeQFT, decodeList_encodeList]

/-- QFT 族（`qftFamily`）第 `n` 项的编码。 -/
def descQFT (n : ℕ) : ℕ :=
  encodeList n (compileQFT n)

/-- **解码正确性**：`decodeQFT` 把 `compileQFT n` 的编码解回 `qftMatrix n`。 -/
theorem decodeQFT_compile (n : ℕ) :
    decodeQFT n (encodeList n (compileQFT n)) = qftMatrix n := by
  rw [decodeQFT_encode, eval_compileQFT]

/-- **`decode (desc n) = qftMatrix n`**（`qftFamily` 形式）。 -/
theorem decodeQFT_descQFT (n : ℕ) :
    decodeQFT n (descQFT n) = qftFamily n := by
  rw [descQFT, decodeQFT_compile]
  rfl

/-- **`decode (desc n) = qftMatrix n`**（矩阵形式）。 -/
theorem decodeQFT_descQFT_qftMatrix (n : ℕ) :
    decodeQFT n (descQFT n) = qftMatrix n := by
  rw [decodeQFT_descQFT]
  rfl

/-- 描述函数按规格写成“编译结果的编码”：`descQFT n = encodeList n (compile n)`。 -/
theorem descQFT_eq_encode_compile (n : ℕ) :
    descQFT n = encodeList n (compile n) := rfl

/-- `qftFamily` 正是 `fun n => qftMatrix n`。 -/
theorem qftFamily_apply (n : ℕ) : qftFamily n = qftMatrix n := rfl

/-- **均匀性义务的显式数据形式**：对固定解码器 `D`，`QFTUniformityObligation D` 等价于
存在编码 `desc`、多项式 `poly`，使 `D` 逐 `n` 把 `desc n` 解回 QFT 族，且 `desc n ≤ poly n`。 -/
theorem qft_uniformity_obligation_iff_data
    (D : QC.UniformIface.Decoder (fun n : ℕ => Fin (2 ^ n))) :
    QFTUniformityObligation D ↔
      ∃ (desc poly : ℕ → ℕ), CBTMPoly.IsPolynomial poly ∧
        (∀ n : ℕ, D n (desc n) = qftFamily n) ∧ ∀ n : ℕ, desc n ≤ poly n := by
  constructor
  · rintro ⟨W⟩
    exact ⟨W.desc, W.poly, W.isPoly, W.correct, W.bounded⟩
  · rintro ⟨desc, poly, hp, hc, hb⟩
    exact ⟨⟨desc, poly, hp, hc, hb⟩⟩

/-- **条件版均匀性见证**：对固定解码器 `decodeQFT`，在显式假设“编码值 `descQFT n` 被某个
多项式 `poly` 控制”下，`UniformWitness` 义务成立。

注意：`decodeQFT_descQFT` 已无条件给出 `correct`；这里唯一未证的是 `bounded`
（`descQFT` 是单射门表编码，其数值随 `n` 指数增长，不可能有多项式上界）。 -/
theorem qft_uniform_witness_conditional
    (poly : ℕ → ℕ) (hpoly : CBTMPoly.IsPolynomial poly)
    (hbounded : ∀ n : ℕ, descQFT n ≤ poly n) :
    Nonempty (QC.UniformIface.UniformWitness decodeQFT qftFamily) :=
  ⟨⟨descQFT, poly, hpoly, fun n => decodeQFT_descQFT n, hbounded⟩⟩

/-- 条件版均匀性见证的 `QFTUniformityObligation` 形式。 -/
theorem qft_uniformity_obligation_conditional
    (poly : ℕ → ℕ) (hpoly : CBTMPoly.IsPolynomial poly)
    (hbounded : ∀ n : ℕ, descQFT n ≤ poly n) :
    QFTUniformityObligation decodeQFT :=
  qft_uniform_witness_conditional poly hpoly hbounded

/-- **一般条件版（抽象编码/解码器接口）**：给定任意解码器 `D` 与编码 `enc`，
若解码接口对**所有**门序列都正确（`D n (enc n l) = evalList n l`），且 `compileQFT n`
的编码值被多项式 `poly` 控制，则 `UniformWitness D qftFamily` 义务成立。

这是第 4 级“可计算编码/解码器接口（显式假设）”的形式：`hdecode` 是解码器正确性假设，
`hbounded` 是接口的 `bounded` 假设；两者正是本文件未从图灵机模型推出的部分。 -/
theorem qft_uniform_witness_conditional_general
    (D : QC.UniformIface.Decoder (fun n : ℕ => Fin (2 ^ n)))
    (enc : (n : ℕ) → List (QOp n) → ℕ)
    (hdecode : ∀ (n : ℕ) (l : List (QOp n)), D n (enc n l) = evalList n l)
    (poly : ℕ → ℕ) (hpoly : CBTMPoly.IsPolynomial poly)
    (hbounded : ∀ n : ℕ, enc n (compileQFT n) ≤ poly n) :
    Nonempty (QC.UniformIface.UniformWitness D qftFamily) := by
  refine ⟨fun n => enc n (compileQFT n), poly, hpoly, ?_, hbounded⟩
  intro n
  rw [hdecode n (compileQFT n), eval_compileQFT]
  rfl

/-- 一般条件版的 `QFTUniformityObligation` 形式。 -/
theorem qft_uniformity_obligation_conditional_general
    (D : QC.UniformIface.Decoder (fun n : ℕ => Fin (2 ^ n)))
    (enc : (n : ℕ) → List (QOp n) → ℕ)
    (hdecode : ∀ (n : ℕ) (l : List (QOp n)), D n (enc n l) = evalList n l)
    (poly : ℕ → ℕ) (hpoly : CBTMPoly.IsPolynomial poly)
    (hbounded : ∀ n : ℕ, enc n (compileQFT n) ≤ poly n) :
    QFTUniformityObligation D :=
  qft_uniform_witness_conditional_general D enc hdecode poly hpoly hbounded

/-- “从 `n` 直接计算”的种子解码器（不读编码）。 -/
def qftSeedDecoder : QC.UniformIface.Decoder (fun n : ℕ => Fin (2 ^ n)) :=
  fun n _ => qftMatrix n

/-- **种子解码器下的无条件均匀性见证**：若解码器允许直接由 `n` 计算，则取
`desc n = n`、`poly n = n` 即可。这显示 `UniformWitness` 的结构本身并不排除“从 `n` 重算”
这种平凡实现；真正的内容是固定真实解码器与多项式时间。 -/
theorem qft_uniform_witness_seed :
    Nonempty (QC.UniformIface.UniformWitness qftSeedDecoder qftFamily) := by
  refine ⟨fun n => n, fun n => n, isPolynomial_id, ?_, ?_⟩
  · intro n
    rfl
  · intro n
    exact le_refl n

/-- 非平凡性检查：零解码器不满足 QFT 均匀性义务（`qftMatrix 0 = 1`）。 -/
theorem not_qftUniformityObligation_zero :
    ¬ QFTUniformityObligation (fun (_ : ℕ) (_ : ℕ) => 0) := by
  rintro ⟨W⟩
  have h := W.correct 0
  have hq0 : qftFamily 0 = 1 := by
    change qftMatrix 0 = 1
    exact qftMatrix_zero
  rw [hq0] at h
  have h00 := congrArg (fun M : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ => M 0 0) h
  simp at h00

end

end QFTCompile
end QC

/-! ## 公理审计 -/

#print axioms QC.QFTCompile.evalList_compileU
#print axioms QC.QFTCompile.eval_compile
#print axioms QC.QFTCompile.eval_compileQFT
#print axioms QC.QFTCompile.eval_compile_eq_qftRecRun
#print axioms QC.QFTCompile.compile_length_le
#print axioms QC.QFTCompile.two_mul_length_compileU
#print axioms QC.QFTCompile.two_mul_length_compileQFT_succ
#print axioms QC.QFTCompile.compile_length_le_sharp
#print axioms QC.QFTCompile.compile_length_poly
#print axioms QC.QFTCompile.encodeOp_injective
#print axioms QC.QFTCompile.encodeOps_injective
#print axioms QC.QFTCompile.decodeOp_encodeOp
#print axioms QC.QFTCompile.decodeList_encodeList
#print axioms QC.QFTCompile.decodeQFT_descQFT
#print axioms QC.QFTCompile.decodeQFT_descQFT_qftMatrix
#print axioms QC.QFTCompile.qft_uniformity_obligation_iff_data
#print axioms QC.QFTCompile.qft_uniform_witness_conditional
#print axioms QC.QFTCompile.qft_uniformity_obligation_conditional
#print axioms QC.QFTCompile.qft_uniform_witness_conditional_general
#print axioms QC.QFTCompile.qft_uniformity_obligation_conditional_general
#print axioms QC.QFTCompile.qft_uniform_witness_seed
#print axioms QC.QFTCompile.not_qftUniformityObligation_zero
