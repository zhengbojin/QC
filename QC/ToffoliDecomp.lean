/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/

import QC.BQPAtmAnc

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

open QC QC.BQPAtm QC.BQPAtmAnc QC.SwapDecomp
open scoped Matrix Kronecker BigOperators

/-!
# 路线图第 5 项：门伴随（逆电路）与 Toffoli 的 H/T/CNOT 分解

本文件只新建 `QC/ToffoliDecomp.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`、`mp`，
不 commit），全文无 `sorry`/`admit`/自造 axiom/`native_decide`，namespace `QC.ToffoliDecomp`。

## 第 1 级：门伴随的电路表示

* `invGateList : QGateA → List QGateA`：H/X/Z/CNOT/SWAP/TOFFOLI 自伴（单元素列表），
  `T` 的伴随用 7 个 `T`（因 `T^8 = 1`，`T^7 = T† = star T`）。`invInstr` 保持位置 `a,b,c`
  （1-qubit 门忽略多余位置）。
* 机检 `evalCircuitA_invInstr : evalCircuitA n (invInstr g) = star (evalInstrA n g)`；
  推论 `evalCircuitA_invInstr_mul` 与 `evalInstrA_mul_evalCircuitA_invInstr`。

## 第 2 级：逆电路

* `invCircuit C = C.reverse.flatMap invInstr`（逆序 + 逐门伴随）。
* 机检 `evalCircuitA_invCircuit : evalCircuitA n (invCircuit C) = star (evalCircuitA n C)`；
  `evalCircuitA_invCircuit_mul`、`evalCircuitA_mul_invCircuit`；
  以及 `evalCircuitA_invCircuit_append`、`evalCircuitA_append_invCircuit`：
  `invCircuit C ++ C` 与 `C ++ invCircuit C` 的求值均为 `1`。

## 第 3 级：Toffoli 的 H/T/CNOT 分解（3 qubit 标准位置 0,1,2）

* `toffoliDecomp : List (InstrA 3)` 是标准 15 门分解（4 个 T、3 个 T†、6 个 CNOT、2 个 H）
  的展开：每个 T† 用 `invInstr (.gate .T q q q)` 的 7 个 T 表示，共 33 条指令
  （`toffoliDecomp_length`）。
* 机检严格矩阵恒等式
  `evalCircuitA_toffoliDecomp :
     evalCircuitA 3 toffoliDecomp = evalInstrA 3 (.gate .TOFFOLI 0 1 2)`；
  无全局相位差（精确相等）；推论 `evalCircuitA_toffoliDecomp_apply` 给出计算基置换语义。
* 证明路线：三个单项式块（B3、D、W）用可计算的单项式语义统一求值并识别为对角相位
  `diag3`，再与 H2 共轭；最后对 8×8 矩阵逐基验证 4 种控制位模式。

## 第 4 级：诚实边界

* **只证 3-qubit 标准位置 (0,1,2)**；任意互异位置 `(a b c : Fin (N+1))` 的重标号/共轭未做。
  路线：用 SWAP 置换或 `toffoliEquiv` 的置换共轭把 `(a,b,c)` 重标号到 `(0,1,2)`，
  再把标准分解中的门位置按同一置换重标号；需要重标号引理与 SWAP 共轭引理，本文件未形式化。
* **T† 未加入门集**：`QGateA` 仍只有 7 个门；`T†` 仅作为 7 个 `T` 的电路展开。
* **Toffoli 仍是 `QGateA` 原语**：本文件只证其可由 H/T/CNOT 电路严格实现（语义等价），
  未把 `QGateA` 的定义改成 H/T/CNOT 生成，也未做门数/深度最优性、T-count 优化或
  任意 n 的统一编译；`toffoliDecomp` 的 33 条指令（25 个 T）只是该静态展开的长度。
* **全局相位**：严格矩阵相等，无相位差。
* 未做 Shor/P/BPP/放大/经典 `{0,1}*` 等路线图其余项目；未做 Toffoli 的任意位置 SWAP 网络、
  magic state 蒸馏、容错/噪声语义。
* 本文件的 `evalCircuitA_toffoliDecomp` 只针对 `InstrA 3` 的 3-qubit 电路；不改变
  `BQPAtmAnc` 中 Toffoli 原语的定义与其 OR 电路族。
* 所有定理机检通过；`#print axioms` 审计见文末。

-/

namespace QC.ToffoliDecomp

noncomputable section

def omega : ℂ := QC.Quantum.h * (1 + Complex.I)

/-! ### 伴随指令与逆电路 -/

def invGateList : QGateA → List QGateA
  | .H => [.H]
  | .X => [.X]
  | .Z => [.Z]
  | .T => [.T, .T, .T, .T, .T, .T, .T]
  | .CNOT => [.CNOT]
  | .SWAP => [.SWAP]
  | .TOFFOLI => [.TOFFOLI]

def invInstr {n : ℕ} : InstrA n → List (InstrA n)
  | .gate g a b c => (invGateList g).map (fun h => .gate h a b c)

def invCircuit {n : ℕ} (C : List (InstrA n)) : List (InstrA n) :=
  C.reverse.flatMap invInstr

/-! ### 星号（伴随）辅助引理 -/

lemma star_topGate (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    star (topGate m M) = topGate m (star M) := by
  unfold topGate
  rw [star_reindex, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rw [← Matrix.star_eq_conjTranspose (M := M), Matrix.conjTranspose_one]

lemma star_singleAt (n : ℕ) (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    star (singleAt n i M) = singleAt n i (star M) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      rw [singleAt_succ, singleAt_succ]
      rw [star_mul, star_mul, star_swapMat, star_topGate]
      noncomm_ring

lemma star_permMatrix_of_involutive {m : Type} [Fintype m] [DecidableEq m]
    (σ : m ≃ m) (hσ : ∀ x, σ (σ x) = x) :
    star (QC.Perm.permMatrix σ) = QC.Perm.permMatrix σ := by
  ext i j
  simp only [Matrix.star_apply, QC.Perm.permMatrix]
  by_cases h : i = σ j
  · have h' : j = σ i := by rw [h, hσ]
    rw [if_pos h', if_pos h]
    simp
  · have h' : j ≠ σ i := by
      intro hh
      apply h
      rw [hh, hσ]
    rw [if_neg h', if_neg h]
    simp

lemma cnotEquiv_involutive (n : ℕ) (a b : Fin n) (h : a ≠ b) (x : Fin (2 ^ n)) :
    cnotEquiv n a b h (cnotEquiv n a b h x) = x := by
  apply Fin.ext
  exact cnotMap_involutive (fun e => h (Fin.ext e)) x.val

lemma toffoliEquiv_involutive (n : ℕ) (a b c : Fin n) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (x : Fin (2 ^ n)) :
    toffoliEquiv n a b c h (toffoliEquiv n a b c h x) = x := by
  apply Fin.ext
  have h1 : a.val ≠ c.val := fun e => h.2.1 (Fin.ext e)
  have h2 : b.val ≠ c.val := fun e => h.2.2 (Fin.ext e)
  exact toffoliMap_involutive h1 h2 x.val

lemma star_singleMat_H : star (singleMat .H) = singleMat .H := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, singleMat, QFTGates.H2, QC.Quantum.star_h]

lemma star_singleMat_X : star (singleMat .X) = singleMat .X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, singleMat, Quantum.X]

lemma star_singleMat_Z : star (singleMat .Z) = singleMat .Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, singleMat, Quantum.Z]

lemma star_evalInstrA_selfAdjoint {n : ℕ} (g : QGateA) (hg : g ≠ .T)
    (a b c : Fin n) :
    star (evalInstrA n (.gate g a b c)) = evalInstrA n (.gate g a b c) := by
  cases g with
  | T => exact absurd rfl hg
  | H =>
      simp only [evalInstrA, evalInstr]
      rw [star_singleAt, star_singleMat_H]
  | X =>
      simp only [evalInstrA, evalInstr]
      rw [star_singleAt, star_singleMat_X]
  | Z =>
      simp only [evalInstrA, evalInstr]
      rw [star_singleAt, star_singleMat_Z]
  | CNOT =>
      simp only [evalInstrA, evalInstr]
      by_cases h : a = b
      · rw [dif_pos h]
        simp
      · rw [dif_neg h]
        rw [star_permMatrix_of_involutive _ (cnotEquiv_involutive n a b h)]
  | SWAP =>
      simp only [evalInstrA, evalInstr]
      rw [star_swapMat]
  | TOFFOLI =>
      simp only [evalInstrA]
      by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · rw [dif_pos h]
        rw [star_permMatrix_of_involutive _ (toffoliEquiv_involutive n a b c h)]
      · rw [dif_neg h]
        simp

/-! ### T 的七次幂表示其伴随 -/

lemma omega_sq : omega ^ 2 = Complex.I := by
  have h1 : (1 + Complex.I)^2 = 2 * Complex.I := by
    calc (1 + Complex.I)^2 = 1 + 2 * Complex.I + Complex.I^2 := by ring
      _ = 1 + 2 * Complex.I + (-1) := by rw [Complex.I_sq]
      _ = 2 * Complex.I := by ring
  have hsq : QC.Quantum.h ^ 2 = (1 / 2 : ℂ) := by rw [sq, QC.Quantum.h_sq]
  calc omega ^ 2 = QC.Quantum.h ^ 2 * (1 + Complex.I)^2 := by unfold omega; ring
    _ = (1 / 2 : ℂ) * (2 * Complex.I) := by rw [hsq, h1]
    _ = Complex.I := by ring

lemma omega_star : star omega = QC.Quantum.h * (1 - Complex.I) := by
  have hstar1 : star (1 + Complex.I : ℂ) = 1 - Complex.I := by
    simp [Complex.conj_I]
    ring
  have h2 : star QC.Quantum.h = QC.Quantum.h := QC.Quantum.star_h
  unfold omega
  rw [star_mul, hstar1, h2]
  ring

lemma omega_pow_seven : omega ^ 7 = star omega := by
  have ha2 : omega ^ 2 = Complex.I := omega_sq
  calc omega ^ 7 = omega ^ 4 * omega ^ 2 * omega := by ring
    _ = (omega ^ 2) ^ 2 * omega ^ 2 * omega := by ring
    _ = Complex.I ^ 2 * Complex.I * omega := by rw [ha2]
    _ = (-1) * Complex.I * omega := by rw [Complex.I_sq]
    _ = star omega := by
        rw [omega_star]
        unfold omega
        ring_nf
        rw [Complex.I_sq]
        ring

def diag2 (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, a]

lemma singleMat_T_eq_diag2 : singleMat .T = diag2 omega := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [singleMat, Quantum.T, diag2, omega]

lemma diag2_mul (a b : ℂ) : diag2 a * diag2 b = diag2 (a * b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2, Matrix.mul_apply, Fin.sum_univ_two]

lemma diag2_one : diag2 (1 : ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.one_apply]

lemma diag2_pow (a : ℂ) (k : ℕ) : diag2 a ^ k = diag2 (a ^ k) := by
  induction k with
  | zero => simp [diag2_one]
  | succ k ih =>
      rw [pow_succ, ih, diag2_mul, pow_succ]

lemma diag2_star (a : ℂ) : star (diag2 a) = diag2 (star a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2, Matrix.star_apply]

lemma singleMat_T_pow_seven : (singleMat .T) ^ 7 = star (singleMat .T) := by
  rw [singleMat_T_eq_diag2, diag2_pow, diag2_star, omega_pow_seven]

lemma topGate_mul (m : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    topGate m (A * B) = topGate m A * topGate m B := by
  unfold topGate
  rw [← Matrix.coe_reindexRingEquiv (R := ℂ) (e := QC.QFTCompile.nextEquiv m)]
  rw [← (Matrix.reindexRingEquiv ℂ (QC.QFTCompile.nextEquiv m)).map_mul]
  congr 1
  rw [← Matrix.mul_kronecker_mul A B
    (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) 1, Matrix.mul_one]

lemma singleAt_mul (n : ℕ) (i : Fin n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleAt n i (A * B) = singleAt n i A * singleAt n i B := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      rw [singleAt_succ, singleAt_succ, singleAt_succ, topGate_mul]
      have hSS : swapMat (m + 1) i (topPos m) * swapMat (m + 1) i (topPos m) = 1 :=
        swapMat_involutive _ _ _
      have h1 : (swapMat (m + 1) i (topPos m) * topGate m A * swapMat (m + 1) i (topPos m)) *
          (swapMat (m + 1) i (topPos m) * topGate m B * swapMat (m + 1) i (topPos m))
          = swapMat (m + 1) i (topPos m) * topGate m A *
              (swapMat (m + 1) i (topPos m) * swapMat (m + 1) i (topPos m)) *
              topGate m B * swapMat (m + 1) i (topPos m) := by
        noncomm_ring
      rw [h1, hSS, Matrix.mul_one]
      noncomm_ring

lemma singleAt_one (n : ℕ) (i : Fin n) :
    singleAt n i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      rw [singleAt_succ]
      have htop : topGate m (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
        unfold topGate
        rw [Matrix.one_kronecker_one, reindex_one]
      rw [htop, Matrix.mul_one, swapMat_involutive]

lemma singleAt_pow (n : ℕ) (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    singleAt n i (M ^ k) = (singleAt n i M) ^ k := by
  induction k with
  | zero => simp [singleAt_one]
  | succ k ih =>
      rw [pow_succ, singleAt_mul, ih, pow_succ]

lemma evalCircuitA_replicate (n : ℕ) (g : InstrA n) (k : ℕ) :
    evalCircuitA n (List.replicate k g) = (evalInstrA n g) ^ k := by
  induction k with
  | zero => simp [evalCircuitA]
  | succ k ih =>
      rw [List.replicate_succ, evalCircuitA_cons, ih, pow_succ']

lemma invInstr_T {n : ℕ} (a b c : Fin n) :
    invInstr (.gate .T a b c) = List.replicate 7 (.gate .T a b c) := by
  simp [invInstr, invGateList, List.replicate]

lemma evalCircuitA_invInstr_T {n : ℕ} (a b c : Fin n) :
    evalCircuitA n (invInstr (.gate .T a b c)) =
      star (evalInstrA n (.gate .T a b c)) := by
  rw [invInstr_T, evalCircuitA_replicate]
  simp only [evalInstrA, evalInstr]
  rw [← singleAt_pow, star_singleAt, ← singleMat_T_pow_seven]

lemma invInstr_nonT {n : ℕ} (g : QGateA) (hg : g ≠ .T) (a b c : Fin n) :
    invInstr (.gate g a b c) = [.gate g a b c] := by
  cases g <;> simp_all [invInstr, invGateList]

lemma evalCircuitA_invInstr {n : ℕ} (g : InstrA n) :
    evalCircuitA n (invInstr g) = star (evalInstrA n g) := by
  cases g with
  | gate q a b c =>
      by_cases hq : q = .T
      · subst hq
        exact evalCircuitA_invInstr_T a b c
      · rw [invInstr_nonT q hq a b c, evalCircuitA_cons, evalCircuitA_nil, Matrix.mul_one]
        exact (star_evalInstrA_selfAdjoint q hq a b c).symm

lemma evalCircuitA_invInstr_mul {n : ℕ} (g : InstrA n) :
    evalCircuitA n (invInstr g) * evalInstrA n g = 1 := by
  rw [evalCircuitA_invInstr, evalInstrA_unitary]

lemma evalInstrA_mul_evalCircuitA_invInstr {n : ℕ} (g : InstrA n) :
    evalInstrA n g * evalCircuitA n (invInstr g) = 1 := by
  rw [evalCircuitA_invInstr]
  exact (mul_eq_one_comm).mp (evalInstrA_unitary g)

/-! ### 逆电路 -/

lemma evalCircuitA_invCircuit {n : ℕ} (C : List (InstrA n)) :
    evalCircuitA n (invCircuit C) = star (evalCircuitA n C) := by
  induction C with
  | nil => simp [invCircuit, evalCircuitA]
  | cons g rest ih =>
      have h : invCircuit (g :: rest) = invCircuit rest ++ invInstr g := by
        simp [invCircuit, List.reverse_cons, List.flatMap_append]
      rw [h, evalCircuitA_append, ih, evalCircuitA_invInstr, evalCircuitA_cons, star_mul]

lemma evalCircuitA_invCircuit_mul {n : ℕ} (C : List (InstrA n)) :
    evalCircuitA n (invCircuit C) * evalCircuitA n C = 1 := by
  rw [evalCircuitA_invCircuit, evalCircuitA_unitary]

lemma evalCircuitA_mul_invCircuit {n : ℕ} (C : List (InstrA n)) :
    evalCircuitA n C * evalCircuitA n (invCircuit C) = 1 := by
  rw [evalCircuitA_invCircuit]
  exact (mul_eq_one_comm).mp (evalCircuitA_unitary n C)

lemma evalCircuitA_invCircuit_append {n : ℕ} (C : List (InstrA n)) :
    evalCircuitA n (invCircuit C ++ C) = 1 := by
  rw [evalCircuitA_append, evalCircuitA_invCircuit, evalCircuitA_unitary]

lemma evalCircuitA_append_invCircuit {n : ℕ} (C : List (InstrA n)) :
    evalCircuitA n (C ++ invCircuit C) = 1 := by
  rw [evalCircuitA_append, evalCircuitA_mul_invCircuit]


/-! ## 第 3 级：Toffoli 的 H/T/CNOT 分解（实现） -/

lemma div_two_pow_lt_two {m : ℕ} (y : Fin (2 ^ (m + 1))) : y.val / 2 ^ m < 2 := by
  have h : y.val < 2 ^ m * 2 := by
    calc y.val < 2 ^ (m + 1) := y.isLt
      _ = 2 ^ m * 2 := by rw [Nat.pow_succ]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by omega)

lemma topGate_apply (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (y x : Fin (2 ^ (m + 1))) :
    topGate m M y x =
      if y.val % 2 ^ m = x.val % 2 ^ m then
        M ⟨y.val / 2 ^ m, div_two_pow_lt_two y⟩
          ⟨x.val / 2 ^ m, div_two_pow_lt_two x⟩
      else 0 := by
  unfold topGate
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
  have hfy : ((QC.QFTCompile.nextEquiv m).symm y).1 =
      ⟨y.val / 2 ^ m, div_two_pow_lt_two y⟩ :=
    Fin.ext (nextEquiv_symm_fst_val m y)
  have hfx : ((QC.QFTCompile.nextEquiv m).symm x).1 =
      ⟨x.val / 2 ^ m, div_two_pow_lt_two x⟩ :=
    Fin.ext (nextEquiv_symm_fst_val m x)
  have hsy : ((QC.QFTCompile.nextEquiv m).symm y).2 =
      ⟨y.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ :=
    Fin.ext (nextEquiv_symm_snd_val m y)
  have hsx : ((QC.QFTCompile.nextEquiv m).symm x).2 =
      ⟨x.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ :=
    Fin.ext (nextEquiv_symm_snd_val m x)
  rw [hfy, hfx, hsy, hsx, Matrix.one_apply]
  by_cases h : y.val % 2 ^ m = x.val % 2 ^ m
  · rw [if_pos h]
    have hfin : (⟨y.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) =
        ⟨x.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ := by
      exact Fin.ext h
    rw [if_pos hfin]
    simp
  · rw [if_neg h]
    have hfin : (⟨y.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) ≠
        ⟨x.val % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ := by
      intro hh
      exact h (congrArg Fin.val hh)
    rw [if_neg hfin]
    simp

lemma singleAt3_apply (q : Fin 3) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (y x : Fin 8) :
    singleAt 3 q M y x =
      topGate 2 M
        ⟨swapBits 3 q 2 y.val, swapBits_lt 3 q 2 y.isLt⟩
        ⟨swapBits 3 q 2 x.val, swapBits_lt 3 q 2 x.isLt⟩ := by
  rw [singleAt_succ (m := 2) q M]
  rw [mul_swapMat_apply, swapMat_mul_apply]
  rfl

lemma swapBits3_0_2 (x : Fin 8) :
    swapBits 3 0 2 x.val = x.val / 4 + 2 * ((x.val / 2) % 2) + 4 * (x.val % 2) := by
  fin_cases x <;> decide

lemma swapBits3_1_2 (x : Fin 8) :
    swapBits 3 1 2 x.val = x.val % 2 + 2 * (x.val / 4) + 4 * ((x.val / 2) % 2) := by
  fin_cases x <;> decide

lemma swapBits3_2_2 (x : Fin 8) : swapBits 3 2 2 x.val = x.val := by
  fin_cases x <;> decide

lemma singleMat_T_entry (i j : Fin 2) :
    singleMat .T i j = if i = j then (if j = 1 then omega else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [singleMat, Quantum.T, omega]

lemma topGate_T_apply (y x : Fin 8) :
    topGate 2 (singleMat .T) y x =
      if y.val % 4 = x.val % 4 then
        (if y.val / 4 = x.val / 4 then (if x.val / 4 = 1 then omega else 1) else 0)
      else 0 := by
  rw [topGate_apply, singleMat_T_entry]
  simp only [Fin.ext_iff, Fin.val_mk]
  norm_num

lemma topGate_T_apply_nat (y x : ℕ) (hy : y < 8) (hx : x < 8) :
    topGate 2 (singleMat .T) ⟨y, hy⟩ ⟨x, hx⟩ =
      if y % 4 = x % 4 then
        (if y / 4 = x / 4 then (if x / 4 = 1 then omega else 1) else 0)
      else 0 := by
  have h := topGate_T_apply (⟨y, hy⟩ : Fin 8) ⟨x, hx⟩
  simpa using h

lemma evalInstrA_T3_apply_zero (b c : Fin 3) (x y : Fin 8) :
    evalInstrA 3 (.gate .T 0 b c) y x =
      if y = x then (if x.val.testBit 0 then omega else 1) else 0 := by
  rw [show evalInstrA 3 (.gate .T 0 b c) = singleAt 3 0 (singleMat .T) from rfl]
  rw [singleAt3_apply]
  rw [topGate_T_apply_nat (swapBits 3 0 2 y.val) (swapBits 3 0 2 x.val)
    (swapBits_lt 3 0 2 y.isLt) (swapBits_lt 3 0 2 x.isLt)]
  rw [swapBits3_0_2 y, swapBits3_0_2 x]
  fin_cases x <;> fin_cases y <;> simp [omega] <;> decide

lemma evalInstrA_T3_apply_one (b c : Fin 3) (x y : Fin 8) :
    evalInstrA 3 (.gate .T 1 b c) y x =
      if y = x then (if x.val.testBit 1 then omega else 1) else 0 := by
  rw [show evalInstrA 3 (.gate .T 1 b c) = singleAt 3 1 (singleMat .T) from rfl]
  rw [singleAt3_apply]
  rw [topGate_T_apply_nat (swapBits 3 1 2 y.val) (swapBits 3 1 2 x.val)
    (swapBits_lt 3 1 2 y.isLt) (swapBits_lt 3 1 2 x.isLt)]
  rw [swapBits3_1_2 y, swapBits3_1_2 x]
  fin_cases x <;> fin_cases y <;> simp [omega] <;> decide

lemma evalInstrA_T3_apply_two (b c : Fin 3) (x y : Fin 8) :
    evalInstrA 3 (.gate .T 2 b c) y x =
      if y = x then (if x.val.testBit 2 then omega else 1) else 0 := by
  rw [show evalInstrA 3 (.gate .T 2 b c) = singleAt 3 2 (singleMat .T) from rfl]
  rw [singleAt3_apply]
  rw [topGate_T_apply_nat (swapBits 3 2 2 y.val) (swapBits 3 2 2 x.val)
    (swapBits_lt 3 2 2 y.isLt) (swapBits_lt 3 2 2 x.isLt)]
  rw [swapBits3_2_2 y, swapBits3_2_2 x]
  fin_cases x <;> fin_cases y <;> simp [omega] <;> decide

lemma evalInstrA_T3_apply (q b c : Fin 3) (x y : Fin 8) :
    evalInstrA 3 (.gate .T q b c) y x =
      if y = x then (if x.val.testBit q.val then omega else 1) else 0 := by
  fin_cases q
  · exact evalInstrA_T3_apply_zero b c x y
  · exact evalInstrA_T3_apply_one b c x y
  · exact evalInstrA_T3_apply_two b c x y

lemma evalInstrA_CNOT_apply (a b c : Fin 3) (h : a ≠ b) (x y : Fin 8) :
    evalInstrA 3 (.gate .CNOT a b c) y x =
      if y = cnotEquiv 3 a b h x then 1 else 0 := by
  rw [evalInstrA_CNOT_eq]
  simp [QC.Perm.permMatrix, instrPerm, h]

/-! ### 单项式门的统一语义 -/

inductive MonoOp : Type
  | t (q : Fin 3)
  | cnot (a b : Fin 3)
  deriving DecidableEq

def MonoOp.toInstr : MonoOp → InstrA 3
  | .t q => .gate .T q q q
  | .cnot a b => .gate .CNOT a b a

def MonoOp.step : MonoOp → Fin 8 → Fin 8 × ℕ
  | .t q, x => (x, if x.val.testBit q.val then 1 else 0)
  | .cnot a b, x =>
      if a = b then (x, 0)
      else (⟨cnotMap a.val b.val x.val, cnotMap_lt x.isLt a.isLt b.isLt⟩, 0)

def monoMat (f : Fin 8 → Fin 8) (e : Fin 8 → ℕ) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun y x => if y = f x then omega ^ (e x) else 0

def monoEvalOps : List MonoOp → Fin 8 → Fin 8 × ℕ
  | [], x => (x, 0)
  | op :: rest, x =>
      let z := monoEvalOps rest x
      ((op.step z.1).1, (op.step z.1).2 + z.2)

lemma evalInstrA_toInstr (op : MonoOp) :
    evalInstrA 3 op.toInstr =
      monoMat (fun x => (op.step x).1) (fun x => (op.step x).2) := by
  cases op with
  | t q =>
      ext y x
      rw [show (MonoOp.t q).toInstr = InstrA.gate .T q q q from rfl,
        evalInstrA_T3_apply]
      cases h : x.val.testBit q.val <;> simp [monoMat, MonoOp.step, h]
  | cnot a b =>
      ext y x
      by_cases h : a = b
      · subst h
        simp [MonoOp.toInstr, MonoOp.step, evalInstrA, evalInstr, monoMat, Matrix.one_apply]
      · rw [show (MonoOp.cnot a b).toInstr = InstrA.gate .CNOT a b a from rfl,
            evalInstrA_CNOT_apply a b a h]
        simp [monoMat, MonoOp.step, h, cnotEquiv, pow_zero]

lemma monoMat_mul (f₁ f₂ : Fin 8 → Fin 8) (e₁ e₂ : Fin 8 → ℕ) :
    monoMat f₁ e₁ * monoMat f₂ e₂ =
      monoMat (fun x => f₁ (f₂ x)) (fun x => e₁ (f₂ x) + e₂ x) := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single (f₂ x)]
  · simp [monoMat, pow_add]
  · intro z _ hz
    simp [monoMat, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma evalCircuitA_map_toInstr (L : List MonoOp) :
    evalCircuitA 3 (L.map MonoOp.toInstr) =
      monoMat (fun x => (monoEvalOps L x).1) (fun x => (monoEvalOps L x).2) := by
  induction L with
  | nil =>
      ext y x
      simp [evalCircuitA, monoMat, Matrix.one_apply, monoEvalOps]
  | cons op rest ih =>
      rw [List.map_cons, evalCircuitA_cons, ih, evalInstrA_toInstr, monoMat_mul]
      rfl

/-! ### 三个单项式块 -/

def b3Ops : List MonoOp :=
  [.cnot 0 1] ++ List.replicate 7 (.t 1) ++ [.t 0, .cnot 0 1]

def dOps : List MonoOp := [.t 2, .t 1]

def wOps : List MonoOp :=
  [.cnot 0 2] ++ List.replicate 7 (.t 2) ++ [.cnot 1 2, .t 2, .cnot 0 2]
    ++ List.replicate 7 (.t 2) ++ [.cnot 1 2]

def dwOps : List MonoOp := dOps ++ wOps

def b3Raw (x : Fin 8) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 8
  | 2 => 7
  | 3 => 1
  | 4 => 0
  | 5 => 8
  | 6 => 7
  | _ => 1

def dRaw (x : Fin 8) : ℕ := (x.val / 2) % 2 + x.val / 4

def wRaw (x : Fin 8) : ℕ :=
  match x.val with
  | 0 => 0
  | 1 => 8
  | 2 => 8
  | 3 => 14
  | 4 => 15
  | 5 => 7
  | 6 => 7
  | _ => 1

def bExp (x : Fin 8) : ℕ :=
  if (x.val / 2) % 2 = 0 then 0 else if x.val % 2 = 0 then 7 else 1

def dwExp (x : Fin 8) : ℕ :=
  if (x.val / 2) % 2 = 0 then 0
  else if x.val % 2 = 0 then 1
  else if x.val / 4 = 0 then 7 else 3

def tDag (q : Fin 3) : List (InstrA 3) := invInstr (.gate .T q q q)

def b3List : List (InstrA 3) :=
  [.gate .CNOT 0 1 0] ++ tDag 1 ++ [.gate .T 0 0 0, .gate .CNOT 0 1 0]

def dList : List (InstrA 3) := [.gate .T 2 2 2, .gate .T 1 1 1]

def wList : List (InstrA 3) :=
  [.gate .CNOT 0 2 0] ++ tDag 2 ++ [.gate .CNOT 1 2 1, .gate .T 2 2 2, .gate .CNOT 0 2 0]
    ++ tDag 2 ++ [.gate .CNOT 1 2 1]

def h2Instr : InstrA 3 := .gate .H 2 2 2

def toffoliDecomp : List (InstrA 3) :=
  b3List ++ [h2Instr] ++ dList ++ wList ++ [h2Instr]

lemma b3List_eq : b3List = b3Ops.map MonoOp.toInstr := by
  simp [b3List, b3Ops, tDag, invInstr, invGateList, MonoOp.toInstr, List.map_replicate]

lemma dwList_eq : dList ++ wList = dwOps.map MonoOp.toInstr := by
  simp [dList, wList, dwOps, dOps, wOps, tDag, invInstr, invGateList, MonoOp.toInstr,
    List.map_replicate]

lemma monoEvalOps_b3 : monoEvalOps b3Ops = fun x => (x, b3Raw x) := by
  funext x
  fin_cases x <;> decide

lemma monoEvalOps_dw : monoEvalOps dwOps = fun x => (x, dRaw x + wRaw x) := by
  funext x
  fin_cases x <;> decide

lemma b3Raw_mod8 (x : Fin 8) : b3Raw x % 8 = bExp x := by
  fin_cases x <;> decide

lemma dwRaw_mod8 (x : Fin 8) : (dRaw x + wRaw x) % 8 = dwExp x := by
  fin_cases x <;> decide

lemma T_mul_self : (QC.Quantum.h * (1 + Complex.I))^2 = Complex.I := by
  have h1 : (1 + Complex.I)^2 = 2 * Complex.I := by
    calc (1 + Complex.I)^2 = 1 + 2 * Complex.I + Complex.I^2 := by ring
      _ = 1 + 2 * Complex.I + (-1) := by rw [Complex.I_sq]
      _ = 2 * Complex.I := by ring
  have hsq : QC.Quantum.h ^ 2 = (1 / 2 : ℂ) := by rw [sq, QC.Quantum.h_sq]
  calc (QC.Quantum.h * (1 + Complex.I))^2
      = QC.Quantum.h^2 * (1 + Complex.I)^2 := by ring
    _ = (1 / 2 : ℂ) * (2 * Complex.I) := by rw [hsq, h1]
    _ = Complex.I := by ring

lemma T_star_eq : star (QC.Quantum.h * (1 + Complex.I)) = QC.Quantum.h * (1 - Complex.I) := by
  have hstar1 : star (1 + Complex.I : ℂ) = 1 - Complex.I := by
    simp [Complex.conj_I]
    ring
  have h2 : star QC.Quantum.h = QC.Quantum.h := QC.Quantum.star_h
  rw [star_mul, hstar1, h2]
  ring

lemma T_pow_seven : (QC.Quantum.h * (1 + Complex.I))^7 = star (QC.Quantum.h * (1 + Complex.I)) := by
  have ha2 := T_mul_self
  calc (QC.Quantum.h * (1 + Complex.I))^7
      = (QC.Quantum.h * (1 + Complex.I))^4 * (QC.Quantum.h * (1 + Complex.I))^2
        * (QC.Quantum.h * (1 + Complex.I)) := by ring
    _ = ((QC.Quantum.h * (1 + Complex.I))^2)^2 * (QC.Quantum.h * (1 + Complex.I))^2
        * (QC.Quantum.h * (1 + Complex.I)) := by ring
    _ = Complex.I^2 * Complex.I * (QC.Quantum.h * (1 + Complex.I)) := by rw [ha2]
    _ = (-1) * Complex.I * (QC.Quantum.h * (1 + Complex.I)) := by rw [Complex.I_sq]
    _ = star (QC.Quantum.h * (1 + Complex.I)) := by
        rw [T_star_eq]
        ring_nf
        rw [Complex.I_sq]
        ring

lemma omega_pow_eight : omega ^ 8 = 1 := by
  have h2 : omega ^ 2 = Complex.I := T_mul_self
  calc omega ^ 8 = (omega ^ 2) ^ 4 := by ring
    _ = Complex.I ^ 4 := by rw [h2]
    _ = 1 := Complex.I_pow_four

lemma omega_pow_mod8 (n : ℕ) : omega ^ n = omega ^ (n % 8) := by
  conv_lhs => rw [← Nat.div_add_mod n 8]
  rw [pow_add, pow_mul, omega_pow_eight]
  simp

def diag3 (e : Fin 8 → ℕ) : Matrix (Fin 8) (Fin 8) ℂ :=
  fun y x => if y = x then omega ^ (e x) else 0

lemma evalCircuitA_b3List :
    evalCircuitA 3 b3List = diag3 bExp := by
  rw [b3List_eq, evalCircuitA_map_toInstr, monoEvalOps_b3]
  ext y x
  simp only [monoMat, diag3]
  rw [omega_pow_mod8 (b3Raw x), b3Raw_mod8 x]

lemma evalCircuitA_dw :
    evalCircuitA 3 (dList ++ wList) = diag3 dwExp := by
  rw [dwList_eq, evalCircuitA_map_toInstr, monoEvalOps_dw]
  ext y x
  simp only [monoMat, diag3]
  rw [omega_pow_mod8 (dRaw x + wRaw x), dwRaw_mod8 x]

lemma singleAt_top (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    singleAt (m + 1) (topPos m) M = topGate m M := by
  rw [singleAt_succ, swapMat_self, Matrix.one_mul, Matrix.mul_one]

def H2gate : Matrix (Fin 8) (Fin 8) ℂ := topGate 2 (singleMat .H)

lemma evalInstrA_h2Instr : evalInstrA 3 h2Instr = H2gate := by
  simp only [h2Instr, evalInstrA, evalInstr, H2gate]
  exact singleAt_top 2 (singleMat .H)

lemma topGate_H_apply (y x : Fin 8) :
    H2gate y x =
      if y.val % 4 = x.val % 4 then
        QC.Quantum.h * (-1 : ℂ) ^ ((y.val / 4) * (x.val / 4))
      else 0 := by
  unfold H2gate
  rw [topGate_apply]
  simp only [Fin.val_mk, singleMat, QFTGates.H2]
  norm_num

def lowPos (x : Fin 8) : Fin 8 :=
  ⟨x.val % 4, by have h := Nat.mod_lt x.val (show 0 < 4 by norm_num); omega⟩

def lowPosTop (x : Fin 8) : Fin 8 :=
  ⟨x.val % 4 + 4, by have h := Nat.mod_lt x.val (show 0 < 4 by norm_num); omega⟩

lemma diag3_mul_apply (b : Fin 8 → ℕ) (M : Matrix (Fin 8) (Fin 8) ℂ) (y x : Fin 8) :
    (diag3 b * M) y x = omega ^ (b y) * M y x := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · simp [diag3]
  · intro z _ hz
    simp [diag3, hz, Ne.symm hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma mul_diag3_apply (M : Matrix (Fin 8) (Fin 8) ℂ) (a : Fin 8 → ℕ) (y x : Fin 8) :
    (M * diag3 a) y x = M y x * omega ^ (a x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · simp [diag3]
  · intro z _ hz
    simp [diag3, hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma H2gate_mul_diag3_mul_H2gate_apply (a : Fin 8 → ℕ) (y x : Fin 8) :
    (H2gate * diag3 a * H2gate) y x =
      if y.val % 4 = x.val % 4 then
        QC.Quantum.h ^ 2 *
          (omega ^ (a (lowPos x)) +
            (-1 : ℂ) ^ (y.val / 4 + x.val / 4) * omega ^ (a (lowPosTop x)))
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [mul_diag3_apply]
  by_cases hlow : y.val % 4 = x.val % 4
  · rw [if_pos hlow]
    have hne : lowPos x ≠ lowPosTop x := by
      intro h
      have hval := congrArg Fin.val h
      simp [lowPos, lowPosTop] at hval
    have hx0 : (lowPos x).val = x.val % 4 := rfl
    have hx1 : (lowPosTop x).val = x.val % 4 + 4 := rfl
    have hzero : ∀ w : Fin 8, w ≠ lowPos x → w ≠ lowPosTop x →
        H2gate y w * omega ^ (a w) * H2gate w x = 0 := by
      intro w hw0 hw1
      have hwlow : w.val % 4 ≠ x.val % 4 := by
        intro h
        have hwval : w.val = x.val % 4 ∨ w.val = x.val % 4 + 4 := by
          have hwlt := w.isLt
          have hc := Nat.mod_lt x.val (show 0 < 4 by norm_num)
          omega
        rcases hwval with h' | h'
        · exact hw0 (Fin.ext (by rw [hx0]; exact h'))
        · exact hw1 (Fin.ext (by rw [hx1]; exact h'))
      have hxzero : H2gate w x = 0 := by
        rw [topGate_H_apply, if_neg]
        intro hh
        exact hwlow hh
      simp [hxzero]
    rw [Finset.sum_eq_add (lowPos x) (lowPosTop x) hne
      (fun c _ hc => hzero c hc.1 hc.2)
      (fun h => absurd (Finset.mem_univ _) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hy0 : H2gate y (lowPos x) = QC.Quantum.h := by
      rw [topGate_H_apply]
      have hcond : y.val % 4 = (lowPos x).val % 4 := by
        rw [hx0, Nat.mod_eq_of_lt (Nat.mod_lt x.val (show 0 < 4 by norm_num))]
        exact hlow
      rw [if_pos hcond]
      have hexp : (y.val / 4) * ((lowPos x).val / 4) = 0 := by
        rw [hx0, Nat.div_eq_of_lt (Nat.mod_lt x.val (show 0 < 4 by norm_num))]
        simp
      rw [hexp]
      simp
    have hy1 : H2gate y (lowPosTop x) = QC.Quantum.h * (-1 : ℂ) ^ (y.val / 4) := by
      rw [topGate_H_apply]
      have hcond : y.val % 4 = (lowPosTop x).val % 4 := by
        rw [hx1]
        have hc := Nat.mod_lt x.val (show 0 < 4 by norm_num)
        omega
      rw [if_pos hcond]
      have hdiv : (lowPosTop x).val / 4 = 1 := by
        rw [hx1]
        have hc := Nat.mod_lt x.val (show 0 < 4 by norm_num)
        omega
      rw [hdiv]
      simp
    have hx0g : H2gate (lowPos x) x = QC.Quantum.h := by
      rw [topGate_H_apply]
      have hcond : (lowPos x).val % 4 = x.val % 4 := by
        rw [hx0, Nat.mod_eq_of_lt (Nat.mod_lt x.val (show 0 < 4 by norm_num))]
      rw [if_pos hcond]
      have hexp : ((lowPos x).val / 4) * (x.val / 4) = 0 := by
        rw [hx0, Nat.div_eq_of_lt (Nat.mod_lt x.val (show 0 < 4 by norm_num))]
        simp
      rw [hexp]
      simp
    have hx1g : H2gate (lowPosTop x) x = QC.Quantum.h * (-1 : ℂ) ^ (x.val / 4) := by
      rw [topGate_H_apply]
      have hcond : (lowPosTop x).val % 4 = x.val % 4 := by
        rw [hx1]
        have hc := Nat.mod_lt x.val (show 0 < 4 by norm_num)
        omega
      rw [if_pos hcond]
      have hdiv : (lowPosTop x).val / 4 = 1 := by
        rw [hx1]
        have hc := Nat.mod_lt x.val (show 0 < 4 by norm_num)
        omega
      rw [hdiv]
      simp
    rw [hy0, hy1, hx0g, hx1g]
    have hpow : (-1 : ℂ) ^ (y.val / 4) * (-1 : ℂ) ^ (x.val / 4) =
        (-1 : ℂ) ^ (y.val / 4 + x.val / 4) := by rw [← pow_add]
    have hpq : QC.Quantum.h * (-1 : ℂ) ^ (y.val / 4) * omega ^ (a (lowPosTop x)) *
        (QC.Quantum.h * (-1 : ℂ) ^ (x.val / 4))
        = QC.Quantum.h ^ 2 * (-1 : ℂ) ^ (y.val / 4 + x.val / 4) *
            omega ^ (a (lowPosTop x)) := by
      rw [← hpow]
      ring
    rw [hpq]
    ring
  · rw [if_neg hlow]
    apply Finset.sum_eq_zero
    intro w _
    rw [topGate_H_apply y w, topGate_H_apply w x]
    by_cases h1 : y.val % 4 = w.val % 4
    · have h2 : w.val % 4 ≠ x.val % 4 := by
        intro h2
        exact hlow (h1.trans h2)
      simp [h1, h2]
    · simp [h1]

lemma diag3_H2gate_diag3_H2gate_apply (b a : Fin 8 → ℕ) (y x : Fin 8) :
    (diag3 b * H2gate * diag3 a * H2gate) y x =
      if y.val % 4 = x.val % 4 then
        omega ^ (b y) * (QC.Quantum.h ^ 2 *
          (omega ^ (a (lowPos x)) +
            (-1 : ℂ) ^ (y.val / 4 + x.val / 4) * omega ^ (a (lowPosTop x))))
      else 0 := by
  have hgroup : diag3 b * H2gate * diag3 a * H2gate
      = diag3 b * (H2gate * diag3 a * H2gate) := by noncomm_ring
  rw [hgroup, diag3_mul_apply, H2gate_mul_diag3_mul_H2gate_apply]
  by_cases hlow : y.val % 4 = x.val % 4 <;> simp [hlow]

/-! ### 相位幂与端点 -/

lemma h_sq' : QC.Quantum.h ^ 2 = (1 / 2 : ℂ) := by rw [sq, QC.Quantum.h_sq]

lemma omega_pow_four : omega ^ 4 = -1 := by
  have h2 : omega ^ 2 = Complex.I := T_mul_self
  calc omega ^ 4 = (omega ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [h2]
    _ = -1 := Complex.I_sq

lemma omega_pow_three : omega ^ 3 = QC.Quantum.h * (Complex.I - 1) := by
  have h2 : omega ^ 2 = Complex.I := T_mul_self
  have h3 : omega ^ 3 = omega ^ 2 * omega := by ring
  rw [h3, h2]
  unfold omega
  rw [show Complex.I * (QC.Quantum.h * (1 + Complex.I))
      = QC.Quantum.h * (Complex.I + Complex.I * Complex.I) by ring]
  rw [Complex.I_mul_I]
  ring

lemma omega_pow_seven_eq : omega ^ 7 = QC.Quantum.h * (1 - Complex.I) := by
  have h := T_pow_seven.trans T_star_eq
  simpa [omega] using h

lemma omega_pow_seven_mul_omega : omega ^ 7 * omega = 1 := by
  rw [show omega ^ 7 * omega = omega ^ 8 by ring, omega_pow_eight]

lemma omega_pow_seven_mul_pow_three : omega ^ 7 * omega ^ 3 = Complex.I := by
  rw [show omega ^ 7 * omega ^ 3 = omega ^ 2 * omega ^ 8 by ring, omega_pow_eight]
  simpa [omega] using (T_mul_self : (QC.Quantum.h * (1 + Complex.I)) ^ 2 = Complex.I)

@[simp] lemma toffoliMap_012_0 : toffoliMap 0 1 2 0 = 0 := by decide
@[simp] lemma toffoliMap_012_1 : toffoliMap 0 1 2 1 = 1 := by decide
@[simp] lemma toffoliMap_012_2 : toffoliMap 0 1 2 2 = 2 := by decide
@[simp] lemma toffoliMap_012_3 : toffoliMap 0 1 2 3 = 7 := by decide
@[simp] lemma toffoliMap_012_4 : toffoliMap 0 1 2 4 = 4 := by decide
@[simp] lemma toffoliMap_012_5 : toffoliMap 0 1 2 5 = 5 := by decide
@[simp] lemma toffoliMap_012_6 : toffoliMap 0 1 2 6 = 6 := by decide
@[simp] lemma toffoliMap_012_7 : toffoliMap 0 1 2 7 = 3 := by decide

lemma evalInstrA_TOFFOLI_012_apply (x y : Fin 8) :
    evalInstrA 3 (.gate .TOFFOLI 0 1 2) y x =
      if y.val = toffoliMap 0 1 2 x.val then 1 else 0 := by
  have h012 : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 := by decide
  have hperm : instrPerm 3 (.gate .TOFFOLI 0 1 2) = toffoliEquiv 3 0 1 2 h012 := by
    simp [instrPerm, h012]
  rw [evalInstrA_TOFFOLI_eq, hperm]
  simp only [QC.Perm.permMatrix]
  by_cases h : y = toffoliEquiv 3 0 1 2 h012 x
  · have hv : y.val = toffoliMap 0 1 2 x.val := by
      rw [h]
      rfl
    rw [if_pos h, if_pos hv]
  · have hv : y.val ≠ toffoliMap 0 1 2 x.val := by
      intro hv
      apply h
      apply Fin.ext
      rw [hv]
      rfl
    rw [if_neg h, if_neg hv]

lemma final_entry (y x : Fin 8) :
    (if y.val % 4 = x.val % 4 then
        omega ^ (bExp y) * (QC.Quantum.h ^ 2 *
          (omega ^ (dwExp (lowPos x)) +
            (-1 : ℂ) ^ (y.val / 4 + x.val / 4) * omega ^ (dwExp (lowPosTop x))))
      else 0) = (if y.val = toffoliMap 0 1 2 x.val then 1 else 0) := by
  fin_cases x <;> fin_cases y <;>
    simp [bExp, dwExp, lowPos, lowPosTop, omega_pow_three, omega_pow_seven_eq, omega_pow_four,
      omega_pow_eight, h_sq'] <;>
    first
      | (norm_num; done)
      | ((right; ring); done)
      | (unfold omega
         have hsq := h_sq'
         ring_nf
         rw [hsq]
         rw [Complex.I_sq]
         ring
         done)

theorem evalCircuitA_toffoliDecomp :
    evalCircuitA 3 toffoliDecomp = evalInstrA 3 (.gate .TOFFOLI 0 1 2) := by
  have hsplit : toffoliDecomp =
      ((b3List ++ [h2Instr]) ++ (dList ++ wList)) ++ [h2Instr] := by
    simp [toffoliDecomp, List.append_assoc]
  rw [hsplit, evalCircuitA_append, evalCircuitA_append, evalCircuitA_append]
  simp only [evalCircuitA_cons, evalCircuitA_nil, Matrix.mul_one]
  rw [evalCircuitA_b3List, evalInstrA_h2Instr, evalCircuitA_dw]
  ext y x
  rw [diag3_H2gate_diag3_H2gate_apply bExp dwExp y x, evalInstrA_TOFFOLI_012_apply x y]
  exact final_entry y x

/-! ### 展开门数与基态语义 -/

/-- 展开后的门表长度：15 门压缩分解把 3 个 `T†` 各展开为 7 个 `T`，共 33 条指令。 -/
lemma toffoliDecomp_length : toffoliDecomp.length = 33 := by
  simp [toffoliDecomp, b3List, dList, wList, tDag, invInstr, invGateList]

/-- 基态语义：分解电路在计算基上的作用与 `toffoliMap 0 1 2` 一致。 -/
lemma evalCircuitA_toffoliDecomp_apply (x y : Fin 8) :
    evalCircuitA 3 toffoliDecomp y x =
      if y.val = toffoliMap 0 1 2 x.val then 1 else 0 := by
  rw [evalCircuitA_toffoliDecomp, evalInstrA_TOFFOLI_012_apply]

end

end QC.ToffoliDecomp

/-! ## 公理审计 -/

#print axioms QC.ToffoliDecomp.evalCircuitA_invInstr
#print axioms QC.ToffoliDecomp.evalCircuitA_invInstr_mul
#print axioms QC.ToffoliDecomp.evalInstrA_mul_evalCircuitA_invInstr
#print axioms QC.ToffoliDecomp.evalCircuitA_invCircuit
#print axioms QC.ToffoliDecomp.evalCircuitA_invCircuit_mul
#print axioms QC.ToffoliDecomp.evalCircuitA_mul_invCircuit
#print axioms QC.ToffoliDecomp.evalCircuitA_invCircuit_append
#print axioms QC.ToffoliDecomp.evalCircuitA_append_invCircuit
#print axioms QC.ToffoliDecomp.toffoliDecomp_length
#print axioms QC.ToffoliDecomp.evalCircuitA_toffoliDecomp
#print axioms QC.ToffoliDecomp.evalCircuitA_toffoliDecomp_apply
