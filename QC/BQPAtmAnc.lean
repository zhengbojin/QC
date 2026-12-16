/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtm
import QC.BQPAtmFixed
import QC.Choice
import Mp.ClassicalProjection
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Size
import Mathlib.SetTheory.Cardinal.Basic

/-!
# QC.BQPAtmAnc：忠实 BQP 的多项式辅助位推广与 α-见证分离

本文件只新建 `QC/BQPAtmAnc.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无 `sorry`/`admit`/自造 axiom/`native_decide`。内容在 namespace `QC.BQPAtmAnc`。

（详细文档见文件末尾。）
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open QC QC.QFTCompile QC.QFTGates QC.SwapDecomp QC.Quantum QC.BQPAtm QC.BQPAtmFixed Mp
open QC.LocP
open scoped Matrix Kronecker BigOperators Classical

namespace QC.BQPAtmAnc

noncomputable section

/-! ## 第 1 级：带 TOFFOLI 的扩展门集与带辅助位的 Born 接受 -/

/-! ### Toffoli 置换 -/

/-- `flipBit t x` 在第 `t` 位的值取反（仅当 `t` 位存在时）。 -/
lemma testBit_flipBit_self (t x : ℕ) :
    (flipBit t x).testBit t = !x.testBit t := by
  unfold flipBit
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  simp

/-- Toffoli 在数上的作用：两个控制位 `c1,c2` 都为 1 时翻转目标位 `t`。 -/
def toffoliMap (c1 c2 t x : ℕ) : ℕ :=
  if x.testBit c1 && x.testBit c2 then flipBit t x else x

lemma toffoliMap_lt {n c1 c2 t x : ℕ} (hx : x < 2 ^ n) (ht : t < n) :
    toffoliMap c1 c2 t x < 2 ^ n := by
  unfold toffoliMap
  by_cases h : (x.testBit c1 && x.testBit c2) = true
  · simp only [h, if_true]
    exact flipBit_lt hx ht
  · simp only [h, if_false]
    exact hx

lemma toffoliMap_testBit_of_ne {c1 c2 t x p : ℕ} (hp : p ≠ t) :
    (toffoliMap c1 c2 t x).testBit p = x.testBit p := by
  unfold toffoliMap
  by_cases h : (x.testBit c1 && x.testBit c2) = true
  · simp only [h, if_true]
    exact testBit_flipBit_of_ne hp
  · rw [if_neg h]

lemma toffoliMap_control_left {c1 c2 t x : ℕ} (h : c1 ≠ t) :
    (toffoliMap c1 c2 t x).testBit c1 = x.testBit c1 :=
  toffoliMap_testBit_of_ne h

lemma toffoliMap_control_right {c1 c2 t x : ℕ} (h : c2 ≠ t) :
    (toffoliMap c1 c2 t x).testBit c2 = x.testBit c2 :=
  toffoliMap_testBit_of_ne h

lemma toffoliMap_target {c1 c2 t x : ℕ} :
    (toffoliMap c1 c2 t x).testBit t =
      (x.testBit t ^^ (x.testBit c1 && x.testBit c2)) := by
  unfold toffoliMap
  by_cases h : (x.testBit c1 && x.testBit c2) = true
  · rw [if_pos h, testBit_flipBit_self, h]
    cases x.testBit t <;> simp
  · rw [if_neg h]
    have h' : (x.testBit c1 && x.testBit c2) = false := by simpa using h
    rw [h']
    simp

lemma toffoliMap_involutive {c1 c2 t : ℕ} (h1 : c1 ≠ t) (h2 : c2 ≠ t) (x : ℕ) :
    toffoliMap c1 c2 t (toffoliMap c1 c2 t x) = x := by
  by_cases h : (x.testBit c1 && x.testBit c2) = true
  · have hx : toffoliMap c1 c2 t x = flipBit t x := by
      unfold toffoliMap; rw [if_pos h]
    rw [hx]
    have hc : ((flipBit t x).testBit c1 && (flipBit t x).testBit c2) = true := by
      rw [testBit_flipBit_of_ne h1, testBit_flipBit_of_ne h2]
      exact h
    unfold toffoliMap
    rw [if_pos hc]
    exact flipBit_involutive t x
  · have hx : toffoliMap c1 c2 t x = x := by
      unfold toffoliMap; rw [if_neg h]
    rw [hx]
    unfold toffoliMap
    rw [if_neg h]

def toffoliEquiv (n : ℕ) (a b c : Fin n) (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun x := ⟨toffoliMap a.val b.val c.val x.val, toffoliMap_lt x.isLt c.isLt⟩
  invFun x := ⟨toffoliMap a.val b.val c.val x.val, toffoliMap_lt x.isLt c.isLt⟩
  left_inv x := by
    have h1 : a.val ≠ c.val := fun e => h.2.1 (Fin.ext e)
    have h2 : b.val ≠ c.val := fun e => h.2.2 (Fin.ext e)
    exact Fin.ext (toffoliMap_involutive h1 h2 x.val)
  right_inv x := by
    have h1 : a.val ≠ c.val := fun e => h.2.1 (Fin.ext e)
    have h2 : b.val ≠ c.val := fun e => h.2.2 (Fin.ext e)
    exact Fin.ext (toffoliMap_involutive h1 h2 x.val)

/-! ### 扩展门集与电路 -/

inductive QGateA : Type
  | H | X | Z | T | CNOT | SWAP | TOFFOLI
  deriving DecidableEq, Fintype

lemma card_QGateA : Fintype.card QGateA = 7 := by decide

def QGateA.toOld : QGateA → Option QGate
  | .H => some .H
  | .X => some .X
  | .Z => some .Z
  | .T => some .T
  | .CNOT => some .CNOT
  | .SWAP => some .SWAP
  | .TOFFOLI => none

def ofOldGate : QGate → QGateA
  | .H => .H
  | .X => .X
  | .Z => .Z
  | .T => .T
  | .CNOT => .CNOT
  | .SWAP => .SWAP

/-- 扩展指令：在 `n` 位量子寄存器上作用一个门；前两个位置 `a,b` 是旧门的位置参数，
第三个位置 `c` 仅 TOFFOLI 使用（`a,b` 为控制位，`c` 为目标位）。 -/
inductive InstrA (n : ℕ) : Type
  | gate (g : QGateA) (a b c : Fin n) : InstrA n

def evalInstrA : (n : ℕ) → InstrA n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | n, .gate g a b c =>
      match g with
      | .TOFFOLI =>
          if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then
            QC.Perm.permMatrix (toffoliEquiv n a b c h)
          else 1
      | .H => evalInstr n (.gate .H a b)
      | .X => evalInstr n (.gate .X a b)
      | .Z => evalInstr n (.gate .Z a b)
      | .T => evalInstr n (.gate .T a b)
      | .CNOT => evalInstr n (.gate .CNOT a b)
      | .SWAP => evalInstr n (.gate .SWAP a b)

lemma evalInstrA_unitary {n : ℕ} (g : InstrA n) :
    star (evalInstrA n g) * evalInstrA n g = 1 := by
  cases g with
  | gate q a b c =>
      cases q with
      | TOFFOLI =>
          simp only [evalInstrA]
          split_ifs with h
          · exact QC.Perm.permMatrix_unitary (toffoliEquiv n a b c h)
          · simp
      | H => simpa [evalInstrA] using evalInstr_unitary (n := n) (.gate .H a b)
      | X => simpa [evalInstrA] using evalInstr_unitary (n := n) (.gate .X a b)
      | Z => simpa [evalInstrA] using evalInstr_unitary (n := n) (.gate .Z a b)
      | T => simpa [evalInstrA] using evalInstr_unitary (n := n) (.gate .T a b)
      | CNOT => simpa [evalInstrA] using evalInstr_unitary (n := n) (.gate .CNOT a b)
      | SWAP => simpa [evalInstrA] using evalInstr_unitary (n := n) (.gate .SWAP a b)

def evalCircuitA (n : ℕ) : List (InstrA n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | g :: rest => evalInstrA n g * evalCircuitA n rest

lemma evalCircuitA_nil (n : ℕ) : evalCircuitA n [] = 1 := rfl

lemma evalCircuitA_cons (n : ℕ) (g : InstrA n) (rest : List (InstrA n)) :
    evalCircuitA n (g :: rest) = evalInstrA n g * evalCircuitA n rest := rfl

lemma evalCircuitA_append (n : ℕ) (l₁ l₂ : List (InstrA n)) :
    evalCircuitA n (l₁ ++ l₂) = evalCircuitA n l₁ * evalCircuitA n l₂ := by
  induction l₁ with
  | nil => simp [evalCircuitA]
  | cons g rest ih => simp [evalCircuitA, ih, Matrix.mul_assoc]

lemma evalCircuitA_unitary (n : ℕ) (C : List (InstrA n)) :
    star (evalCircuitA n C) * evalCircuitA n C = 1 := by
  induction C with
  | nil => simp [evalCircuitA]
  | cons g rest ih =>
      exact unitary_mul (evalInstrA_unitary g) ih

/-! ### 旧指令嵌入 -/

def embedInstr {n : ℕ} : Instr n → InstrA n
  | .gate g a b => .gate (ofOldGate g) a b b

lemma evalInstrA_embedInstr {n : ℕ} (i : Instr n) :
    evalInstrA n (embedInstr i) = evalInstr n i := by
  cases i with
  | gate g a b =>
      cases g <;> rfl

lemma evalCircuitA_map_embedInstr (n : ℕ) (C : List (Instr n)) :
    evalCircuitA n (C.map embedInstr) = evalCircuit n C := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
      simp [evalCircuitA, evalCircuit, evalInstrA_embedInstr, ih]

/-! ### 带辅助位的 Born 接受 -/

/-- 初态下标：`toBits w` 占低 `2|w|` 位，辅助位与输出位初态为 0。 -/
def initIndexA (w : List F4) (anc : ℕ) :
    Fin (2 ^ (2 * w.length + anc + 1)) :=
  ⟨bitsToNat (Mp.QChoice.toBits w), by
    have h := bitsToNat_lt (Mp.QChoice.toBits w)
    rw [toBits_length] at h
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma initIndexA_val_lt (w : List F4) (anc : ℕ) :
    (initIndexA w anc).val < 2 ^ (2 * w.length + anc) := by
  have h := bitsToNat_lt (Mp.QChoice.toBits w)
  rw [toBits_length] at h
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))

/-- 带 `anc` 个辅助位时，输出位（最高位，位置 `2|w|+anc`）为 1 的接受区域。 -/
def acceptSetA (n : ℕ) : Finset (Fin (2 ^ (n + 1))) := acceptSet n

/-- 带 `anc` 个辅助位的 Born 接受概率：`w` 的低 `2|w|` 位为输入，输出位为最高位。 -/
def bornAcceptA (w : List F4) (anc : ℕ)
    (C : List (InstrA (2 * w.length + anc + 1))) : ℝ :=
  ∑ y ∈ acceptSet (2 * w.length + anc),
    Complex.normSq (evalCircuitA (2 * w.length + anc + 1) C y (initIndexA w anc))

lemma bornAcceptA_nonneg (w : List F4) (anc : ℕ)
    (C : List (InstrA (2 * w.length + anc + 1))) :
    0 ≤ bornAcceptA w anc C := by
  unfold bornAcceptA
  exact Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _)

lemma bornAcceptA_le_one_of_unitary (w : List F4) (anc : ℕ)
    (C : List (InstrA (2 * w.length + anc + 1)))
    (hU : star (evalCircuitA (2 * w.length + anc + 1) C) *
      evalCircuitA (2 * w.length + anc + 1) C = 1) :
    bornAcceptA w anc C ≤ 1 := by
  rw [← col_normSq_eq_one (evalCircuitA (2 * w.length + anc + 1) C) hU
    (initIndexA w anc)]
  unfold bornAcceptA acceptSet
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun y _ _ => Complex.normSq_nonneg _)

lemma bornAcceptA_le_one (w : List F4) (anc : ℕ)
    (C : List (InstrA (2 * w.length + anc + 1))) :
    bornAcceptA w anc C ≤ 1 :=
  bornAcceptA_le_one_of_unitary w anc C (evalCircuitA_unitary _ C)

theorem bornAcceptA_mem_unit_interval (w : List F4) (anc : ℕ)
    (C : List (InstrA (2 * w.length + anc + 1))) :
    0 ≤ bornAcceptA w anc C ∧ bornAcceptA w anc C ≤ 1 :=
  ⟨bornAcceptA_nonneg w anc C, bornAcceptA_le_one w anc C⟩

lemma bornAcceptA_nil (w : List F4) (anc : ℕ) :
    bornAcceptA w anc [] = 0 := by
  unfold bornAcceptA acceptSet
  apply Finset.sum_eq_zero
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have hlt := initIndexA_val_lt w anc
  have hne : y ≠ initIndexA w anc := by
    intro h
    rw [h] at hy
    omega
  simp [evalCircuitA, Matrix.one_apply, hne]

/-- 最高位上的 `X` 门（输出位翻转）。 -/
def xInstrAt (n : ℕ) : InstrA (n + 1) :=
  .gate .X (topPos n) (topPos n) (topPos n)

lemma xInstrAt_eq_embed (n : ℕ) : xInstrAt n = embedInstr (xInstr n) := rfl

lemma evalInstrA_xInstrAt (n : ℕ) :
    evalInstrA (n + 1) (xInstrAt n) = QC.Perm.permMatrix (flipTopEquiv n) := by
  rw [xInstrAt_eq_embed, evalInstrA_embedInstr, evalInstr_xInstr_eq_perm]

lemma bornAcceptA_prepend_X (w : List F4) (anc : ℕ)
    (C : List (InstrA (2 * w.length + anc + 1))) :
    bornAcceptA w anc (xInstrAt (2 * w.length + anc) :: C) =
      1 - bornAcceptA w anc C := by
  let m := 2 * w.length + anc
  let N := m + 1
  let U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := evalCircuitA N C
  have hU : star U * U = 1 := evalCircuitA_unitary N C
  have hval : ∀ y : Fin (2 ^ N),
      (evalCircuitA N (xInstrAt m :: C)) y (initIndexA w anc)
        = U (flipTopEquiv m y) (initIndexA w anc) := by
    intro y
    rw [evalCircuitA_cons, evalInstrA_xInstrAt, permMatrix_mul_apply, flipTopEquiv_symm]
  have hnew : bornAcceptA w anc (xInstrAt m :: C)
      = ∑ y ∈ acceptSet m,
          Complex.normSq (U (flipTopEquiv m y) (initIndexA w anc)) := by
    unfold bornAcceptA
    exact Finset.sum_congr rfl (fun y _ => by rw [hval y])
  have hreindex : ∑ y ∈ acceptSet m,
        Complex.normSq (U (flipTopEquiv m y) (initIndexA w anc))
      = ∑ z ∈ rejectSet m,
          Complex.normSq (U z (initIndexA w anc)) :=
    sum_accept_flipTop m (fun z => Complex.normSq (U z (initIndexA w anc)))
  have hrejectEq : (Finset.univ.filter
        (fun y : Fin (2 ^ N) => ¬ 2 ^ m ≤ y.val)) = rejectSet m := by
    ext y
    simp [rejectSet, Nat.not_le]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (2 ^ N))) (fun y => 2 ^ m ≤ y.val)
    (fun y => Complex.normSq (U y (initIndexA w anc)))
  rw [hrejectEq, col_normSq_eq_one U hU (initIndexA w anc)] at hpart
  have hpart' : (∑ y ∈ acceptSet m,
        Complex.normSq (U y (initIndexA w anc)))
      + (∑ z ∈ rejectSet m,
        Complex.normSq (U z (initIndexA w anc))) = 1 := by
    simpa [acceptSet] using hpart
  have hold : bornAcceptA w anc C
      = ∑ y ∈ acceptSet m,
          Complex.normSq (U y (initIndexA w anc)) := by
    unfold bornAcceptA
    apply Finset.sum_congr rfl
    intro y _
    simp only [U, N, m]
  rw [hnew, hreindex, hold]
  linarith

lemma bornAcceptA_xInstr (w : List F4) (anc : ℕ) :
    bornAcceptA w anc [xInstrAt (2 * w.length + anc)] = 1 := by
  rw [show [xInstrAt (2 * w.length + anc)] =
      xInstrAt (2 * w.length + anc) :: [] from rfl,
    bornAcceptA_prepend_X, bornAcceptA_nil]
  norm_num

/-- 旧模型（无辅助位）是带辅助位模型在 `anc = 0` 时的特例。 -/
lemma bornAcceptA_embed (w : List F4)
    (C : List (Instr (2 * w.length + 1))) :
    bornAcceptA w 0 (C.map embedInstr) = bornAccept w C := by
  unfold bornAcceptA bornAccept
  have heval : evalCircuitA (2 * w.length + 0 + 1) (C.map embedInstr) =
      evalCircuit (2 * w.length + 1) C := by
    simpa using evalCircuitA_map_embedInstr (2 * w.length + 1) C
  rw [heval]
  have hinit : initIndexA w 0 = initWordIndex w := rfl
  have hset : acceptSet (2 * w.length + 0) = acceptSet (2 * w.length) := rfl
  rw [hinit, hset]

/-! ## 第 2 级：OR 电路与 Born 精确语义 -/

/-! ### 比特串与二进制展开 -/

/-- 本文件的 `bitsToNat` 与 `QC.BQPRepair.bitsToNat` 是同一个函数。 -/
lemma bitsToNat_eq_bqpRepair : bitsToNat = QC.BQPRepair.bitsToNat := by
  funext l
  induction l with
  | nil => rfl
  | cons b bs ih => simp [bitsToNat, QC.BQPRepair.bitsToNat, ih]

lemma bitsToNat_bitsOf_bqp (n : ℕ) (v : Fin (2 ^ n)) :
    bitsToNat (Mp.QChoice.bitsOf n v) = v.val := by
  rw [bitsToNat_eq_bqpRepair]
  exact QC.BQPRepair.bitsToNat_bitsOf n v

/-- `bitsToNat` 对前两个比特的展开。 -/
lemma bitsToNat_cons2 (a b : Bool) (l : List Bool) :
    bitsToNat (a :: b :: l) =
      (if a then 2 ^ (l.length + 1) else 0) + (if b then 2 ^ l.length else 0) +
        bitsToNat l := by
  simp only [bitsToNat, List.length_cons, Nat.add_assoc]

/-- `List.get` 在 cons 上的后继情形。 -/
lemma list_get_cons_succ {α : Type} (a : α) (l : List α) (n : ℕ)
    (h : n + 1 < (a :: l).length) :
    (a :: l).get ⟨n + 1, h⟩ = l.get ⟨n, by simp at h; omega⟩ := by
  simp [List.get_eq_getElem]

/-! ### `bitsToNat` 的逐位公式 -/

lemma testBit_add_mul_two_pow {e x r L : ℕ} (hx : x < 2 ^ L) (hr : r < L) :
    (e * 2 ^ L + x).testBit r = x.testBit r := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  congr 2
  have hL : 2 ^ L = 2 ^ r * 2 ^ (L - r) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hr)]
  have hpos : 0 < 2 ^ r := by positivity
  have hdiv : (e * 2 ^ L + x) / 2 ^ r = x / 2 ^ r + e * 2 ^ (L - r) := by
    rw [hL]
    rw [show e * (2 ^ r * 2 ^ (L - r)) = 2 ^ r * (e * 2 ^ (L - r)) by ring]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos]
  have hstep : (x / 2 ^ r + e * 2 ^ (L - r)) % 2 = (x / 2 ^ r) % 2 := by
    have hpow : 2 ^ (L - r) = 2 * 2 ^ (L - r - 1) := by
      have hLr : L - r = (L - r - 1) + 1 := by omega
      conv_lhs => rw [hLr]
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : e * 2 ^ (L - r) = 2 * (e * 2 ^ (L - r - 1)) := by
      rw [hpow]; ring
    rw [hmul, Nat.add_mul_mod_self_left]
  rw [hdiv, hstep]

/-- 高阶项 `e * 2^L` 在第 `L` 位的值。 -/
lemma testBit_at_mul_pow {e x L : ℕ} (hx : x < 2 ^ L) :
    (e * 2 ^ L + x).testBit L = decide (e % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : e * 2 ^ L + x = x + 2 ^ L * e := by ring
  have hdiv : (e * 2 ^ L + x) / 2 ^ L = e := by
    rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]
  rw [hdiv]

/-- 偶数位提取：`toBits w` 的偶数位（从低位起）恰为 `w` 的虚部位（逆序）。 -/
lemma testBit_even_toBits (w : List F4) {t : ℕ} (ht : t < w.length) :
    (bitsToNat (Mp.QChoice.toBits w)).testBit (2 * t) =
      F4.im (w.get ⟨w.length - 1 - t, by omega⟩) := by
  induction w generalizing t with
  | nil => simp at ht
  | cons s rest ih =>
      let L := 2 * rest.length
      let x := bitsToNat (Mp.QChoice.toBits rest)
      let e := 2 * (if F4.re s then 1 else 0) + (if F4.im s then 1 else 0)
      have hl : (Mp.QChoice.toBits rest).length = L := by
        simp [L, toBits_length]
      have hx : x < 2 ^ L := by
        have h := bitsToNat_lt (Mp.QChoice.toBits rest)
        rw [hl] at h
        exact h
      have hval : bitsToNat (Mp.QChoice.toBits (s :: rest)) = e * 2 ^ L + x := by
        have hbits : Mp.QChoice.toBits (s :: rest) =
            F4.re s :: F4.im s :: Mp.QChoice.toBits rest := rfl
        rw [hbits, bitsToNat_cons2]
        simp only [hl]
        have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        dsimp [e]
        cases hre : F4.re s <;> cases him : F4.im s <;> simp [hre, him] <;> ring
      by_cases hlast : t = rest.length
      · have ht2 : 2 * t = L := by simp [hlast, L]
        rw [ht2, hval, testBit_at_mul_pow hx]
        have hget : (s :: rest).get ⟨(s :: rest).length - 1 - t, by omega⟩ = s := by
          have hidx : (s :: rest).length - 1 - t = 0 := by simp [hlast]
          have hfin : (⟨(s :: rest).length - 1 - t, by omega⟩ : Fin (s :: rest).length) =
              ⟨0, by simp⟩ := by
            apply Fin.ext
            exact hidx
          rw [hfin]
          rfl
        rw [hget]
        have he : e % 2 = (if F4.im s then 1 else 0) := by
          dsimp [e]
          rw [Nat.add_comm, Nat.add_mul_mod_self_left]
          cases F4.im s <;> simp
        rw [he]
        cases h : F4.im s <;> simp [h]
      · have hlt : t < rest.length := by
          simp only [List.length_cons] at ht
          omega
        have htlt : 2 * t < L := by simp [L]; omega
        rw [hval, testBit_add_mul_two_pow hx htlt]
        dsimp only [x]
        rw [ih hlt]
        have hget : (s :: rest).get ⟨(s :: rest).length - 1 - t, by omega⟩ =
            rest.get ⟨rest.length - 1 - t, by omega⟩ := by
          have hfin : (⟨(s :: rest).length - 1 - t, by omega⟩ : Fin (s :: rest).length) =
              ⟨(rest.length - 1 - t) + 1, by simp; omega⟩ := by
            apply Fin.ext
            simp
            omega
          rw [hfin]
          exact list_get_cons_succ s rest (rest.length - 1 - t) (by simp; omega)
        rw [hget]

/-- 偶数位是否有 1 等价于某个符号的虚部为真。 -/
lemma exists_testBit_even_toBits_iff (w : List F4) :
    (∃ t < w.length, (bitsToNat (Mp.QChoice.toBits w)).testBit (2 * t) = true) ↔
      ∃ s ∈ w, F4.im s = true := by
  constructor
  · rintro ⟨t, ht, hbit⟩
    rw [testBit_even_toBits w ht] at hbit
    exact ⟨w.get ⟨w.length - 1 - t, by omega⟩, List.get_mem _ _, hbit⟩
  · rintro ⟨s, hs, him⟩
    rw [List.mem_iff_get] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    refine ⟨w.length - 1 - i, by omega, ?_⟩
    rw [testBit_even_toBits w (by omega)]
    have hfin : (⟨w.length - 1 - (w.length - 1 - i), by omega⟩ : Fin w.length) = i := by
      apply Fin.ext
      simp
      omega
    rw [hfin]
    exact him

/-! ### 辅助位多项式与 OR 电路定义 -/

/-- OR 族使用的辅助位多项式：`anc m = 1 * (m+1)^1 = m+1`（由编译码决定）。 -/
abbrev orAnc (m : ℕ) : ℕ := 1 * (m + 1) ^ 1

/-- OR 族的量子位数减一：`N - 1 = m + anc m = 2m+1`。 -/
abbrev orNq (m : ℕ) : ℕ := m + orAnc m

lemma orAnc_eq (m : ℕ) : orAnc m = m + 1 := by
  unfold orAnc
  simp

lemma orNq_eq (m : ℕ) : orNq m = 2 * m + 1 := by
  unfold orNq
  rw [orAnc_eq]
  ring

/-- 第 `j` 个 token 位（`toBits w` 的偶数位）。 -/
def orTokPos (m j : ℕ) (hj : j < m / 2) : Fin (orNq m + 1) :=
  ⟨2 * j, by
    have h := orNq_eq m
    have h2 : 2 * (m / 2) ≤ m := by have := Nat.div_add_mod m 2; omega
    omega⟩

/-- 第 `j` 个累加辅助位 `a_j`（位置 `m+1+j`）。 -/
def orCurPos (m j : ℕ) (hj : j < m / 2) : Fin (orNq m + 1) :=
  ⟨m + 1 + j, by
    have h := orNq_eq m
    have h2 : 2 * (m / 2) ≤ m := by have := Nat.div_add_mod m 2; omega
    have hm : m / 2 ≤ m := by omega
    omega⟩

/-- 前驱位置：`j = 0` 时为零辅助位 `m`，否则为 `a_{j-1}` 的位置 `m+j`。 -/
def orPrevPos (m j : ℕ) (hj : j < m / 2) : Fin (orNq m + 1) :=
  ⟨if j = 0 then m else m + j, by
    have h := orNq_eq m
    have h2 : 2 * (m / 2) ≤ m := by have := Nat.div_add_mod m 2; omega
    have hm : m / 2 ≤ m := by omega
    split_ifs with h0
    · omega
    · omega⟩

/-- 一轮 OR 递推的三条物理门：`CNOT(prev, cur)`、`CNOT(tok, cur)`、`TOFFOLI(prev, tok, cur)`。 -/
def orLoopStep (m j : ℕ) (hj : j < m / 2) : List (InstrA (orNq m + 1)) :=
  [ InstrA.gate .CNOT (orPrevPos m j hj) (orCurPos m j hj) (orCurPos m j hj),
    InstrA.gate .CNOT (orTokPos m j hj) (orCurPos m j hj) (orCurPos m j hj),
    InstrA.gate .TOFFOLI (orPrevPos m j hj) (orTokPos m j hj) (orCurPos m j hj) ]

/-- 前 `t` 轮 OR 递推（`t ≤ m/2`）。 -/
def orLoops (m : ℕ) : (t : ℕ) → t ≤ m / 2 → List (InstrA (orNq m + 1))
  | 0, _ => []
  | t + 1, ht =>
      orLoops m t (by omega) ++ orLoopStep m t (by omega)

/-- 收尾门：把最后一个累加位送到输出位（最高位）。 -/
def orEpilogue (m : ℕ) (h : 0 < m / 2) : List (InstrA (orNq m + 1)) :=
  [InstrA.gate .CNOT (orCurPos m (m / 2 - 1) (by omega))
    (topPos (orNq m)) (topPos (orNq m))]

/-- OR 电路的物理顺序门表。 -/
def orPhysSteps (m : ℕ) : List (InstrA (orNq m + 1)) :=
  orLoops m (m / 2) (Nat.le_refl _) ++
    (if h : 0 < m / 2 then orEpilogue m h else [])

/-- OR 电路族（按矩阵乘积顺序，即物理顺序的逆序）。 -/
def orFamily (m : ℕ) : List (InstrA (orNq m + 1)) :=
  (orPhysSteps m).reverse

/-! ### 置换语义 -/

/-- 单条指令对应的置换（CNOT/TOFFOLI 为实际置换，其余门占位为恒等）。 -/
def instrPerm (N : ℕ) : InstrA N → Equiv.Perm (Fin (2 ^ N))
  | .gate .CNOT a b _ => if h : a ≠ b then cnotEquiv N a b h else Equiv.refl _
  | .gate .TOFFOLI a b c =>
      if h : a ≠ b ∧ a ≠ c ∧ b ≠ c then toffoliEquiv N a b c h else Equiv.refl _
  | _ => Equiv.refl _

def permOfPhys (N : ℕ) : List (InstrA N) → Equiv.Perm (Fin (2 ^ N))
  | [] => Equiv.refl _
  | g :: rest => permOfPhys N rest * instrPerm N g

lemma permOfPhys_cons_apply (N : ℕ) (g : InstrA N) (rest : List (InstrA N))
    (x : Fin (2 ^ N)) :
    permOfPhys N (g :: rest) x = permOfPhys N rest (instrPerm N g x) := by
  simp [permOfPhys, Equiv.Perm.mul_apply]

lemma permOfPhys_append (N : ℕ) (l₁ l₂ : List (InstrA N)) :
    permOfPhys N (l₁ ++ l₂) = permOfPhys N l₂ * permOfPhys N l₁ := by
  induction l₁ with
  | nil =>
      rw [List.nil_append, permOfPhys, ← Equiv.Perm.one_def]
      exact (_root_.mul_one (permOfPhys N l₂)).symm
  | cons g rest ih =>
      simp only [List.cons_append, permOfPhys, ih]
      rw [mul_assoc]

lemma permMatrix_mulA {α : Type} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) :
    QC.Perm.permMatrix σ * QC.Perm.permMatrix τ = QC.Perm.permMatrix (σ * τ) := by
  ext i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp [QC.Perm.permMatrix, Equiv.Perm.mul_apply]
  · intro x _ hx
    simp [QC.Perm.permMatrix, hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma evalInstrA_CNOT_eq (N : ℕ) (a b c : Fin N) :
    evalInstrA N (.gate .CNOT a b c) =
      QC.Perm.permMatrix (instrPerm N (.gate .CNOT a b c)) := by
  unfold evalInstrA instrPerm
  by_cases h : a = b
  · simp [evalInstr, h, permMatrix_refl]
  · simp [evalInstr, h]

lemma evalInstrA_TOFFOLI_eq (N : ℕ) (a b c : Fin N) :
    evalInstrA N (.gate .TOFFOLI a b c) =
      QC.Perm.permMatrix (instrPerm N (.gate .TOFFOLI a b c)) := by
  unfold evalInstrA instrPerm
  by_cases h : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · simp [h]
  · simp [h, permMatrix_refl]

/-- “可逆门”指令：CNOT 或 TOFFOLI。 -/
def IsRevInstr {N : ℕ} (g : InstrA N) : Prop :=
  (∃ a b c, g = .gate .CNOT a b c) ∨ (∃ a b c, g = .gate .TOFFOLI a b c)

lemma evalInstrA_eq_perm_of_isRev {N : ℕ} {g : InstrA N} (hg : IsRevInstr g) :
    evalInstrA N g = QC.Perm.permMatrix (instrPerm N g) := by
  rcases hg with ⟨a, b, c, rfl⟩ | ⟨a, b, c, rfl⟩
  · exact evalInstrA_CNOT_eq N a b c
  · exact evalInstrA_TOFFOLI_eq N a b c

/-- 全由可逆门构成的电路，其矩阵是 `permOfPhys` 的置换矩阵。 -/
lemma evalCircuitA_reverse_eq_permMatrix (N : ℕ) (L : List (InstrA N))
    (hL : ∀ g ∈ L, IsRevInstr g) :
    evalCircuitA N L.reverse = QC.Perm.permMatrix (permOfPhys N L) := by
  induction L with
  | nil =>
      simp [evalCircuitA, permOfPhys, permMatrix_refl]
  | cons g rest ih =>
      have hrest : ∀ x ∈ rest, IsRevInstr x :=
        fun x hx => hL x (List.mem_cons_of_mem g hx)
      have hg : IsRevInstr g := hL g (List.mem_cons_self ..)
      rw [List.reverse_cons, evalCircuitA_append]
      simp only [evalCircuitA_cons, evalCircuitA_nil, Matrix.mul_one]
      rw [ih hrest, evalInstrA_eq_perm_of_isRev hg, permMatrix_mulA]
      rfl

/-- 物理门表只含可逆门。 -/
lemma orPhysSteps_rev (m : ℕ) : ∀ g ∈ orPhysSteps m, IsRevInstr g := by
  -- 先对 `orLoops` 归纳
  have hLoops : ∀ (t : ℕ) (ht : t ≤ m / 2) (g : InstrA (orNq m + 1)),
      g ∈ orLoops m t ht → IsRevInstr g := by
    intro t
    induction t with
    | zero =>
        intro ht g hg
        simp [orLoops] at hg
    | succ t ih =>
        intro ht g hg
        simp only [orLoops, List.mem_append] at hg
        rcases hg with hg | hg
        · exact ih (by omega) g hg
        · simp only [orLoopStep, List.mem_cons, List.mem_singleton, List.not_mem_nil,
            or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact Or.inl ⟨_, _, _, rfl⟩
          · exact Or.inl ⟨_, _, _, rfl⟩
          · exact Or.inr ⟨_, _, _, rfl⟩
  intro g hg
  simp only [orPhysSteps, List.mem_append] at hg
  rcases hg with hg | hg
  · exact hLoops (m / 2) (Nat.le_refl _) g hg
  · split_ifs at hg with h
    · simp only [orEpilogue, List.mem_cons, List.mem_singleton, List.not_mem_nil,
        or_false] at hg
      rcases hg with rfl
      exact Or.inl ⟨_, _, _, rfl⟩
    · simp at hg

lemma evalCircuitA_orFamily (m : ℕ) :
    evalCircuitA (orNq m + 1) (orFamily m) =
      QC.Perm.permMatrix (permOfPhys (orNq m + 1) (orPhysSteps m)) :=
  evalCircuitA_reverse_eq_permMatrix (orNq m + 1) (orPhysSteps m) (orPhysSteps_rev m)

/-! ### OR 精确语义 -/

/-- 布尔前缀 OR：`bitOrUpTo x i = b_0 ∨ ... ∨ b_i`，其中 `b_j = x` 的第 `2j` 位。 -/
def bitOrUpTo (x : ℕ) : ℕ → Bool
  | 0 => x.testBit 0
  | i + 1 => bitOrUpTo x i || x.testBit (2 * (i + 1))

lemma bitOrUpTo_zero (x : ℕ) : bitOrUpTo x 0 = x.testBit 0 := rfl

lemma bitOrUpTo_succ (x i : ℕ) :
    bitOrUpTo x (i + 1) = (bitOrUpTo x i || x.testBit (2 * (i + 1))) := rfl

lemma bitOrUpTo_eq_true_iff (x i : ℕ) :
    bitOrUpTo x i = true ↔ ∃ t ≤ i, x.testBit (2 * t) = true := by
  induction i with
  | zero => simp [bitOrUpTo]
  | succ i ih =>
      rw [bitOrUpTo_succ, Bool.or_eq_true, ih]
      constructor
      · rintro (⟨t, ht, hb⟩ | hb)
        · exact ⟨t, by omega, hb⟩
        · exact ⟨i + 1, by omega, hb⟩
      · rintro ⟨t, ht, hb⟩
        by_cases hti : t ≤ i
        · exact Or.inl ⟨t, hti, hb⟩
        · have ht' : t = i + 1 := by omega
          subst ht'
          exact Or.inr hb

lemma two_mul_div_two (k : ℕ) : (2 * k) / 2 = k :=
  Nat.mul_div_right k (m := 2) (by decide)

/-! ### CNOT 的逐位作用 -/

lemma testBit_cnotMap_of_ne {i j x p : ℕ} (hp : p ≠ j) :
    (cnotMap i j x).testBit p = x.testBit p := by
  unfold cnotMap
  by_cases h : x.testBit i = true
  · rw [if_pos h]
    exact testBit_flipBit_of_ne hp
  · rw [if_neg h]

lemma testBit_cnotMap_target {i j x : ℕ} :
    (cnotMap i j x).testBit j = (x.testBit j ^^ x.testBit i) := by
  unfold cnotMap
  by_cases h : x.testBit i = true
  · rw [if_pos h, testBit_flipBit_self, h]
    simp
  · rw [if_neg h]
    have h' : x.testBit i = false := by simpa using h
    rw [h']; simp

/-- 一轮 OR 递推在数上的作用（物理顺序：CNOT(prev→cur), CNOT(tok→cur), TOFFOLI(prev,tok→cur)）。 -/
def orApplyStep (m t x : ℕ) : ℕ :=
  let prev := if t = 0 then m else m + t
  let cur := m + 1 + t
  let tok := 2 * t
  toffoliMap prev tok cur (cnotMap tok cur (cnotMap prev cur x))

lemma orApplyStep_other {m t x p : ℕ} (hp : p ≠ m + 1 + t) :
    (orApplyStep m t x).testBit p = x.testBit p := by
  unfold orApplyStep
  dsimp only
  rw [toffoliMap_testBit_of_ne (t := m + 1 + t) hp]
  rw [testBit_cnotMap_of_ne (i := 2 * t) (j := m + 1 + t) hp]
  rw [testBit_cnotMap_of_ne (i := if t = 0 then m else m + t) (j := m + 1 + t) hp]

/-- 三条门作用在目标位 `c` 上的公式。 -/
lemma apply3_target {p q c x : ℕ} (hpc : p ≠ c) (hqc : q ≠ c) :
    (toffoliMap p q c (cnotMap q c (cnotMap p c x))).testBit c =
      ((x.testBit c ^^ x.testBit p ^^ x.testBit q) ^^
        (x.testBit p && x.testBit q)) := by
  rw [toffoliMap_target]
  have h1 : (cnotMap q c (cnotMap p c x)).testBit p = x.testBit p := by
    rw [testBit_cnotMap_of_ne (i := q) (j := c) hpc]
    rw [testBit_cnotMap_of_ne (i := p) (j := c) hpc]
  have h2 : (cnotMap q c (cnotMap p c x)).testBit q = x.testBit q := by
    rw [cnotMap_control (i := q) (j := c) hqc]
    rw [testBit_cnotMap_of_ne (i := p) (j := c) hqc]
  have h3 : (cnotMap q c (cnotMap p c x)).testBit c =
      ((x.testBit c ^^ x.testBit p) ^^ x.testBit q) := by
    rw [testBit_cnotMap_target (i := q) (j := c)]
    rw [testBit_cnotMap_target (i := p) (j := c)]
    rw [testBit_cnotMap_of_ne (i := p) (j := c) hqc]
  rw [h1, h2, h3]

lemma orApplyStep_cur {m t x : ℕ}
    (hpc : (if t = 0 then m else m + t) ≠ m + 1 + t)
    (hqc : 2 * t ≠ m + 1 + t) :
    (orApplyStep m t x).testBit (m + 1 + t) =
      ((x.testBit (m + 1 + t) ^^ x.testBit (if t = 0 then m else m + t) ^^
        x.testBit (2 * t)) ^^
        (x.testBit (if t = 0 then m else m + t) && x.testBit (2 * t))) := by
  unfold orApplyStep
  dsimp only
  exact apply3_target (p := if t = 0 then m else m + t) (q := 2 * t)
    (c := m + 1 + t) (x := x) hpc hqc

lemma bool_xor_and_or (a b : Bool) : ((a ^^ b) ^^ (a && b)) = (a || b) := by
  cases a <;> cases b <;> rfl

/-! ### OR 递推不变量 -/

/-- 在 `m = 2k` 的寄存器上的 OR 递推不变量：前 `t` 轮已经算好 `a_0..a_{t-1}`。 -/
def OrInv (k : ℕ) (x0 x : ℕ) (t : ℕ) : Prop :=
  (∀ i < k, x.testBit (2 * i) = x0.testBit (2 * i)) ∧
  (∀ i < k, x.testBit (2 * k + 1 + i) =
      (if i < t then bitOrUpTo x0 i else false)) ∧
  (x.testBit (2 * k) = false) ∧
  (x.testBit (orNq (2 * k)) = false)

/-- 每轮作用后的迭代状态。 -/
def orIterate (k : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 => orApplyStep (2 * k) t (orIterate k x t)

lemma OrInv_zero_of_lt {k x0 : ℕ} (hx : x0 < 2 ^ (2 * k)) :
    OrInv k x0 x0 0 := by
  have hfalse : ∀ r, 2 * k ≤ r → x0.testBit r = false := by
    intro r hr
    exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hr))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _; rfl
  · intro i _
    rw [hfalse (2 * k + 1 + i) (by omega)]
    simp
  · exact hfalse (2 * k) (Nat.le_refl _)
  · rw [orNq_eq]
    exact hfalse (2 * (2 * k) + 1) (by omega)

lemma OrInv_step {k x0 x t : ℕ} (ht : t < k) (h : OrInv k x0 x t) :
    OrInv k x0 (orApplyStep (2 * k) t x) (t + 1) := by
  have hpc : (if t = 0 then 2 * k else 2 * k + t) ≠ 2 * k + 1 + t := by
    split_ifs <;> omega
  have hqc : 2 * t ≠ 2 * k + 1 + t := by omega
  have hcur_false : x.testBit (2 * k + 1 + t) = false := by
    rw [h.2.1 t ht]; simp
  have hprev : x.testBit (if t = 0 then 2 * k else 2 * k + t) =
      (if t = 0 then false else bitOrUpTo x0 (t - 1)) := by
    split_ifs with h0
    · exact h.2.2.1
    · have hlt : t - 1 < k := by omega
      have hlt' : t - 1 < t := by omega
      rw [show 2 * k + t = 2 * k + 1 + (t - 1) by omega, h.2.1 (t - 1) hlt]
      simp [hlt']
  have htok : x.testBit (2 * t) = x0.testBit (2 * t) := h.1 t ht
  have hbit : (orApplyStep (2 * k) t x).testBit (2 * k + 1 + t) =
      ((if t = 0 then false else bitOrUpTo x0 (t - 1)) || x0.testBit (2 * t)) := by
    rw [orApplyStep_cur hpc hqc, hcur_false, hprev, htok]
    rw [show ((false ^^ (if t = 0 then false else bitOrUpTo x0 (t - 1)) ^^
        x0.testBit (2 * t)) ^^
        ((if t = 0 then false else bitOrUpTo x0 (t - 1)) && x0.testBit (2 * t))) =
        (((if t = 0 then false else bitOrUpTo x0 (t - 1)) ^^ x0.testBit (2 * t)) ^^
          ((if t = 0 then false else bitOrUpTo x0 (t - 1)) && x0.testBit (2 * t))) by
      simp]
    exact bool_xor_and_or _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [orApplyStep_other (m := 2 * k) (t := t) (p := 2 * i) (by omega)]
    exact h.1 i hi
  · intro i hi
    by_cases hit : i = t
    · subst hit
      rw [hbit]
      by_cases h0 : i = 0
      · subst h0
        simp [bitOrUpTo]
      · have hlt : i - 1 < i := by omega
        have hif : (if i = 0 then false else bitOrUpTo x0 (i - 1)) =
            bitOrUpTo x0 (i - 1) := by simp [h0]
        rw [hif]
        have hstep : bitOrUpTo x0 i =
            (bitOrUpTo x0 (i - 1) || x0.testBit (2 * i)) := by
          have hi : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi]
          rw [bitOrUpTo_succ]
          have h2 : 2 * ((i - 1) + 1) = 2 * i := by omega
          rw [h2]
        rw [hstep]
        simp
    · have hne : i ≠ t := hit
      have hne_pos : 2 * k + 1 + i ≠ 2 * k + 1 + t := by omega
      rw [orApplyStep_other hne_pos, h.2.1 i hi]
      by_cases hlt : i < t
      · have hlt1 : i < t + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬ i < t + 1 := by omega
        simp [hlt, hlt1]
  · rw [orApplyStep_other (m := 2 * k) (t := t) (p := 2 * k) (by omega)]
    exact h.2.2.1
  · have hnq : orNq (2 * k) = 2 * (2 * k) + 1 := orNq_eq _
    have hne : orNq (2 * k) ≠ 2 * k + 1 + t := by rw [hnq]; omega
    rw [orApplyStep_other hne]
    exact h.2.2.2

lemma orInv_iterate {k x0 : ℕ} (hx : x0 < 2 ^ (2 * k)) :
    ∀ t ≤ k, OrInv k x0 (orIterate k x0 t) t := by
  intro t
  induction t with
  | zero => intro _; exact OrInv_zero_of_lt hx
  | succ t ih =>
      intro ht
      exact OrInv_step (by omega : t < k) (ih (by omega))

/-! ### 物理门表与置换的对应 -/

lemma permOfPhys_single_apply (N : ℕ) (g : InstrA N) (x : Fin (2 ^ N)) :
    permOfPhys N [g] x = instrPerm N g x := by
  simp [permOfPhys, Equiv.Perm.mul_apply]

lemma permOfPhys_cons3_apply (N : ℕ) (g₁ g₂ g₃ : InstrA N) (x : Fin (2 ^ N)) :
    permOfPhys N [g₁, g₂, g₃] x =
      instrPerm N g₃ (instrPerm N g₂ (instrPerm N g₁ x)) := by
  simp [permOfPhys, Equiv.Perm.mul_apply]

lemma instrPerm_CNOT_apply (N : ℕ) (a b c : Fin N) (h : a ≠ b) (x : Fin (2 ^ N)) :
    instrPerm N (.gate .CNOT a b c) x = cnotEquiv N a b h x := by
  simp [instrPerm, h]

lemma instrPerm_TOFFOLI_apply (N : ℕ) (a b c : Fin N)
    (h : a ≠ b ∧ a ≠ c ∧ b ≠ c) (x : Fin (2 ^ N)) :
    instrPerm N (.gate .TOFFOLI a b c) x = toffoliEquiv N a b c h x := by
  simp [instrPerm, h]

lemma permOfPhys_orLoopStep_val (k t : ℕ) (ht : t < k)
    (x : Fin (2 ^ (orNq (2 * k) + 1))) :
    (permOfPhys (orNq (2 * k) + 1)
        (orLoopStep (2 * k) t (by rw [two_mul_div_two]; exact ht)) x).val =
      orApplyStep (2 * k) t x.val := by
  have ht' : t < (2 * k) / 2 := by rw [two_mul_div_two]; exact ht
  have hpc : (orPrevPos (2 * k) t ht') ≠ (orCurPos (2 * k) t ht') := by
    intro h
    have hv := congrArg Fin.val h
    simp only [orPrevPos, orCurPos] at hv
    split_ifs at hv <;> omega
  have htc : (orTokPos (2 * k) t ht') ≠ (orCurPos (2 * k) t ht') := by
    intro h
    have hv := congrArg Fin.val h
    simp only [orTokPos, orCurPos] at hv
    omega
  have hpt : (orPrevPos (2 * k) t ht') ≠ (orTokPos (2 * k) t ht') := by
    intro h
    have hv := congrArg Fin.val h
    simp only [orPrevPos, orTokPos] at hv
    split_ifs at hv <;> omega
  have htof : (orPrevPos (2 * k) t ht') ≠ (orTokPos (2 * k) t ht') ∧
      (orPrevPos (2 * k) t ht') ≠ (orCurPos (2 * k) t ht') ∧
      (orTokPos (2 * k) t ht') ≠ (orCurPos (2 * k) t ht') := ⟨hpt, hpc, htc⟩
  rw [show orLoopStep (2 * k) t ht' =
      [InstrA.gate .CNOT (orPrevPos (2 * k) t ht') (orCurPos (2 * k) t ht')
          (orCurPos (2 * k) t ht'),
        InstrA.gate .CNOT (orTokPos (2 * k) t ht') (orCurPos (2 * k) t ht')
          (orCurPos (2 * k) t ht'),
        InstrA.gate .TOFFOLI (orPrevPos (2 * k) t ht') (orTokPos (2 * k) t ht')
          (orCurPos (2 * k) t ht')] from rfl]
  rw [permOfPhys_cons3_apply]
  rw [instrPerm_TOFFOLI_apply (N := orNq (2 * k) + 1) (h := htof)]
  rw [instrPerm_CNOT_apply (N := orNq (2 * k) + 1) (h := htc)]
  rw [instrPerm_CNOT_apply (N := orNq (2 * k) + 1) (h := hpc)]
  simp only [toffoliEquiv, cnotEquiv, orPrevPos, orCurPos, orTokPos, orApplyStep]
  rfl

lemma permOfPhys_orLoops_val (k : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ (2 * k) / 2) (x : Fin (2 ^ (orNq (2 * k) + 1))),
      (permOfPhys (orNq (2 * k) + 1) (orLoops (2 * k) t ht) x).val =
        orIterate k x.val t := by
  intro t
  induction t with
  | zero =>
      intro ht x
      simp [orLoops, orIterate, permOfPhys]
  | succ t ih =>
      intro ht x
      have hk : (2 * k) / 2 = k := two_mul_div_two k
      have ht_lt : t < k := by omega
      have ht_le : t ≤ (2 * k) / 2 := by omega
      simp only [orLoops]
      rw [permOfPhys_append]
      rw [Equiv.Perm.mul_apply]
      set y : Fin (2 ^ (orNq (2 * k) + 1)) :=
        permOfPhys (orNq (2 * k) + 1) (orLoops (2 * k) t (by omega)) x with hy
      rw [permOfPhys_orLoopStep_val k t ht_lt y]
      rw [orIterate]
      congr 1
      rw [hy]
      exact ih ht_le x

/-! ### OR 族的精确接受概率 -/

lemma bitOrUpTo_last_iff (w : List F4) :
    bitOrUpTo (bitsToNat (Mp.QChoice.toBits w)) (w.length - 1) = true ↔
      ∃ s ∈ w, F4.im s = true := by
  rw [bitOrUpTo_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hb⟩
    by_cases hw : w.length = 0
    · have hw' : w = [] := List.length_eq_zero_iff.mp hw
      subst hw'
      have ht0 : t = 0 := by omega
      subst ht0
      simp [bitsToNat, Mp.QChoice.toBits] at hb
    · exact (exists_testBit_even_toBits_iff w).mp ⟨t, by omega, hb⟩
  · intro h
    obtain ⟨t, ht, hb⟩ := (exists_testBit_even_toBits_iff w).mpr h
    exact ⟨t, by omega, hb⟩

lemma permOfPhys_orEpilogue_testBit (k : ℕ) (h : 0 < (2 * k) / 2)
    (z : Fin (2 ^ (orNq (2 * k) + 1))) :
    (permOfPhys (orNq (2 * k) + 1) (orEpilogue (2 * k) h) z).val.testBit (orNq (2 * k)) =
      (z.val.testBit (orNq (2 * k)) ^^ z.val.testBit (2 * k + 1 + (k - 1))) := by
  have hcurval : 2 * k + 1 + ((2 * k) / 2 - 1) = 2 * k + 1 + (k - 1) := by
    rw [two_mul_div_two]
  have hepi : orEpilogue (2 * k) h =
      [InstrA.gate .CNOT
        (orCurPos (2 * k) ((2 * k) / 2 - 1) (by omega))
        (topPos (orNq (2 * k))) (topPos (orNq (2 * k)))] := rfl
  rw [hepi, permOfPhys_single_apply]
  have hne : orCurPos (2 * k) ((2 * k) / 2 - 1) (by omega) ≠
      topPos (orNq (2 * k)) := by
    intro h₁
    have hv := congrArg Fin.val h₁
    simp only [orCurPos, topPos] at hv
    rw [hcurval] at hv
    have hnq := orNq_eq (2 * k)
    omega
  rw [instrPerm_CNOT_apply (N := orNq (2 * k) + 1) (h := hne)]
  have hval : (cnotEquiv (orNq (2 * k) + 1)
      (orCurPos (2 * k) ((2 * k) / 2 - 1) (by omega))
      (topPos (orNq (2 * k))) hne z).val =
      cnotMap (2 * k + 1 + (k - 1)) (orNq (2 * k)) z.val := by
    simp [cnotEquiv, orCurPos, topPos, hcurval]
  rw [hval, testBit_cnotMap_target]

lemma ge_two_pow_iff_testBit {n : ℕ} (y : Fin (2 ^ (n + 1))) :
    2 ^ n ≤ y.val ↔ y.val.testBit n = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ n := by positivity
  have hdivlt : y.val / 2 ^ n < 2 := by
    rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm, ← Nat.pow_succ]
    exact y.isLt
  have hq1 : y.val / 2 ^ n = 1 ↔ 2 ^ n ≤ y.val := by
    have h := Nat.le_div_iff_mul_le (x := 1) (y := y.val) (k := 2 ^ n) hpos
    have h' : 1 ≤ y.val / 2 ^ n ↔ 2 ^ n ≤ y.val := by simpa using h
    constructor
    · intro hq; exact h'.mp (by omega)
    · intro hge; have := h'.mpr hge; omega
  rw [Nat.mod_eq_of_lt hdivlt]
  constructor
  · intro hge
    have hq := hq1.mpr hge
    simp [hq]
  · intro hdec
    exact hq1.mp (of_decide_eq_true hdec)

lemma permOfPhys_orPhysSteps_testBit (k : ℕ) (x : Fin (2 ^ (orNq (2 * k) + 1)))
    (hx : x.val < 2 ^ (2 * k)) :
    (permOfPhys (orNq (2 * k) + 1) (orPhysSteps (2 * k)) x).val.testBit (orNq (2 * k)) =
      bitOrUpTo x.val (k - 1) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hx1 : x.val < 1 := by simpa using hx
    have hx0 : x.val = 0 := by omega
    simp [orPhysSteps, orLoops, permOfPhys, bitOrUpTo, orNq, orAnc, hx0]
  · have hk' : 0 < (2 * k) / 2 := by rw [two_mul_div_two]; exact hk
    have hsteps : orPhysSteps (2 * k) =
        orLoops (2 * k) ((2 * k) / 2) (Nat.le_refl _) ++ orEpilogue (2 * k) hk' := by
      unfold orPhysSteps
      rw [dif_pos hk']
    rw [hsteps, permOfPhys_append]
    set z : Fin (2 ^ (orNq (2 * k) + 1)) :=
      permOfPhys (orNq (2 * k) + 1) (orLoops (2 * k) ((2 * k) / 2) (Nat.le_refl _)) x with hz
    have hzval : z.val = orIterate k x.val ((2 * k) / 2) := by
      rw [hz]
      exact permOfPhys_orLoops_val k ((2 * k) / 2) (Nat.le_refl _) x
    have hzval' : z.val = orIterate k x.val k := by
      rw [hzval, two_mul_div_two]
    have hinv : OrInv k x.val z.val k := by
      rw [hzval']
      exact orInv_iterate hx k (Nat.le_refl _)
    change (permOfPhys (orNq (2 * k) + 1) (orEpilogue (2 * k) hk') z).val.testBit
      (orNq (2 * k)) = bitOrUpTo x.val (k - 1)
    rw [permOfPhys_orEpilogue_testBit k hk' z]
    have hzout : z.val.testBit (orNq (2 * k)) = false := hinv.2.2.2
    have hzcur : z.val.testBit (2 * k + 1 + (k - 1)) = bitOrUpTo x.val (k - 1) := by
      rw [hinv.2.1 (k - 1) (by omega)]
      simp [show k - 1 < k by omega]
    rw [hzout, hzcur]
    simp

/-- 置换矩阵在固定输出位上的 Born 接受概率。 -/
lemma bornAcceptA_eq_perm (w : List F4) (anc : ℕ)
    {C : List (InstrA (2 * w.length + anc + 1))}
    {σ : Equiv.Perm (Fin (2 ^ (2 * w.length + anc + 1)))}
    (hC : evalCircuitA (2 * w.length + anc + 1) C = QC.Perm.permMatrix σ) :
    bornAcceptA w anc C =
      if 2 ^ (2 * w.length + anc) ≤ (σ (initIndexA w anc)).val then (1 : ℝ) else 0 := by
  unfold bornAcceptA
  rw [hC]
  have hterm : ∀ y : Fin (2 ^ (2 * w.length + anc + 1)),
      Complex.normSq (QC.Perm.permMatrix σ y (initIndexA w anc)) =
        if y = σ (initIndexA w anc) then (1 : ℝ) else 0 := by
    intro y
    rw [QC.Perm.permMatrix]
    by_cases h : y = σ (initIndexA w anc)
    · simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl (fun y _ => hterm y)]
  by_cases hmem : σ (initIndexA w anc) ∈ acceptSet (2 * w.length + anc)
  · rw [if_pos (by simpa [acceptSet] using hmem)]
    rw [Finset.sum_eq_single (σ (initIndexA w anc))]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg (by intro hge; exact hmem (by simpa [acceptSet] using hge))]
    apply Finset.sum_eq_zero
    intro y hy
    have hyne : y ≠ σ (initIndexA w anc) := fun e => hmem (e ▸ hy)
    simp [hyne]

/-- **OR 族精确计算 token 位 OR**：对齐时接受概率恰为 `ContainsImTrueAligned` 的指示。 -/
theorem bornAcceptA_orFamily (w : List F4) :
    bornAcceptA w (orAnc (2 * w.length)) (orFamily (2 * w.length)) =
      if (∃ s ∈ w, F4.im s = true) then (1 : ℝ) else 0 := by
  have hC := evalCircuitA_orFamily (2 * w.length)
  have h := bornAcceptA_eq_perm (w := w) (anc := orAnc (2 * w.length))
    (C := orFamily (2 * w.length))
    (σ := permOfPhys (orNq (2 * w.length) + 1) (orPhysSteps (2 * w.length))) hC
  let σ : Equiv.Perm (Fin (2 ^ (2 * w.length + orAnc (2 * w.length) + 1))) :=
    permOfPhys (orNq (2 * w.length) + 1) (orPhysSteps (2 * w.length))
  let y : Fin (2 ^ (2 * w.length + orAnc (2 * w.length) + 1)) :=
    σ (initIndexA w (orAnc (2 * w.length)))
  have hxlt : (initIndexA w (orAnc (2 * w.length))).val < 2 ^ (2 * w.length) := by
    have hb := bitsToNat_lt (Mp.QChoice.toBits w)
    rw [toBits_length] at hb
    exact hb
  have hybit : y.val.testBit (orNq (2 * w.length)) = bitOrUpTo
      (bitsToNat (Mp.QChoice.toBits w)) (w.length - 1) := by
    dsimp only [y, σ]
    exact permOfPhys_orPhysSteps_testBit (w.length)
      (initIndexA w (orAnc (2 * w.length))) hxlt
  have htarget : (2 ^ (2 * w.length + orAnc (2 * w.length)) ≤ y.val) ↔
      (∃ s ∈ w, F4.im s = true) := by
    have h1 : (2 ^ (2 * w.length + orAnc (2 * w.length)) ≤ y.val) ↔
        y.val.testBit (2 * w.length + orAnc (2 * w.length)) = true :=
      ge_two_pow_iff_testBit y
    have h1' : (2 ^ (2 * w.length + orAnc (2 * w.length)) ≤ y.val) ↔
        y.val.testBit (orNq (2 * w.length)) = true := by
      simpa [orNq] using h1
    rw [h1', hybit]
    exact bitOrUpTo_last_iff w
  rw [h]
  change (if 2 ^ (2 * w.length + orAnc (2 * w.length)) ≤ y.val then (1 : ℝ) else 0) =
    if (∃ s ∈ w, F4.im s = true) then (1 : ℝ) else 0
  by_cases hL : ∃ s ∈ w, F4.im s = true
  · rw [if_pos (htarget.mpr hL), if_pos hL]
  · rw [if_neg (fun hh => hL (htarget.mp hh)), if_neg hL]

/-- 对齐域上的形式：接受概率恰为 `ContainsImTrueAligned` 的指示。 -/
theorem bornAcceptA_orFamily_aligned (w : List F4) (hal : IsSymbolAligned w) :
    bornAcceptA w (orAnc (2 * w.length)) (orFamily (2 * w.length)) =
      if Mp.QChoice.ContainsImTrueAligned w then (1 : ℝ) else 0 := by
  classical
  rw [bornAcceptA_orFamily]
  have hiff : (∃ s ∈ w, F4.im s = true) ↔ Mp.QChoice.ContainsImTrueAligned w := by
    constructor
    · intro h; exact ⟨hal, h⟩
    · intro h; exact h.2
  by_cases h : Mp.QChoice.ContainsImTrueAligned w
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h]

/-! ## 第 3 级：带辅助位的编译码、`BQP_atm_wide` 与条件分离 -/

/-- 编译码格式：旧格式（`QC.BQPAtm` 的解码器，用于包含旧类）或新结构化格式。 -/
inductive CodeFmt : Type
  | legacy
  | structured
  deriving DecidableEq, Fintype

/-- 带辅助位多项式的编译码。 -/
structure CompilerCodeA where
  T : ClassicalLocTM
  e : CInit T
  timeDeg : ℕ
  timeCoeff : ℕ
  ancDeg : ℕ
  ancCoeff : ℕ
  fmt : CodeFmt
  post : List QGate

namespace CompilerCodeA

/-- 时间多项式 `timeCoeff * (m+1)^timeDeg`。 -/
abbrev timePoly (c : CompilerCodeA) (m : ℕ) : ℕ :=
  c.timeCoeff * (m + 1) ^ c.timeDeg

/-- 辅助位数多项式 `ancCoeff * (m+1)^ancDeg`；`legacy` 码取 `ancDeg=ancCoeff=0` 即 `anc=0`。 -/
abbrev anc (c : CompilerCodeA) (m : ℕ) : ℕ :=
  c.ancCoeff * (m + 1) ^ c.ancDeg

/-- 量子位数 `N = m + anc m + 1`。 -/
abbrev nQ (c : CompilerCodeA) (m : ℕ) : ℕ := m + c.anc m + 1

/-- 时间界：在输入 `false^m` 上，`T` 的所有 run 长度 ≤ `timePoly c m`。 -/
def TimeBounded (c : CompilerCodeA) : Prop :=
  ∀ m : ℕ, CTimeBoundedFrom c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m)

end CompilerCodeA

/-- 从新编译码取旧的编译码（共享 `T,e,timeDeg,timeCoeff,post`）。 -/
def CompilerCodeA.toLegacy (c : CompilerCodeA) : QC.BQPAtm.CompilerCode :=
  { T := c.T, e := c.e, timeDeg := c.timeDeg, timeCoeff := c.timeCoeff, post := c.post }

/-- 用旧编译码构造 legacy 格式的新编译码。 -/
def legacyCode (c : QC.BQPAtm.CompilerCode) (ancDeg ancCoeff : ℕ) : CompilerCodeA :=
  { T := c.T, e := c.e, timeDeg := c.timeDeg, timeCoeff := c.timeCoeff,
    ancDeg := ancDeg, ancCoeff := ancCoeff, fmt := .legacy, post := c.post }

/-! ### 结构化解码器（由固定格式的比特流解码出指令表） -/

/-- 自然数的标准二进制展开（高位在前、无前导零；`0` 对应空表）。 -/
def bitsOfNatA (n : ℕ) : List Bool :=
  Mp.QChoice.bitsOf (Nat.size n) ⟨n, Nat.lt_size_self n⟩

/-- 统计前缀中形如 `10` 的重复块个数。 -/
def countLoopsAux : List Bool → ℕ → ℕ
  | true :: false :: rest, acc => countLoopsAux rest (acc + 1)
  | _, acc => acc

/-- 取比特串第 `i` 位（越界为 0）。 -/
def bitA (bs : List Bool) (i : ℕ) : ℕ :=
  if bs.getD i false then 1 else 0

/-- 门编码：`0..6` 对应 `H,X,Z,T,CNOT,SWAP,TOFFOLI`。 -/
def gateOfCodeA : ℕ → QGateA
  | 0 => .H
  | 1 => .X
  | 2 => .Z
  | 3 => .T
  | 4 => .CNOT
  | 5 => .SWAP
  | _ => .TOFFOLI

/-- 一条结构化指令块（`kind=0` 循环体，`kind≠0` 收尾）。 -/
structure OrBlock where
  kind : ℕ
  gate : QGateA
  m0 : ℕ
  m1 : ℕ
  m2 : ℕ
  deriving DecidableEq

/-- 从 16 位块解析出一条结构化指令。 -/
def parseOrBlock (bs : List Bool) : OrBlock :=
  { kind := bitA bs 0 + 2 * bitA bs 1,
    gate := gateOfCodeA (bitA bs 2 + 2 * bitA bs 3 + 4 * bitA bs 4),
    m0 := bitA bs 5 + 2 * bitA bs 6 + 4 * bitA bs 7,
    m1 := bitA bs 8 + 2 * bitA bs 9 + 4 * bitA bs 10,
    m2 := bitA bs 11 + 2 * bitA bs 12 + 4 * bitA bs 13 }

/-- 把比特串按 16 位一块解析。 -/
def parseBlocks (bs : List Bool) : List OrBlock :=
  (List.range (bs.length / 16)).map
    (fun i => parseOrBlock ((bs.drop (16 * i)).take 16))

/-- 位置取模（`nq+1` 个量子位）。 -/
def posMod (nq x : ℕ) : Fin (nq + 1) :=
  ⟨x % (nq + 1), Nat.mod_lt _ (Nat.succ_pos nq)⟩

/-- 结构化操作数模式：`0=tok j`、`2=anc j`、`4=prev`（`j=0` 时为零辅助位）、
`6=输出位`；其余模式为占位。 -/
def evalMode (m nq j : ℕ) : ℕ → Fin (nq + 1)
  | 0 => posMod nq (2 * j)
  | 1 => posMod nq (2 * (j + 1))
  | 2 => posMod nq (m + 1 + j)
  | 3 => posMod nq (m + 1 + (j + 1))
  | 4 => posMod nq (if j = 0 then m else m + j)
  | 5 => posMod nq (m + 2 + j)
  | 6 => topPos nq
  | _ => posMod nq (m + j)

/-- 执行一条结构化指令块。 -/
def evalOrBlock (m nq j : ℕ) (blk : OrBlock) : InstrA (nq + 1) :=
  InstrA.gate blk.gate (evalMode m nq j blk.m0) (evalMode m nq j blk.m1)
    (evalMode m nq j blk.m2)

/-- 结构化比特流解码器：前缀 `(10)^k` 给出循环次数，随后是标记 `11` 与 16 位指令块；
`kind=0` 的块按 `j=0..k-1` 展开，其余块在 `j=k-1` 执行一次。 -/
def decodeBitsA (m nq : ℕ) (n : ℕ) : List (InstrA (nq + 1)) :=
  let bs := bitsOfNatA n
  let k := countLoopsAux bs 0
  let rest := bs.drop (2 * k + m % 2)
  let blocks := parseBlocks (rest.drop 2)
  if k = 0 then []
  else
    let loopBlocks := blocks.filter (fun b => b.kind = 0)
    let postBlocks := blocks.filter (fun b => b.kind ≠ 0)
    ((List.range k).flatMap (fun j => loopBlocks.map (fun b => evalOrBlock m nq j b)) ++
      postBlocks.map (fun b => evalOrBlock m nq (k - 1) b)).reverse

/-- 把旧指令从 `n` 位寄存器提升到 `N` 位寄存器（`n ≤ N`）。 -/
def liftInstr {n N : ℕ} (h : n ≤ N) : Instr n → InstrA N
  | .gate g a b =>
      .gate (ofOldGate g) ⟨a.val, lt_of_lt_of_le a.isLt h⟩
        ⟨b.val, lt_of_lt_of_le b.isLt h⟩ ⟨b.val, lt_of_lt_of_le b.isLt h⟩

lemma liftInstr_self {n : ℕ} (h : n ≤ n) (i : Instr n) :
    liftInstr h i = embedInstr i := by
  cases i with
  | gate g a b => rfl

lemma evalCircuitA_map_liftInstr_self {n : ℕ} (h : n ≤ n) (C : List (Instr n)) :
    evalCircuitA n (C.map (liftInstr h)) = evalCircuit n C := by
  have hmap : C.map (liftInstr h) = C.map embedInstr := by
    apply List.map_congr_left
    intro x _
    exact liftInstr_self h x
  rw [hmap]
  exact evalCircuitA_map_embedInstr n C

/-- 一个编译码对应的族类型：`m` 个输入位、`anc m` 个辅助位、1 个输出位。 -/
abbrev FamilyA (c : CompilerCodeA) := ∀ m : ℕ, List (InstrA (m + c.anc m + 1))

/-- 编译出的电路族。
* `legacy` 分支：旧解码器得到的电路提升到 `N = m+anc+1` 位，并用一条 CNOT 把旧输出位 `m`
  送到新的最高输出位 `N-1`；`post` 门作用在新输出位。
* `structured` 分支：本文件的结构化解码器；`post` 门作用在新输出位。 -/
def compiledFamilyA (c : CompilerCodeA) (m : ℕ) : List (InstrA (m + c.anc m + 1)) :=
  match c.fmt with
  | .legacy =>
      let N := m + c.anc m + 1
      let hle : m + 1 ≤ N := by dsimp only [N]; omega
      let oldOut : Fin N := ⟨m, by dsimp only [N]; omega⟩
      let newOut : Fin N := topPos (m + c.anc m)
      (c.post.map (fun g => InstrA.gate (ofOldGate g) newOut newOut newOut)) ++
        (InstrA.gate .CNOT oldOut newOut newOut ::
          (rawFamily c.T c.e (c.timePoly m) m).map (liftInstr hle))
  | .structured =>
      let out : Fin (m + c.anc m + 1) := topPos (m + c.anc m)
      (c.post.map (fun g => InstrA.gate (ofOldGate g) out out out)) ++
        decodeBitsA m (m + c.anc m)
          (bitsToNat (tapeBits c.T c.e
            (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m))))

/-- `PCompilesA c F`：码 `c` 时间有界且其编译族恰为 `F`。 -/
def PCompilesA (c : CompilerCodeA) (F : FamilyA c) : Prop :=
  c.TimeBounded ∧ F = compiledFamilyA c

/-- 带辅助位的 Born 接受概率。 -/
def bornAcceptWide (c : CompilerCodeA) (F : FamilyA c) (w : List F4) : ℝ :=
  bornAcceptA w (c.anc (2 * w.length)) (F (2 * w.length))

/-- **带多项式辅助位的忠实 BQP 类**（gap 在符号对齐域上断言）。 -/
def BQP_atm_wide (L : Set (List F4)) : Prop :=
  ∃ (c : CompilerCodeA) (F : FamilyA c),
    PCompilesA c F ∧
      (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
        (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
      ∀ w : List F4, IsSymbolAligned w →
        (L w → (2 / 3 : ℝ) ≤ bornAcceptWide c F w) ∧
        (¬ L w → bornAcceptWide c F w ≤ (1 / 3 : ℝ))

/-! ### 旧类嵌入与基本性质 -/

lemma compiledFamilyA_cons_post (c : CompilerCodeA) (g : QGate) (m : ℕ) :
    compiledFamilyA { c with post := g :: c.post } m =
      InstrA.gate (ofOldGate g) (topPos (m + c.anc m)) (topPos (m + c.anc m))
        (topPos (m + c.anc m)) :: compiledFamilyA c m := by
  cases hfmt : c.fmt with
  | legacy =>
      simp only [compiledFamilyA, hfmt, List.map_cons, List.cons_append]
  | structured =>
      simp only [compiledFamilyA, hfmt, List.map_cons, List.cons_append]

lemma legacyCode_timeBounded (c : QC.BQPAtm.CompilerCode) (h : c.TimeBounded)
    (ancDeg ancCoeff : ℕ) :
    (legacyCode c ancDeg ancCoeff).TimeBounded := by
  simpa [CompilerCodeA.TimeBounded, CompilerCodeA.timePoly, legacyCode,
    QC.BQPAtm.CompilerCode.TimeBounded, QC.BQPAtm.CompilerCode.timePoly] using h

lemma legacyCode_anc_zero (c : QC.BQPAtm.CompilerCode) (m : ℕ) :
    (legacyCode c 0 0).anc m = 0 := by
  simp [legacyCode, CompilerCodeA.anc]

lemma compiledFamilyA_legacy_zero_length (c : QC.BQPAtm.CompilerCode) (m : ℕ) :
    (compiledFamilyA (legacyCode c 0 0) m).length = (compiledFamily c m).length + 1 := by
  change (c.post.map (fun g => InstrA.gate (ofOldGate g) (topPos m) (topPos m) (topPos m)) ++
      (InstrA.gate .CNOT (topPos m) (topPos m) (topPos m) ::
        (rawFamily c.T c.e (c.timePoly m) m).map (liftInstr (by omega : m + 1 ≤ m + 1)))).length =
    (compiledFamily c m).length + 1
  rw [show compiledFamily c m =
      (c.post.map (fun g => Instr.gate g (outBit m) (outBit m))) ++
        rawFamily c.T c.e (c.timePoly m) m from rfl]
  simp only [List.length_append, List.length_cons, List.length_map, List.length_nil]
  omega

/-- `anc = 0` 的 legacy 码：`evalCircuitA` 与旧 `compiledFamily` 相同（多出的 CNOT 是恒等）。 -/
lemma compiledFamilyA_legacy_zero_eval (c : QC.BQPAtm.CompilerCode) (m : ℕ) :
    evalCircuitA (m + 1) (compiledFamilyA (legacyCode c 0 0) m) =
      evalCircuit (m + 1) (compiledFamily c m) := by
  change evalCircuitA (m + 1)
      ((c.post.map (fun g => InstrA.gate (ofOldGate g) (topPos m) (topPos m) (topPos m))) ++
        (InstrA.gate .CNOT (topPos m) (topPos m) (topPos m) ::
          (rawFamily c.T c.e (c.timePoly m) m).map (liftInstr (by omega : m + 1 ≤ m + 1)))) =
    evalCircuit (m + 1) (compiledFamily c m)
  have hpost : evalCircuitA (m + 1)
      (c.post.map (fun g => InstrA.gate (ofOldGate g) (topPos m) (topPos m) (topPos m))) =
      evalCircuit (m + 1)
        (c.post.map (fun g => Instr.gate g (outBit m) (outBit m))) := by
    have hmap : c.post.map (fun g => InstrA.gate (ofOldGate g) (topPos m) (topPos m) (topPos m)) =
        (c.post.map (fun g => Instr.gate g (outBit m) (outBit m))).map embedInstr := by
      rw [List.map_map]
      apply List.map_congr_left
      intro g _
      rfl
    rw [hmap]
    exact evalCircuitA_map_embedInstr (m + 1) _
  have hdummy : evalInstrA (m + 1) (InstrA.gate .CNOT (topPos m) (topPos m) (topPos m)) = 1 := by
    simp [evalInstrA, evalInstr, topPos, outBit]
  have hraw : evalCircuitA (m + 1)
      ((rawFamily c.T c.e (c.timePoly m) m).map (liftInstr (by omega : m + 1 ≤ m + 1))) =
      evalCircuit (m + 1) (rawFamily c.T c.e (c.timePoly m) m) :=
    evalCircuitA_map_liftInstr_self (by omega : m + 1 ≤ m + 1) _
  rw [evalCircuitA_append, evalCircuitA_cons, hdummy, hraw, hpost]
  rw [show compiledFamily c m =
      (c.post.map (fun g => Instr.gate g (outBit m) (outBit m))) ++
        rawFamily c.T c.e (c.timePoly m) m from rfl]
  rw [evalCircuit_append]
  simp [_root_.one_mul]

lemma bornAcceptA_legacy_zero (c : QC.BQPAtm.CompilerCode) (w : List F4) :
    bornAcceptA w 0 (compiledFamilyA (legacyCode c 0 0) (2 * w.length)) =
      bornAccept w (compiledFamily c (2 * w.length)) := by
  unfold bornAcceptA bornAccept
  rw [compiledFamilyA_legacy_zero_eval c (2 * w.length)]
  rfl

/-- **旧忠实类包含于带辅助位类**（`anc=0` 嵌入，输出位移到新的最高位）。 -/
theorem BQP_atm_subset_BQP_atm_wide :
    ∀ L : Set (List F4), QC.BQPAtm.BQP_atm L → BQP_atm_wide L := by
  intro L hL
  obtain ⟨F, ⟨c, htime, hFeq⟩, ⟨sizeDeg, sizeCoeff, hsize⟩, hgap⟩ := hL
  subst hFeq
  refine ⟨legacyCode c 0 0, compiledFamilyA (legacyCode c 0 0),
    ⟨legacyCode_timeBounded c htime 0 0, rfl⟩, ?_, ?_⟩
  · refine ⟨sizeDeg, sizeCoeff + 1, fun m => ?_⟩
    rw [compiledFamilyA_legacy_zero_length]
    have hb := hsize m
    have hpow : 0 < (m + 1) ^ sizeDeg := by positivity
    have hpow1 : 1 ≤ (m + 1) ^ sizeDeg := by omega
    calc
      (compiledFamily c m).length + 1
          ≤ sizeCoeff * (m + 1) ^ sizeDeg + 1 := Nat.add_le_add_right hb 1
      _ ≤ sizeCoeff * (m + 1) ^ sizeDeg + (m + 1) ^ sizeDeg :=
            Nat.add_le_add_left hpow1 _
      _ = (sizeCoeff + 1) * (m + 1) ^ sizeDeg := by
            rw [Nat.add_mul, Nat.one_mul]
  · intro w _hal
    have hprob : bornAcceptWide (legacyCode c 0 0)
        (compiledFamilyA (legacyCode c 0 0)) w =
        bornAccept w (compiledFamily c (2 * w.length)) := by
      unfold bornAcceptWide
      exact bornAcceptA_legacy_zero c w
    constructor
    · intro hLw
      rw [hprob]
      exact (hgap w).1 hLw
    · intro hnot
      rw [hprob]
      exact (hgap w).2 hnot

theorem empty_mem_BQP_atm_wide : BQP_atm_wide (∅ : Set (List F4)) :=
  BQP_atm_subset_BQP_atm_wide ∅ QC.BQPAtm.empty_mem_BQP_atm

theorem univ_mem_BQP_atm_wide : BQP_atm_wide (Set.univ : Set (List F4)) :=
  BQP_atm_subset_BQP_atm_wide Set.univ QC.BQPAtm.univ_mem_BQP_atm

theorem BQP_atm_wide_empty : BQP_atm_wide (∅ : Set (List F4)) := empty_mem_BQP_atm_wide
theorem BQP_atm_wide_univ : BQP_atm_wide (Set.univ : Set (List F4)) := univ_mem_BQP_atm_wide

theorem BQP_atm_wide_nonempty : ∃ L : Set (List F4), BQP_atm_wide L :=
  ⟨∅, empty_mem_BQP_atm_wide⟩

/-- 集合形式的包含：旧类（作为语言集合）包含于新类。 -/
theorem BQP_atm_subset_BQP_atm_wide_set :
    { L : Set (List F4) | QC.BQPAtm.BQP_atm L } ⊆
      { L : Set (List F4) | BQP_atm_wide L } := by
  intro L hL
  exact BQP_atm_subset_BQP_atm_wide L hL

/-- 带辅助位类对补封闭（固定输出位前加 `X`）。 -/
theorem BQP_atm_wide_complement {L : Set (List F4)} (hL : BQP_atm_wide L) :
    BQP_atm_wide { w | ¬ L w } := by
  obtain ⟨c, F, hcomp, ⟨sizeDeg, sizeCoeff, hsize⟩, hgap⟩ := hL
  have hF : F = compiledFamilyA c := hcomp.2
  subst hF
  let c' : CompilerCodeA := { c with post := QGate.X :: c.post }
  let F' : FamilyA c' := fun m =>
    xInstrAt (m + c'.anc m) :: compiledFamilyA c m
  have hF' : F' = compiledFamilyA c' := by
    funext m
    have h := compiledFamilyA_cons_post c QGate.X m
    rw [h]
    have hx : InstrA.gate (ofOldGate QGate.X) (topPos (m + c.anc m))
        (topPos (m + c.anc m)) (topPos (m + c.anc m)) =
        xInstrAt (m + c.anc m) := rfl
    rw [hx]
  have htime' : c'.TimeBounded := by
    simpa [CompilerCodeA.TimeBounded, CompilerCodeA.timePoly, c'] using hcomp.1
  refine ⟨c', F', ⟨htime', hF'⟩, ?_, ?_⟩
  · refine ⟨sizeDeg, sizeCoeff + 1, fun m => ?_⟩
    have hlen : (F' m).length = (compiledFamilyA c m).length + 1 := by
      simp [F', xInstrAt]
    rw [hlen]
    have hb := hsize m
    have hpow : 0 < (m + 1) ^ sizeDeg := by positivity
    have hpow1 : 1 ≤ (m + 1) ^ sizeDeg := by omega
    calc
      (compiledFamilyA c m).length + 1
          ≤ sizeCoeff * (m + 1) ^ sizeDeg + 1 := Nat.add_le_add_right hb 1
      _ ≤ sizeCoeff * (m + 1) ^ sizeDeg + (m + 1) ^ sizeDeg :=
            Nat.add_le_add_left hpow1 _
      _ = (sizeCoeff + 1) * (m + 1) ^ sizeDeg := by
            rw [Nat.add_mul, Nat.one_mul]
  · intro w _hal
    have hprob : bornAcceptWide c' F' w =
        1 - bornAcceptWide c (compiledFamilyA c) w := by
      unfold bornAcceptWide
      have hF'm : F' (2 * w.length) =
          xInstrAt (2 * w.length + c'.anc (2 * w.length)) ::
            compiledFamilyA c (2 * w.length) := rfl
      rw [hF'm]
      exact bornAcceptA_prepend_X w (c'.anc (2 * w.length))
        (compiledFamilyA c (2 * w.length))
    constructor
    · intro hnot
      have hle := (hgap w _hal).2 hnot
      show (2 / 3 : ℝ) ≤ bornAcceptWide c' F' w
      rw [hprob]
      linarith
    · intro hnotnot
      have hLw : L w := by
        by_contra hn
        exact hnotnot hn
      have hge := (hgap w _hal).1 hLw
      show bornAcceptWide c' F' w ≤ (1 / 3 : ℝ)
      rw [hprob]
      linarith

/-! ### 可数性与非退化 -/

def CompilerCodeA.toTuple (c : CompilerCodeA) :
    Σ T : ClassicalLocTM,
      CInit T × List QGate × ℕ × ℕ × ℕ × ℕ × CodeFmt :=
  ⟨c.T, (c.e, c.post, c.timeDeg, c.timeCoeff, c.ancDeg, c.ancCoeff, c.fmt)⟩

lemma CompilerCodeA.toTuple_injective : Function.Injective CompilerCodeA.toTuple := by
  intro a b h
  cases a with | mk T1 e1 td1 tc1 ad1 ac1 f1 p1 =>
  cases b with | mk T2 e2 td2 tc2 ad2 ac2 f2 p2 =>
  simp only [CompilerCodeA.toTuple, Sigma.mk.injEq] at h
  obtain ⟨hT, hrest⟩ := h
  subst hT
  have hrest' : (e1, p1, td1, tc1, ad1, ac1, f1) =
      (e2, p2, td2, tc2, ad2, ac2, f2) := eq_of_heq hrest
  simp only [Prod.mk.injEq] at hrest'
  obtain ⟨he, hp, htd, htc, had, hac, hf⟩ := hrest'
  subst he; subst hp; subst htd; subst htc; subst had; subst hac; subst hf
  rfl

instance : Countable CompilerCodeA :=
  Function.Injective.countable CompilerCodeA.toTuple_injective

/-- 每个编译码在对齐域上诱导的阈值语言。 -/
noncomputable def threshWide (c : CompilerCodeA) :
    Set { w : List F4 // IsSymbolAligned w } :=
  { x | (2 / 3 : ℝ) ≤ bornAcceptWide c (compiledFamilyA c) x.1 }

/-- 若带辅助位类为 top，则对齐域的每个子集都是某个阈值语言。 -/
lemma range_threshWide_eq_univ_of_top
    (htop : ∀ L : Set (List F4), BQP_atm_wide L) :
    Set.range threshWide = Set.univ := by
  apply Set.eq_univ_of_forall
  intro S
  let L : Set (List F4) :=
    { w | ∃ h : IsSymbolAligned w,
      (⟨w, h⟩ : { w : List F4 // IsSymbolAligned w }) ∈ S }
  obtain ⟨c, F, hcomp, _hsize, hgap⟩ := htop L
  have hF : F = compiledFamilyA c := hcomp.2
  subst hF
  refine ⟨c, ?_⟩
  ext x
  have hLS : L x.1 ↔ x ∈ S := by
    constructor
    · rintro ⟨h, hmem⟩
      have hx : (⟨x.1, h⟩ : { w : List F4 // IsSymbolAligned w }) = x := Subtype.ext rfl
      rwa [hx] at hmem
    · intro hmem
      exact ⟨x.2, hmem⟩
  have hp : (2 / 3 : ℝ) ≤ bornAcceptWide c (compiledFamilyA c) x.1 ↔ L x.1 := by
    constructor
    · intro hge
      by_contra hn
      have hle := (hgap x.1 x.2).2 hn
      linarith
    · intro hLw
      exact (hgap x.1 x.2).1 hLw
  simp only [threshWide, Set.mem_setOf_eq]
  exact hp.trans hLS

theorem BQP_atm_wide_ne_top : ∃ L : Set (List F4), ¬ BQP_atm_wide L := by
  by_contra h
  have htop : ∀ L : Set (List F4), BQP_atm_wide L := by
    intro L
    by_contra hL
    exact h ⟨L, hL⟩
  have hrange := range_threshWide_eq_univ_of_top htop
  have hcrange : (Set.range threshWide).Countable := Set.countable_range threshWide
  have huniv : (Set.univ : Set (Set { w : List F4 // IsSymbolAligned w })).Countable := by
    rw [← hrange]
    exact hcrange
  have hc : Countable (Set { w : List F4 // IsSymbolAligned w }) :=
    Set.countable_univ_iff.mp huniv
  exact QC.BQPAtmFixed.uncountable_alignedDomain_power.not_countable hc

theorem BQP_atm_wide_neq_univ : BQP_atm_wide ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := BQP_atm_wide_ne_top
  have hmem : BQP_atm_wide L := by
    rw [h]
    exact Set.mem_univ L
  exact hL hmem

/-! ### OR 族的编译码与条件分离 -/

/-- OR 族的结构化编译码骨架：给定图灵机 `T`、输入编码 `e` 与时间多项式参数，
辅助位多项式取 `1*(m+1)^1 = m+1`。本文件未构造出使 `PCompilesA` 成立的 `T,e`。 -/
def orCodeWith (T : ClassicalLocTM) (e : CInit T) (timeDeg timeCoeff : ℕ) : CompilerCodeA where
  T := T
  e := e
  timeDeg := timeDeg
  timeCoeff := timeCoeff
  ancDeg := 1
  ancCoeff := 1
  fmt := .structured
  post := []

lemma orCodeWith_anc (T : ClassicalLocTM) (e : CInit T) (timeDeg timeCoeff m : ℕ) :
    (orCodeWith T e timeDeg timeCoeff).anc m = orAnc m := rfl

lemma orLoops_length (m : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ m / 2), (orLoops m t ht).length = 3 * t := by
  intro t
  induction t with
  | zero => intro _; simp [orLoops]
  | succ t ih =>
      intro ht
      simp only [orLoops, List.length_append, orLoopStep, List.length_cons,
        List.length_nil]
      rw [ih (by omega)]
      omega

lemma orPhysSteps_length (m : ℕ) :
    (orPhysSteps m).length = 3 * (m / 2) + (if 0 < m / 2 then 1 else 0) := by
  unfold orPhysSteps
  rw [List.length_append, orLoops_length]
  split_ifs with h
  · simp [orEpilogue]
  · simp

lemma orFamily_length_le (m : ℕ) : (orFamily m).length ≤ 4 * (m + 1) := by
  unfold orFamily
  rw [List.length_reverse, orPhysSteps_length]
  by_cases h : 0 < m / 2
  · rw [if_pos h]
    have hm : m / 2 ≤ m := Nat.div_le_self m 2
    omega
  · rw [if_neg h]
    have hm : m / 2 ≤ m := Nat.div_le_self m 2
    omega

/-- **条件形式**：若存在 `ClassicalLocTM` 编译码（结构化格式、`anc m = m+1`）生成 `orFamily`，
则 α-见证 `ContainsImTrueAligned` 属于带辅助位的忠实 BQP 类。 -/
theorem containsImTrueAligned_in_BQP_atm_wide_of_compiles
    (T : ClassicalLocTM) (e : CInit T) (timeDeg timeCoeff : ℕ)
    (hcomp : PCompilesA (orCodeWith T e timeDeg timeCoeff) orFamily) :
    BQP_atm_wide Mp.QChoice.ContainsImTrueAligned := by
  refine ⟨orCodeWith T e timeDeg timeCoeff, orFamily, hcomp, ?_, ?_⟩
  · refine ⟨1, 4, fun m => ?_⟩
    rw [pow_one]
    exact orFamily_length_le m
  · intro w hal
    have hprob : bornAcceptWide (orCodeWith T e timeDeg timeCoeff) orFamily w =
        bornAcceptA w (orAnc (2 * w.length)) (orFamily (2 * w.length)) := rfl
    rw [hprob, bornAcceptA_orFamily_aligned w hal]
    constructor
    · intro hL
      rw [if_pos hL]
      norm_num
    · intro hnot
      rw [if_neg hnot]
      norm_num

/-- **条件形式**：若 OR 族可被上述结构化编译码编译，则 `P_atm ≠ BQP_atm_wide`。 -/
theorem P_atm_neq_BQP_atm_wide_of_compiles
    (T : ClassicalLocTM) (e : CInit T) (timeDeg timeCoeff : ℕ)
    (hcomp : PCompilesA (orCodeWith T e timeDeg timeCoeff) orFamily) :
    Mp.IsP_atm ≠ BQP_atm_wide := by
  intro hEq
  have hmem := containsImTrueAligned_in_BQP_atm_wide_of_compiles T e timeDeg timeCoeff hcomp
  have hP : Mp.IsP_atm Mp.QChoice.ContainsImTrueAligned := by
    rw [hEq]
    exact hmem
  exact Mp.QChoice.containsImTrueAligned_not_in_P_F ((Mp.isP_sym0_iff_isP_F _).mp hP)

theorem containsImTrueAligned_not_in_P_atm :
    ¬ Mp.IsP_atm Mp.QChoice.ContainsImTrueAligned := by
  intro h
  exact Mp.QChoice.containsImTrueAligned_not_in_P_F ((Mp.isP_sym0_iff_isP_F _).mp h)

/-- 条件形式的“存在编译器”版本。 -/
theorem containsImTrueAligned_in_BQP_atm_wide_of_exists_compiles
    (h : ∃ (T : ClassicalLocTM) (e : CInit T) (timeDeg timeCoeff : ℕ),
      PCompilesA (orCodeWith T e timeDeg timeCoeff) orFamily) :
    BQP_atm_wide Mp.QChoice.ContainsImTrueAligned := by
  obtain ⟨T, e, timeDeg, timeCoeff, hcomp⟩ := h
  exact containsImTrueAligned_in_BQP_atm_wide_of_compiles T e timeDeg timeCoeff hcomp

/-- 条件形式的“存在编译器”版本。 -/
theorem P_atm_neq_BQP_atm_wide_of_exists_compiles
    (h : ∃ (T : ClassicalLocTM) (e : CInit T) (timeDeg timeCoeff : ℕ),
      PCompilesA (orCodeWith T e timeDeg timeCoeff) orFamily) :
    Mp.IsP_atm ≠ BQP_atm_wide := by
  obtain ⟨T, e, timeDeg, timeCoeff, hcomp⟩ := h
  exact P_atm_neq_BQP_atm_wide_of_compiles T e timeDeg timeCoeff hcomp

/-! ## 第 4 级：文档、结果清单与诚实边界

### 0. 命名与文件

* 本文件只新建 `QC/BQPAtmAnc.lean`（未改 `lakefile.toml`、`QC.lean`、`Main.lean`，未 commit），
  namespace `QC.BQPAtmAnc`。
* 新类名为 **`BQP_atm_wide`**（避免与 `QC.BQPAtm.BQP_atm` 冲突）；其 gap 在**符号对齐域**
  `IsSymbolAligned` 上断言（见下）。辅助位多项式由编译码的 `ancDeg, ancCoeff` 决定：
  `CompilerCodeA.anc c m = c.ancCoeff * (m+1)^c.ancDeg`，`FamilyA c = ∀ m, List (InstrA (m + c.anc m + 1))`。

### 1. 第 1 级（完成，全部机检）

* 扩展门集 `QGateA`（7 门：H/X/Z/T/CNOT/SWAP/TOFFOLI；`card_QGateA = 7`），
  `InstrA`、`evalInstrA`、`evalCircuitA`；`evalInstrA_unitary`、`evalCircuitA_unitary`。
  Toffoli 为原始门（任意互异位置对/目标位；退化情形取恒等），未在本文分解为 H/T/CNOT。
* Toffoli 数作用：`toffoliMap`、`toffoliEquiv`、`toffoliMap_lt`、`toffoliMap_involutive`、
  `toffoliMap_testBit_of_ne`、`toffoliMap_control_left/right`、`toffoliMap_target`。
* 旧指令嵌入：`embedInstr`、`evalInstrA_embedInstr`、`evalCircuitA_map_embedInstr`。
* 带辅助位的 Born 接受：`initIndexA`、`bornAcceptA`（输出位 = 最高位，位置 `2|w|+anc`）；
  `bornAcceptA_nonneg`、`bornAcceptA_le_one`、`bornAcceptA_mem_unit_interval`、
  `bornAcceptA_nil = 0`、`bornAcceptA_xInstr = 1`、`bornAcceptA_prepend_X`（`1-p`）、
  `bornAcceptA_embed`（`anc=0` 退化为旧 `bornAccept`）。
* 编译码：`CodeFmt`（legacy/structured）、`CompilerCodeA`（含 `ancDeg, ancCoeff, timeDeg,
  timeCoeff, fmt, post`）、`CompilerCodeA.TimeBounded`、`PCompilesA`、`compiledFamilyA`；
  `CompilerCodeA` 可数（`toTuple_injective` + `Countable` 实例），且 `anc` 由码决定。
* 类与基本性质：`BQP_atm_wide`；
  `BQP_atm_subset_BQP_atm_wide`（旧 `BQP_atm ⊆ BQP_atm_wide`，通过 `anc=0` 的 legacy 码、
  旧 `rawFamily` 提升与输出位 CNOT 重定位实现；`bornAcceptA_legacy_zero`）；
  `empty_mem_BQP_atm_wide`、`univ_mem_BQP_atm_wide`、`BQP_atm_wide_empty`、
  `BQP_atm_wide_univ`、`BQP_atm_wide_nonempty`、`BQP_atm_subset_BQP_atm_wide_set`、
  `BQP_atm_wide_complement`（输出位前加 `X`；`compiledFamilyA_cons_post`）、
  `BQP_atm_wide_ne_top`（计数/对角化：`threshWide` 可数 vs 对齐域幂集不可数）、
  `BQP_atm_wide_neq_univ`。

### 2. 第 2 级（完成，全部机检）

* 比特事实：`testBit_add_mul_two_pow`、`testBit_at_mul_pow`、`testBit_even_toBits`
  （`toBits w` 的偶数位恰为 `w` 的虚部位、逆序）、`exists_testBit_even_toBits_iff`、
  `bitOrUpTo_eq_true_iff`、`bitOrUpTo_last_iff`。
* OR 电路：`orAnc m = 1*(m+1)^1 = m+1`、`orNq m = 2m+1`；位置 `orTokPos`（token 位 `2j`）、
  `orCurPos`（`a_j` 位置 `m+1+j`）、`orPrevPos`（`j=0` 时零辅助位 `m`，否则 `m+j`）；
  物理门表 `orLoopStep` / `orLoops` / `orEpilogue` / `orPhysSteps`，矩阵序族 `orFamily`。
* 置换语义：`instrPerm`、`permOfPhys`、`evalCircuitA_orFamily`、`orPhysSteps_rev`；
  不变量 `OrInv`、迭代 `orIterate`、`orInv_iterate`、`permOfPhys_orPhysSteps_testBit`。
* **精确 OR 语义**：`bornAcceptA_orFamily`：
  `bornAcceptA w (orAnc (2|w|)) (orFamily (2|w|)) = if (∃ s ∈ w, F4.im s = true) then 1 else 0`；
  对齐域形式 `bornAcceptA_orFamily_aligned`：
  对齐 `w` 时接受概率 = `if ContainsImTrueAligned w then 1 else 0`。
  因此对齐时 `L w → p = 1 ≥ 2/3`，`¬L w → p = 0 ≤ 1/3`。

### 3. 第 3 级（**仅条件形式**，未完成无条件版）

* `orCodeWith T e timeDeg timeCoeff`：结构化编译码骨架（`anc m = 1*(m+1)^1 = m+1`）。
* `orFamily_length_le : |orFamily m| ≤ 4(m+1)`（大小界）。
* **`containsImTrueAligned_in_BQP_atm_wide_of_compiles`**：
  若存在 `T,e,timeDeg,timeCoeff` 使 `PCompilesA (orCodeWith T e timeDeg timeCoeff) orFamily`，
  则 `BQP_atm_wide ContainsImTrueAligned`。
* **`P_atm_neq_BQP_atm_wide_of_compiles`**：在上述条件下 `Mp.IsP_atm ≠ BQP_atm_wide`
  （用 `containsImTrueAligned_not_in_P_F` 与 `Mp.isP_sym0_iff_isP_F`）。
* “存在编译器”形式：`containsImTrueAligned_in_BQP_atm_wide_of_exists_compiles`、
  `P_atm_neq_BQP_atm_wide_of_exists_compiles`（存在 `T,e,timeDeg,timeCoeff` 使
  `PCompilesA (orCodeWith T e ...) orFamily`）。
* `containsImTrueAligned_not_in_P_atm`：`¬ Mp.IsP_atm ContainsImTrueAligned`。
* **缺口**：本文件**没有**构造出满足 `PCompilesA (orCodeWith T e ...) orFamily` 的具体
  `ClassicalLocTM`（也没有证明其 `TimeBounded`），因此**未证明无条件**
  `containsImTrueAligned_in_BQP_atm` 与无条件 `P_atm ≠ BQP_atm_wide`。
  `decodeBitsA`/`parseBlocks` 只是按预期编码格式定义的解码器；`orCodeWith` 的 `T,e,time` 是参数，
  不是占位机（避免把条件前提取成显然为假的 `trivialTM` 而空洞化）。

### 4. 诚实边界（必读）

1. **无条件编译器未完成**：需要一台 `ClassicalLocTM`，在输入 `false^m` 上写入
   `(10)^k`（`k=m/2`）加固定后缀（标记 `11` + 若干 16 位指令块），使
   `decodeBitsA m (m+1) (bitsToNat (tapeBits ...)) = orFamily m`，并证明 `TimeBounded`。
   本文件已给出与解码器匹配的格式与 OR 语义，但未完成该 TM 的构造与运行证明；故第 3 级
   及 `P_atm ≠ BQP_atm_wide` 目前只是条件定理。下一步：按该格式定义 `orTM`（扫描计数 +
   固定后缀写入），证明其停机格局磁带与 `TimeBounded`，再代入 `containsImTrueAligned_in_...`。
2. **与 v1.47 `QC.BQPAtm.BQP_atm` 的关系**：旧类 gap 对**所有** `List F4` 断言；本类 gap 只在
   **对齐域** `IsSymbolAligned` 上断言（与 `P_atm`/`BPP_atm_uni` 的框架口径一致）。因此
   旧 `BQP_atm ⊆ BQP_atm_wide`（`BQP_atm_subset_BQP_atm_wide`）仍无条件成立，但反向包含
   未证/不必成立。`ContainsImTrueAligned` 直接以对齐域形式入类（条件性）。
   若要对所有输入（含非对齐）给 `ContainsImTrueAligned` 的 gap，需在电路中额外检查对齐性
   （本文件未构造对齐检查电路）；替代方案是使用 `Mp.QChoice.ContainsImTrue`（非对齐版），
   但任务目标是 `ContainsImTrueAligned`，故本文件按对齐域 gap 表述。
3. **Toffoli 分解未证**：Toffoli 作为扩展有限门集的原语（任意互异位置），其 H/T/CNOT
   精确分解是文献事实，本文件未形式化，也未证明由此得到的门数界。
4. **Shor 未接**：`QC/Shor*` 的 Born 质量与电路未接入 `orFamily`/`BQP_atm_wide`；
   α-见证不是 Shor 的非平凡量子优势。
5. **P/BPP ⊆ BQP 未证**：经典计算到可逆量子电路的模拟未形式化；本文件不声称
   `P_atm ⊆ BQP_atm_wide`（也无条件版 `P_atm ≠ BQP_atm_wide` 未证）。
6. **经典 `{0,1}*` 表述与 `EncodingFaithful` 未证**：语言域是 `List F4`，无经典比特串桥接。
7. **`orCodeWith` 的 `fmt=structured` 分支**：使用 `rawFamily`/`tapeBits`/`runStepsFn`（旧
   `QC.BQPAtm` 的确定性模拟）与 `decodeBitsA`；`TimeBounded` 只在假设中。legacy 分支为旧
   `rawFamily` 提升加输出位 CNOT；`anc=0` 时 CNOT 为恒等，故精确保持旧接受概率
   （`bornAcceptA_legacy_zero`）。`post` 是有限旧门列表，作用在新输出位；补封闭用 `X` 前缀。
8. **非退化证明**：`BQP_atm_wide_ne_top` 只用 `CompilerCodeA` 可数性与对齐域幂集不可数
   （`QC.BQPAtmFixed.uncountable_alignedDomain_power`），不涉及停机问题、不构造显式语言。
9. **误差放大未证**：类定义本身带 2/3–1/3 gap；未证明重复/放大等价。
10. **无 `sorry`/`admit`/自造 axiom/`native_decide`**；文末 `#print axioms` 审计。

### 5. 公理审计

以下 `#print axioms` 覆盖主要定理与电路/OR 语义；预期只含 `propext`、`choice`、`Quot.sound`
（个别可能不含 `choice`）。无 `sorryAx`，无自造 axiom。
-/

#print axioms evalInstrA_unitary
#print axioms evalCircuitA_unitary
#print axioms bornAcceptA_nonneg
#print axioms bornAcceptA_le_one
#print axioms bornAcceptA_nil
#print axioms bornAcceptA_xInstr
#print axioms bornAcceptA_prepend_X
#print axioms evalCircuitA_orFamily
#print axioms bornAcceptA_orFamily
#print axioms bornAcceptA_orFamily_aligned
#print axioms BQP_atm_subset_BQP_atm_wide
#print axioms BQP_atm_subset_BQP_atm_wide_set
#print axioms empty_mem_BQP_atm_wide
#print axioms univ_mem_BQP_atm_wide
#print axioms BQP_atm_wide_empty
#print axioms BQP_atm_wide_univ
#print axioms BQP_atm_wide_complement
#print axioms BQP_atm_wide_ne_top
#print axioms BQP_atm_wide_neq_univ
#print axioms containsImTrueAligned_in_BQP_atm_wide_of_compiles
#print axioms P_atm_neq_BQP_atm_wide_of_compiles
#print axioms containsImTrueAligned_in_BQP_atm_wide_of_exists_compiles
#print axioms P_atm_neq_BQP_atm_wide_of_exists_compiles
#print axioms containsImTrueAligned_not_in_P_atm

end

end QC.BQPAtmAnc
