/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtmAnc
import Mathlib.Data.Nat.Size

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open QC QC.BQPAtm QC.BQPAtmAnc Mp Mp.QChoice QC.LocP
open scoped BigOperators Matrix

namespace QC.BQPAtmSepConst

/-!
# `Mp.IsP_atm ≠ BQP_atm`：常数 legacy 码编译器（无条件分离）

见证语言为
`last4ImTrue w := (w.length = 1 ∨ w.length = 4) ∧ lastImTrue w`，
其中 `lastImTrue w` 表示 `w` 末符号的虚部位为 `true`。

路线：`BQP_atm` 的 gap 要对**所有** `w : List F4` 成立，而 `P_atm = IsP_atm`
只在符号对齐域上约束。取一个**常数** legacy 码即可同时满足：

* `constNum = encodeCodeList [{ g := CNOT, a := 0, b := 8 }] = 16822303`
  （`decodeCodeList_encode` 给出解码回单条指令 `CNOT(0, 8)`）；
* 对任意 `m`，`decodeList m constNum` 把位置 `8 % (m+1)` 作为目标位；
  当 `m = 2|w|` 为偶数时，`8 % (m+1) = m` 恰在 `|w| = 1, 4` 发生，其余情形
  要么是恒等（`m = 0`），要么目标位 `< m`（不触碰输出位），于是 Born 接受概率精确为
  `if last4ImTrue w then 1 else 0`；
* 常数码编译器 `constTM` 在 `25` 步内把输入覆盖为 `constBits = bitsOfNatA constNum`
  （25 位），停机后 `tapeBits = constBits`，故 `rawFamily = constFamily`。

由此 `PCompiles constFamily`、`BQP_atm last4ImTrue`；而 `last4ImTrue ∉ Mp.IsP_atm`
（`qFourAlpha` 与 `qFourZero` 只差未读位置 3），故无条件得到
`P_atm_neq_BQP_atm : Mp.IsP_atm ≠ BQP_atm`。

说明：计划中的数值 `367654` 经 `#eval`/`decide` 核验**不是**
`encodeCodeList [{g := CNOT, a := 0, b := 8}]`（该值是 `16822303`；`367654` 解码为
5 条指令）。本文件使用真实码值 `16822303`，相应常数位串长 `25`、状态数 `26`、
运行步数 `25`；证明结构不变。

全文无 `sorry`/`admit`/`native_decide`/自造公理；公理审计见文件末尾。
-/

/-! ## 1. 见证语言与 `P_atm` 侧分离 -/

/-- 末符号虚部位的布尔值（空串取 `false`）。 -/
def lastImBit : List F4 → Bool
  | w => w.getLast?.elim false F4.im

/-- 末符号的虚部位为 `true`。 -/
abbrev lastImTrue (w : List F4) : Prop := lastImBit w = true

/-- 见证语言：长度 `1` 或 `4`，且末符号虚部位为 `true`。 -/
def last4ImTrue (w : List F4) : Prop := (w.length = 1 ∨ w.length = 4) ∧ lastImTrue w

instance (w : List F4) : Decidable (last4ImTrue w) := by
  unfold last4ImTrue lastImTrue lastImBit
  infer_instance

lemma last4ImTrue_qFourAlpha : last4ImTrue qFourAlpha := by
  unfold last4ImTrue lastImTrue lastImBit qFourAlpha F4.alpha F4.im
  decide

lemma not_last4ImTrue_qFourZero : ¬ last4ImTrue qFourZero := by
  unfold last4ImTrue lastImTrue lastImBit qFourZero F4.zero F4.im
  decide

/-- 一般 P 侧分离：任何在 `qFourAlpha` 上真、在 `qFourZero` 上假的语言都不在 `P_atm`。

证明：若受限机 `M` 接受 `qFourAlpha`，取接受路径。若路径访问位置 3，则首次访问时
该格仍为 `α`（持久性），该步转移非空 ⇒ `α ∈ M.alphabet`，与受限机字母表
`⊆ {zero, one}` 矛盾；若从不访问位置 3，则翻转该位置得到 `qFourZero` 而不改接受性，
与 `qFourZero ∉ L` 矛盾。 -/
theorem not_in_P_atm_of_qFour (L : Set (List F4))
    (hα : L qFourAlpha) (h0 : ¬ L qFourZero) : ¬ Mp.IsP_atm L := by
  classical
  rintro ⟨M, hrest, _hpoly, hcorr⟩
  have hacc : M.tapeAccepts qFourAlpha :=
    (hcorr qFourAlpha qFourAlpha_aligned).2 hα
  rcases hacc with ⟨π, cfg, hr, ha⟩
  have hsteps : SymToF4.TapeSteps M qFourAlpha (initialConfig M qFourAlpha) π cfg :=
    (SymToF4.tapeSteps_initial_iff M qFourAlpha π cfg).2 hr
  by_cases hvisit : ∃ t, t < π.length ∧ (CBTM.configAt M qFourAlpha π t).headPos = (3 : ℤ)
  · obtain ⟨t, ht, hpos⟩ := hvisit
    let P : ℕ → Prop := fun u =>
      u < π.length ∧ (CBTM.configAt M qFourAlpha π u).headPos = (3 : ℤ)
    have hP : ∃ u, P u := ⟨t, ht, hpos⟩
    let t₀ := Nat.find hP
    have ht₀ : P t₀ := Nat.find_spec hP
    have hmin : ∀ u, u < t₀ → ¬ P u := fun u hu => Nat.find_min hP hu
    have hskip₀ : ∀ u, u < t₀ → (CBTM.configAt M qFourAlpha π u).headPos ≠ (3 : ℤ) := by
      intro u hu h3
      exact hmin u hu ⟨by omega, h3⟩
    have hpers := configAt_tapeAt_of_no_visit (M := M) (input := qFourAlpha) (π := π)
      (i := (3 : ℤ)) t₀ (by omega) hskip₀
    have hread := tapeSteps_readSym_at hsteps t₀ ht₀.1
    have hreadα : (π.get ⟨t₀, ht₀.1⟩).readSym = F4.alpha := by
      rw [hread, ht₀.2, hpers]
      simp [CBTMConfig.tapeAt, initialConfig, initialTapeOf, qFourAlpha, F4.zero, F4.alpha]
    have hres := tapeSteps_result_at hsteps t₀ ht₀.1
    have hcell : (CBTM.configAt M qFourAlpha π t₀).tapeAt
        (CBTM.configAt M qFourAlpha π t₀).headPos = F4.alpha := by
      rw [← hread]
      exact hreadα
    have homega : F4.alpha ∈ M.alphabet := by
      have hn : (M.transition ((CBTM.configAt M qFourAlpha π t₀).state,
          (CBTM.configAt M qFourAlpha π t₀).tapeAt
            (CBTM.configAt M qFourAlpha π t₀).headPos,
          (CBTM.configAt M qFourAlpha π t₀).headPos)).Nonempty := ⟨_, hres⟩
      rw [hcell, ht₀.2] at hn
      exact mem_alphabet_of_transition_nonempty M _ F4.alpha _ hn
    have hsub : F4.alpha ∈ ({F4.zero, F4.one} : Finset F4) := hrest.h_alphabet_subset homega
    simp [F4.zero, F4.one] at hsub
    rcases hsub with h | h <;> exact absurd h (by decide)
  · have hskip : ∀ t, t < π.length → (CBTM.configAt M qFourAlpha π t).headPos ≠ (3 : ℤ) := by
      intro t ht h3
      exact hvisit ⟨t, ht, h3⟩
    have hinit : ∀ j : ℤ, j ≠ (3 : ℤ) →
        (initialConfig M qFourAlpha).tapeAt j = (initialConfig M qFourZero).tapeAt j := by
      intro j hj
      simp only [CBTMConfig.tapeAt, initialConfig, initialTapeOf]
      by_cases hb : 0 ≤ j ∧ j.toNat < qFourAlpha.length
      · rw [dif_pos hb]
        have hb' : 0 ≤ j ∧ j.toNat < qFourZero.length :=
          ⟨hb.1, by simpa [qFourAlpha, qFourZero] using hb.2⟩
        rw [dif_pos hb']
        have hne : j.toNat ≠ 3 := by
          intro h3
          exact hj (by omega)
        have hlt : j.toNat < 4 := by simpa [qFourAlpha] using hb.2
        have hcases : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 := by omega
        rcases hcases with h | h | h
        · simp [h, qFourAlpha, qFourZero, F4.zero]
        · simp [h, qFourAlpha, qFourZero, F4.zero]
        · simp [h, qFourAlpha, qFourZero, F4.zero]
      · rw [dif_neg hb]
        have hb' : ¬ (0 ≤ j ∧ j.toNat < qFourZero.length) := by
          intro h
          exact hb ⟨h.1, by simpa [qFourAlpha, qFourZero] using h.2⟩
        rw [dif_neg hb']
    have hacc₁ : M.tapeAccepts qFourZero :=
      tapeAccepts_insensitive_to_unread_update hr ha hinit hskip
    exact h0 ((hcorr qFourZero qFourZero_aligned).1 hacc₁)

/-- 见证语言不在（非有效）符号层 P 类 `Mp.IsP_atm`。 -/
theorem last4ImTrue_not_in_P_atm : ¬ Mp.IsP_atm last4ImTrue :=
  not_in_P_atm_of_qFour last4ImTrue last4ImTrue_qFourAlpha not_last4ImTrue_qFourZero

/-! ## 2. 常数电路族与 Born 语义 -/

/-- 常数族：对所有 `m` 都解码成同一条指令 `CNOT(0, 8 % (m+1))`。 -/
def constFamily (m : ℕ) : List (Instr (m + 1)) :=
  [Instr.gate QGate.CNOT (0 : Fin (m + 1)) ⟨8 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩]

lemma constFamily_length (m : ℕ) : (constFamily m).length = 1 := rfl

lemma bitsToNat_append_singleton (l : List Bool) (b : Bool) :
    bitsToNat (l ++ [b]) = 2 * bitsToNat l + (if b then 1 else 0) := by
  induction l with
  | nil => simp [bitsToNat]
  | cons a rest ih =>
      simp only [List.cons_append, bitsToNat, List.length_cons]
      rw [show (rest ++ [b]).length = rest.length + 1 by simp]
      rw [ih]
      have hp : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by rw [Nat.pow_succ]; ring
      cases a <;> cases b <;> simp [hp] <;> ring

lemma toBits_append_singleton (w : List F4) (s : F4) :
    toBits (w ++ [s]) = toBits w ++ [F4.re s, F4.im s] := by
  induction w with
  | nil => simp [toBits]
  | cons a rest ih =>
      simp only [List.cons_append, toBits]
      rw [ih]
      simp [List.append_assoc]

lemma bitsToNat_toBits_append_singleton (w : List F4) (s : F4) :
    bitsToNat (toBits (w ++ [s])) =
      4 * bitsToNat (toBits w) + 2 * (if F4.re s then 1 else 0) +
        (if F4.im s then 1 else 0) := by
  rcases s with ⟨re, im⟩
  simp only [toBits_append_singleton, F4.re, F4.im]
  have h : [re, im] = [re] ++ [im] := rfl
  rw [h, ← List.append_assoc, bitsToNat_append_singleton, bitsToNat_append_singleton]
  cases re <;> cases im <;> simp <;> ring

lemma testBit_zero_toBits_iff (w : List F4) :
    (bitsToNat (Mp.QChoice.toBits w)).testBit 0 = true ↔ lastImTrue w := by
  by_cases hw : w = []
  · subst hw
    simp [lastImTrue, lastImBit, toBits, bitsToNat, Nat.testBit_zero]
  · let s := w.getLast hw
    have hw' : w = w.dropLast ++ [s] := (List.dropLast_append_getLast hw).symm
    conv_lhs => rw [hw']
    rw [bitsToNat_toBits_append_singleton]
    have hlast : lastImTrue w ↔ F4.im s = true := by
      unfold lastImTrue
      rw [show lastImBit w = F4.im (w.getLast hw) from by
        simp [lastImBit, List.getLast?_eq_some_getLast hw]]
    rw [hlast]
    have hbit : (4 * bitsToNat (toBits w.dropLast) + 2 * (if F4.re s then 1 else 0) +
        (if F4.im s then 1 else 0)) % 2 = (if F4.im s then 1 else 0) := by
      rcases s with ⟨re, im⟩
      cases re <;> cases im <;> simp <;> omega
    rw [Nat.testBit_zero, hbit]
    have hiff : ∀ b : Bool, (decide ((if b then (1 : ℕ) else 0) = 1) = true) ↔ (b = true) := by
      intro b; cases b <;> simp
    exact hiff (F4.im s)

noncomputable section

lemma sum_acceptSet_indicator (m : ℕ) (z : Fin (2 ^ (m + 1))) :
    ∑ y ∈ acceptSet m, Complex.normSq ((if y = z then (1 : ℂ) else 0)) =
      if z ∈ acceptSet m then 1 else 0 := by
  classical
  have hterm : ∀ y : Fin (2 ^ (m + 1)),
      Complex.normSq ((if y = z then (1 : ℂ) else 0)) =
        (if y = z then (1 : ℝ) else 0) := by
    intro y
    by_cases h : y = z <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']

/-- 单条 `CNOT(0, b)` 的 Born 接受概率：恰好是置换后初态落在接受集的指示函数。 -/
lemma bornAccept_cnot_eq_indicator (w : List F4) (b : Fin (2 * w.length + 1))
    (hne : (0 : Fin (2 * w.length + 1)) ≠ b) :
    bornAccept w [Instr.gate QGate.CNOT (0 : Fin (2 * w.length + 1)) b] =
      if (cnotEquiv (2 * w.length + 1) 0 b hne) (initWordIndex w) ∈ acceptSet (2 * w.length)
        then 1 else 0 := by
  classical
  set σ := cnotEquiv (2 * w.length + 1) 0 b hne with hσ
  have hcirc : evalCircuit (2 * w.length + 1)
      [Instr.gate QGate.CNOT (0 : Fin (2 * w.length + 1)) b] = QC.Perm.permMatrix σ := by
    simp only [evalCircuit, Matrix.mul_one, evalInstr]
    rw [dif_neg hne]
  have hval : bornAccept w [Instr.gate QGate.CNOT (0 : Fin (2 * w.length + 1)) b] =
      ∑ y ∈ acceptSet (2 * w.length),
        Complex.normSq ((if y = σ (initWordIndex w) then (1 : ℂ) else 0)) := by
    unfold bornAccept
    apply Finset.sum_congr rfl
    intro y _
    rw [hcirc]
    simp [QC.Perm.permMatrix]
  rw [hval, sum_acceptSet_indicator]

/-- 目标位为输出位（最高位）时，`CNOT(0, m)` 把输出位翻成末符号的虚部位。 -/
lemma cnot_outBit_mem_acceptSet_iff (w : List F4)
    (hne : (0 : Fin (2 * w.length + 1)) ≠ outBit (2 * w.length)) :
    (cnotEquiv (2 * w.length + 1) 0 (outBit (2 * w.length)) hne) (initWordIndex w) ∈
        acceptSet (2 * w.length) ↔ lastImTrue w := by
  classical
  set m := 2 * w.length with hm
  set n := m + 1 with hn
  set x := initWordIndex w with hx
  set σ := cnotEquiv n 0 (outBit m) hne with hσ
  have h1 : σ x ∈ acceptSet m ↔ 2 ^ m ≤ (σ x).val := by
    simp [acceptSet]
  rw [h1]
  have hge := ge_two_pow_iff_testBit (n := m) (σ x)
  rw [hge]
  have hσx : (σ x).val = cnotMap 0 m x.val := rfl
  rw [hσx, testBit_cnotMap_target]
  have hxlt : x.val < 2 ^ m := initWordIndex_val_lt w
  have hxm : x.val.testBit m = false := Nat.testBit_eq_false_of_lt hxlt
  rw [hxm]
  simp only [Bool.false_xor]
  have hx0 : x.val = bitsToNat (Mp.QChoice.toBits w) := rfl
  rw [hx0, testBit_zero_toBits_iff]

/-- `w` 非空且目标位为输出位时，Born 接受恰为 `lastImTrue w` 的 `1/0`。 -/
lemma bornAccept_cnot_outBit_of_pos (w : List F4) (hw : 0 < w.length) :
    bornAccept w [Instr.gate QGate.CNOT (0 : Fin (2 * w.length + 1)) (outBit (2 * w.length))] =
      if lastImTrue w then 1 else 0 := by
  classical
  have hne : (0 : Fin (2 * w.length + 1)) ≠ outBit (2 * w.length) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, outBit, topPos] at hv
    omega
  rw [bornAccept_cnot_eq_indicator w (outBit (2 * w.length)) hne]
  have hmem := cnot_outBit_mem_acceptSet_iff w hne
  by_cases hL : lastImTrue w
  · rw [if_pos (hmem.mpr hL), if_pos hL]
  · rw [if_neg (fun h => hL (hmem.mp h)), if_neg hL]

/-- 目标位 `0 < b < m`：`CNOT(0,b)` 不触碰输出位，Born 接受为 `0`。 -/
lemma bornAccept_cnot_nonTop (w : List F4) (b : Fin (2 * w.length + 1))
    (hb0 : 0 < b.val) (hbm : b.val < 2 * w.length) :
    bornAccept w [Instr.gate QGate.CNOT (0 : Fin (2 * w.length + 1)) b] = 0 := by
  classical
  have hne : (0 : Fin (2 * w.length + 1)) ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero] at hv
    omega
  rw [bornAccept_cnot_eq_indicator w b hne]
  have hnot : (cnotEquiv (2 * w.length + 1) 0 b hne) (initWordIndex w) ∉
      acceptSet (2 * w.length) := by
    simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hxlt : (initWordIndex w).val < 2 ^ (2 * w.length) := initWordIndex_val_lt w
    have hval : ((cnotEquiv (2 * w.length + 1) 0 b hne) (initWordIndex w)).val =
        cnotMap 0 b.val (initWordIndex w).val := rfl
    rw [hval]
    exact cnotMap_lt hxlt (by omega) hbm
  rw [if_neg hnot]

/-- 长度不为 `0,1,4` 时，`8 % (2|w|+1)` 是 `(0, 2|w|)` 内的合法目标位。 -/
lemma other_arith (l : ℕ) (h0 : l ≠ 0) (h1 : l ≠ 1) (h4 : l ≠ 4) :
    0 < 8 % (2 * l + 1) ∧ 8 % (2 * l + 1) < 2 * l := by
  by_cases h2 : l = 2
  · subst h2; norm_num
  · by_cases h3 : l = 3
    · subst h3; norm_num
    · have h5 : 5 ≤ l := by omega
      have hmod : 8 % (2 * l + 1) = 8 := by
        rw [Nat.mod_eq_of_lt]; omega
      rw [hmod]; omega

/-- 长度 `1` 或 `4` 时，`decodeList` 的目标位恰为输出位 `outBit (2|w|)`。 -/
lemma constFamily_eq_outBit (w : List F4) (h : w.length = 1 ∨ w.length = 4) :
    constFamily (2 * w.length) =
      [Instr.gate QGate.CNOT (0 : Fin (2 * w.length + 1)) (outBit (2 * w.length))] := by
  unfold constFamily
  rw [show (⟨8 % (2 * w.length + 1), Nat.mod_lt _ (Nat.succ_pos (2 * w.length))⟩ :
      Fin (2 * w.length + 1)) = outBit (2 * w.length) from by
    apply Fin.ext
    rcases h with h | h <;> simp [outBit, topPos, h]]

/-- 常数族的 Born 语义：对所有 `w` 精确等于 `last4ImTrue` 的 `1/0`。 -/
theorem bornAccept_constFamily (w : List F4) :
    bornAccept w (constFamily (2 * w.length)) = if last4ImTrue w then 1 else 0 := by
  classical
  by_cases h0 : w.length = 0
  · have hw : w = [] := List.length_eq_zero_iff.mp h0
    subst hw
    have hcirc : evalCircuit 1 (constFamily 0) = 1 := by
      have hF : constFamily 0 = [Instr.gate QGate.CNOT (0 : Fin 1) (0 : Fin 1)] := rfl
      rw [hF]
      simp [evalCircuit, evalInstr]
    have hz : bornAccept ([] : List F4) (constFamily (2 * ([] : List F4).length)) = 0 := by
      have hnil := bornAccept_nil ([] : List F4)
      have h1 : bornAccept ([] : List F4) (constFamily (2 * ([] : List F4).length)) =
          bornAccept ([] : List F4) [] := by
        unfold bornAccept
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
        rw [hcirc]
        rfl
      rw [h1, hnil]
    rw [hz]
    simp [last4ImTrue, lastImTrue, lastImBit]
  · by_cases h1 : w.length = 1
    · rw [constFamily_eq_outBit w (Or.inl h1), bornAccept_cnot_outBit_of_pos w (by omega)]
      have hL : last4ImTrue w ↔ lastImTrue w := by
        unfold last4ImTrue
        constructor
        · rintro ⟨_, hLt⟩; exact hLt
        · intro hLt; exact ⟨Or.inl h1, hLt⟩
      by_cases hLt : lastImTrue w
      · rw [if_pos hLt, if_pos (hL.mpr hLt)]
      · rw [if_neg hLt, if_neg (fun h => hLt (hL.mp h))]
    · by_cases h4 : w.length = 4
      · rw [constFamily_eq_outBit w (Or.inr h4), bornAccept_cnot_outBit_of_pos w (by omega)]
        have hL : last4ImTrue w ↔ lastImTrue w := by
          unfold last4ImTrue
          constructor
          · rintro ⟨_, hLt⟩; exact hLt
          · intro hLt; exact ⟨Or.inr h4, hLt⟩
        by_cases hLt : lastImTrue w
        · rw [if_pos hLt, if_pos (hL.mpr hLt)]
        · rw [if_neg hLt, if_neg (fun h => hLt (hL.mp h))]
      · have harith := other_arith w.length h0 h1 h4
        have hnot : ¬ last4ImTrue w := by
          unfold last4ImTrue
          rintro ⟨h | h, _⟩ <;> omega
        rw [if_neg hnot]
        exact bornAccept_cnot_nonTop w
          ⟨8 % (2 * w.length + 1), Nat.mod_lt _ (Nat.succ_pos (2 * w.length))⟩
          harith.1 harith.2

end

/-! ## 3. 常数 legacy 码编译器 `constTM` -/

/-- 单条指令 `CNOT(0, 8)` 的 legacy 码值（经 `decide` 核验）。 -/
def constNum : ℕ := 16822303

/-- 常数码的 25 位二进制展开（高位在前）。 -/
def constBits : List Bool := bitsOfNatA constNum

lemma constBits_length : constBits.length = 25 := by
  unfold constBits bitsOfNatA
  rw [QC.BQPRepair.bitsOf_length]
  decide

lemma bitsToNat_constBits : bitsToNat constBits = constNum := by
  unfold constBits bitsOfNatA
  exact bitsToNat_bitsOf_bqp (Nat.size constNum) ⟨constNum, Nat.lt_size_self constNum⟩

lemma encode_constCode :
    encodeCodeList [{ g := QGate.CNOT, a := 0, b := 8 }] = constNum := by
  unfold constNum
  decide

/-- 线性写带状态：`k % 26`（`k ≤ 25` 时为第 `k` 步状态）。 -/
def constState (k : ℕ) : Fin 26 := ⟨k % 26, Nat.mod_lt _ (by decide)⟩

/-- 常数码编译器：从位置 `0` 开始，每步写出当前码位并右移；`25` 步后停机。 -/
def constTM : ClassicalLocTM where
  k := 3
  m := 26
  hk := by decide
  hm := by decide
  delta := fun q _a =>
    if q.val < 25 then
      some ((if constBits.getD q.val false then (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩),
        Move.right, constState (q.val + 1))
    else none
  q0 := ⟨0, by decide⟩

/-- 第 `i` 个码位对应的字母（`0 = false`，`1 = true`）。 -/
def constSym (i : ℕ) : Fin constTM.k :=
  if constBits.getD i false then (⟨1, by decide⟩ : Fin constTM.k) else ⟨0, by decide⟩

/-- 字母表：`false = 0`（空白）、`true = 1`、`endSym = 2`。 -/
def constE : CInit constTM where
  bitFalse := ⟨0, by decide⟩
  bitTrue := ⟨1, by decide⟩
  endSym := ⟨2, by decide⟩
  hFT := by decide
  hFE := by decide
  hTE := by decide

/-- 运行 `k` 步后的带：头左侧为码位，其余保留初始输入。 -/
def constTape (m k : ℕ) : ℕ → Fin constTM.k := fun i =>
  if i < k then constSym i else cEncode constTM constE (compilerInput m) i

/-- 运行 `k` 步后的规范格局。 -/
def constCfg (m k : ℕ) : Cfg constTM := (constTape m k, k, constState k)

lemma constState_val_of_lt {k : ℕ} (hk : k < 26) : (constState k).val = k := by
  simp [constState, Nat.mod_eq_of_lt hk]

lemma constTape_of_lt (m k i : ℕ) (hi : i < k) : constTape m k i = constSym i := by
  simp [constTape, hi]

lemma constTape_of_ge (m k i : ℕ) (hi : k ≤ i) :
    constTape m k i = cEncode constTM constE (compilerInput m) i := by
  have h : ¬ i < k := by omega
  simp [constTape, h]

lemma constTM_delta (k : ℕ) (hk : k < 25) (a : Fin 3) :
    constTM.delta (constState k) a = some (constSym k, Move.right, constState (k + 1)) := by
  have hval : (constState k).val = k := constState_val_of_lt (by omega)
  have hred : constTM.delta (constState k) a =
      (if (constState k).val < 25 then
        some ((if constBits.getD (constState k).val false then
            (⟨1, by decide⟩ : Fin 3) else ⟨0, by decide⟩),
          Move.right, constState ((constState k).val + 1))
      else none) := rfl
  rw [hred, if_pos (by rw [hval]; exact hk)]
  simp only [hval]
  rfl

lemma constCfg_zero (m : ℕ) : cStart constTM constE (compilerInput m) = constCfg m 0 := by
  unfold cStart constCfg
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp [constTape]
  · rfl
  · apply Fin.ext
    simp [constState, constTM]

lemma constCfg_step (m k : ℕ) (hk : k < 25) :
    cStepFn constTM (constCfg m k) = constCfg m (k + 1) := by
  have hdelta : constTM.delta (constState k) (constTape m k k) =
      some (constSym k, Move.right, constState (k + 1)) := constTM_delta k hk (constTape m k k)
  unfold cStepFn
  dsimp only [constCfg]
  rw [hdelta]
  unfold cStepTarget
  dsimp only [constCfg]
  simp only [moveHead_right]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    funext i
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_apply, if_pos rfl, if_true]
      rw [constTape_of_lt m (i + 1) i (by omega)]
    · have hupd : Function.update (constTape m k) k (constSym k) i = constTape m k i := by
        rw [Function.update_apply, if_neg hik]
      rw [hupd]
      by_cases hlt : i < k
      · rw [constTape_of_lt m k i hlt, constTape_of_lt m (k + 1) i (by omega)]
      · have hge : k + 1 ≤ i := by omega
        rw [constTape_of_ge m k i (by omega), constTape_of_ge m (k + 1) i hge]
  · rfl
  · rfl

lemma constCfg_halt (m : ℕ) : CHalting constTM (constCfg m 25) := by
  unfold CHalting
  dsimp only [constCfg]
  simp [constTM, constState]

lemma runStepsFn_constCfg (m : ℕ) :
    ∀ k ≤ 25, runStepsFn constTM (constCfg m 0) k = constCfg m k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      rw [runStepsFn_succ, ih (by omega)]
      exact constCfg_step m k (by omega)

lemma runStepsFn_const_start (m : ℕ) :
    runStepsFn constTM (cStart constTM constE (compilerInput m)) 25 = constCfg m 25 := by
  rw [constCfg_zero m]
  exact runStepsFn_constCfg m 25 (le_refl 25)

/-- 停机带（头左侧 25 格）恰为 `constBits`。 -/
lemma tapeBits_constCfg (m : ℕ) :
    tapeBits constTM constE (constCfg m 25) = constBits := by
  have hmap : tapeBits constTM constE (constCfg m 25) =
      (List.range 25).map (fun i => constBits.getD i false) := by
    unfold tapeBits
    rw [show (constCfg m 25).2.1 = 25 from rfl]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hcell : (constCfg m 25).1 i = constSym i := constTape_of_lt m 25 i hi
    change decide ((constCfg m 25).1 i = constE.bitTrue) = constBits.getD i false
    rw [hcell]
    interval_cases i <;> decide
  have hrange : (List.range constBits.length).map (fun i => constBits.getD i false) = constBits := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem constBits false h2
  rw [hmap, ← constBits_length]
  exact hrange

/-- `decodeList` 的常数解码：任意 `m` 都得到 `constFamily m`。 -/
lemma decodeInstr_const (m : ℕ) :
    decodeInstr m { g := QGate.CNOT, a := 0, b := 8 } =
      Instr.gate QGate.CNOT (0 : Fin (m + 1)) ⟨8 % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by
  rfl

lemma decodeList_constCode (m : ℕ) : decodeList m constNum = constFamily m := by
  rw [← encode_constCode]
  unfold decodeList
  rw [decodeCodeList_encode]
  simp only [List.map_cons, List.map_nil]
  unfold constFamily
  rw [decodeInstr_const]

/-- 常数编译器的原始输出就是 `constFamily`。 -/
lemma rawFamily_constTM (m : ℕ) : rawFamily constTM constE 25 m = constFamily m := by
  unfold rawFamily
  dsimp only
  rw [runStepsFn_const_start m, tapeBits_constCfg m, bitsToNat_constBits]
  exact decodeList_constCode m

/-- 停机引理：`constTM` 在 25 步后停机，且停机带为 `constBits`。 -/
lemma constTM_halts (m : ℕ) :
    CHalting constTM
      (runStepsFn constTM (cStart constTM constE (compilerInput m)) 25) := by
  rw [runStepsFn_const_start m]
  exact constCfg_halt m

lemma constTM_halting_tape (m : ℕ) :
    tapeBits constTM constE
      (runStepsFn constTM (cStart constTM constE (compilerInput m)) 25) = constBits := by
  rw [runStepsFn_const_start m]
  exact tapeBits_constCfg m

lemma cStep_eq_cStepFn {T : ClassicalLocTM} {a b : Cfg T} (h : CStep T a b) :
    b = cStepFn T a := by
  obtain ⟨r, hr, rfl⟩ := h
  unfold cStepFn
  rw [hr]

/-- 从规范格局出发的任意 run 都在 25 步内，且终点与步数一致。 -/
lemma constCfg_run_steps (m : ℕ) :
    ∀ (k j : ℕ) (c : Cfg constTM), k ≤ 25 →
      CRunSteps constTM (constCfg m k) j c →
        k + j ≤ 25 ∧ c = constCfg m (k + j) := by
  intro k j
  induction j generalizing k with
  | zero =>
      intro c _ hrun
      have hc : c = constCfg m k := cRunSteps_zero_cases hrun
      exact ⟨by omega, by simpa using hc⟩
  | succ j ih =>
      intro c hk hrun
      obtain ⟨c', hstep, hrest⟩ := cRunSteps_succ_cases hrun
      by_cases hklt : k < 25
      · have hc' : c' = constCfg m (k + 1) := by
          rw [cStep_eq_cStepFn hstep]
          exact constCfg_step m k hklt
        have hrec := ih (k + 1) c (by omega) (by simpa [hc'] using hrest)
        obtain ⟨hle, hc⟩ := hrec
        refine ⟨by omega, ?_⟩
        rw [hc]
        have hidx : k + 1 + j = k + (j + 1) := by omega
        rw [hidx]
      · have hkeq : k = 25 := by omega
        have hhalt : CHalting constTM (constCfg m k) := by
          rw [hkeq]
          exact constCfg_halt m
        exact absurd hstep ((cHalting_iff_no_step constTM (constCfg m k)).mp hhalt c')

/-- `constTM` 在输入 `false^m` 上的时间界：`25` 步。 -/
lemma constTM_timeBounded (m : ℕ) :
    CTimeBoundedFrom constTM (cStart constTM constE (compilerInput m)) 25 := by
  intro c k hrun
  rw [constCfg_zero m] at hrun
  have h := constCfg_run_steps m 0 k c (by omega) hrun
  omega

/-- 常数码的编译码对象。 -/
def constCode : CompilerCode where
  T := constTM
  e := constE
  timeDeg := 0
  timeCoeff := 25
  post := []

lemma compiledFamily_constCode (m : ℕ) : compiledFamily constCode m = constFamily m := by
  have hpoly : constCode.timePoly m = 25 := by simp [constCode, CompilerCode.timePoly]
  simp only [compiledFamily, constCode, hpoly, List.map_nil, List.nil_append]
  exact rawFamily_constTM m

lemma constCode_timeBounded : constCode.TimeBounded := by
  intro m
  have hpoly : constCode.timePoly m = 25 := by simp [constCode, CompilerCode.timePoly]
  rw [hpoly]
  exact constTM_timeBounded m

/-- **常数族被常数 legacy 码编译器编译**。 -/
theorem constFamily_compiles : PCompiles constFamily := by
  refine ⟨constCode, constCode_timeBounded, ?_⟩
  funext m
  exact (compiledFamily_constCode m).symm

/-! ## 4. 无条件分离 -/

/-- **`last4ImTrue ∈ BQP_atm`**（由常数族与 Born 精确 gap）。 -/
theorem last4ImTrue_in_BQP_atm : BQP_atm last4ImTrue := by
  refine ⟨constFamily, constFamily_compiles, ⟨0, 1, ?_⟩, ?_⟩
  · intro m
    rw [constFamily_length]
    simp
  · intro w
    rw [bornAccept_constFamily w]
    constructor
    · intro h
      rw [if_pos h]
      norm_num
    · intro h
      rw [if_neg h]
      norm_num

/-- **主定理**：`Mp.IsP_atm ≠ BQP_atm`（无条件，1 辅助位类）。 -/
theorem P_atm_neq_BQP_atm : Mp.IsP_atm ≠ BQP_atm := by
  intro heq
  have hmem : BQP_atm last4ImTrue := last4ImTrue_in_BQP_atm
  have hP : Mp.IsP_atm last4ImTrue := by
    rw [heq]
    exact hmem
  exact last4ImTrue_not_in_P_atm hP

/-! ## 公理审计（`#print axioms`） -/

#print axioms last4ImTrue_not_in_P_atm
#print axioms bornAccept_constFamily
#print axioms constBits_length
#print axioms bitsToNat_constBits
#print axioms decodeList_constCode
#print axioms rawFamily_constTM
#print axioms constTM_halts
#print axioms constTM_timeBounded
#print axioms constFamily_compiles
#print axioms last4ImTrue_in_BQP_atm
#print axioms P_atm_neq_BQP_atm

end QC.BQPAtmSepConst
