/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtmAnc
import QC.BQPAtmAncCompile
import Mathlib.Data.Nat.Size

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

open QC QC.BQPAtm QC.BQPAtmAnc Mp Mp.QChoice QC.LocP
open scoped BigOperators Matrix

namespace QC.BQPAtmSep

/-!
# `Mp.IsP_atm ≠ BQP_atm`：单辅助位类分离（当前状态与诚实边界）

## 本文件已机检完成

1. **见证语言**：`lastImTrue : Set (List F4)`（末符号 `im = true`），
   `lastImTrue qFourAlpha`、`¬ lastImTrue qFourZero`。
2. **第 1 级（P 侧分离）**：`lastImTrue_not_in_P_atm : ¬ Mp.IsP_atm lastImTrue`。
3. **第 2 级（Born 侧行为）**：`bornAccept_lastImTrue`，对任意词
   `w` 有 `bornAccept w (lastImFamily (2 * w.length)) = if lastImTrue w then 1 else 0`。
4. **条件分离形式**：
   `lastImTrue_in_BQP_atm_of_compiles (hcomp : PCompiles lastImFamily) : BQP_atm lastImTrue`，
   `P_atm_neq_BQP_atm_of_compiles (hcomp : PCompiles lastImFamily) : Mp.IsP_atm ≠ BQP_atm`。
5. **具体编译器构造**：`seqTM : ClassicalLocTM`（`k = 20`, `m = 170`）的完整有限状态
   转移表与初始带 `seqInit`；`m = 0` 路径已机检
   `seqTM_m0_run : runStepsFn seqTM (cStart ... (compilerInput 0)) 8 = (m0Tape, 8, q8)`
   （`m0Tape` 前缀位 `01000011`，即单元素码 `67`）。
6. **通用三角宏（已机检）**：`tri_run`（以及 `tri_iter`、`tri_suffix`、`tri_mark_append`、
   `tri_finish`）对任意源长 `n` 与初始输出长 `out0` 精确给出 `T(n)` 个输出标记与
   `triIters n + 2 * out0 * tri n` 步；`triHyp0`、`triHyp1` 给出两个三角阶段的
   `TriHyp` 实例。
7. **已机检的具体编译器全流程**（`m ≥ 1`）：
   `setup_run`（`2m + 9` 步）→
   `phase0_run`（`2m + 9 + triIters (m + 1) + 1` 步，到 `q50`）→
   `segment2_run`（`2 tri(m+1) + 17` 步，擦除/追加/放置分隔符，到 `q80` 读 `sE`）→
   `phase1_run`（`triIters (tri(m+1) + 4)` 步，到 `q80` 读右分隔符 `sE`）→
   `segment3_run`（`tri(tri(m+1)+4) + 9 = T4 + 9` 步，到 `q106`）→
   `counter_run`（`2x² + 7x + 5` 步，到 `q122`，`x = Xm m`）→
   `inc_from_zero`（`4x + 2` 步，到 `q141`，值从 `0` 变为 `1`）→
   里程表轮循环 `odo_rounds`（`roundsCost m x` 步，每轮 `r` 次加一并擦除对应 `sW`）→
   `q141` 读 `sZ` 停到 `q160` 再右扫到 `sR`（`2x + 1` 步）。
   合并得到：
   `odo_run : runStepsFn seqTM (counterTape m, pIm m+1, q122)
       (4x+2 + roundsCost m x + (2x+1)) = (odoTape m 0 (1 + T(x)), Rm m, q160)`。
   再把外层与上述阶段用 `run_add` 复合，得到端到端定理：
   `seqTM_run (m) (hm : 1 ≤ m) :
       runStepsFn seqTM (cStart seqTM seqInit (compilerInput m)) (seqTime m)
         = (odoTape m 0 (1 + T(x)), Rm m, q160)`，
   其中 `seqTime` 是上述各阶段精确步数之和。由该公式/求值：`m=1` 为 `27605` 步、
   停机前缀值 `301`；`m=2` 为 `239025` 步、前缀值 `1327`。

## 已机检结果与**关键目标不一致**（诚实边界）

`seqTM` 现有实现从 `counterTape` 继续运行后，停机带的前缀位（`tapeBits` 读出的自然数）
是 `c = 1 + T(x)`，其中 `x = Xm m = T(T(m+1)+4) - 4`。旧计划曾声称该 `c` 等于
`encodeCodeList [Instr.gate .CNOT 0 (outBit m)]`，从而 `compiledFamily seqTM … = lastImFamily`。
**该声称不成立**（用 `#eval`/`decide` 可直接核对）：

* `m = 1`：机器输出 `c = 1 + T(24) = 301`，而目标 `encodeCodeList [CNOT 0 1] = 507`；
* `m = 2`：机器输出 `c = 1 + T(51) = 1327`，而目标 `encodeCodeList [CNOT 0 2] = 651`；
* 实际 `decodeList 1 301 = [X(1,1), H(0,0), H(0,0), H(0,0)]`，
  `decodeList 2 1327 = [CNOT(1,2), H(1,0), H(0,0), H(0,0), H(0,0)]`，均不等于
  `lastImFamily 1/2`。

因此：**本文件现有的 `seqTM` 不能给出 `PCompiles lastImFamily`，也不能由本文件当前
机器导出无条件 `Mp.IsP_atm ≠ BQP_atm`**。本文件保留条件分离定理与已验证的编译器前半 +
里程表/停机全流程；无条件分离由常数码路线 `QC/BQPAtmSepConst.lean` 给出
（其 `constFamily_compiles`、`last4ImTrue_in_BQP_atm`、`P_atm_neq_BQP_atm : Mp.IsP_atm ≠ BQP_atm`
已独立机检并入库）。本文件不把 `seqTM` 声称为 `PCompiles lastImFamily` 的见证。

尚未完成（本路线）：
1. 修正停机带目标，使 `tapeBits` 恰为 `encodeCodeList [CNOT 0 (outBit m)]`（或证明某个等价可接受族的 `PCompiles`）。
2. 时间界：`4x+2 + roundsCost m x + (2x+1) + 外层步数 ≤ 1000*(m+1)^12`（待证）。
3. 由 1、2 组装 `PCompiles lastImFamily`，再导出无条件 `Mp.IsP_atm ≠ BQP_atm`。

## 边界与不涉及内容

* 本文件只处理 **1 个辅助位** 的 `BQP_atm`；不涉及 wide/generation 分离（已在 v1.49 / v1.50 中处理）。
* 不涉及 Toffoli、Shor、P-BPP、放大（amplification）、经典 `{0,1}*` 等其它分离问题。
* 不涉及 legacy 码的 `O(log m)` 指令长度限制等编码边界问题。
* 文件不使用任何占位证明、自造公理或编译期判定捷径；公理审计见文件末尾
  `#print axioms`。
-/

/-- 末符号虚部位的布尔值（空串取 `false`）。 -/
def lastImBit : List F4 → Bool
  | w => w.getLast?.elim false F4.im

/-- 见证语言：末符号的虚部位为 `true`（`w ≠ []`）。 -/
abbrev lastImTrue (w : List F4) : Prop := lastImBit w = true

lemma lastImTrue_nil : ¬ lastImTrue [] := by
  simp [lastImTrue, lastImBit]

lemma lastImBit_iff_of_ne {w : List F4} (h : w ≠ []) :
    lastImBit w = F4.im (w.getLast h) := by
  simp [lastImBit, List.getLast?_eq_some_getLast h]

lemma lastImTrue_iff_of_ne {w : List F4} (h : w ≠ []) :
    lastImTrue w ↔ F4.im (w.getLast h) = true := by
  unfold lastImTrue
  rw [lastImBit_iff_of_ne h]

lemma lastImTrue_append_singleton (l : List F4) (s : F4) :
    lastImTrue (l ++ [s]) ↔ F4.im s = true := by
  unfold lastImTrue
  simp [lastImBit]

lemma qFourAlpha_mem_lastImTrue : lastImTrue qFourAlpha := by
  rw [show qFourAlpha = [F4.zero, F4.zero, F4.zero] ++ [F4.alpha] from rfl,
    lastImTrue_append_singleton]
  decide

lemma qFourZero_not_mem_lastImTrue : ¬ lastImTrue qFourZero := by
  rw [show qFourZero = [F4.zero, F4.zero, F4.zero] ++ [F4.zero] from rfl,
    lastImTrue_append_singleton]
  decide

/-! ## P 侧：`lastImTrue ∉ P_atm` -/

/-- 翻转位置 3 的符号不改接受性（P 侧分离核心）。 -/
theorem lastImTrue_not_in_P_atm : ¬ Mp.IsP_atm lastImTrue := by
  classical
  rintro ⟨M, hrest, _hpoly, hcorr⟩
  have hacc : M.tapeAccepts qFourAlpha :=
    (hcorr qFourAlpha qFourAlpha_aligned).2 qFourAlpha_mem_lastImTrue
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
    have hα : (π.get ⟨t₀, ht₀.1⟩).readSym = F4.alpha := by
      rw [hread, ht₀.2, hpers]
      simp [CBTMConfig.tapeAt, initialConfig, initialTapeOf, qFourAlpha, F4.zero, F4.alpha]
    have hres := tapeSteps_result_at hsteps t₀ ht₀.1
    have hcell : (CBTM.configAt M qFourAlpha π t₀).tapeAt
        (CBTM.configAt M qFourAlpha π t₀).headPos = F4.alpha := by
      rw [← hread]
      exact hα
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
    exact qFourZero_not_mem_lastImTrue ((hcorr qFourZero qFourZero_aligned).1 hacc₁)

/-! ## BQP 侧：见证族与 Born 语义 -/

/-- 单指令族：`CNOT(0, outBit m)`（`m = 0` 时是恒等）。 -/
def lastImFamily : UniformCircuitFamily :=
  fun m => [Instr.gate .CNOT (0 : Fin (m + 1)) (outBit m)]

lemma lastImFamily_length (m : ℕ) : (lastImFamily m).length = 1 := rfl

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
    rw [lastImTrue_iff_of_ne hw]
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

lemma bornAccept_lastImTrue (w : List F4) :
    bornAccept w (lastImFamily (2 * w.length)) = if lastImTrue w then 1 else 0 := by
  classical
  by_cases hw : w = []
  · subst hw
    have hF : lastImFamily (2 * ([] : List F4).length) =
        [Instr.gate .CNOT (0 : Fin 1) (outBit 0)] := rfl
    have hcirc : evalCircuit 1 [Instr.gate .CNOT (0 : Fin 1) (outBit 0)] = 1 := by
      simp [evalCircuit, evalInstr, outBit, topPos]
    have hb : bornAccept ([] : List F4) [Instr.gate .CNOT (0 : Fin 1) (outBit 0)] = 0 := by
      have := bornAccept_nil ([] : List F4)
      have h1 : bornAccept ([] : List F4) [Instr.gate .CNOT (0 : Fin 1) (outBit 0)] =
          bornAccept ([] : List F4) [] := by
        unfold bornAccept
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_add]
        rw [hcirc]
        rfl
      rw [h1, this]
    rw [hF, hb]
    simp [lastImBit]
  · have hlen : 1 ≤ w.length := by
      cases w with
      | nil => exact absurd rfl hw
      | cons a t => simp
    set m := 2 * w.length with hm
    have hm2 : 2 ≤ m := by omega
    set n := m + 1 with hn
    set x := initWordIndex w with hx
    have hne : (0 : Fin n) ≠ outBit m := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, outBit, topPos] at hv
      omega
    set σ := cnotEquiv n 0 (outBit m) hne with hσ
    have hF : lastImFamily (2 * w.length) =
        [Instr.gate .CNOT (0 : Fin n) (outBit m)] := rfl
    rw [hF]
    have hcirc : evalCircuit n [Instr.gate .CNOT (0 : Fin n) (outBit m)] =
        QC.Perm.permMatrix σ := by
      simp only [evalCircuit, Matrix.mul_one, evalInstr]
      rw [dif_neg hne]
    have hval : bornAccept w [Instr.gate .CNOT (0 : Fin n) (outBit m)] =
        ∑ y ∈ acceptSet m,
          Complex.normSq ((if y = σ x then (1 : ℂ) else 0)) := by
      unfold bornAccept
      apply Finset.sum_congr rfl
      intro y _
      rw [hcirc]
      rw [← hx]
      simp [QC.Perm.permMatrix]
    rw [hval, sum_acceptSet_indicator]
    have hmem : σ x ∈ acceptSet m ↔ lastImTrue w := by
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
    by_cases hL : lastImTrue w
    · rw [if_pos (hmem.mpr hL), if_pos hL]
    · rw [if_neg (fun h => hL (hmem.mp h)), if_neg hL]

end

lemma lastImTrue_in_BQP_atm_of_compiles (hcomp : PCompiles lastImFamily) :
    BQP_atm lastImTrue := by
  refine ⟨lastImFamily, hcomp, ⟨0, 1, ?_⟩, ?_⟩
  · intro m
    rw [lastImFamily_length]
    simp
  · intro w
    rw [bornAccept_lastImTrue w]
    constructor
    · intro h
      rw [if_pos h]
      norm_num
    · intro h
      rw [if_neg h]
      norm_num

theorem P_atm_neq_BQP_atm_of_compiles (hcomp : PCompiles lastImFamily) :
    Mp.IsP_atm ≠ BQP_atm := by
  intro heq
  have hmem : BQP_atm lastImTrue := lastImTrue_in_BQP_atm_of_compiles hcomp
  have hP : Mp.IsP_atm lastImTrue := by
    rw [heq]
    exact hmem
  exact lastImTrue_not_in_P_atm hP


/-! ## Concrete compiler: sequential arithmetic TM (seqTM) -/

-- symbols
def sZ : Fin 20 := ⟨0, by decide⟩   -- bitFalse / blank
def sO : Fin 20 := ⟨1, by decide⟩   -- bitTrue
def sE : Fin 20 := ⟨2, by decide⟩   -- endSym
def sL : Fin 20 := ⟨3, by decide⟩   -- left marker
def sU : Fin 20 := ⟨4, by decide⟩   -- unprocessed source mark
def sUp : Fin 20 := ⟨5, by decide⟩  -- processed source mark
def sT : Fin 20 := ⟨6, by decide⟩   -- temp suffix mark
def sV : Fin 20 := ⟨7, by decide⟩   -- y marks
def sY : Fin 20 := ⟨8, by decide⟩   -- y delimiter
def sVp : Fin 20 := ⟨9, by decide⟩  -- processed y mark
def sP : Fin 20 := ⟨10, by decide⟩  -- P delimiter
def sF : Fin 20 := ⟨11, by decide⟩  -- phase2 right delimiter
def sI : Fin 20 := ⟨12, by decide⟩  -- I delimiter
def sW : Fin 20 := ⟨13, by decide⟩  -- x marks
def sWp : Fin 20 := ⟨14, by decide⟩ -- processed x mark (counter placement)
def sM : Fin 20 := ⟨15, by decide⟩  -- moving marker
def sR : Fin 20 := ⟨16, by decide⟩  -- counter right delimiter
def sA : Fin 20 := ⟨17, by decide⟩  -- processed y mark (append phase)
def sC : Fin 20 := ⟨18, by decide⟩  -- current x mark (odometer)

-- states
def q0 : Fin 170 := ⟨0, by decide⟩
def q1 : Fin 170 := ⟨1, by decide⟩
def q2 : Fin 170 := ⟨2, by decide⟩
def q3 : Fin 170 := ⟨3, by decide⟩
def q4 : Fin 170 := ⟨4, by decide⟩
def q5 : Fin 170 := ⟨5, by decide⟩
def q6 : Fin 170 := ⟨6, by decide⟩
def q7 : Fin 170 := ⟨7, by decide⟩
def q8 : Fin 170 := ⟨8, by decide⟩
def q10 : Fin 170 := ⟨10, by decide⟩
def q11 : Fin 170 := ⟨11, by decide⟩
def q12 : Fin 170 := ⟨12, by decide⟩
def q13 : Fin 170 := ⟨13, by decide⟩
def q14 : Fin 170 := ⟨14, by decide⟩
def q20 : Fin 170 := ⟨20, by decide⟩
def q21 : Fin 170 := ⟨21, by decide⟩
def q22 : Fin 170 := ⟨22, by decide⟩
def q23 : Fin 170 := ⟨23, by decide⟩
def q30 : Fin 170 := ⟨30, by decide⟩
def q31 : Fin 170 := ⟨31, by decide⟩
def q32 : Fin 170 := ⟨32, by decide⟩
def q33 : Fin 170 := ⟨33, by decide⟩
def q34 : Fin 170 := ⟨34, by decide⟩
def q50 : Fin 170 := ⟨50, by decide⟩
def q51 : Fin 170 := ⟨51, by decide⟩
def q52 : Fin 170 := ⟨52, by decide⟩
def q60 : Fin 170 := ⟨60, by decide⟩
def q61 : Fin 170 := ⟨61, by decide⟩
def q62 : Fin 170 := ⟨62, by decide⟩
def q63 : Fin 170 := ⟨63, by decide⟩
def q64 : Fin 170 := ⟨64, by decide⟩
def q65 : Fin 170 := ⟨65, by decide⟩
def q66 : Fin 170 := ⟨66, by decide⟩
def q67 : Fin 170 := ⟨67, by decide⟩
def q68 : Fin 170 := ⟨68, by decide⟩
def q69 : Fin 170 := ⟨69, by decide⟩
def q70 : Fin 170 := ⟨70, by decide⟩
def q71 : Fin 170 := ⟨71, by decide⟩
def q72 : Fin 170 := ⟨72, by decide⟩
def q73 : Fin 170 := ⟨73, by decide⟩
def q80 : Fin 170 := ⟨80, by decide⟩
def q81 : Fin 170 := ⟨81, by decide⟩
def q82 : Fin 170 := ⟨82, by decide⟩
def q83 : Fin 170 := ⟨83, by decide⟩
def q90 : Fin 170 := ⟨90, by decide⟩
def q91 : Fin 170 := ⟨91, by decide⟩
def q92 : Fin 170 := ⟨92, by decide⟩
def q93 : Fin 170 := ⟨93, by decide⟩
def q94 : Fin 170 := ⟨94, by decide⟩
def q100 : Fin 170 := ⟨100, by decide⟩
def q101 : Fin 170 := ⟨101, by decide⟩
def q102 : Fin 170 := ⟨102, by decide⟩
def q103 : Fin 170 := ⟨103, by decide⟩
def q104 : Fin 170 := ⟨104, by decide⟩
def q105 : Fin 170 := ⟨105, by decide⟩
def q106 : Fin 170 := ⟨106, by decide⟩
def q111 : Fin 170 := ⟨111, by decide⟩
def q112 : Fin 170 := ⟨112, by decide⟩
def q113 : Fin 170 := ⟨113, by decide⟩
def q115 : Fin 170 := ⟨115, by decide⟩
def q121 : Fin 170 := ⟨121, by decide⟩
def q122 : Fin 170 := ⟨122, by decide⟩
def q131 : Fin 170 := ⟨131, by decide⟩
def q132 : Fin 170 := ⟨132, by decide⟩
def q141 : Fin 170 := ⟨141, by decide⟩
def q142 : Fin 170 := ⟨142, by decide⟩
def q143 : Fin 170 := ⟨143, by decide⟩
def q144 : Fin 170 := ⟨144, by decide⟩
def q145 : Fin 170 := ⟨145, by decide⟩
def q146 : Fin 170 := ⟨146, by decide⟩
def q147 : Fin 170 := ⟨147, by decide⟩
def q160 : Fin 170 := ⟨160, by decide⟩

abbrev seqTM : ClassicalLocTM where
  k := 20
  m := 170
  hk := by decide
  hm := by decide
  q0 := q0
  delta := fun q a =>
    match q.val with
    | 0 => if a = sZ then some (sL, Move.right, q10) else if a = sE then some (sZ, Move.right, q1) else none
    | 1 => some (sO, Move.right, q2)
    | 2 => some (sZ, Move.right, q3)
    | 3 => some (sZ, Move.right, q4)
    | 4 => some (sZ, Move.right, q5)
    | 5 => some (sZ, Move.right, q6)
    | 6 => some (sO, Move.right, q7)
    | 7 => some (sO, Move.right, q8)
    | 8 => none
    | 10 => if a = sZ then some (sU, Move.right, q10) else if a = sE then some (sU, Move.right, q11) else none
    | 11 => some (sU, Move.right, q12)
    | 12 => some (sE, Move.right, q13)
    | 13 => some (sY, Move.right, q14)
    | 14 => if a = sL then some (sL, Move.right, q20) else some (a, Move.left, q14)
    | 20 => if a = sU then some (sT, Move.right, q22) else if a = sUp then some (a, Move.right, q20) else if a = sE then some (a, Move.right, q50) else none
    | 21 => if a = sU then some (sT, Move.right, q22) else if a = sUp then some (a, Move.right, q21) else if a = sE then some (a, Move.left, q31) else none
    | 22 => if a = sZ then some (sU, Move.left, q23) else some (a, Move.right, q22)
    | 23 => if a = sT then some (a, Move.right, q21) else some (a, Move.left, q23)
    | 30 => some (a, Move.left, q31)
    | 31 => if a = sT then some (a, Move.left, q31) else some (a, Move.right, q32)
    | 32 => some (sUp, Move.right, q33)
    | 33 => if a = sT then some (sU, Move.right, q33) else if a = sE then some (a, Move.left, q34) else none
    | 34 => if a = sUp then some (a, Move.right, q20) else some (a, Move.left, q34)
    | 50 => if a = sZ then some (a, Move.left, q51) else some (a, Move.right, q50)
    | 51 => some (sU, Move.right, q60)
    | 60 => some (sU, Move.right, q61)
    | 61 => some (sU, Move.right, q62)
    | 62 => some (sU, Move.right, q63)
    | 63 => some (sU, Move.right, q64)
    | 64 => some (sE, Move.right, q65)
    | 65 => some (sI, Move.right, q66)
    | 66 => if a = sY then some (a, Move.right, q80) else some (a, Move.left, q66)
    | 67 => if a = sZ then some (a, Move.left, q68) else some (a, Move.right, q67)
    | 68 => some (sZ, Move.left, q69)
    | 69 => some (sZ, Move.left, q70)
    | 70 => some (sZ, Move.left, q71)
    | 71 => some (sZ, Move.left, q72)
    | 72 => if a = sZ then some (sM, Move.right, q106) else some (a, Move.right, q72)
    | 73 => none
    | 80 => if a = sU then some (sT, Move.right, q82) else if a = sUp then some (a, Move.right, q80) else if a = sE then some (a, Move.right, q67) else none
    | 81 => if a = sU then some (sT, Move.right, q82) else if a = sUp then some (a, Move.right, q81) else if a = sE then some (a, Move.left, q91) else none
    | 82 => if a = sZ then some (sW, Move.left, q83) else some (a, Move.right, q82)
    | 83 => if a = sT then some (a, Move.right, q81) else some (a, Move.left, q83)
    | 90 => some (a, Move.left, q91)
    | 91 => if a = sT then some (a, Move.left, q91) else some (a, Move.right, q92)
    | 92 => some (sUp, Move.right, q93)
    | 93 => if a = sT then some (sU, Move.right, q93) else if a = sE then some (a, Move.left, q94) else none
    | 94 => if a = sUp then some (a, Move.right, q80) else some (a, Move.left, q94)
    | 100 => if a = sY then some (a, Move.right, q101) else some (a, Move.left, q100)
    | 101 => if a = sA then some (a, Move.right, q101) else if a = sVp then some (sA, Move.right, q102) else if a = sP then some (a, Move.right, q104) else none
    | 102 => if a = sZ then some (sW, Move.left, q103) else some (a, Move.right, q102)
    | 103 => if a = sA then some (a, Move.right, q101) else some (a, Move.left, q103)
    | 104 => if a = sZ then some (sW, Move.right, q105) else some (a, Move.right, q104)
    | 105 => some (sM, Move.right, q106)
    | 106 => if a = sI then some (a, Move.right, q111) else some (a, Move.left, q106)
    | 111 => if a = sWp then some (a, Move.right, q111) else if a = sW then some (sWp, Move.right, q112) else if a = sZ then some (a, Move.right, q111) else if a = sM then some (sR, Move.left, q121) else none
    | 112 => if a = sM then some (sZ, Move.right, q115) else some (a, Move.right, q112)
    | 113 => if a = sWp then some (a, Move.right, q111) else some (a, Move.left, q113)
    | 115 => some (sM, Move.left, q113)
    | 121 => if a = sWp then some (sW, Move.left, q121) else if a = sI then some (a, Move.right, q122) else some (a, Move.left, q121)
    | 122 => if a = sR then some (a, Move.left, q131) else some (a, Move.right, q122)
    | 131 => if a = sO then some (sZ, Move.left, q131) else if a = sZ then some (sO, Move.left, q132) else none
    | 132 => if a = sI then some (a, Move.right, q141) else some (a, Move.left, q132)
    | 141 => if a = sW then some (sC, Move.right, q145) else if a = sZ then some (a, Move.stay, q160) else none
    | 142 => if a = sW then some (sC, Move.right, q145) else if a = sZ then some (a, Move.left, q143) else none
    | 143 => if a = sW then some (sZ, Move.left, q144) else none
    | 144 => if a = sI then some (a, Move.right, q141) else some (a, Move.left, q144)
    | 145 => if a = sR then some (a, Move.left, q146) else some (a, Move.right, q145)
    | 146 => if a = sO then some (sZ, Move.left, q146) else if a = sZ then some (sO, Move.left, q147) else none
    | 147 => if a = sC then some (sW, Move.right, q142) else some (a, Move.left, q147)
    | 160 => if a = sR then none else some (a, Move.right, q160)
    | _ => none

def seqInit : CInit seqTM where
  bitFalse := sZ
  bitTrue := sO
  endSym := sE
  hFT := by decide
  hFE := by decide
  hTE := by decide

/-! ## 单步与扫描引理 -/

lemma Move_enum : ∀ mv : Move, mv = Move.left ∨ mv = Move.right ∨ mv = Move.stay := by
  intro mv; cases mv <;> simp

lemma cStep_right {t : ℕ → Fin 20} {p : ℕ} {q q' : Fin 170} {sym : Fin 20}
    (h : seqTM.delta q (t p) = some (sym, Move.right, q')) :
    cStepFn seqTM (t, p, q) = (Function.update t p sym, p + 1, q') := by
  unfold cStepFn; rw [h]; rfl

lemma cStep_left {t : ℕ → Fin 20} {p : ℕ} {q q' : Fin 170} {sym : Fin 20}
    (h : seqTM.delta q (t p) = some (sym, Move.left, q')) :
    cStepFn seqTM (t, p, q) = (Function.update t p sym, p - 1, q') := by
  unfold cStepFn; rw [h]; rfl

lemma cStep_stay {t : ℕ → Fin 20} {p : ℕ} {q q' : Fin 170} {sym : Fin 20}
    (h : seqTM.delta q (t p) = some (sym, Move.stay, q')) :
    cStepFn seqTM (t, p, q) = (Function.update t p sym, p, q') := by
  unfold cStepFn; rw [h]; rfl

lemma update_self_eq {α : Type} (t : ℕ → α) (p : ℕ) : Function.update t p (t p) = t := by
  funext x; by_cases h : x = p <;> simp [Function.update, h]

lemma run_one_right {t : ℕ → Fin 20} {p : ℕ} {q q' : Fin 170} {sym : Fin 20}
    (h : seqTM.delta q (t p) = some (sym, Move.right, q')) :
    runStepsFn seqTM (t, p, q) 1 = (Function.update t p sym, p + 1, q') := by
  show cStepFn seqTM (t, p, q) = _; exact cStep_right h

lemma run_one_left {t : ℕ → Fin 20} {p : ℕ} {q q' : Fin 170} {sym : Fin 20}
    (h : seqTM.delta q (t p) = some (sym, Move.left, q')) :
    runStepsFn seqTM (t, p, q) 1 = (Function.update t p sym, p - 1, q') := by
  show cStepFn seqTM (t, p, q) = _; exact cStep_left h

lemma run_one_stay {t : ℕ → Fin 20} {p : ℕ} {q q' : Fin 170} {sym : Fin 20}
    (h : seqTM.delta q (t p) = some (sym, Move.stay, q')) :
    runStepsFn seqTM (t, p, q) 1 = (Function.update t p sym, p, q') := by
  show cStepFn seqTM (t, p, q) = _; exact cStep_stay h

lemma run_add {c c' c'' : Cfg seqTM} {a b : ℕ}
    (h1 : runStepsFn seqTM c a = c') (h2 : runStepsFn seqTM c' b = c'') :
    runStepsFn seqTM c (a + b) = c'' := by
  rw [runStepsFn_add, h1, h2]

lemma run_step_right {t : ℕ → Fin 20} {p : ℕ} {q q' : Fin 170} {sym : Fin 20}
    (h : seqTM.delta q (t p) = some (sym, Move.right, q')) :
    cStepFn seqTM (t, p, q) = (Function.update t p sym, p + 1, q') := cStep_right h

/-- 沿不变符号向右扫描：从 `p` 到 `r` 共 `r-p` 步。 -/
lemma run_right_stay {t : ℕ → Fin 20} {p r : ℕ} {q : Fin 170}
    (hpr : p ≤ r)
    (h : ∀ i, p ≤ i → i < r → seqTM.delta q (t i) = some (t i, Move.right, q)) :
    runStepsFn seqTM (t, p, q) (r - p) = (t, r, q) := by
  have key : ∀ d p', p ≤ p' → p' ≤ r → p' + d = r →
      runStepsFn seqTM (t, p', q) d = (t, r, q) := by
    intro d
    induction d with
    | zero =>
        intro p' _ _ hd
        have hp' : p' = r := by omega
        subst hp'
        rfl
    | succ d ih =>
        intro p' hp' hpr' hd
        have hlt : p' < r := by omega
        have hstep : runStepsFn seqTM (t, p', q) 1 = (t, p' + 1, q) := by
          rw [run_one_right (h := h p' hp' hlt), update_self_eq]
        have h1 : runStepsFn seqTM (t, p', q) (d + 1) =
            runStepsFn seqTM (runStepsFn seqTM (t, p', q) 1) d := by
          rw [show d + 1 = 1 + d by omega, runStepsFn_add]
        rw [h1, hstep]
        exact ih (p' + 1) (by omega) (by omega) (by omega)
  exact key (r - p) p (le_refl p) hpr (by omega)

/-- 沿不变符号向左扫描。 -/
lemma run_left_stay {t : ℕ → Fin 20} {p r : ℕ} {st : Fin 170}
    (hrp : r ≤ p)
    (h : ∀ i, r < i → i ≤ p → seqTM.delta st (t i) = some (t i, Move.left, st)) :
    runStepsFn seqTM (t, p, st) (p - r) = (t, r, st) := by
  have key : ∀ d p', r ≤ p' → p' ≤ p → p' - r = d →
      runStepsFn seqTM (t, p', st) d = (t, r, st) := by
    intro d
    induction d with
    | zero =>
        intro p' hrp' _ hd
        have hp' : p' = r := by omega
        subst hp'
        rfl
    | succ d ih =>
        intro p' hrp' hpp' hd
        have hlt : r < p' := by omega
        have hstep : runStepsFn seqTM (t, p', st) 1 = (t, p' - 1, st) := by
          rw [run_one_left (h := h p' hlt hpp'), update_self_eq]
        have h1 : runStepsFn seqTM (t, p', st) (d + 1) =
            runStepsFn seqTM (runStepsFn seqTM (t, p', st) 1) d := by
          rw [show d + 1 = 1 + d by omega, runStepsFn_add]
        rw [h1, hstep]
        exact ih (p' - 1) (by omega) (by omega) (by omega)
  exact key (p - r) p hrp (le_refl p) (by omega)

/-- 沿满足谓词 `P` 的符号向右扫描（不改变符号）。 -/
lemma run_right_pred {t : ℕ → Fin 20} {p r : ℕ} {q : Fin 170} {P : Fin 20 → Prop}
    (hpr : p ≤ r)
    (h : ∀ a, P a → seqTM.delta q a = some (a, Move.right, q))
    (ht : ∀ i, p ≤ i → i < r → P (t i)) :
    runStepsFn seqTM (t, p, q) (r - p) = (t, r, q) :=
  run_right_stay hpr (fun i hi hir => h (t i) (ht i hi hir))

/-- 沿满足谓词 `P` 的符号向左扫描（不改变符号）。 -/
lemma run_left_pred {t : ℕ → Fin 20} {p r : ℕ} {q : Fin 170} {P : Fin 20 → Prop}
    (hpr : r ≤ p)
    (h : ∀ a, P a → seqTM.delta q a = some (a, Move.left, q))
    (ht : ∀ i, r < i → i ≤ p → P (t i)) :
    runStepsFn seqTM (t, p, q) (p - r) = (t, r, q) :=
  run_left_stay hpr (fun i hi hip => h (t i) (ht i hi hip))

/-! ## 初始带、输入编码与 `m = 0` 特例 -/

def initTape (m : ℕ) : ℕ → Fin 20 := fun i => if i = m then sE else sZ

lemma cEncode_compilerInput (i m : ℕ) :
    cEncode seqTM seqInit (compilerInput m) i = if i = m then sE else sZ := by
  unfold cEncode
  have hlen : (compilerInput m).length = m := by simp [compilerInput]
  by_cases h1 : i < m
  · have h2 : i ≠ m := by omega
    rw [dif_pos (by omega : i < (compilerInput m).length)]
    simp [compilerInput, h2, seqInit]
  · rw [dif_neg (by omega : ¬ i < (compilerInput m).length)]
    by_cases h2 : i = m
    · subst h2
      simp [seqInit, hlen]
    · have h3 : i ≠ (compilerInput m).length := by omega
      simp [h2, h3, seqInit]

lemma cStart_eq (m : ℕ) :
    cStart seqTM seqInit (compilerInput m) = (initTape m, 0, q0) := by
  apply Prod.ext
  · funext i
    rw [cStart]
    exact cEncode_compilerInput i m
  · apply Prod.ext
    · rfl
    · rfl

def m0Tape : ℕ → Fin 20 :=
  fun i => if i = 1 ∨ i = 6 ∨ i = 7 then sO else sZ

/-- `m = 0` 路径第 `k` 步后的带：前 `k` 格已写入，`0` 号格初始为终止符。 -/
def m0TapeK (k : ℕ) : ℕ → Fin 20 :=
  fun i =>
    if i < k then (if i = 1 ∨ i = 6 ∨ i = 7 then sO else sZ)
    else if i = 0 then sE else sZ

/-- `m = 0` 路径第 `k` 步的状态。 -/
def m0State : ℕ → Fin 170
  | 0 => q0
  | 1 => q1
  | 2 => q2
  | 3 => q3
  | 4 => q4
  | 5 => q5
  | 6 => q6
  | 7 => q7
  | _ => q8

lemma m0TapeK_zero : m0TapeK 0 = initTape 0 := by
  funext i
  simp only [m0TapeK, initTape]
  by_cases h : i = 0 <;> simp [h]

lemma m0TapeK_eight : m0TapeK 8 = m0Tape := by
  funext i
  simp only [m0TapeK, m0Tape]
  by_cases h1 : i < 8
  · simp [h1]
  · have h0 : i ≠ 0 := by omega
    have h1' : i ≠ 1 := by omega
    have h6 : i ≠ 6 := by omega
    have h7 : i ≠ 7 := by omega
    simp [h1, h0, h1', h6, h7]

lemma m0TapeK_succ (k : ℕ) (hk : k < 8) :
    Function.update (m0TapeK k) k (if k = 1 ∨ k = 6 ∨ k = 7 then sO else sZ) =
      m0TapeK (k + 1) := by
  funext i
  by_cases hik : i = k
  · subst hik
    simp [m0TapeK, Function.update]
  · by_cases hlt : i < k
    · have hlt1 : i < k + 1 := by omega
      simp [m0TapeK, Function.update, hlt, hlt1, hik]
    · have hlt1 : ¬ i < k + 1 := by omega
      simp [m0TapeK, Function.update, hlt, hlt1, hik]

lemma m0_step (k : ℕ) (hk : k < 8) :
    cStepFn seqTM (m0TapeK k, k, m0State k) =
      (m0TapeK (k + 1), k + 1, m0State (k + 1)) := by
  have hdel : seqTM.delta (m0State k) (m0TapeK k k) =
      some ((if k = 1 ∨ k = 6 ∨ k = 7 then sO else sZ), Move.right, m0State (k + 1)) := by
    interval_cases k <;> simp [m0State, m0TapeK] <;> decide
  rw [cStep_right (h := hdel), m0TapeK_succ k hk]

lemma m0_run_aux : ∀ k ≤ 8,
    runStepsFn seqTM (m0TapeK 0, 0, m0State 0) k = (m0TapeK k, k, m0State k) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
      intro hk
      have hk8 : k < 8 := by omega
      rw [runStepsFn_succ, ih (by omega)]
      exact m0_step k hk8

lemma seqTM_m0_run :
    runStepsFn seqTM (cStart seqTM seqInit (compilerInput 0)) 8 = (m0Tape, 8, q8) := by
  rw [cStart_eq 0, ← m0TapeK_zero]
  have h := m0_run_aux 8 (le_refl 8)
  simpa [m0TapeK_eight, m0State] using h




lemma run_right_rewrite_uniform {q : Fin 170} {src dst : Fin 20}
    (hδ : seqTM.delta q src = some (dst, Move.right, q)) :
    ∀ (base : ℕ → Fin 20) (p r : ℕ), p ≤ r →
      (∀ i, p ≤ i → i < r → base i = src) →
      runStepsFn seqTM (base, p, q) (r - p) =
        ((fun i => if p ≤ i ∧ i < r then dst else base i), r, q) := by
  have key : ∀ d, ∀ (base : ℕ → Fin 20) (p r : ℕ), p ≤ r → r - p = d →
      (∀ i, p ≤ i → i < r → base i = src) →
      runStepsFn seqTM (base, p, q) d =
        ((fun i => if p ≤ i ∧ i < r then dst else base i), r, q) := by
    intro d
    induction d with
    | zero =>
        intro base p r hpr hd hbase
        have hp : p = r := by omega
        rw [hp]
        have hfun : (fun i => if r ≤ i ∧ i < r then dst else base i) = base := by
          funext i; have hnot : ¬ (r ≤ i ∧ i < r) := by omega
          rw [if_neg hnot]
        rw [hfun]
        rfl
    | succ d ih =>
        intro base p r hpr hd hbase
        have hlt : p < r := by omega
        have hstep : runStepsFn seqTM (base, p, q) 1 =
            (Function.update base p dst, p + 1, q) := by
          rw [run_one_right (h := by rw [hbase p (le_refl p) hlt]; exact hδ)]
        have h1 : runStepsFn seqTM (base, p, q) (d + 1) =
            runStepsFn seqTM (runStepsFn seqTM (base, p, q) 1) d := by
          rw [show d + 1 = 1 + d by omega, runStepsFn_add]
        rw [h1, hstep]
        have hbase' : ∀ i, p + 1 ≤ i → i < r → (Function.update base p dst) i = src := by
          intro i hi hir
          have hne : i ≠ p := by omega
          rw [show (Function.update base p dst) i = base i by simp [Function.update, hne]]
          exact hbase i (by omega) hir
        have hrec := ih (Function.update base p dst) (p + 1) r (by omega) (by omega) hbase'
        rw [hrec]
        congr 1
        funext i
        by_cases hi : i = p
        · rw [hi]
          have hnot : ¬ (p + 1 ≤ p ∧ p < r) := by omega
          rw [if_neg hnot, if_pos (by omega : p ≤ p ∧ p < r)]
          simp [Function.update]
        · by_cases h1 : p + 1 ≤ i ∧ i < r
          · have h2 : p ≤ i ∧ i < r := ⟨by omega, h1.2⟩
            rw [if_pos h1, if_pos h2]
          · have h2 : ¬ (p ≤ i ∧ i < r) := by
              intro h
              exact h1 ⟨by omega, h.2⟩
            rw [if_neg h1, if_neg h2]
            simp [Function.update, hi]
  intro base p r hpr hbase
  exact key (r - p) base p r hpr rfl hbase

lemma run_left_rewrite_uniform {q : Fin 170} {src dst : Fin 20}
    (hδ : seqTM.delta q src = some (dst, Move.left, q)) :
    ∀ (base : ℕ → Fin 20) (r p : ℕ), r ≤ p →
      (∀ i, r < i → i ≤ p → base i = src) →
      runStepsFn seqTM (base, p, q) (p - r) =
        ((fun i => if r < i ∧ i ≤ p then dst else base i), r, q) := by
  have key : ∀ d, ∀ (base : ℕ → Fin 20) (r p : ℕ), r ≤ p → p - r = d →
      (∀ i, r < i → i ≤ p → base i = src) →
      runStepsFn seqTM (base, p, q) d =
        ((fun i => if r < i ∧ i ≤ p then dst else base i), r, q) := by
    intro d
    induction d with
    | zero =>
        intro base r p hrp hd hbase
        have hp : p = r := by omega
        rw [hp]
        have hfun : (fun i => if r < i ∧ i ≤ r then dst else base i) = base := by
          funext i; have hnot : ¬ (r < i ∧ i ≤ r) := by omega
          rw [if_neg hnot]
        rw [hfun]
        rfl
    | succ d ih =>
        intro base r p hrp hd hbase
        have hlt : r < p := by omega
        have hstep : runStepsFn seqTM (base, p, q) 1 =
            (Function.update base p dst, p - 1, q) := by
          rw [run_one_left (h := by rw [hbase p hlt (le_refl p)]; exact hδ)]
        have h1 : runStepsFn seqTM (base, p, q) (d + 1) =
            runStepsFn seqTM (runStepsFn seqTM (base, p, q) 1) d := by
          rw [show d + 1 = 1 + d by omega, runStepsFn_add]
        rw [h1, hstep]
        have hbase' : ∀ i, r < i → i ≤ p - 1 → (Function.update base p dst) i = src := by
          intro i hi hip
          have hne : i ≠ p := by omega
          rw [show (Function.update base p dst) i = base i by simp [Function.update, hne]]
          exact hbase i hi (by omega)
        have hrec := ih (Function.update base p dst) r (p - 1) (by omega) (by omega) hbase'
        rw [hrec]
        congr 1
        funext i
        by_cases hi : i = p
        · rw [hi]
          have hnot : ¬ (r < p ∧ p ≤ p - 1) := by omega
          rw [if_neg hnot, if_pos (by omega : r < p ∧ p ≤ p)]
          simp [Function.update]
        · by_cases h2 : r < i ∧ i ≤ p - 1
          · have h1 : r < i ∧ i ≤ p := ⟨h2.1, by omega⟩
            rw [if_pos h1, if_pos h2]
          · have h1 : ¬ (r < i ∧ i ≤ p) := by
              intro h; exact h2 ⟨h.1, by omega⟩
            rw [if_neg h1, if_neg h2]
            simp [Function.update, hi]
  intro base r p hrp hbase
  exact key (p - r) base r p hrp rfl hbase



def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

def sqSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => sqSum n + (n + 1) ^ 2

def triIters : ℕ → ℕ
  | 0 => 0
  | n + 1 => triIters n + (2 * (n + 1) * (n + 2) + 6 * (n + 1) + 3) +
      2 * (n + 1) * tri n

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := rfl
lemma sqSum_succ (n : ℕ) : sqSum (n + 1) = sqSum n + (n + 1) ^ 2 := rfl
lemma triIters_succ (n : ℕ) :
    triIters (n + 1) = triIters n + (2 * (n + 1) * (n + 2) + 6 * (n + 1) + 3) +
      2 * (n + 1) * tri n := rfl

structure TriHyp (qF qS qA qB qPL qMark qRest qBackU : Fin 170)
    (symE symO symOut : Fin 20) : Prop where
  hF_U : seqTM.delta qF sU = some (sT, Move.right, qA)
  hS_U : seqTM.delta qS sU = some (sT, Move.right, qA)
  hS_E : seqTM.delta qS symE = some (symE, Move.left, qPL)
  hA_Z : seqTM.delta qA sZ = some (symOut, Move.left, qB)
  hA_NZ : ∀ a, a ≠ sZ → seqTM.delta qA a = some (a, Move.right, qA)
  hB_T : seqTM.delta qB sT = some (sT, Move.right, qS)
  hB_NT : ∀ a, a ≠ sT → seqTM.delta qB a = some (a, Move.left, qB)
  hPL_T : seqTM.delta qPL sT = some (sT, Move.left, qPL)
  hPL_NT : ∀ a, a ≠ sT → seqTM.delta qPL a = some (a, Move.right, qMark)
  hMark : seqTM.delta qMark sT = some (sUp, Move.right, qRest)
  hRest_T : seqTM.delta qRest sT = some (sU, Move.right, qRest)
  hRest_E : seqTM.delta qRest symE = some (symE, Move.left, qBackU)
  hBU_UP : seqTM.delta qBackU sUp = some (sUp, Move.right, qF)
  hBU_NUP : ∀ a, a ≠ sUp → seqTM.delta qBackU a = some (a, Move.left, qBackU)
  hU_t : sU ≠ sT
  hU_up : sU ≠ sUp
  hU_z : sU ≠ sZ
  hUp_t : sUp ≠ sT
  hE_t : symE ≠ sT
  hO_t : symO ≠ sT
  hOut_t : symOut ≠ sT
  hE_z : symE ≠ sZ
  hO_z : symO ≠ sZ
  hOut_z : symOut ≠ sZ

variable {qF qS qA qB qPL qMark qRest qBackU : Fin 170} {symE symO symOut : Fin 20}

/-- 处理一个源标记：写 `sT`、追加一个输出标记、返回 `qS`。 -/
lemma tri_mark_append (H : TriHyp qF qS qA qB qPL qMark qRest qBackU symE symO symOut)
    {q0 : Fin 170} (h0U : seqTM.delta q0 sU = some (sT, Move.right, qA))
    (t : ℕ → Fin 20) (x E out : ℕ) (hxE : x < E)
    (hx : t x = sU)
    (hsrc : ∀ i, x < i → i < E → t i = sU)
    (hE : t E = symE) (hO : t (E + 1) = symO)
    (hout : ∀ j, j < out → t (E + 2 + j) = symOut)
    (hZ : t (E + 2 + out) = sZ) :
    runStepsFn seqTM (t, x, q0) (2 * (E + 1 + out - x) + 3) =
      ((fun i => if i = x then sT else if i = E + 2 + out then symOut else t i),
        x + 1, qS) := by
  set D := E + 1 + out - x with hD
  set Z := E + 2 + out with hZdef
  -- step 1
  have hstep1 : runStepsFn seqTM (t, x, q0) 1 =
      (Function.update t x sT, x + 1, qA) := by
    rw [run_one_right (h := by rw [hx]; exact h0U)]
  -- 2. qA scan right from x+1 to Z
  have hDZ : Z - (x + 1) = D := by omega
  have hcellA : ∀ i, x + 1 ≤ i → i < Z → (Function.update t x sT) i ≠ sZ := by
    intro i hi hiZ
    have hne : i ≠ x := by omega
    rw [show (Function.update t x sT) i = t i by simp [Function.update, hne]]
    by_cases hiE : i < E
    · rw [hsrc i (by omega) hiE]; exact H.hU_z
    · by_cases hiEeq : i = E
      · subst hiEeq; rw [hE]; exact H.hE_z
      · by_cases hiO : i = E + 1
        · subst hiO; rw [hO]; exact H.hO_z
        · have hj : i - (E + 2) < out := by omega
          have hje : i = E + 2 + (i - (E + 2)) := by omega
          rw [hje, hout _ hj]; exact H.hOut_z
  have hscanA : runStepsFn seqTM (Function.update t x sT, x + 1, qA) D =
      (Function.update t x sT, Z, qA) := by
    rw [← hDZ]
    exact run_right_pred (P := fun a => a ≠ sZ) (by omega) (fun a ha => H.hA_NZ a ha) hcellA
  -- 3. qA at Z writes symOut
  have hZcell : (Function.update t x sT) Z = sZ := by
    have hne : Z ≠ x := by omega
    rw [show (Function.update t x sT) Z = t Z by simp [Function.update, hne]]
    exact hZ
  have hstepZ : runStepsFn seqTM (Function.update t x sT, Z, qA) 1 =
      (Function.update (Function.update t x sT) Z symOut, Z - 1, qB) := by
    rw [run_one_left (h := by rw [hZcell]; exact H.hA_Z)]
  -- 4. qB scan left from Z-1 to x
  set t2 := Function.update (Function.update t x sT) Z symOut with ht2
  have hcellB : ∀ i, x < i → i ≤ Z - 1 → t2 i ≠ sT := by
    intro i hxi hiZ
    have hneX : i ≠ x := by omega
    have hneZ : i ≠ Z := by omega
    rw [show t2 i = t i by simp [t2, Function.update, hneX, hneZ]]
    by_cases hiE : i < E
    · rw [hsrc i hxi hiE]; exact H.hU_t
    · by_cases hiEeq : i = E
      · subst hiEeq; rw [hE]; exact H.hE_t
      · by_cases hiO : i = E + 1
        · subst hiO; rw [hO]; exact H.hO_t
        · have hj : i - (E + 2) < out := by omega
          have hje : i = E + 2 + (i - (E + 2)) := by omega
          rw [hje, hout _ hj]; exact H.hOut_t
  have hscanB : runStepsFn seqTM (t2, Z - 1, qB) D = (t2, x, qB) := by
    have hlen : Z - 1 - x = D := by omega
    rw [← hlen]
    exact run_left_pred (P := fun a => a ≠ sT) (by omega) (fun a ha => H.hB_NT a ha) hcellB
  -- 5. qB at x writes sT, moves right
  have hxcell : t2 x = sT := by
    have hneZ : x ≠ Z := by omega
    rw [show t2 x = Function.update t x sT x by simp [t2, Function.update, hneZ]]
    simp [Function.update]
  have hupd : Function.update t2 x sT = t2 := by
    funext i
    by_cases hi : i = x
    · rw [hi]; simp [Function.update, hxcell]
    · simp [Function.update, hi]
  have hstepX : runStepsFn seqTM (t2, x, qB) 1 = (t2, x + 1, qS) := by
    rw [run_one_right (h := by rw [hxcell]; exact H.hB_T), hupd]
  -- 组合
  have h12 : runStepsFn seqTM (t, x, q0) (1 + D) = (Function.update t x sT, Z, qA) :=
    run_add hstep1 hscanA
  have h123 : runStepsFn seqTM (t, x, q0) (1 + D + 1) = (t2, Z - 1, qB) :=
    run_add h12 hstepZ
  have h1234 : runStepsFn seqTM (t, x, q0) (1 + D + 1 + D) = (t2, x, qB) :=
    run_add h123 hscanB
  have h12345 : runStepsFn seqTM (t, x, q0) (1 + D + 1 + D + 1) = (t2, x + 1, qS) :=
    run_add h1234 hstepX
  have hcount : 2 * D + 3 = 1 + D + 1 + D + 1 := by omega
  rw [hcount, h12345]
  congr 1
  funext i
  by_cases hix : i = x
  · rw [hix]
    have h1 : x = x := rfl
    have h2 : ¬ (x = Z) := by omega
    simp only [if_pos h1, if_neg h2]
    exact hxcell
  · by_cases hiZ : i = Z
    · rw [hiZ]
      have h1 : ¬ (Z = x) := by omega
      simp [t2, Function.update, h1]
    · have h1 : ¬ (i = x) := hix
      have h2 : ¬ (i = Z) := hiZ
      simp [t2, Function.update, h1, h2]

/-- 一轮收尾：把 `sT` 恢复为 `sU`，标记首个源位为 `sUp`，回到 `qF` 并前进一步。 -/
lemma tri_finish (H : TriHyp qF qS qA qB qPL qMark qRest qBackU symE symO symOut)
    (t : ℕ → Fin 20) (p E : ℕ) (hp1 : 1 ≤ p) (hpE : p < E)
    (hprev : t (p - 1) ≠ sT)
    (hsrc : ∀ i, p ≤ i → i < E → t i = sT)
    (hE : t E = symE) :
    runStepsFn seqTM (t, E, qS) (3 * (E - p) + 3) =
      ((fun i => if i = p then sUp else if p ≤ i ∧ i < E then sU else t i), p + 1, qF) := by
  have hEp : E - 1 - (p - 1) = E - p := by omega
  -- 1. qS at E reads symE, moves left
  have h1 : runStepsFn seqTM (t, E, qS) 1 = (t, E - 1, qPL) := by
    have hupd : Function.update t E symE = t := by
      rw [← hE]; exact update_self_eq t E
    rw [run_one_left (h := by rw [hE]; exact H.hS_E), hupd]
  -- 2. qPL scans left over sT to p-1
  have h2 : runStepsFn seqTM (t, E - 1, qPL) (E - p) = (t, p - 1, qPL) := by
    rw [← hEp]
    exact run_left_pred (P := fun a => a = sT) (by omega)
      (fun a ha => by rw [ha]; exact H.hPL_T)
      (fun i hi hip => by
        have h1 : p ≤ i := by omega
        have h2 : i < E := by omega
        rw [hsrc i h1 h2])
  -- 3. qPL at p-1 stops
  have h3 : runStepsFn seqTM (t, p - 1, qPL) 1 = (t, p, qMark) := by
    rw [run_one_right (h := H.hPL_NT (t (p - 1)) hprev), update_self_eq]
    have : p - 1 + 1 = p := by omega
    rw [this]
  -- 4. qMark at p
  have h4 : runStepsFn seqTM (t, p, qMark) 1 =
      (Function.update t p sUp, p + 1, qRest) := by
    rw [run_one_right (h := by rw [hsrc p (le_refl p) hpE]; exact H.hMark)]
  set t1 := Function.update t p sUp with ht1
  -- 5. qRest rewrites sT->sU on [p+1,E)
  have hbase5 : ∀ i, p + 1 ≤ i → i < E → t1 i = sT := by
    intro i hi hiE
    have hne : i ≠ p := by omega
    rw [show t1 i = t i by simp [t1, Function.update, hne]]
    exact hsrc i (by omega) hiE
  have h5 : runStepsFn seqTM (t1, p + 1, qRest) (E - (p + 1)) =
      ((fun i => if p + 1 ≤ i ∧ i < E then sU else t1 i), E, qRest) :=
    run_right_rewrite_uniform (q := qRest) (src := sT) (dst := sU) H.hRest_T
      t1 (p + 1) E (by omega) hbase5
  set t2 := (fun i => if p + 1 ≤ i ∧ i < E then sU else t1 i) with ht2
  have ht2_in : ∀ i, p + 1 ≤ i → i < E → t2 i = sU := by
    intro i hi hiE
    simp only [t2]; rw [if_pos ⟨hi, hiE⟩]
  have ht2_out : ∀ i, ¬ (p + 1 ≤ i ∧ i < E) → t2 i = t1 i := by
    intro i h
    simp only [t2]; rw [if_neg h]
  have ht1_eq : ∀ i, i ≠ p → t1 i = t i := by
    intro i hi
    simp [t1, Function.update, hi]
  -- 6. qRest at E stops
  have h2E : t2 E = symE := by
    have hnot : ¬ (p + 1 ≤ E ∧ E < E) := by omega
    have hne : E ≠ p := by omega
    simp [t2, hnot, t1, Function.update, hne, hE]
  have h6 : runStepsFn seqTM (t2, E, qRest) 1 = (t2, E - 1, qBackU) := by
    have hupd : Function.update t2 E symE = t2 := by
      rw [← h2E]; exact update_self_eq t2 E
    rw [run_one_left (h := by rw [h2E]; exact H.hRest_E), hupd]
  -- 7. qBackU scans left over sU to p
  have hbase7 : ∀ i, p < i → i ≤ E - 1 → t2 i = sU := by
    intro i hi hiE
    exact ht2_in i (by omega) (by omega)
  have hlen7 : E - 1 - p = E - p - 1 := by omega
  have h7 : runStepsFn seqTM (t2, E - 1, qBackU) (E - p - 1) = (t2, p, qBackU) := by
    rw [← hlen7]
    exact run_left_pred (P := fun a => a = sU) (by omega)
      (fun a ha => by
        rw [ha]
        exact H.hBU_NUP sU H.hU_up)
      (fun i hi hip => by
        rw [hbase7 i (by omega) hip])
  -- 8. qBackU at p stops
  have hpcell : t2 p = sUp := by
    have hnot : ¬ (p + 1 ≤ p ∧ p < E) := by omega
    simp [t2, hnot, t1, Function.update]
  have hupd : Function.update t2 p sUp = t2 := by
    funext i
    by_cases hi : i = p
    · rw [hi]; simp [Function.update, hpcell]
    · simp [Function.update, hi]
  have h8 : runStepsFn seqTM (t2, p, qBackU) 1 = (t2, p + 1, qF) := by
    rw [run_one_right (h := by rw [hpcell]; exact H.hBU_UP), hupd]
  -- 组合
  have h12 : runStepsFn seqTM (t, E, qS) (1 + (E - p)) = (t, p - 1, qPL) :=
    run_add h1 h2
  have h123 : runStepsFn seqTM (t, E, qS) (1 + (E - p) + 1) = (t, p, qMark) :=
    run_add h12 h3
  have h1234 : runStepsFn seqTM (t, E, qS) (1 + (E - p) + 1 + 1) =
      (t1, p + 1, qRest) := run_add h123 h4
  have h12345 : runStepsFn seqTM (t, E, qS) (1 + (E - p) + 1 + 1 + (E - (p + 1))) =
      (t2, E, qRest) := run_add h1234 h5
  have h123456 : runStepsFn seqTM (t, E, qS)
      (1 + (E - p) + 1 + 1 + (E - (p + 1)) + 1) = (t2, E - 1, qBackU) :=
    run_add h12345 h6
  have h1234567 : runStepsFn seqTM (t, E, qS)
      (1 + (E - p) + 1 + 1 + (E - (p + 1)) + 1 + (E - p - 1)) =
      (t2, p, qBackU) := run_add h123456 h7
  have h12345678 : runStepsFn seqTM (t, E, qS)
      (1 + (E - p) + 1 + 1 + (E - (p + 1)) + 1 + (E - p - 1) + 1) =
      (t2, p + 1, qF) := run_add h1234567 h8
  have hcount : 3 * (E - p) + 3 =
      1 + (E - p) + 1 + 1 + (E - (p + 1)) + 1 + (E - p - 1) + 1 := by omega
  rw [hcount, h12345678]
  congr 1
  funext i
  by_cases hip : i = p
  · rw [hip]
    simp only [if_pos rfl]
    exact hpcell
  · by_cases h1 : p + 1 ≤ i ∧ i < E
    · have h2 : p ≤ i ∧ i < E := ⟨by omega, h1.2⟩
      rw [ht2_in i h1.1 h1.2, if_neg hip, if_pos h2]
    · by_cases h2 : p ≤ i ∧ i < E
      · have h1' : p + 1 ≤ i ∧ i < E := by omega
        exact absurd h1' h1
      · rw [ht2_out i h1, ht1_eq i hip, if_neg hip, if_neg h2]

/-- 连续处理 `r` 个源标记（`qS` 状态下的后缀扫描），追加 `r` 个输出标记。 -/
lemma tri_suffix (H : TriHyp qF qS qA qB qPL qMark qRest qBackU symE symO symOut) :
    ∀ (t : ℕ → Fin 20) (p r out : ℕ),
      (∀ i, p ≤ i → i < p + r → t i = sU) →
      t (p + r) = symE → t (p + r + 1) = symO →
      (∀ j, j < out → t (p + r + 2 + j) = symOut) →
      (∀ j, j < r → t (p + r + 2 + out + j) = sZ) →
      runStepsFn seqTM (t, p, qS) (r * (2 * (r + 1 + out) + 3)) =
        ((fun i => if p ≤ i ∧ i < p + r then sT
                   else if p + r + 2 ≤ i ∧ i < p + r + 2 + (out + r) then symOut
                   else t i), p + r, qS) := by
  have key : ∀ r : ℕ, ∀ (t : ℕ → Fin 20) (p out : ℕ),
      (∀ i, p ≤ i → i < p + r → t i = sU) →
      t (p + r) = symE → t (p + r + 1) = symO →
      (∀ j, j < out → t (p + r + 2 + j) = symOut) →
      (∀ j, j < r → t (p + r + 2 + out + j) = sZ) →
      runStepsFn seqTM (t, p, qS) (r * (2 * (r + 1 + out) + 3)) =
        ((fun i => if p ≤ i ∧ i < p + r then sT
                   else if p + r + 2 ≤ i ∧ i < p + r + 2 + (out + r) then symOut
                   else t i), p + r, qS) := by
    intro r
    induction r with
    | zero =>
        intro t p out hsrc hE hO hout hZall
        have hpost : (fun i => if p ≤ i ∧ i < p + 0 then sT
                     else if p + 0 + 2 ≤ i ∧ i < p + 0 + 2 + (out + 0) then symOut
                     else t i) = t := by
          funext i
          have hnot1 : ¬ (p ≤ i ∧ i < p + 0) := by omega
          by_cases h2 : p + 0 + 2 ≤ i ∧ i < p + 0 + 2 + (out + 0)
          · have hj : i - (p + 2) < out := by omega
            have hje : i = p + 2 + (i - (p + 2)) := by omega
            rw [if_neg hnot1, if_pos h2, hje, hout _ hj]
          · rw [if_neg hnot1, if_neg h2]
        rw [hpost, Nat.zero_mul]
        rfl
    | succ r ih =>
        intro t p out hsrc hE hO hout hZall
        -- 先处理第一个源标记
        have hmark := tri_mark_append H (q0 := qS) H.hS_U t p (p + (r + 1)) out
          (by omega) (hsrc p (le_refl p) (by omega)) (fun i hi hiE => hsrc i (by omega) hiE)
          hE hO hout (hZall 0 (by omega))
        set Z := p + (r + 1) + 2 + out with hZdef
        set t1 := (fun i => if i = p then sT else if i = Z then symOut else t i) with ht1
        have hmark' : runStepsFn seqTM (t, p, qS) (2 * (r + 2 + out) + 3) =
            (t1, p + 1, qS) := by
          have hlen : 2 * (p + (r + 1) + 1 + out - p) + 3 = 2 * (r + 2 + out) + 3 := by omega
          rw [← hlen]
          have hZeq : p + (r + 1) + 2 + out = Z := by rw [hZdef]
          simpa [t1, hZeq] using hmark
        -- 剩余 r 个标记
        have hsrc1 : ∀ i, p + 1 ≤ i → i < p + 1 + r → t1 i = sU := by
          intro i hi hiE
          have hneP : i ≠ p := by omega
          have hneZ : i ≠ Z := by omega
          have h1 : t1 i = t i := by simp [t1, hneP, hneZ]
          rw [h1]
          exact hsrc i (by omega) (by omega)
        have hE1 : t1 (p + 1 + r) = symE := by
          have hneP : p + 1 + r ≠ p := by omega
          have hneZ : p + 1 + r ≠ Z := by omega
          have h1 : t1 (p + 1 + r) = t (p + 1 + r) := by simp [t1, hneP, hneZ]
          rw [h1]
          have heq : p + 1 + r = p + (r + 1) := by omega
          rw [heq]; exact hE
        have hO1 : t1 (p + 1 + r + 1) = symO := by
          have hneP : p + 1 + r + 1 ≠ p := by omega
          have hneZ : p + 1 + r + 1 ≠ Z := by omega
          have h1 : t1 (p + 1 + r + 1) = t (p + 1 + r + 1) := by simp [t1, hneP, hneZ]
          rw [h1]
          have heq : p + 1 + r + 1 = p + (r + 1) + 1 := by omega
          rw [heq]; exact hO
        have hout1 : ∀ j, j < out + 1 → t1 (p + 1 + r + 2 + j) = symOut := by
          intro j hj
          by_cases hjo : j < out
          · have hneP : p + 1 + r + 2 + j ≠ p := by omega
            have hneZ : p + 1 + r + 2 + j ≠ Z := by omega
            have h1 : t1 (p + 1 + r + 2 + j) = t (p + 1 + r + 2 + j) := by simp [t1, hneP, hneZ]
            rw [h1]
            have heq : p + 1 + r + 2 + j = p + (r + 1) + 2 + j := by omega
            rw [heq]; exact hout j hjo
          · have hjEq : j = out := by omega
            rw [hjEq]
            have hZeq : p + 1 + r + 2 + out = Z := by omega
            have hZne : Z ≠ p := by omega
            rw [hZeq]
            simp [t1, hZne]
        have hZall1 : ∀ j, j < r → t1 (p + 1 + r + 2 + (out + 1) + j) = sZ := by
          intro j hj
          have hneP : p + 1 + r + 2 + (out + 1) + j ≠ p := by omega
          have hneZ : p + 1 + r + 2 + (out + 1) + j ≠ Z := by omega
          have h1 : t1 (p + 1 + r + 2 + (out + 1) + j) =
              t (p + 1 + r + 2 + (out + 1) + j) := by simp [t1, hneP, hneZ]
          rw [h1]
          have h := hZall (j + 1) (by omega)
          have heq : p + 1 + r + 2 + (out + 1) + j = p + (r + 1) + 2 + out + (j + 1) := by omega
          rw [heq]; exact h
        have hsuf := ih t1 (p + 1) (out + 1) hsrc1 hE1 hO1 hout1 hZall1
        have htotal : runStepsFn seqTM (t, p, qS)
            ((2 * (r + 2 + out) + 3) + r * (2 * (r + 1 + (out + 1)) + 3)) =
            ((fun i => if p + 1 ≤ i ∧ i < p + 1 + r then sT
                       else if p + 1 + r + 2 ≤ i ∧ i < p + 1 + r + 2 + (out + 1 + r) then symOut
                       else t1 i), p + 1 + r, qS) :=
          run_add hmark' hsuf
        have hD : r + 1 + (out + 1) = r + 2 + out := by omega
        have hcount : (r + 1) * (2 * (r + 1 + 1 + out) + 3) =
            (2 * (r + 2 + out) + 3) + r * (2 * (r + 1 + (out + 1)) + 3) := by
          rw [hD]; ring
        rw [hcount, htotal]
        apply Prod.ext
        · funext i
          dsimp only
          by_cases hip : i = p
          · rw [hip]
            have hL1 : ¬ (p + 1 ≤ p ∧ p < p + 1 + r) := by omega
            have hL2 : ¬ (p + 1 + r + 2 ≤ p ∧ p < p + 1 + r + 2 + (out + 1 + r)) := by omega
            have hR : p ≤ p ∧ p < p + (r + 1) := by omega
            have ht1p : t1 p = sT := by simp [t1]
            rw [if_neg hL1, if_neg hL2, ht1p, if_pos hR]
          · by_cases hsrcR : p ≤ i ∧ i < p + (r + 1)
            · have h2 : p + 1 ≤ i ∧ i < p + 1 + r := by omega
              have ht2val : (if p + 1 ≤ i ∧ i < p + 1 + r then sT
                         else if p + 1 + r + 2 ≤ i ∧ i < p + 1 + r + 2 + (out + 1 + r) then symOut
                         else t1 i) = sT := by rw [if_pos h2]
              rw [ht2val, if_pos hsrcR]
            · by_cases houtR : p + (r + 1) + 2 ≤ i ∧ i < p + (r + 1) + 2 + (out + (r + 1))
              · have h2 : p + 1 + r + 2 ≤ i ∧ i < p + 1 + r + 2 + (out + 1 + r) := by omega
                have h3 : ¬ (p ≤ i ∧ i < p + (r + 1)) := hsrcR
                have h1' : ¬ (p + 1 ≤ i ∧ i < p + 1 + r) := by omega
                have ht2val : (if p + 1 ≤ i ∧ i < p + 1 + r then sT
                          else if p + 1 + r + 2 ≤ i ∧ i < p + 1 + r + 2 + (out + 1 + r) then symOut
                          else t1 i) = symOut := by rw [if_neg h1', if_pos h2]
                rw [ht2val, if_neg h3, if_pos houtR]
              · have h1' : ¬ (p + 1 ≤ i ∧ i < p + 1 + r) := by
                  intro h; exact hsrcR ⟨by omega, by omega⟩
                have h2' : ¬ (p + 1 + r + 2 ≤ i ∧ i < p + 1 + r + 2 + (out + 1 + r)) := by
                  intro h; exact houtR ⟨by omega, by omega⟩
                have h3 : ¬ (p ≤ i ∧ i < p + (r + 1)) := hsrcR
                have h4 : ¬ (p + (r + 1) + 2 ≤ i ∧ i < p + (r + 1) + 2 + (out + (r + 1))) := houtR
                have hne : i ≠ p := hip
                have hneZ : i ≠ Z := by
                  intro h; apply houtR
                  subst h
                  constructor <;> omega
                have ht1val : t1 i = t i := by simp [t1, hne, hneZ]
                rw [if_neg h1', if_neg h2', ht1val, if_neg h3, if_neg h4]
        · apply Prod.ext
          · dsimp only
            omega
          · rfl
  intro t p r out hsrc hE hO hout hZall
  exact key r t p out hsrc hE hO hout hZall

/-- 一轮三角循环：处理 `r` 个源标记，追加 `r` 个输出标记，首标记记为 `sUp`。 -/
lemma tri_iter (H : TriHyp qF qS qA qB qPL qMark qRest qBackU symE symO symOut)
    (t : ℕ → Fin 20) (p r out : ℕ) (hp1 : 1 ≤ p) (hr : 1 ≤ r)
    (hprev : t (p - 1) ≠ sT)
    (hsrc : ∀ i, p ≤ i → i < p + r → t i = sU)
    (hE : t (p + r) = symE) (hO : t (p + r + 1) = symO)
    (hout : ∀ j, j < out → t (p + r + 2 + j) = symOut)
    (hZall : ∀ j, j < r → t (p + r + 2 + out + j) = sZ) :
    runStepsFn seqTM (t, p, qF) (2 * r * (r + 1 + out) + 6 * r + 3) =
      ((fun i => if i = p then sUp else if p < i ∧ i < p + r then sU
                 else if p + r + 2 ≤ i ∧ i < p + r + 2 + (out + r) then symOut
                 else t i), p + 1, qF) := by
  set D := r + 1 + out with hD
  set Z := p + r + 2 + out with hZdef
  -- 首标记
  have hmark := tri_mark_append H (q0 := qF) H.hF_U t p (p + r) out
    (by omega) (hsrc p (le_refl p) (by omega)) (fun i hi hiE => hsrc i (by omega) hiE)
    hE hO hout (hZall 0 (by omega))
  set t1 := (fun i => if i = p then sT else if i = Z then symOut else t i) with ht1
  have ht1_p : t1 p = sT := by simp [t1]
  have ht1_Z : t1 Z = symOut := by
    have hZne : Z ≠ p := by omega
    simp [t1, hZne]
  have ht1_other : ∀ i, i ≠ p → i ≠ Z → t1 i = t i := by
    intro i hp hZ
    simp only [t1]
    rw [if_neg hp, if_neg hZ]
  have hmark' : runStepsFn seqTM (t, p, qF) (2 * D + 3) = (t1, p + 1, qS) := by
    have hlen : 2 * (p + r + 1 + out - p) + 3 = 2 * D + 3 := by rw [hD]; omega
    rw [← hlen]
    simpa [t1, Z] using hmark
  -- 剩余 r-1 个标记
  have hsrc1 : ∀ i, p + 1 ≤ i → i < p + 1 + (r - 1) → t1 i = sU := by
    intro i hi hiE
    have hneP : i ≠ p := by omega
    have hneZ : i ≠ Z := by rw [hZdef]; omega
    have h1 : t1 i = t i := ht1_other i hneP hneZ
    rw [h1]
    exact hsrc i (by omega) (by omega)
  have hE1 : t1 (p + 1 + (r - 1)) = symE := by
    have hEq : p + 1 + (r - 1) = p + r := by omega
    rw [hEq]
    have hneP : p + r ≠ p := by omega
    have hneZ : p + r ≠ Z := by rw [hZdef]; omega
    have h1 : t1 (p + r) = t (p + r) := ht1_other (p + r) hneP hneZ
    rw [h1]; exact hE
  have hO1 : t1 (p + 1 + (r - 1) + 1) = symO := by
    have hEq : p + 1 + (r - 1) + 1 = p + r + 1 := by omega
    rw [hEq]
    have hneP : p + r + 1 ≠ p := by omega
    have hneZ : p + r + 1 ≠ Z := by rw [hZdef]; omega
    have h1 : t1 (p + r + 1) = t (p + r + 1) := ht1_other (p + r + 1) hneP hneZ
    rw [h1]; exact hO
  have hout1 : ∀ j, j < out + 1 → t1 (p + 1 + (r - 1) + 2 + j) = symOut := by
    intro j hj
    have hEq : p + 1 + (r - 1) + 2 + j = p + r + 2 + j := by omega
    rw [hEq]
    by_cases hjo : j < out
    · have hneP : p + r + 2 + j ≠ p := by omega
      have hneZ : p + r + 2 + j ≠ Z := by rw [hZdef]; omega
      have h1 : t1 (p + r + 2 + j) = t (p + r + 2 + j) := ht1_other (p + r + 2 + j) hneP hneZ
      rw [h1, hout j hjo]
    · have hjEq : j = out := by omega
      rw [hjEq]
      have hZeq : p + r + 2 + out = Z := by rw [hZdef]
      rw [hZeq, ht1_Z]
  have hZall1 : ∀ j, j < r - 1 → t1 (p + 1 + (r - 1) + 2 + (out + 1) + j) = sZ := by
    intro j hj
    have hEq : p + 1 + (r - 1) + 2 + (out + 1) + j = p + r + 2 + out + (j + 1) := by omega
    rw [hEq]
    have hneP : p + r + 2 + out + (j + 1) ≠ p := by omega
    have hneZ : p + r + 2 + out + (j + 1) ≠ Z := by rw [hZdef]; omega
    have h1 : t1 (p + r + 2 + out + (j + 1)) = t (p + r + 2 + out + (j + 1)) :=
      ht1_other _ hneP hneZ
    rw [h1]
    exact hZall (j + 1) (by omega)
  have hsuf := tri_suffix H t1 (p + 1) (r - 1) (out + 1) hsrc1 hE1 hO1 hout1 hZall1
  have hEqE : p + 1 + (r - 1) = p + r := by omega
  have hEqO : out + 1 + (r - 1) = out + r := by omega
  have hD' : r - 1 + 1 + (out + 1) = D := by rw [hD]; omega
  rw [hEqE, hEqO, hD'] at hsuf
  set t2 := (fun i => if p + 1 ≤ i ∧ i < p + r then sT
              else if p + r + 2 ≤ i ∧ i < p + r + 2 + (out + r) then symOut else t1 i) with ht2
  have ht2_in : ∀ i, p + 1 ≤ i → i < p + r → t2 i = sT := by
    intro i h1 h2
    simp only [t2]; rw [if_pos ⟨h1, h2⟩]
  have ht2_out : ∀ i, p + r + 2 ≤ i → i < p + r + 2 + (out + r) → t2 i = symOut := by
    intro i h1 h2
    simp only [t2]
    rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
  have ht2_other : ∀ i, ¬ (p + 1 ≤ i ∧ i < p + r) →
      ¬ (p + r + 2 ≤ i ∧ i < p + r + 2 + (out + r)) → t2 i = t1 i := by
    intro i h1 h2
    simp only [t2]; rw [if_neg h1, if_neg h2]
  have hsuf' : runStepsFn seqTM (t1, p + 1, qS) ((r - 1) * (2 * D + 3)) =
      (t2, p + r, qS) := by simpa [t2] using hsuf
  -- 收尾
  have hprev2 : t2 (p - 1) ≠ sT := by
    have h1 : t2 (p - 1) = t1 (p - 1) := ht2_other _ (by omega) (by omega)
    rw [h1]
    have hneP : p - 1 ≠ p := by omega
    have hneZ : p - 1 ≠ Z := by rw [hZdef]; omega
    have h2 : t1 (p - 1) = t (p - 1) := ht1_other _ hneP hneZ
    rw [h2]; exact hprev
  have hsrc2 : ∀ i, p ≤ i → i < p + r → t2 i = sT := by
    intro i hi hiE
    by_cases hip : i = p
    · rw [hip]
      have hnot1 : ¬ (p + 1 ≤ p ∧ p < p + r) := by omega
      have hnot2 : ¬ (p + r + 2 ≤ p ∧ p < p + r + 2 + (out + r)) := by omega
      rw [show t2 p = t1 p from ht2_other p (by omega) (by omega)]
      exact ht1_p
    · have h1 : p + 1 ≤ i ∧ i < p + r := by omega
      rw [show t2 i = sT from ht2_in i h1.1 h1.2]
  have hE2 : t2 (p + r) = symE := by
    have hnot1 : ¬ (p + 1 ≤ p + r ∧ p + r < p + r) := by omega
    have hnot2 : ¬ (p + r + 2 ≤ p + r ∧ p + r < p + r + 2 + (out + r)) := by omega
    rw [show t2 (p + r) = t1 (p + r) from ht2_other _ hnot1 hnot2]
    have hneP : p + r ≠ p := by omega
    have hneZ : p + r ≠ Z := by rw [hZdef]; omega
    have h1 : t1 (p + r) = t (p + r) := ht1_other (p + r) hneP hneZ
    rw [h1]; exact hE
  have hfin := tri_finish H t2 p (p + r) hp1 (by omega) hprev2 hsrc2 hE2
  -- 组合
  have h1 : runStepsFn seqTM (t, p, qF) ((2 * D + 3) + (r - 1) * (2 * D + 3)) =
      (t2, p + r, qS) := run_add hmark' hsuf'
  have h2 : runStepsFn seqTM (t, p, qF)
      ((2 * D + 3) + (r - 1) * (2 * D + 3) + (3 * ((p + r) - p) + 3)) =
      ((fun i => if i = p then sUp else if p ≤ i ∧ i < p + r then sU else t2 i), p + 1, qF) :=
    run_add h1 hfin
  have hdiff : (p + r) - p = r := by omega
  have hmerge : (r - 1) * (2 * D + 3) + (2 * D + 3) = r * (2 * D + 3) := by
    have hr1 : (r - 1) + 1 = r := by omega
    calc (r - 1) * (2 * D + 3) + (2 * D + 3)
        = ((r - 1) + 1) * (2 * D + 3) := by ring
      _ = r * (2 * D + 3) := by rw [hr1]
  have hcount : 2 * r * (r + 1 + out) + 6 * r + 3 =
      (2 * D + 3) + (r - 1) * (2 * D + 3) + (3 * ((p + r) - p) + 3) := by
    rw [hdiff]
    calc 2 * r * (r + 1 + out) + 6 * r + 3
        = r * (2 * D + 3) + (3 * r + 3) := by rw [hD]; ring
      _ = ((r - 1) * (2 * D + 3) + (2 * D + 3)) + (3 * r + 3) := by rw [hmerge]
      _ = (2 * D + 3) + (r - 1) * (2 * D + 3) + (3 * r + 3) := by ring
  rw [hcount, h2]
  congr 1
  funext i
  by_cases hip : i = p
  · rw [hip]; simp
  · by_cases hsrcR : p < i ∧ i < p + r
    · have h4 : p ≤ i ∧ i < p + r := ⟨by omega, hsrcR.2⟩
      simp only [if_pos h4, if_neg hip, if_pos hsrcR]
    · have h1 : ¬ (p ≤ i ∧ i < p + r) := by
        intro h; exact hsrcR ⟨by omega, h.2⟩
      rw [if_neg h1, if_neg hsrcR]
      by_cases houtR : p + r + 2 ≤ i ∧ i < p + r + 2 + (out + r)
      · have hnot1 : ¬ (p + 1 ≤ i ∧ i < p + r) := by omega
        rw [show t2 i = symOut from ht2_out i houtR.1 houtR.2, if_pos houtR]
      · have hnot1 : ¬ (p + 1 ≤ i ∧ i < p + r) := by omega
        have hnot2 : ¬ (p + r + 2 ≤ i ∧ i < p + r + 2 + (out + r)) := houtR
        have hne : i ≠ p := hip
        have hZne : i ≠ Z := by
          intro h; apply houtR
          rw [h, hZdef]
          constructor <;> omega
        rw [show t2 i = t1 i from ht2_other i hnot1 hnot2,
          show t1 i = t i from ht1_other i hne hZne, if_neg houtR]

/-- 完整的三角阶段：从 `a0` 起 `n` 个源标记，追加 `T(n)` 个输出标记。 -/
lemma tri_run (H : TriHyp qF qS qA qB qPL qMark qRest qBackU symE symO symOut) :
    ∀ (t : ℕ → Fin 20) (a0 n out0 : ℕ), 1 ≤ a0 →
      t (a0 - 1) ≠ sT →
      (∀ i, a0 ≤ i → i < a0 + n → t i = sU) →
      t (a0 + n) = symE → t (a0 + n + 1) = symO →
      (∀ j, j < out0 → t (a0 + n + 2 + j) = symOut) →
      (∀ j, t (a0 + n + 2 + out0 + j) = sZ) →
      runStepsFn seqTM (t, a0, qF) (triIters n + 2 * out0 * tri n) =
        ((fun i => if a0 ≤ i ∧ i < a0 + n then sUp
                   else if a0 + n + 2 ≤ i ∧ i < a0 + n + 2 + (out0 + tri n) then symOut
                   else t i), a0 + n, qF) := by
  have key : ∀ n : ℕ, ∀ (t : ℕ → Fin 20) (a0 out0 : ℕ), 1 ≤ a0 →
      t (a0 - 1) ≠ sT →
      (∀ i, a0 ≤ i → i < a0 + n → t i = sU) →
      t (a0 + n) = symE → t (a0 + n + 1) = symO →
      (∀ j, j < out0 → t (a0 + n + 2 + j) = symOut) →
      (∀ j, t (a0 + n + 2 + out0 + j) = sZ) →
      runStepsFn seqTM (t, a0, qF) (triIters n + 2 * out0 * tri n) =
        ((fun i => if a0 ≤ i ∧ i < a0 + n then sUp
                   else if a0 + n + 2 ≤ i ∧ i < a0 + n + 2 + (out0 + tri n) then symOut
                   else t i), a0 + n, qF) := by
    intro n
    induction n with
    | zero =>
        intro t a0 out0 ha0 hprev hsrc hE hO hout hZ
        have hpost : (fun i => if a0 ≤ i ∧ i < a0 + 0 then sUp
                     else if a0 + 0 + 2 ≤ i ∧ i < a0 + 0 + 2 + (out0 + tri 0) then symOut
                     else t i) = t := by
          funext i
          have hnot1 : ¬ (a0 ≤ i ∧ i < a0 + 0) := by omega
          have htri0 : tri 0 = 0 := rfl
          rw [htri0]
          by_cases h2 : a0 + 0 + 2 ≤ i ∧ i < a0 + 0 + 2 + (out0 + 0)
          · have hj : i - (a0 + 2) < out0 := by omega
            have hje : i = a0 + 2 + (i - (a0 + 2)) := by omega
            rw [if_neg hnot1, if_pos h2, hje]
            have h := hout _ hj
            simpa using h.symm
          · rw [if_neg hnot1, if_neg h2]
        rw [hpost]
        have hzero : triIters 0 + 2 * out0 * tri 0 = 0 := by simp [triIters, tri]
        rw [hzero]
        rfl
    | succ n ih =>
        intro t a0 out0 ha0 hprev hsrc hE hO hout hZ
        -- 一轮
        have hiter := tri_iter H t a0 (n + 1) out0 ha0 (by omega) hprev
          (fun i hi hiE => hsrc i hi hiE) hE hO hout (fun j _ => hZ j)
        set t1 := (fun i => if i = a0 then sUp else if a0 < i ∧ i < a0 + (n + 1) then sU
                    else if a0 + (n + 1) + 2 ≤ i ∧ i < a0 + (n + 1) + 2 + (out0 + (n + 1)) then symOut
                    else t i) with ht1
        have ht1_a0 : t1 a0 = sUp := by simp [t1]
        have ht1_up : ∀ i, a0 < i → i < a0 + (n + 1) → t1 i = sU := by
          intro i h1 h2
          simp only [t1]
          rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
        have ht1_out : ∀ i, a0 + (n + 1) + 2 ≤ i → i < a0 + (n + 1) + 2 + (out0 + (n + 1)) → t1 i = symOut := by
          intro i h1 h2
          simp only [t1]
          rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
        have ht1_other : ∀ i, i ≠ a0 → ¬ (a0 < i ∧ i < a0 + (n + 1)) →
            ¬ (a0 + (n + 1) + 2 ≤ i ∧ i < a0 + (n + 1) + 2 + (out0 + (n + 1))) → t1 i = t i := by
          intro i h1 h2 h3
          simp only [t1]
          rw [if_neg h1, if_neg h2, if_neg h3]
        have hiter' : runStepsFn seqTM (t, a0, qF)
            (2 * (n + 1) * (n + 1 + 1 + out0) + 6 * (n + 1) + 3) = (t1, a0 + 1, qF) := by
          have hEq : 2 * (n + 1) * ((n + 1) + 1 + out0) + 6 * (n + 1) + 3 =
              2 * (n + 1) * (n + 1 + 1 + out0) + 6 * (n + 1) + 3 := by ring
          rw [← hEq]
          simpa [t1] using hiter
        -- 剩余 n 个
        have hsrc1 : ∀ i, a0 + 1 ≤ i → i < a0 + 1 + n → t1 i = sU := by
          intro i hi hiE
          have h1 : a0 < i := by omega
          have h2 : i < a0 + (n + 1) := by omega
          exact ht1_up i h1 h2
        have hE1 : t1 (a0 + 1 + n) = symE := by
          have heq : a0 + 1 + n = a0 + (n + 1) := by omega
          rw [heq]
          have h1 : a0 + (n + 1) ≠ a0 := by omega
          have h2 : ¬ (a0 < a0 + (n + 1) ∧ a0 + (n + 1) < a0 + (n + 1)) := by omega
          have h3 : ¬ (a0 + (n + 1) + 2 ≤ a0 + (n + 1) ∧
              a0 + (n + 1) < a0 + (n + 1) + 2 + (out0 + (n + 1))) := by omega
          rw [show t1 (a0 + (n + 1)) = t (a0 + (n + 1)) from ht1_other _ h1 h2 h3]
          exact hE
        have hO1 : t1 (a0 + 1 + n + 1) = symO := by
          have heq : a0 + 1 + n + 1 = a0 + (n + 1) + 1 := by omega
          rw [heq]
          have h1 : a0 + (n + 1) + 1 ≠ a0 := by omega
          have h2 : ¬ (a0 < a0 + (n + 1) + 1 ∧ a0 + (n + 1) + 1 < a0 + (n + 1)) := by omega
          have h3 : ¬ (a0 + (n + 1) + 2 ≤ a0 + (n + 1) + 1 ∧
              a0 + (n + 1) + 1 < a0 + (n + 1) + 2 + (out0 + (n + 1))) := by omega
          rw [show t1 (a0 + (n + 1) + 1) = t (a0 + (n + 1) + 1) from ht1_other _ h1 h2 h3]
          exact hO
        have hout1 : ∀ j, j < out0 + (n + 1) → t1 (a0 + 1 + n + 2 + j) = symOut := by
          intro j hj
          have hpos : a0 + 1 + n + 2 + j = a0 + (n + 1) + 2 + j := by omega
          rw [hpos]
          exact ht1_out _ (by omega) (by omega)
        have hZ1 : ∀ j, t1 (a0 + 1 + n + 2 + (out0 + (n + 1)) + j) = sZ := by
          intro j
          have hpos : a0 + 1 + n + 2 + (out0 + (n + 1)) + j =
              a0 + (n + 1) + 2 + out0 + (n + 1 + j) := by omega
          rw [hpos]
          have h1 : a0 + (n + 1) + 2 + out0 + (n + 1 + j) ≠ a0 := by omega
          have h2 : ¬ (a0 < a0 + (n + 1) + 2 + out0 + (n + 1 + j) ∧
              a0 + (n + 1) + 2 + out0 + (n + 1 + j) < a0 + (n + 1)) := by omega
          have h3 : ¬ (a0 + (n + 1) + 2 ≤ a0 + (n + 1) + 2 + out0 + (n + 1 + j) ∧
              a0 + (n + 1) + 2 + out0 + (n + 1 + j) < a0 + (n + 1) + 2 + (out0 + (n + 1))) := by omega
          rw [show t1 (a0 + (n + 1) + 2 + out0 + (n + 1 + j)) =
              t (a0 + (n + 1) + 2 + out0 + (n + 1 + j)) from ht1_other _ h1 h2 h3]
          have h := hZ (n + 1 + j)
          have heq : a0 + (n + 1) + 2 + out0 + (n + 1 + j) = a0 + (n + 1) + 2 + out0 + (n + 1 + j) := rfl
          exact h
        have hsuf := ih t1 (a0 + 1) (out0 + (n + 1)) (by omega)
          (by rw [show a0 + 1 - 1 = a0 by omega, ht1_a0]; decide) hsrc1 hE1 hO1 hout1 hZ1
        set t2 := (fun i => if a0 + 1 ≤ i ∧ i < a0 + 1 + n then sUp
                    else if a0 + 1 + n + 2 ≤ i ∧ i < a0 + 1 + n + 2 + ((out0 + (n + 1)) + tri n) then symOut
                    else t1 i) with ht2
        have ht2_up : ∀ i, a0 + 1 ≤ i → i < a0 + 1 + n → t2 i = sUp := by
          intro i h1 h2; simp only [t2]; rw [if_pos ⟨h1, h2⟩]
        have ht2_out : ∀ i, a0 + 1 + n + 2 ≤ i → i < a0 + 1 + n + 2 + ((out0 + (n + 1)) + tri n) → t2 i = symOut := by
          intro i h1 h2; simp only [t2]; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
        have ht2_other : ∀ i, ¬ (a0 + 1 ≤ i ∧ i < a0 + 1 + n) →
            ¬ (a0 + 1 + n + 2 ≤ i ∧ i < a0 + 1 + n + 2 + ((out0 + (n + 1)) + tri n)) → t2 i = t1 i := by
          intro i h1 h2; simp only [t2]; rw [if_neg h1, if_neg h2]
        have hsuf' : runStepsFn seqTM (t1, a0 + 1, qF) (triIters n + 2 * (out0 + (n + 1)) * tri n) =
            (t2, a0 + 1 + n, qF) := by simpa [t2] using hsuf
        have htotal : runStepsFn seqTM (t, a0, qF)
            ((2 * (n + 1) * (n + 1 + 1 + out0) + 6 * (n + 1) + 3) +
              (triIters n + 2 * (out0 + (n + 1)) * tri n)) = (t2, a0 + 1 + n, qF) :=
          run_add hiter' hsuf'
        have hcount : triIters (n + 1) + 2 * out0 * tri (n + 1) =
            (2 * (n + 1) * (n + 1 + 1 + out0) + 6 * (n + 1) + 3) +
              (triIters n + 2 * (out0 + (n + 1)) * tri n) := by
          rw [triIters_succ, tri_succ]; ring
        rw [hcount, htotal]
        apply Prod.ext
        · funext i
          dsimp only
          by_cases hip : i = a0
          · rw [hip]
            have h1 : ¬ (a0 + 1 ≤ a0 ∧ a0 < a0 + 1 + n) := by omega
            have h2 : ¬ (a0 + 1 + n + 2 ≤ a0 ∧ a0 < a0 + 1 + n + 2 + ((out0 + (n + 1)) + tri n)) := by omega
            have h3 : a0 ≤ a0 ∧ a0 < a0 + (n + 1) := by omega
            have h4 : ¬ (a0 + (n + 1) + 2 ≤ a0 ∧ a0 < a0 + (n + 1) + 2 + (out0 + tri (n + 1))) := by omega
            rw [show t2 a0 = t1 a0 from ht2_other _ (by omega) (by omega), ht1_a0, if_pos h3]
          · by_cases hsrcR : a0 + 1 ≤ i ∧ i < a0 + 1 + n
            · have h4 : a0 < i ∧ i < a0 + (n + 1) := ⟨by omega, by omega⟩
              have h5 : a0 ≤ i ∧ i < a0 + (n + 1) := ⟨by omega, by omega⟩
              rw [show t2 i = sUp from ht2_up i hsrcR.1 hsrcR.2, if_pos h5]
            · by_cases houtR : a0 + (n + 1) + 2 ≤ i ∧ i < a0 + (n + 1) + 2 + (out0 + tri (n + 1))
              · have h2 : a0 + 1 + n + 2 ≤ i ∧ i < a0 + 1 + n + 2 + ((out0 + (n + 1)) + tri n) := by
                  have htri : tri (n + 1) = tri n + (n + 1) := tri_succ n
                  rw [htri] at houtR; constructor <;> omega
                have h1 : ¬ (a0 + 1 ≤ i ∧ i < a0 + 1 + n) := by omega
                have h3 : ¬ (a0 ≤ i ∧ i < a0 + (n + 1)) := by omega
                rw [show t2 i = symOut from ht2_out i h2.1 h2.2, if_neg h3, if_pos houtR]
              · have hnot1 : ¬ (a0 + 1 ≤ i ∧ i < a0 + 1 + n) := by omega
                have hnot2 : ¬ (a0 + 1 + n + 2 ≤ i ∧ i < a0 + 1 + n + 2 + ((out0 + (n + 1)) + tri n)) := by
                  intro hh
                  apply houtR
                  have htri : tri (n + 1) = tri n + (n + 1) := tri_succ n
                  rw [htri]; constructor <;> omega
                have hnot3 : ¬ (a0 ≤ i ∧ i < a0 + (n + 1)) := by
                  intro hh; exact hsrcR ⟨by omega, by omega⟩
                have hnot4 : ¬ (a0 + (n + 1) + 2 ≤ i ∧ i < a0 + (n + 1) + 2 + (out0 + tri (n + 1))) := houtR
                have hne : i ≠ a0 := hip
                have hnotin : ¬ (a0 < i ∧ i < a0 + (n + 1)) := by omega
                have hnotout1 : ¬ (a0 + (n + 1) + 2 ≤ i ∧ i < a0 + (n + 1) + 2 + (out0 + (n + 1))) := by
                  intro hh; apply houtR
                  constructor
                  · exact hh.1
                  · have htri : tri (n + 1) = tri n + (n + 1) := tri_succ n
                    rw [htri]; have := hh.2; omega
                rw [show t2 i = t1 i from ht2_other i hnot1 hnot2,
                  show t1 i = t i from ht1_other i hne hnotin hnotout1, if_neg hnot3, if_neg hnot4]
        · apply Prod.ext
          · dsimp only
            omega
          · rfl
  intro t a0 n out0 ha0 hprev hsrc hE hO hout hZ
  exact key n t a0 out0 ha0 hprev hsrc hE hO hout hZ



/-! ### 三角阶段的两个实例 -/

lemma d20_u : seqTM.delta q20 sU = some (sT, Move.right, q22) := by decide
lemma d21_u : seqTM.delta q21 sU = some (sT, Move.right, q22) := by decide
lemma d21_e : seqTM.delta q21 sE = some (sE, Move.left, q31) := by decide
lemma d22_z : seqTM.delta q22 sZ = some (sU, Move.left, q23) := by decide
lemma d22_nz : ∀ a : Fin 20, a ≠ sZ → seqTM.delta q22 a = some (a, Move.right, q22) := by
  intro a ha; simp only [seqTM, q22]; rw [if_neg ha]
lemma d23_t : seqTM.delta q23 sT = some (sT, Move.right, q21) := by decide
lemma d23_nt : ∀ a : Fin 20, a ≠ sT → seqTM.delta q23 a = some (a, Move.left, q23) := by
  intro a ha; simp only [seqTM, q23]; rw [if_neg ha]
lemma d31_t : seqTM.delta q31 sT = some (sT, Move.left, q31) := by decide
lemma d31_nt : ∀ a : Fin 20, a ≠ sT → seqTM.delta q31 a = some (a, Move.right, q32) := by
  intro a ha; simp only [seqTM, q31]; rw [if_neg ha]
lemma d32_t : seqTM.delta q32 sT = some (sUp, Move.right, q33) := by decide
lemma d33_t : seqTM.delta q33 sT = some (sU, Move.right, q33) := by decide
lemma d33_e : seqTM.delta q33 sE = some (sE, Move.left, q34) := by decide
lemma d34_up : seqTM.delta q34 sUp = some (sUp, Move.right, q20) := by decide
lemma d34_nup : ∀ a : Fin 20, a ≠ sUp → seqTM.delta q34 a = some (a, Move.left, q34) := by
  intro a ha; simp only [seqTM, q34]; rw [if_neg ha]

lemma triHyp0 : TriHyp q20 q21 q22 q23 q31 q32 q33 q34 sE sY sU where
  hF_U := d20_u
  hS_U := d21_u
  hS_E := d21_e
  hA_Z := d22_z
  hA_NZ := d22_nz
  hB_T := d23_t
  hB_NT := d23_nt
  hPL_T := d31_t
  hPL_NT := d31_nt
  hMark := d32_t
  hRest_T := d33_t
  hRest_E := d33_e
  hBU_UP := d34_up
  hBU_NUP := d34_nup
  hU_t := by decide
  hU_up := by decide
  hU_z := by decide
  hUp_t := by decide
  hE_t := by decide
  hO_t := by decide
  hOut_t := by decide
  hE_z := by decide
  hO_z := by decide
  hOut_z := by decide

lemma d80_u : seqTM.delta q80 sU = some (sT, Move.right, q82) := by decide
lemma d81_u : seqTM.delta q81 sU = some (sT, Move.right, q82) := by decide
lemma d81_e : seqTM.delta q81 sE = some (sE, Move.left, q91) := by decide
lemma d82_z : seqTM.delta q82 sZ = some (sW, Move.left, q83) := by decide
lemma d82_nz : ∀ a : Fin 20, a ≠ sZ → seqTM.delta q82 a = some (a, Move.right, q82) := by
  intro a ha; simp only [seqTM, q82]; rw [if_neg ha]
lemma d83_t : seqTM.delta q83 sT = some (sT, Move.right, q81) := by decide
lemma d83_nt : ∀ a : Fin 20, a ≠ sT → seqTM.delta q83 a = some (a, Move.left, q83) := by
  intro a ha; simp only [seqTM, q83]; rw [if_neg ha]
lemma d91_t : seqTM.delta q91 sT = some (sT, Move.left, q91) := by decide
lemma d91_nt : ∀ a : Fin 20, a ≠ sT → seqTM.delta q91 a = some (a, Move.right, q92) := by
  intro a ha; simp only [seqTM, q91]; rw [if_neg ha]
lemma d92_t : seqTM.delta q92 sT = some (sUp, Move.right, q93) := by decide
lemma d93_t : seqTM.delta q93 sT = some (sU, Move.right, q93) := by decide
lemma d93_e : seqTM.delta q93 sE = some (sE, Move.left, q94) := by decide
lemma d94_up : seqTM.delta q94 sUp = some (sUp, Move.right, q80) := by decide
lemma d94_nup : ∀ a : Fin 20, a ≠ sUp → seqTM.delta q94 a = some (a, Move.left, q94) := by
  intro a ha; simp only [seqTM, q94]; rw [if_neg ha]

lemma triHyp1 : TriHyp q80 q81 q82 q83 q91 q92 q93 q94 sE sI sW where
  hF_U := d80_u
  hS_U := d81_u
  hS_E := d81_e
  hA_Z := d82_z
  hA_NZ := d82_nz
  hB_T := d83_t
  hB_NT := d83_nt
  hPL_T := d91_t
  hPL_NT := d91_nt
  hMark := d92_t
  hRest_T := d93_t
  hRest_E := d93_e
  hBU_UP := d94_up
  hBU_NUP := d94_nup
  hU_t := by decide
  hU_up := by decide
  hU_z := by decide
  hUp_t := by decide
  hE_t := by decide
  hO_t := by decide
  hOut_t := by decide
  hE_z := by decide
  hO_z := by decide
  hOut_z := by decide

/-! ### 初始布置 -/

def setupTape (m : ℕ) : ℕ → Fin 20 :=
  fun i => if i = 0 then sL
    else if 1 ≤ i ∧ i ≤ m + 1 then sU
    else if i = m + 2 then sE
    else if i = m + 3 then sY
    else sZ

lemma setupTape_zero (m : ℕ) : setupTape m 0 = sL := by simp [setupTape]
lemma setupTape_U (m : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1) : setupTape m i = sU := by
  simp only [setupTape]; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma setupTape_E (m : ℕ) : setupTape m (m + 2) = sE := by
  simp only [setupTape]; rw [if_neg (by omega), if_neg (by omega)]; simp
lemma setupTape_Y (m : ℕ) : setupTape m (m + 3) = sY := by
  simp only [setupTape]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
lemma setupTape_Z (m : ℕ) {i : ℕ} (h0 : i ≠ 0) (h1 : ¬ (1 ≤ i ∧ i ≤ m + 1))
    (h2 : i ≠ m + 2) (h3 : i ≠ m + 3) : setupTape m i = sZ := by
  simp only [setupTape]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]

lemma d0_z : seqTM.delta q0 sZ = some (sL, Move.right, q10) := by decide
lemma d20_e : seqTM.delta q20 sE = some (sE, Move.right, q50) := by decide
lemma d10_z : seqTM.delta q10 sZ = some (sU, Move.right, q10) := by decide
lemma d10_e : seqTM.delta q10 sE = some (sU, Move.right, q11) := by decide
lemma d11_any : ∀ a : Fin 20, seqTM.delta q11 a = some (sU, Move.right, q12) := by
  simp [seqTM, q11]
lemma d12_any : ∀ a : Fin 20, seqTM.delta q12 a = some (sE, Move.right, q13) := by
  simp [seqTM, q12]
lemma d13_any : ∀ a : Fin 20, seqTM.delta q13 a = some (sY, Move.right, q14) := by
  simp [seqTM, q13]
lemma d14_l : seqTM.delta q14 sL = some (sL, Move.right, q20) := by decide
lemma d14_nl : ∀ a : Fin 20, a ≠ sL → seqTM.delta q14 a = some (a, Move.left, q14) := by
  intro a ha; simp only [seqTM, q14]; rw [if_neg ha]

lemma setup_run (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn seqTM (cStart seqTM seqInit (compilerInput m)) (2 * m + 9) =
      (setupTape m, 1, q20) := by
  rw [cStart_eq m]
  -- 初始带
  set t0 := initTape m with ht0
  have h0 : t0 0 = sZ := by simp [t0, initTape, show 0 ≠ m by omega]
  -- 第 1 步
  have s1 : runStepsFn seqTM (t0, 0, q0) 1 = (Function.update t0 0 sL, 1, q10) := by
    rw [run_one_right (h := by rw [h0]; exact d0_z)]
  -- q10 扫描 1..m-1 的 sZ，再在 m 处读 sE
  have hbase1 : ∀ i, 1 ≤ i → i < m → (Function.update t0 0 sL) i = sZ := by
    intro i h1 h2
    have hne0 : i ≠ 0 := by omega
    have hnem : i ≠ m := by omega
    simp [t0, initTape, Function.update, hne0, hnem]
  have s2 : runStepsFn seqTM (Function.update t0 0 sL, 1, q10) (m - 1) =
      ((fun i => if 1 ≤ i ∧ i < m then sU else (Function.update t0 0 sL) i), m, q10) :=
    run_right_rewrite_uniform (q := q10) (src := sZ) (dst := sU) d10_z
      (Function.update t0 0 sL) 1 m (by omega) hbase1
  set t2 := (fun i => if 1 ≤ i ∧ i < m then sU else (Function.update t0 0 sL) i) with ht2
  have ht2_m : t2 m = sE := by
    have hnot : ¬ (1 ≤ m ∧ m < m) := by omega
    have hne0 : m ≠ 0 := by omega
    simp [t2, hnot, t0, initTape, Function.update, hne0]
  have s3 : runStepsFn seqTM (t2, m, q10) 1 = (Function.update t2 m sU, m + 1, q11) := by
    rw [run_one_right (h := by rw [ht2_m]; exact d10_e)]
  have s4 : runStepsFn seqTM (Function.update t2 m sU, m + 1, q11) 1 =
      (Function.update (Function.update t2 m sU) (m + 1) sU, m + 2, q12) := by
    rw [run_one_right (h := d11_any _)]
  have s5 : runStepsFn seqTM (Function.update (Function.update t2 m sU) (m + 1) sU, m + 2, q12) 1 =
      (Function.update (Function.update (Function.update t2 m sU) (m + 1) sU) (m + 2) sE, m + 3, q13) := by
    rw [run_one_right (h := d12_any _)]
  have s6 : runStepsFn seqTM
        (Function.update (Function.update (Function.update t2 m sU) (m + 1) sU) (m + 2) sE, m + 3, q13) 1 =
      (Function.update (Function.update (Function.update (Function.update t2 m sU) (m + 1) sU) (m + 2) sE) (m + 3) sY, m + 4, q14) := by
    rw [run_one_right (h := d13_any _)]
  set t5 := Function.update (Function.update (Function.update (Function.update t2 m sU) (m + 1) sU) (m + 2) sE) (m + 3) sY with ht5
  have ht5_eq : t5 = setupTape m := by
    funext i
    simp only [t5, t2, setupTape, Function.update, initTape]
    split_ifs
    all_goals first | rfl | omega | (simp_all [initTape, Function.update])
  -- q14 向左扫到 0
  have hbase14 : ∀ i, 0 < i → i ≤ m + 4 → setupTape m i ≠ sL := by
    intro i hi hiE
    by_cases h1 : i ≤ m + 1
    · rw [setupTape_U m (by omega) h1]; decide
    · by_cases h2 : i = m + 2
      · subst h2; rw [setupTape_E m]; decide
      · by_cases h3 : i = m + 3
        · subst h3; rw [setupTape_Y m]; decide
        · rw [setupTape_Z m (by omega) (by omega) h2 h3]; decide
  have s7 : runStepsFn seqTM (setupTape m, m + 4, q14) (m + 4) = (setupTape m, 0, q14) := by
    rw [show m + 4 = m + 4 - 0 by omega]
    exact run_left_pred (P := fun a => a ≠ sL) (by omega)
      (fun a ha => d14_nl a ha)
      (fun i hi hip => hbase14 i (by omega) (by omega))
  have s8 : runStepsFn seqTM (setupTape m, 0, q14) 1 = (setupTape m, 1, q20) := by
    have hcell : setupTape m 0 = sL := by simp [setupTape]
    rw [run_one_right (h := by rw [hcell]; exact d14_l)]
    congr 1
    rw [← hcell]
    exact update_self_eq (setupTape m) 0
  -- 组合
  have a1 : runStepsFn seqTM (t0, 0, q0) (1 + (m - 1)) = (t2, m, q10) := run_add s1 s2
  have a2 : runStepsFn seqTM (t0, 0, q0) (1 + (m - 1) + 1) = (Function.update t2 m sU, m + 1, q11) := run_add a1 s3
  have a3 : runStepsFn seqTM (t0, 0, q0) (1 + (m - 1) + 1 + 1) =
      (Function.update (Function.update t2 m sU) (m + 1) sU, m + 2, q12) := run_add a2 s4
  have a4 : runStepsFn seqTM (t0, 0, q0) (1 + (m - 1) + 1 + 1 + 1) =
      (Function.update (Function.update (Function.update t2 m sU) (m + 1) sU) (m + 2) sE, m + 3, q13) := run_add a3 s5
  have a5 : runStepsFn seqTM (t0, 0, q0) (1 + (m - 1) + 1 + 1 + 1 + 1) = (t5, m + 4, q14) := run_add a4 s6
  have a6 : runStepsFn seqTM (t0, 0, q0) (1 + (m - 1) + 1 + 1 + 1 + 1 + (m + 4)) = (setupTape m, 0, q14) := by
    rw [ht5_eq] at a5
    exact run_add a5 s7
  have a7 : runStepsFn seqTM (t0, 0, q0) (1 + (m - 1) + 1 + 1 + 1 + 1 + (m + 4) + 1) = (setupTape m, 1, q20) :=
    run_add a6 s8
  have hcount : 2 * m + 9 = 1 + (m - 1) + 1 + 1 + 1 + 1 + (m + 4) + 1 := by omega
  rw [hcount, a7]

/-! ### 第 0 三角阶段与擦除 -/

def phase0Tape (m : ℕ) : ℕ → Fin 20 :=
  fun i => if i = 0 then sL
    else if 1 ≤ i ∧ i ≤ m + 1 then sUp
    else if i = m + 2 then sE
    else if i = m + 3 then sY
    else if m + 4 ≤ i ∧ i < m + 4 + tri (m + 1) then sU
    else sZ

lemma phase0_run (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn seqTM (cStart seqTM seqInit (compilerInput m)) (2 * m + 9 + triIters (m + 1) + 1) =
      (phase0Tape m, m + 3, q50) := by
  have hsetup := setup_run m hm
  have hprev : setupTape m (1 - 1) ≠ sT := by
    rw [show (1 : ℕ) - 1 = 0 by omega, setupTape_zero m]; decide
  have hsrc : ∀ i, 1 ≤ i → i < 1 + (m + 1) → setupTape m i = sU := by
    intro i h1 h2
    exact setupTape_U m h1 (by omega)
  have hE : setupTape m (1 + (m + 1)) = sE := by
    have heq : 1 + (m + 1) = m + 2 := by omega
    rw [heq]; exact setupTape_E m
  have hO : setupTape m (1 + (m + 1) + 1) = sY := by
    have heq : 1 + (m + 1) + 1 = m + 3 := by omega
    rw [heq]; exact setupTape_Y m
  have hout : ∀ j, j < 0 → setupTape m (1 + (m + 1) + 2 + j) = sU := by
    intro j hj; omega
  have hZ : ∀ j, setupTape m (1 + (m + 1) + 2 + 0 + j) = sZ := by
    intro j
    have heq : 1 + (m + 1) + 2 + 0 + j = m + 4 + j := by omega
    rw [heq]
    exact setupTape_Z m (by omega) (by omega) (by omega) (by omega)
  have htri := tri_run triHyp0 (setupTape m) 1 (m + 1) 0 (by omega) hprev hsrc hE hO hout hZ
  set outTape := (fun i => if 1 ≤ i ∧ i < 1 + (m + 1) then sUp
                  else if 1 + (m + 1) + 2 ≤ i ∧ i < 1 + (m + 1) + 2 + (0 + tri (m + 1)) then sU
                  else setupTape m i) with houtdef
  have htri' : runStepsFn seqTM (setupTape m, 1, q20) (triIters (m + 1)) =
      (outTape, 1 + (m + 1), q20) := by
    have hzero : triIters (m + 1) + 2 * 0 * tri (m + 1) = triIters (m + 1) := by omega
    rw [← hzero]
    simpa [houtdef] using htri
  have hhead : 1 + (m + 1) = m + 2 := by omega
  rw [hhead] at htri'
  have hexit : runStepsFn seqTM (outTape, m + 2, q20) 1 = (outTape, m + 3, q50) := by
    have hcell : outTape (m + 2) = sE := by
      rw [houtdef]
      dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      exact setupTape_E m
    rw [run_one_right (h := by rw [hcell]; exact d20_e)]
    congr 1
    rw [← hcell]
    exact update_self_eq outTape (m + 2)
  have houtEq : outTape = phase0Tape m := by
    funext i
    rw [houtdef]
    dsimp only
    by_cases h0 : i = 0
    · subst h0
      rw [if_neg (by omega), if_neg (by omega)]
      simp [phase0Tape, setupTape_zero]
    · by_cases h1 : 1 ≤ i ∧ i ≤ m + 1
      · have hlt : i < 1 + (m + 1) := by omega
        rw [if_pos ⟨h1.1, hlt⟩]
        simp only [phase0Tape]
        rw [if_neg (by omega), if_pos ⟨h1.1, h1.2⟩]
      · by_cases h2 : i = m + 2
        · subst h2
          rw [if_neg (by omega), if_neg (by omega)]
          simp only [phase0Tape]
          rw [if_neg (by omega), if_neg (by omega)]
          simp
          exact setupTape_E m
        · by_cases h3 : i = m + 3
          · subst h3
            rw [if_neg (by omega), if_neg (by omega), setupTape_Y m]
            simp only [phase0Tape]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            simp
          · by_cases h4 : m + 4 ≤ i ∧ i < m + 4 + tri (m + 1)
            · have h4' : 1 + (m + 1) + 2 ≤ i ∧ i < 1 + (m + 1) + 2 + (0 + tri (m + 1)) := by omega
              rw [if_neg (by omega), if_pos h4']
              simp only [phase0Tape]
              rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h4]
            · have h4' : ¬ (1 + (m + 1) + 2 ≤ i ∧ i < 1 + (m + 1) + 2 + (0 + tri (m + 1))) := by omega
              rw [if_neg (by omega), if_neg h4', setupTape_Z m (by omega) (by omega) h2 h3]
              simp only [phase0Tape]
              rw [if_neg (by omega), if_neg (by omega), if_neg h2, if_neg h3, if_neg h4]
  have hphase : runStepsFn seqTM (setupTape m, 1, q20) (triIters (m + 1) + 1) =
      (phase0Tape m, m + 3, q50) := by
    have h := run_add htri' hexit
    rw [houtEq] at h
    exact h
  have htot := run_add hsetup hphase
  have hcount : 2 * m + 9 + triIters (m + 1) + 1 = (2 * m + 9) + (triIters (m + 1) + 1) := by omega
  rw [hcount, htot]

/-! ### phase0Tape 的取值 -/

lemma phase0Tape_zero (m : ℕ) : phase0Tape m 0 = sL := by simp [phase0Tape]
lemma phase0Tape_up (m : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1) : phase0Tape m i = sUp := by
  simp only [phase0Tape]; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma phase0Tape_E (m : ℕ) : phase0Tape m (m + 2) = sE := by
  simp only [phase0Tape]; rw [if_neg (by omega), if_neg (by omega)]; simp
lemma phase0Tape_Y (m : ℕ) : phase0Tape m (m + 3) = sY := by
  simp only [phase0Tape]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
lemma phase0Tape_U (m : ℕ) {i : ℕ} (h1 : m + 4 ≤ i) (h2 : i < m + 4 + tri (m + 1)) :
    phase0Tape m i = sU := by
  simp only [phase0Tape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma phase0Tape_Z (m : ℕ) {i : ℕ} (h0 : i ≠ 0) (h1 : ¬ (1 ≤ i ∧ i ≤ m + 1))
    (h2 : i ≠ m + 2) (h3 : i ≠ m + 3) (h4 : ¬ (m + 4 ≤ i ∧ i < m + 4 + tri (m + 1))) :
    phase0Tape m i = sZ := by
  simp only [phase0Tape]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-! ### q50 → q80 段 -/

def sourceTape (m : ℕ) : ℕ → Fin 20 :=
  fun i => if i = 0 then sL
    else if 1 ≤ i ∧ i ≤ m + 1 then sUp
    else if i = m + 2 then sE
    else if i = m + 3 then sY
    else if m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4) then sU
    else if i = m + 4 + (tri (m + 1) + 4) then sE
    else if i = m + 4 + (tri (m + 1) + 4) + 1 then sI
    else sZ

lemma sourceTape_zero (m : ℕ) : sourceTape m 0 = sL := by simp [sourceTape]
lemma sourceTape_up (m : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ m + 1) : sourceTape m i = sUp := by
  simp only [sourceTape]; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma sourceTape_E (m : ℕ) : sourceTape m (m + 2) = sE := by
  simp only [sourceTape]; rw [if_neg (by omega), if_neg (by omega)]; simp
lemma sourceTape_Y (m : ℕ) : sourceTape m (m + 3) = sY := by
  simp only [sourceTape]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
lemma sourceTape_U (m : ℕ) {i : ℕ} (h1 : m + 4 ≤ i) (h2 : i < m + 4 + (tri (m + 1) + 4)) :
    sourceTape m i = sU := by
  simp only [sourceTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma sourceTape_E2 (m : ℕ) : sourceTape m (m + 4 + (tri (m + 1) + 4)) = sE := by
  simp only [sourceTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp
lemma sourceTape_I (m : ℕ) : sourceTape m (m + 4 + (tri (m + 1) + 4) + 1) = sI := by
  simp only [sourceTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  simp
lemma sourceTape_Z (m : ℕ) {i : ℕ} (h0 : i ≠ 0) (h1 : ¬ (1 ≤ i ∧ i ≤ m + 1))
    (h2 : i ≠ m + 2) (h3 : i ≠ m + 3)
    (h4 : ¬ (m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4)))
    (h5 : i ≠ m + 4 + (tri (m + 1) + 4)) (h6 : i ≠ m + 4 + (tri (m + 1) + 4) + 1) :
    sourceTape m i = sZ := by
  simp only [sourceTape]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]

lemma d50 : seqTM.delta q50 sZ = some (sZ, Move.left, q51) := by decide
lemma d50_nz : ∀ a : Fin 20, a ≠ sZ → seqTM.delta q50 a = some (a, Move.right, q50) := by
  intro a ha; simp only [seqTM, q50]; rw [if_neg ha]
lemma d51_any : ∀ a : Fin 20, seqTM.delta q51 a = some (sU, Move.right, q60) := by simp [seqTM, q51]
lemma d60_any : ∀ a : Fin 20, seqTM.delta q60 a = some (sU, Move.right, q61) := by simp [seqTM, q60]
lemma d61_any : ∀ a : Fin 20, seqTM.delta q61 a = some (sU, Move.right, q62) := by simp [seqTM, q61]
lemma d62_any : ∀ a : Fin 20, seqTM.delta q62 a = some (sU, Move.right, q63) := by simp [seqTM, q62]
lemma d63_any : ∀ a : Fin 20, seqTM.delta q63 a = some (sU, Move.right, q64) := by simp [seqTM, q63]
lemma d64_any : ∀ a : Fin 20, seqTM.delta q64 a = some (sE, Move.right, q65) := by simp [seqTM, q64]
lemma d65_any : ∀ a : Fin 20, seqTM.delta q65 a = some (sI, Move.right, q66) := by simp [seqTM, q65]
lemma d66_y : seqTM.delta q66 sY = some (sY, Move.right, q80) := by decide
lemma d66_ny : ∀ a : Fin 20, a ≠ sY → seqTM.delta q66 a = some (a, Move.left, q66) := by
  intro a ha; simp only [seqTM, q66]; rw [if_neg ha]

lemma segment2_run (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn seqTM (phase0Tape m, m + 3, q50) (2 * tri (m + 1) + 17) =
      (sourceTape m, m + 4, q80) := by
  set y := tri (m + 1) with hy
  have hy3 : 3 ≤ y := by
    have hk : m + 1 = ((m - 1) + 1) + 1 := by omega
    rw [hy, hk, tri_succ, tri_succ]; omega
  -- 第一步：q50 向右扫到第一个空白
  have hscan : runStepsFn seqTM (phase0Tape m, m + 3, q50) (y + 1) =
      (phase0Tape m, m + 4 + y, q50) := by
    have hbase : ∀ i, m + 3 ≤ i → i < m + 4 + y → phase0Tape m i ≠ sZ := by
      intro i h1 h2
      by_cases h3 : i = m + 3
      · subst h3; rw [phase0Tape_Y m]; decide
      · have h4 : m + 4 ≤ i := by omega
        rw [phase0Tape_U m h4 (by omega)]; decide
    have h := run_right_pred (q := q50) (P := fun a => a ≠ sZ) (by omega)
      (fun a ha => d50_nz a ha) hbase
    have hlen : m + 4 + y - (m + 3) = y + 1 := by omega
    rwa [hlen] at h
  have hzcell : phase0Tape m (m + 4 + y) = sZ := by
    rw [phase0Tape_Z m (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hzstep : runStepsFn seqTM (phase0Tape m, m + 4 + y, q50) 1 =
      (phase0Tape m, m + 3 + y, q51) := by
    rw [run_one_left (h := by rw [hzcell]; exact d50)]
    have hupd : Function.update (phase0Tape m) (m + 4 + y) sZ = phase0Tape m := by
      rw [← hzcell]; exact update_self_eq (phase0Tape m) (m + 4 + y)
    rw [hupd, show m + 4 + y - 1 = m + 3 + y by omega]
  -- q51 到 q65 的逐步改写
  set t1 := Function.update (phase0Tape m) (m + 3 + y) sU with ht1
  have h51 : runStepsFn seqTM (phase0Tape m, m + 3 + y, q51) 1 =
      (t1, m + 4 + y, q60) := by
    have h := run_one_right (t := phase0Tape m) (p := m + 3 + y) (q := q51) (q' := q60)
      (sym := sU) (h := d51_any _)
    rw [show m + 3 + y + 1 = m + 4 + y by omega] at h
    exact h
  set t2 := Function.update t1 (m + 4 + y) sU with ht2
  have h60 : runStepsFn seqTM (t1, m + 4 + y, q60) 1 =
      (t2, m + 5 + y, q61) := by
    have h := run_one_right (t := t1) (p := m + 4 + y) (q := q60) (q' := q61)
      (sym := sU) (h := d60_any _)
    rw [show m + 4 + y + 1 = m + 5 + y by omega] at h
    exact h
  set t3 := Function.update t2 (m + 5 + y) sU with ht3
  have h61 : runStepsFn seqTM (t2, m + 5 + y, q61) 1 =
      (t3, m + 6 + y, q62) := by
    have h := run_one_right (t := t2) (p := m + 5 + y) (q := q61) (q' := q62)
      (sym := sU) (h := d61_any _)
    rw [show m + 5 + y + 1 = m + 6 + y by omega] at h
    exact h
  set t4 := Function.update t3 (m + 6 + y) sU with ht4
  have h62 : runStepsFn seqTM (t3, m + 6 + y, q62) 1 =
      (t4, m + 7 + y, q63) := by
    have h := run_one_right (t := t3) (p := m + 6 + y) (q := q62) (q' := q63)
      (sym := sU) (h := d62_any _)
    rw [show m + 6 + y + 1 = m + 7 + y by omega] at h
    exact h
  set t5 := Function.update t4 (m + 7 + y) sU with ht5
  have h63 : runStepsFn seqTM (t4, m + 7 + y, q63) 1 =
      (t5, m + 8 + y, q64) := by
    have h := run_one_right (t := t4) (p := m + 7 + y) (q := q63) (q' := q64)
      (sym := sU) (h := d63_any _)
    rw [show m + 7 + y + 1 = m + 8 + y by omega] at h
    exact h
  set t6 := Function.update t5 (m + 8 + y) sE with ht6
  have h64 : runStepsFn seqTM (t5, m + 8 + y, q64) 1 =
      (t6, m + 9 + y, q65) := by
    have h := run_one_right (t := t5) (p := m + 8 + y) (q := q64) (q' := q65)
      (sym := sE) (h := d64_any _)
    rw [show m + 8 + y + 1 = m + 9 + y by omega] at h
    exact h
  set t7 := Function.update t6 (m + 9 + y) sI with ht7
  have h65 : runStepsFn seqTM (t6, m + 9 + y, q65) 1 =
      (t7, m + 10 + y, q66) := by
    have h := run_one_right (t := t6) (p := m + 9 + y) (q := q65) (q' := q66)
      (sym := sI) (h := d65_any _)
    rw [show m + 9 + y + 1 = m + 10 + y by omega] at h
    exact h
  -- q66 向左扫回 sY
  have hY : t7 (m + 3) = sY := by
    rw [ht7, ht6, ht5, ht4, ht3, ht2, ht1]
    have hne1 : m + 3 ≠ m + 9 + y := by omega
    have hne2 : m + 3 ≠ m + 8 + y := by omega
    have hne3 : m + 3 ≠ m + 7 + y := by omega
    have hne4 : m + 3 ≠ m + 6 + y := by omega
    have hne5 : m + 3 ≠ m + 5 + y := by omega
    have hne6 : m + 3 ≠ m + 4 + y := by omega
    have hne7 : m + 3 ≠ m + 3 + y := by omega
    have hy0 : y ≠ 0 := by omega
    simp [Function.update, hne1, hne2, hne3, hne4, hne5, hne6, hne7, phase0Tape_Y m, hy0]
  have hscan2 : runStepsFn seqTM (t7, m + 10 + y, q66) (y + 7) =
      (t7, m + 3, q66) := by
    have hbase : ∀ i, m + 3 < i → i ≤ m + 10 + y → t7 i ≠ sY := by
      intro i h1 h2
      rw [ht7, ht6, ht5, ht4, ht3, ht2, ht1]
      by_cases hI : i = m + 9 + y
      · subst hI; simp [Function.update]; decide
      · by_cases hE : i = m + 8 + y
        · subst hE; simp [Function.update]; decide
        · by_cases h7 : i = m + 7 + y
          · subst h7; simp [Function.update]; decide
          · by_cases h6 : i = m + 6 + y
            · subst h6; simp [Function.update]; decide
            · by_cases h5 : i = m + 5 + y
              · subst h5; simp [Function.update]; decide
              · by_cases h4 : i = m + 4 + y
                · subst h4; simp [Function.update]; decide
                · by_cases h3 : i = m + 3 + y
                  · subst h3; simp [Function.update]; decide
                  · have hnot : ¬ (i = m + 9 + y) := hI
                    have hnot2 : ¬ (i = m + 8 + y) := hE
                    have hnot3 : ¬ (i = m + 7 + y) := h7
                    have hnot4 : ¬ (i = m + 6 + y) := h6
                    have hnot5 : ¬ (i = m + 5 + y) := h5
                    have hnot6 : ¬ (i = m + 4 + y) := h4
                    have hnot7 : ¬ (i = m + 3 + y) := h3
                    simp [Function.update, hnot, hnot2, hnot3, hnot4, hnot5, hnot6, hnot7]
                    by_cases hle : i ≤ m + 3 + y
                    · have hup : m + 4 ≤ i := by omega
                      have hlt : i < m + 4 + y := by omega
                      rw [phase0Tape_U m hup hlt]; decide
                    · have hz : phase0Tape m i = sZ := by
                        apply phase0Tape_Z m (by omega) (by omega) (by omega) (by omega)
                        intro hh; omega
                      rw [hz]; decide
    have h := run_left_pred (q := q66) (P := fun a => a ≠ sY) (by omega)
      (fun a ha => d66_ny a ha) hbase
    have hlen : m + 10 + y - (m + 3) = y + 7 := by omega
    rwa [hlen] at h
  have hYstep : runStepsFn seqTM (t7, m + 3, q66) 1 = (t7, m + 4, q80) := by
    rw [run_one_right (h := by rw [hY]; exact d66_y)]
    have hupd : Function.update t7 (m + 3) sY = t7 := by
      rw [← hY]; exact update_self_eq t7 (m + 3)
    rw [hupd, show m + 3 + 1 = m + 4 by omega]
  -- 组合
  have a1 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1) =
      (phase0Tape m, m + 3 + y, q51) := run_add hscan hzstep
  have a2 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1 + 1) =
      (t1, m + 4 + y, q60) := run_add a1 h51
  have a3 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1 + 1 + 1) =
      (t2, m + 5 + y, q61) := run_add a2 h60
  have a4 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1 + 1 + 1 + 1) =
      (t3, m + 6 + y, q62) := run_add a3 h61
  have a5 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1 + 1 + 1 + 1 + 1) =
      (t4, m + 7 + y, q63) := run_add a4 h62
  have a6 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1 + 1 + 1 + 1 + 1 + 1) =
      (t5, m + 8 + y, q64) := run_add a5 h63
  have a7 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
      (t6, m + 9 + y, q65) := run_add a6 h64
  have a8 : runStepsFn seqTM (phase0Tape m, m + 3, q50) ((y + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
      (t7, m + 10 + y, q66) := run_add a7 h65
  have a9 : runStepsFn seqTM (phase0Tape m, m + 3, q50)
      ((y + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (y + 7)) = (t7, m + 3, q66) := run_add a8 hscan2
  have a10 : runStepsFn seqTM (phase0Tape m, m + 3, q50)
      ((y + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (y + 7) + 1) = (t7, m + 4, q80) := run_add a9 hYstep
  have hcount : 2 * tri (m + 1) + 17 =
      (y + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (y + 7) + 1 := by rw [hy]; omega
  rw [hcount, a10]
  -- 末带等式
  have t7_val : ∀ i, t7 i =
      (if i = m + 9 + y then sI else if i = m + 8 + y then sE else if i = m + 7 + y then sU
       else if i = m + 6 + y then sU else if i = m + 5 + y then sU else if i = m + 4 + y then sU
       else if i = m + 3 + y then sU else phase0Tape m i) := by
    intro i
    rw [ht7, ht6, ht5, ht4, ht3, ht2, ht1]
    simp only [Function.update]
    split_ifs
    all_goals first | rfl | omega | simp_all
  have ht7_eq : t7 = sourceTape m := by
    funext i
    by_cases h0 : i = 0
    · subst h0
      rw [t7_val 0, phase0Tape_zero m, sourceTape_zero m]
      split_ifs <;> first | rfl | omega
    · by_cases h1 : 1 ≤ i ∧ i ≤ m + 1
      · have hne9 : i ≠ m + 9 + y := by omega
        have hne8 : i ≠ m + 8 + y := by omega
        have hne7 : i ≠ m + 7 + y := by omega
        have hne6 : i ≠ m + 6 + y := by omega
        have hne5 : i ≠ m + 5 + y := by omega
        have hne4 : i ≠ m + 4 + y := by omega
        have hne3 : i ≠ m + 3 + y := by omega
        rw [t7_val i, phase0Tape_up m h1.1 h1.2, sourceTape_up m h1.1 h1.2]
        simp [hne9, hne8, hne7, hne6, hne5, hne4, hne3]
      · by_cases h2 : i = m + 2
        · subst h2
          rw [t7_val (m + 2), phase0Tape_E m, sourceTape_E m]
          split_ifs <;> first | rfl | omega
        · by_cases h3 : i = m + 3
          · subst h3
            rw [t7_val (m + 3), phase0Tape_Y m, sourceTape_Y m]
            split_ifs <;> first | rfl | omega
          · by_cases h4 : m + 4 ≤ i ∧ i ≤ m + 3 + y
            · rw [t7_val i, phase0Tape_U m h4.1 (by omega), sourceTape_U m (by omega) (by omega)]
              split_ifs <;> first | rfl | omega
            · by_cases h5 : m + 4 + y ≤ i ∧ i ≤ m + 7 + y
              · rw [t7_val i, sourceTape_U m (by omega) (by omega)]
                split_ifs <;> first | rfl | omega
              · by_cases h6 : i = m + 8 + y
                · subst h6
                  have harg : m + 8 + y = m + 4 + (tri (m + 1) + 4) := by rw [hy]; omega
                  rw [t7_val (m + 8 + y), harg, sourceTape_E2 m]
                  split_ifs <;> first | rfl | omega
                · by_cases h7 : i = m + 9 + y
                  · subst h7
                    have harg : m + 9 + y = m + 4 + (tri (m + 1) + 4) + 1 := by rw [hy]; omega
                    rw [t7_val (m + 9 + y), harg, sourceTape_I m]
                    split_ifs <;> first | rfl | omega
                  · -- 其余位置
                    have hne0 : i ≠ 0 := h0
                    have hne1 : ¬ (1 ≤ i ∧ i ≤ m + 1) := h1
                    have hne2 : i ≠ m + 2 := h2
                    have hne3 : i ≠ m + 3 := h3
                    have hne4 : ¬ (m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4)) := by
                      rw [← hy]; intro hh; omega
                    have hne5 : i ≠ m + 4 + (tri (m + 1) + 4) := by
                      rw [← hy]; omega
                    have hne6 : i ≠ m + 4 + (tri (m + 1) + 4) + 1 := by
                      rw [← hy]; omega
                    have hZ : phase0Tape m i = sZ := by
                      apply phase0Tape_Z m hne0 hne1 hne2 hne3
                      rw [← hy]; omega
                    rw [t7_val i, hZ, sourceTape_Z m hne0 hne1 hne2 hne3 hne4 hne5 hne6]
                    split_ifs <;> first | rfl | omega
  rw [ht7_eq]



/-! ### 第 1 三角阶段 -/

def phase1Tape (m : ℕ) : ℕ → Fin 20 :=
  fun i => if m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4) then sUp
    else if m + 4 + (tri (m + 1) + 4) + 2 ≤ i ∧
        i < m + 4 + (tri (m + 1) + 4) + 2 + tri (tri (m + 1) + 4) then sW
    else sourceTape m i

lemma phase1_run (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn seqTM (sourceTape m, m + 4, q80) (triIters (tri (m + 1) + 4)) =
      (phase1Tape m, m + 4 + (tri (m + 1) + 4), q80) := by
  set y := tri (m + 1) with hy
  have hy3 : 3 ≤ y := by
    have hk : m + 1 = ((m - 1) + 1) + 1 := by omega
    rw [hy, hk, tri_succ, tri_succ]; omega
  have hprev : sourceTape m (m + 4 - 1) ≠ sT := by
    have heq : m + 4 - 1 = m + 3 := by omega
    rw [heq, sourceTape_Y m]; decide
  have hsrc : ∀ i, m + 4 ≤ i → i < m + 4 + (y + 4) → sourceTape m i = sU := by
    intro i h1 h2
    exact sourceTape_U m h1 (by rw [← hy]; exact h2)
  have hE : sourceTape m (m + 4 + (y + 4)) = sE := by
    rw [show m + 4 + (y + 4) = m + 4 + (tri (m + 1) + 4) by rw [hy]]
    exact sourceTape_E2 m
  have hO : sourceTape m (m + 4 + (y + 4) + 1) = sI := by
    rw [show m + 4 + (y + 4) + 1 = m + 4 + (tri (m + 1) + 4) + 1 by rw [hy]]
    exact sourceTape_I m
  have hout : ∀ j, j < 0 → sourceTape m (m + 4 + (y + 4) + 2 + j) = sW := by
    intro j hj; omega
  have hZ : ∀ j, sourceTape m (m + 4 + (y + 4) + 2 + 0 + j) = sZ := by
    intro j
    have hpos : m + 4 + (y + 4) + 2 + 0 + j = m + 4 + (tri (m + 1) + 4) + 2 + j := by rw [hy]
    rw [hpos]
    apply sourceTape_Z m (by omega) (by omega) (by omega) (by omega)
    · intro hh; rw [← hy] at hh; omega
    · intro hh; rw [← hy] at hh; omega
    · intro hh; rw [← hy] at hh; omega
  have htri := tri_run triHyp1 (sourceTape m) (m + 4) (y + 4) 0 (by omega) hprev hsrc hE hO hout hZ
  have hzero : triIters (y + 4) + 2 * 0 * tri (y + 4) = triIters (y + 4) := by omega
  rw [← hzero]
  have hp1 : phase1Tape m = (fun i => if m + 4 ≤ i ∧ i < m + 4 + (y + 4) then sUp
      else if m + 4 + (y + 4) + 2 ≤ i ∧ i < m + 4 + (y + 4) + 2 + (0 + tri (y + 4)) then sW
      else sourceTape m i) := by
    funext i; simp [phase1Tape, hy]
  rw [hp1]
  exact htri


/-! ## 公理审计 -/

#print axioms lastImTrue_not_in_P_atm
#print axioms bornAccept_lastImTrue
#print axioms lastImTrue_in_BQP_atm_of_compiles
#print axioms P_atm_neq_BQP_atm_of_compiles
#print axioms seqTM_m0_run
#print axioms setup_run
#print axioms phase0_run
#print axioms tri_run
#print axioms segment2_run
#print axioms phase1_run


/-! ### q80 → q106 段：擦除 4 个 `sW` 并放置 `sM` -/

def counterStartTape (m : ℕ) : ℕ → Fin 20 :=
  fun i => if m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4) then sUp
    else if i = m + 4 + (tri (m + 1) + 4) then sE
    else if i = m + 4 + (tri (m + 1) + 4) + 1 then sI
    else if m + 4 + (tri (m + 1) + 4) + 2 ≤ i ∧
        i < m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) then sW
    else if i = m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) then sM
    else sourceTape m i

lemma counterStartTape_U (m : ℕ) {i : ℕ} (h1 : m + 4 ≤ i) (h2 : i < m + 4 + (tri (m + 1) + 4)) :
    counterStartTape m i = sUp := by
  simp only [counterStartTape]; rw [if_pos ⟨h1, h2⟩]
lemma counterStartTape_E2 (m : ℕ) : counterStartTape m (m + 4 + (tri (m + 1) + 4)) = sE := by
  simp only [counterStartTape]; rw [if_neg (by omega)]; simp
lemma counterStartTape_I (m : ℕ) : counterStartTape m (m + 4 + (tri (m + 1) + 4) + 1) = sI := by
  simp only [counterStartTape]; rw [if_neg (by omega), if_neg (by omega)]; simp
lemma counterStartTape_W (m : ℕ) {i : ℕ}
    (h1 : m + 4 + (tri (m + 1) + 4) + 2 ≤ i)
    (h2 : i < m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4)) :
    counterStartTape m i = sW := by
  simp only [counterStartTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma counterStartTape_M (m : ℕ) :
    counterStartTape m (m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4)) = sM := by
  simp only [counterStartTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp
lemma counterStartTape_else (m : ℕ) {i : ℕ}
    (hU : ¬ (m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4)))
    (hE2 : i ≠ m + 4 + (tri (m + 1) + 4))
    (hI : i ≠ m + 4 + (tri (m + 1) + 4) + 1)
    (hW : ¬ (m + 4 + (tri (m + 1) + 4) + 2 ≤ i ∧
        i < m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4)))
    (hM : i ≠ m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4)) :
    counterStartTape m i = sourceTape m i := by
  simp only [counterStartTape]; rw [if_neg hU, if_neg hE2, if_neg hI, if_neg hW, if_neg hM]
lemma sourceTape_far (m : ℕ) {i : ℕ} (h : m + 4 + (tri (m + 1) + 4) + 2 ≤ i) :
    sourceTape m i = sZ := by
  apply sourceTape_Z m (by omega) (by omega) (by omega) (by omega)
  · intro hh; omega
  · omega
  · omega
lemma d80_e : seqTM.delta q80 sE = some (sE, Move.right, q67) := by decide
lemma d67_z : seqTM.delta q67 sZ = some (sZ, Move.left, q68) := by decide
lemma d67_nz : ∀ a : Fin 20, a ≠ sZ → seqTM.delta q67 a = some (a, Move.right, q67) := by
  intro a ha; simp only [seqTM, q67]; rw [if_neg ha]
lemma d68_any : ∀ a : Fin 20, seqTM.delta q68 a = some (sZ, Move.left, q69) := by
  intro a; simp [seqTM, q68]
lemma d69_any : ∀ a : Fin 20, seqTM.delta q69 a = some (sZ, Move.left, q70) := by
  intro a; simp [seqTM, q69]
lemma d70_any : ∀ a : Fin 20, seqTM.delta q70 a = some (sZ, Move.left, q71) := by
  intro a; simp [seqTM, q70]
lemma d71_any : ∀ a : Fin 20, seqTM.delta q71 a = some (sZ, Move.left, q72) := by
  intro a; simp [seqTM, q71]
lemma d72_z : seqTM.delta q72 sZ = some (sM, Move.right, q106) := by decide
lemma d72_nz : ∀ a : Fin 20, a ≠ sZ → seqTM.delta q72 a = some (a, Move.right, q72) := by
  intro a ha; simp only [seqTM, q72]; rw [if_neg ha]

lemma segment3_run (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn seqTM (phase1Tape m, m + 4 + (tri (m + 1) + 4), q80)
      (tri (tri (m + 1) + 4) + 9) =
      (counterStartTape m, m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) + 1, q106) := by
  set y := tri (m + 1) with hy
  set T4 := tri (y + 4) with hT4
  set X := T4 - 4 with hX
  have hy3 : 3 ≤ y := by
    have hk : m + 1 = ((m - 1) + 1) + 1 := by omega
    rw [hy, hk, tri_succ, tri_succ]; omega
  have hT4ge : 7 ≤ T4 := by
    rw [hT4]
    have h1 : tri (y + 4) = tri (y + 3) + (y + 4) := by
      rw [show y + 4 = (y + 3) + 1 by omega, tri_succ]
    omega
  set E2 := m + 4 + (y + 4) with hE2
  set pI := E2 + 1 with hpI
  set B := pI + X + 1 with hB
  have hE2val : E2 = m + y + 8 := by rw [hE2]; omega
  have hpIval : pI = m + y + 9 := by rw [hpI, hE2]; omega
  have hBval : B = m + y + T4 + 6 := by rw [hB, hpI, hE2, hX]; omega
  have hX3 : 3 ≤ X := by omega
  have hBgt : pI + 1 < B := by rw [hB]; omega
  have hBle : B + 3 = pI + T4 := by rw [hB, hX]; omega
  have hE2w : phase1Tape m E2 = sE := by
    rw [hE2]; simp only [phase1Tape]
    have h1 : ¬ (m + 4 ≤ m + 4 + (y + 4) ∧ m + 4 + (y + 4) < m + 4 + (tri (m + 1) + 4)) := by omega
    have h2 : ¬ (m + 4 + (tri (m + 1) + 4) + 2 ≤ m + 4 + (y + 4) ∧
        m + 4 + (y + 4) < m + 4 + (tri (m + 1) + 4) + 2 + tri (tri (m + 1) + 4)) := by omega
    rw [if_neg h1, if_neg h2]
    rw [show m + 4 + (y + 4) = m + 4 + (tri (m + 1) + 4) by rw [hy]]
    exact sourceTape_E2 m
  have hpIw : phase1Tape m pI = sI := by
    rw [hpI, hE2]; simp only [phase1Tape]
    have h1 : ¬ (m + 4 ≤ m + 4 + (y + 4) + 1 ∧ m + 4 + (y + 4) + 1 < m + 4 + (tri (m + 1) + 4)) := by omega
    have h2 : ¬ (m + 4 + (tri (m + 1) + 4) + 2 ≤ m + 4 + (y + 4) + 1 ∧
        m + 4 + (y + 4) + 1 < m + 4 + (tri (m + 1) + 4) + 2 + tri (tri (m + 1) + 4)) := by omega
    rw [if_neg h1, if_neg h2]
    rw [show m + 4 + (y + 4) + 1 = m + 4 + (tri (m + 1) + 4) + 1 by rw [hy]]
    exact sourceTape_I m
  have hW : ∀ i, pI + 1 ≤ i → i < B + 4 → phase1Tape m i = sW := by
    intro i h1 h2
    rw [hpI, hE2] at h1
    have h1' : m + 4 + (tri (m + 1) + 4) + 2 ≤ i := by omega
    have h2' : i < m + 4 + (tri (m + 1) + 4) + 2 + tri (tri (m + 1) + 4) := by
      rw [hBval] at h2; rw [← hy, ← hT4]; omega
    simp only [phase1Tape]
    have hn1 : ¬ (m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4)) := by omega
    rw [if_neg hn1, if_pos ⟨h1', h2'⟩]
  have hZ : phase1Tape m (B + 4) = sZ := by
    simp only [phase1Tape]
    have hn1 : ¬ (m + 4 ≤ B + 4 ∧ B + 4 < m + 4 + (tri (m + 1) + 4)) := by rw [hBval]; omega
    have hn2 : ¬ (m + 4 + (tri (m + 1) + 4) + 2 ≤ B + 4 ∧
        B + 4 < m + 4 + (tri (m + 1) + 4) + 2 + tri (tri (m + 1) + 4)) := by
      rw [hBval]; rw [← hT4]; omega
    rw [if_neg hn1, if_neg hn2]
    have hne0 : B + 4 ≠ 0 := by omega
    have hneU : ¬ (1 ≤ B + 4 ∧ B + 4 ≤ m + 1) := by omega
    have hneE : B + 4 ≠ m + 2 := by omega
    have hneY : B + 4 ≠ m + 3 := by omega
    have hU : ¬ (m + 4 ≤ B + 4 ∧ B + 4 < m + 4 + (tri (m + 1) + 4)) := by omega
    have hE2ne : B + 4 ≠ m + 4 + (tri (m + 1) + 4) := by omega
    have hIne : B + 4 ≠ m + 4 + (tri (m + 1) + 4) + 1 := by omega
    exact sourceTape_Z m hne0 hneU hneE hneY hU hE2ne hIne
  -- q80 读 sE → q67
  have h0 : runStepsFn seqTM (phase1Tape m, E2, q80) 1 = (phase1Tape m, pI, q67) := by
    rw [run_one_right (h := by rw [hE2w]; exact d80_e)]
    have hupd : Function.update (phase1Tape m) E2 sE = phase1Tape m := by
      rw [← hE2w]; exact update_self_eq (phase1Tape m) E2
    rw [hupd]
  -- q67 向右扫到第一个空白
  have hscan : runStepsFn seqTM (phase1Tape m, pI, q67) (T4 + 1) =
      (phase1Tape m, B + 4, q67) := by
    have hbase : ∀ i, pI ≤ i → i < B + 4 → phase1Tape m i ≠ sZ := by
      intro i h1 h2
      by_cases hI : i = pI
      · subst hI; rw [hpIw]; decide
      · have h1' : pI + 1 ≤ i := by omega
        rw [hW i h1' h2]; decide
    have h := run_right_pred (q := q67) (P := fun a => a ≠ sZ) (by omega)
      (fun a ha => d67_nz a ha) hbase
    have hlen : B + 4 - pI = T4 + 1 := by omega
    rwa [hlen] at h
  -- q67 在空白处左移进入 q68
  have hzstep : runStepsFn seqTM (phase1Tape m, B + 4, q67) 1 =
      (phase1Tape m, B + 3, q68) := by
    rw [run_one_left (h := by rw [hZ]; exact d67_z)]
    have hupd : Function.update (phase1Tape m) (B + 4) sZ = phase1Tape m := by
      rw [← hZ]; exact update_self_eq (phase1Tape m) (B + 4)
    rw [hupd, show B + 4 - 1 = B + 3 by omega]
  -- 依次擦除 4 个标记
  set u1 := Function.update (phase1Tape m) (B + 3) sZ with hu1
  have e68 : runStepsFn seqTM (phase1Tape m, B + 3, q68) 1 =
      (u1, B + 2, q69) := by
    rw [run_one_left (h := d68_any _)]
    rw [show B + 3 - 1 = B + 2 by omega]
  have e69 : runStepsFn seqTM (u1, B + 2, q69) 1 =
      (Function.update u1 (B + 2) sZ, B + 1, q70) := by
    rw [run_one_left (h := d69_any _)]
    rw [show B + 2 - 1 = B + 1 by omega]
  set u2 := Function.update u1 (B + 2) sZ with hu2
  have e70 : runStepsFn seqTM (u2, B + 1, q70) 1 =
      (Function.update u2 (B + 1) sZ, B, q71) := by
    rw [run_one_left (h := d70_any _)]
    rw [show B + 1 - 1 = B by omega]
  set u3 := Function.update u2 (B + 1) sZ with hu3
  set u4 := Function.update u3 B sZ with hu4
  have e71 : runStepsFn seqTM (u3, B, q71) 1 =
      (u4, B - 1, q72) := by
    rw [run_one_left (h := d71_any _)]
  set u5 := Function.update u4 B sM with hu5
  -- q72 在 B-1（最后一个剩余 sW）右移，再在 B 写 sM
  have hBm1 : u4 (B - 1) = sW := by
    rw [hu4, hu3, hu2, hu1]
    have hne1 : B - 1 ≠ B := by omega
    have hne2 : B - 1 ≠ B + 1 := by omega
    have hne3 : B - 1 ≠ B + 2 := by omega
    have hne4 : B - 1 ≠ B + 3 := by omega
    simp [Function.update, hne1, hne2, hne3, hne4]
    have h1 : pI + 1 ≤ B - 1 := by omega
    have h2 : B - 1 < B + 4 := by omega
    exact hW (B - 1) h1 h2
  have hBcell : u4 B = sZ := by
    rw [hu4]
    simp [Function.update]
  have q72a : runStepsFn seqTM (u4, B - 1, q72) 1 = (u4, B, q72) := by
    rw [run_one_right (h := by rw [hBm1]; exact d72_nz sW (by decide))]
    have hupd : Function.update u4 (B - 1) sW = u4 := by
      rw [← hBm1]; exact update_self_eq u4 (B - 1)
    rw [hupd, show B - 1 + 1 = B by omega]
  have q72b : runStepsFn seqTM (u4, B, q72) 1 = (u5, B + 1, q106) := by
    rw [run_one_right (h := by rw [hBcell]; exact d72_z)]
  -- 组合
  have a1 : runStepsFn seqTM (phase1Tape m, E2, q80) (1 + (T4 + 1)) =
      (phase1Tape m, B + 4, q67) := run_add h0 hscan
  have a2 : runStepsFn seqTM (phase1Tape m, E2, q80) (1 + (T4 + 1) + 1) =
      (phase1Tape m, B + 3, q68) := run_add a1 hzstep
  have a3 : runStepsFn seqTM (phase1Tape m, E2, q80) (1 + (T4 + 1) + 1 + 1) =
      (u1, B + 2, q69) := run_add a2 e68
  have a4 : runStepsFn seqTM (phase1Tape m, E2, q80) (1 + (T4 + 1) + 1 + 1 + 1) =
      (u2, B + 1, q70) := run_add a3 e69
  have a5 : runStepsFn seqTM (phase1Tape m, E2, q80) (1 + (T4 + 1) + 1 + 1 + 1 + 1) =
      (u3, B, q71) := run_add a4 e70
  have a6 : runStepsFn seqTM (phase1Tape m, E2, q80) (1 + (T4 + 1) + 1 + 1 + 1 + 1 + 1) =
      (u4, B - 1, q72) := run_add a5 e71
  have a7 : runStepsFn seqTM (phase1Tape m, E2, q80) (1 + (T4 + 1) + 1 + 1 + 1 + 1 + 1 + 1) =
      (u4, B, q72) := run_add a6 q72a
  have a8 : runStepsFn seqTM (phase1Tape m, E2, q80)
      (1 + (T4 + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1) = (u5, B + 1, q106) := run_add a7 q72b
  have hMpos : m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) = B := by
    rw [hBval, ← hy, ← hT4]; omega
  have hphaseUpper : m + 4 + (tri (m + 1) + 4) + 2 + tri (tri (m + 1) + 4) = B + 4 := by
    omega
  have hcount : tri (tri (m + 1) + 4) + 9 =
      1 + (T4 + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by
    rw [← hy, ← hT4]; omega
  have hhead : B + 1 = m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) + 1 := by
    rw [hMpos]
  rw [hcount, a8, hhead]
  -- 末带等式
  have u5_val : ∀ i, u5 i =
      (if i = B then sM else if i = B + 1 then sZ else if i = B + 2 then sZ
        else if i = B + 3 then sZ else phase1Tape m i) := by
    intro i
    by_cases h0 : i = B
    · subst h0
      simp [hu5, hu4, hu3, hu2, hu1, Function.update]
    · by_cases h1 : i = B + 1
      · subst h1
        have hb0 : B + 1 ≠ B := by omega
        simp [hu5, hu4, hu3, hu2, hu1, Function.update, hb0]
      · by_cases h2 : i = B + 2
        · subst h2
          have hb0 : B + 2 ≠ B := by omega
          have hb1 : B + 2 ≠ B + 1 := by omega
          simp [hu5, hu4, hu3, hu2, hu1, Function.update, hb0, hb1]
        · by_cases h3 : i = B + 3
          · subst h3
            have hb0 : B + 3 ≠ B := by omega
            have hb1 : B + 3 ≠ B + 1 := by omega
            have hb2 : B + 3 ≠ B + 2 := by omega
            simp [hu5, hu4, hu3, hu2, hu1, Function.update, hb0, hb1, hb2]
          · simp [hu5, hu4, hu3, hu2, hu1, Function.update, h0, h1, h2, h3]
  have hu5_eq : u5 = counterStartTape m := by
    funext i
    rw [u5_val i]
    by_cases hU : m + 4 ≤ i ∧ i < m + 4 + (tri (m + 1) + 4)
    · have hb1 : i ≠ B := by omega
      have hb2 : i ≠ B + 1 := by omega
      have hb3 : i ≠ B + 2 := by omega
      have hb4 : i ≠ B + 3 := by omega
      rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg hb4]
      have hp : phase1Tape m i = sUp := by simp only [phase1Tape]; rw [if_pos hU]
      rw [hp, counterStartTape_U m hU.1 hU.2]
    · by_cases hE : i = m + 4 + (tri (m + 1) + 4)
      · have hiE2 : i = E2 := by rw [hE, hE2, hy]
        subst hiE2
        have hb1 : E2 ≠ B := by omega
        have hb2 : E2 ≠ B + 1 := by omega
        have hb3 : E2 ≠ B + 2 := by omega
        have hb4 : E2 ≠ B + 3 := by omega
        rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg hb4, hE2w]
        rw [show E2 = m + 4 + (tri (m + 1) + 4) by rw [hE2, hy]]
        exact (counterStartTape_E2 m).symm
      · by_cases hI : i = m + 4 + (tri (m + 1) + 4) + 1
        · have hiI : i = pI := by rw [hI, hpI, hE2, hy]
          subst hiI
          have hb1 : pI ≠ B := by omega
          have hb2 : pI ≠ B + 1 := by omega
          have hb3 : pI ≠ B + 2 := by omega
          have hb4 : pI ≠ B + 3 := by omega
          rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg hb4, hpIw]
          rw [show pI = m + 4 + (tri (m + 1) + 4) + 1 by rw [hpI, hE2, hy]]
          exact (counterStartTape_I m).symm
        · by_cases hWc : m + 4 + (tri (m + 1) + 4) + 2 ≤ i ∧
              i < m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4)
          · have hb1 : i ≠ B := by omega
            have hb2 : i ≠ B + 1 := by omega
            have hb3 : i ≠ B + 2 := by omega
            have hb4 : i ≠ B + 3 := by omega
            rw [if_neg hb1, if_neg hb2, if_neg hb3, if_neg hb4]
            have hl : pI + 1 ≤ i := by rw [hpI, hE2, hy]; omega
            have hu : i < B + 4 := by omega
            rw [hW i hl hu, counterStartTape_W m hWc.1 hWc.2]
          · by_cases hM : i = m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4)
            · subst hM
              rw [if_pos (show (m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4)) = B from hMpos)]
              exact (counterStartTape_M m).symm
            · by_cases hb1 : i = B + 1 ∨ i = B + 2 ∨ i = B + 3
              · rcases hb1 with h | h | h
                · subst h
                  rw [if_neg (by omega), if_pos rfl]
                  rw [counterStartTape_else m (by omega) (by omega) (by omega)
                    (by rw [hMpos]; omega) (by rw [hMpos]; omega)]
                  exact (sourceTape_far m (by omega)).symm
                · subst h
                  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
                  rw [counterStartTape_else m (by omega) (by omega) (by omega)
                    (by rw [hMpos]; omega) (by rw [hMpos]; omega)]
                  exact (sourceTape_far m (by omega)).symm
                · subst h
                  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
                  rw [counterStartTape_else m (by omega) (by omega) (by omega)
                    (by rw [hMpos]; omega) (by rw [hMpos]; omega)]
                  exact (sourceTape_far m (by omega)).symm
              · have hbB : i ≠ B := by
                  intro hh; exact hM (by rw [hh, hMpos])
                have hb1' : i ≠ B + 1 := by intro hh; exact hb1 (Or.inl hh)
                have hb2' : i ≠ B + 2 := by intro hh; exact hb1 (Or.inr (Or.inl hh))
                have hb3' : i ≠ B + 3 := by intro hh; exact hb1 (Or.inr (Or.inr hh))
                rw [if_neg hbB, if_neg hb1', if_neg hb2', if_neg hb3']
                have hcs : counterStartTape m i = sourceTape m i := by
                  apply counterStartTape_else m hU (by omega) (by omega) (by omega) hM
                rw [hcs]
                have hp2 : phase1Tape m i = sourceTape m i := by
                  simp only [phase1Tape]
                  rw [if_neg hU]
                  have hn2 : ¬ (m + 4 + (tri (m + 1) + 4) + 2 ≤ i ∧
                      i < m + 4 + (tri (m + 1) + 4) + 2 + tri (tri (m + 1) + 4)) := by
                    intro hh
                    rw [hphaseUpper] at hh
                    by_cases hlt : i < B
                    · exact hWc ⟨hh.1, by rw [hMpos]; exact hlt⟩
                    · have hcases : i = B ∨ i = B + 1 ∨ i = B + 2 ∨ i = B + 3 := by omega
                      rcases hcases with h | h | h | h
                      · exact hbB h
                      · exact hb1' h
                      · exact hb2' h
                      · exact hb3' h
                  rw [if_neg hn2]
                rw [hp2]
  rw [hu5_eq]



/-! ### 计数器放置：`q106 → q122` -/

def E2m (m : ℕ) : ℕ := m + 4 + (tri (m + 1) + 4)
def pIm (m : ℕ) : ℕ := E2m m + 1
def Xm (m : ℕ) : ℕ := tri (tri (m + 1) + 4) - 4
def Bm (m : ℕ) : ℕ := pIm m + Xm m + 1
def Rm (m : ℕ) : ℕ := Bm m + Xm m

/-- `k ∈ [1, x+1]` 轮后的带：前 `k-1` 个 `sW` 已标为 `sWp`，`k-1` 个 `sZ`
已被 `sM` 跨过，`sM` 位于 `B+k-1`。 -/
def ctape (m k : ℕ) : ℕ → Fin 20 :=
  fun i => if m + 4 ≤ i ∧ i < E2m m then sUp
    else if i = E2m m then sE
    else if i = pIm m then sI
    else if pIm m < i ∧ i < pIm m + k then sWp
    else if pIm m + k ≤ i ∧ i < Bm m then sW
    else if Bm m ≤ i ∧ i < Bm m + k - 1 then sZ
    else if i = Bm m + k - 1 then sM
    else sourceTape m i

def counterTape (m : ℕ) : ℕ → Fin 20 :=
  fun i => if m + 4 ≤ i ∧ i < E2m m then sUp
    else if i = E2m m then sE
    else if i = pIm m then sI
    else if pIm m < i ∧ i < Bm m then sW
    else if i = Rm m then sR
    else sourceTape m i

/-! #### 值引理 -/

lemma E2m_eq (m : ℕ) : E2m m = m + tri (m + 1) + 8 := by
  rw [E2m]; omega
lemma pIm_eq (m : ℕ) : pIm m = m + tri (m + 1) + 9 := by
  rw [pIm, E2m]; omega
lemma tri_ge_ten (n : ℕ) : 10 ≤ tri (n + 4) := by
  have h1 : tri (n + 4) = tri (n + 3) + (n + 4) := by
    rw [show n + 4 = (n + 3) + 1 by omega, tri_succ]
  have h2 : tri (n + 3) = tri (n + 2) + (n + 3) := by
    rw [show n + 3 = (n + 2) + 1 by omega, tri_succ]
  have h3 : tri (n + 2) = tri (n + 1) + (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, tri_succ]
  have h4 : tri (n + 1) = tri n + (n + 1) := tri_succ n
  omega
lemma Xm_ge_six (m : ℕ) : 6 ≤ Xm m := by
  rw [Xm]; have := tri_ge_ten (tri (m + 1)); omega
lemma Bm_eq (m : ℕ) : Bm m = m + tri (m + 1) + tri (tri (m + 1) + 4) + 6 := by
  have hT := tri_ge_ten (tri (m + 1))
  rw [Bm, pIm, E2m, Xm]; omega
lemma Rm_eq (m : ℕ) : Rm m = m + tri (m + 1) + 2 * tri (tri (m + 1) + 4) + 2 := by
  have hT := tri_ge_ten (tri (m + 1))
  rw [Rm, Bm, pIm, E2m, Xm]; omega

lemma E2m_gt_m4 (m : ℕ) : m + 4 ≤ E2m m := by rw [E2m]; omega
lemma E2m_lt_pIm (m : ℕ) : E2m m < pIm m := by rw [pIm]; omega
lemma pIm_lt_Bm (m : ℕ) : pIm m < Bm m := by
  rw [Bm]; have := Xm_ge_six m; omega

lemma ctape_U (m k : ℕ) {i : ℕ} (h1 : m + 4 ≤ i) (h2 : i < E2m m) : ctape m k i = sUp := by
  simp only [ctape]; rw [if_pos ⟨h1, h2⟩]
lemma ctape_E2 (m k : ℕ) : ctape m k (E2m m) = sE := by
  simp only [ctape]; rw [if_neg (by omega)]; simp
lemma ctape_I (m k : ℕ) : ctape m k (pIm m) = sI := by
  have hlt := E2m_lt_pIm m
  simp only [ctape]; rw [if_neg (by omega), if_neg (by omega)]; simp
lemma ctape_Wp (m k : ℕ) {i : ℕ} (h1 : pIm m < i) (h2 : i < pIm m + k) : ctape m k i = sWp := by
  have hlt := E2m_lt_pIm m
  simp only [ctape]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma ctape_W (m k : ℕ) {i : ℕ} (hk : 1 ≤ k) (h1 : pIm m + k ≤ i) (h2 : i < Bm m) : ctape m k i = sW := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  simp only [ctape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma ctape_Z (m k : ℕ) {i : ℕ} (hk : 1 ≤ k) (hkB : pIm m + k ≤ Bm m) (h1 : Bm m ≤ i) (h2 : i < Bm m + k - 1) : ctape m k i = sZ := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  simp only [ctape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨h1, h2⟩]
lemma ctape_M (m k : ℕ) (hk : 1 ≤ k) (hkB : pIm m + k ≤ Bm m) : ctape m k (Bm m + k - 1) = sM := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  simp only [ctape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  simp
lemma ctape_else (m k : ℕ) {i : ℕ}
    (hU : ¬ (m + 4 ≤ i ∧ i < E2m m)) (hE : i ≠ E2m m) (hI : i ≠ pIm m)
    (hWp : ¬ (pIm m < i ∧ i < pIm m + k)) (hW : ¬ (pIm m + k ≤ i ∧ i < Bm m))
    (hZ : ¬ (Bm m ≤ i ∧ i < Bm m + k - 1)) (hM : i ≠ Bm m + k - 1) :
    ctape m k i = sourceTape m i := by
  simp only [ctape]
  rw [if_neg hU, if_neg hE, if_neg hI, if_neg hWp, if_neg hW, if_neg hZ, if_neg hM]

lemma ctape_one_eq (m : ℕ) : ctape m 1 = counterStartTape m := by
  funext i
  simp only [ctape, counterStartTape, Bm, pIm, E2m, Xm]
  split_ifs <;> first | rfl | omega | simp_all

/-! #### 转移引理 -/

lemma d106_i : seqTM.delta q106 sI = some (sI, Move.right, q111) := by decide
lemma d106_ni : ∀ a : Fin 20, a ≠ sI → seqTM.delta q106 a = some (a, Move.left, q106) := by
  intro a ha; simp only [seqTM, q106]; rw [if_neg ha]
lemma d111_wp : seqTM.delta q111 sWp = some (sWp, Move.right, q111) := by decide
lemma d111_w : seqTM.delta q111 sW = some (sWp, Move.right, q112) := by decide
lemma d111_z : seqTM.delta q111 sZ = some (sZ, Move.right, q111) := by decide
lemma d111_m : seqTM.delta q111 sM = some (sR, Move.left, q121) := by decide
lemma d112_m : seqTM.delta q112 sM = some (sZ, Move.right, q115) := by decide
lemma d112_nm : ∀ a : Fin 20, a ≠ sM → seqTM.delta q112 a = some (a, Move.right, q112) := by
  intro a ha; simp only [seqTM, q112]; rw [if_neg ha]
lemma d113_wp : seqTM.delta q113 sWp = some (sWp, Move.right, q111) := by decide
lemma d113_nwp : ∀ a : Fin 20, a ≠ sWp → seqTM.delta q113 a = some (a, Move.left, q113) := by
  intro a ha; simp only [seqTM, q113]; rw [if_neg ha]
lemma d115 : seqTM.delta q115 sM = some (sM, Move.left, q113) := by decide
lemma d121_wp : seqTM.delta q121 sWp = some (sW, Move.left, q121) := by decide
lemma d121_i : seqTM.delta q121 sI = some (sI, Move.right, q122) := by decide
lemma d121_ni : ∀ a : Fin 20, a ≠ sWp → a ≠ sI → seqTM.delta q121 a = some (a, Move.left, q121) := by
  intro a h1 h2; simp only [seqTM, q121]; rw [if_neg h1, if_neg h2]


lemma counterStartTape_far (m : ℕ) {i : ℕ}
    (h : m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) + 1 ≤ i) : counterStartTape m i = sZ := by
  have hBm : Bm m = m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) := by
    have hT := tri_ge_ten (tri (m + 1))
    rw [Bm_eq]; omega
  have h1 := E2m_lt_pIm m
  have h2 := pIm_lt_Bm m
  rw [counterStartTape_else m (by omega) (by omega) (by omega)
    (by omega) (by omega)]
  exact sourceTape_far m (by omega)

lemma place_init (m : ℕ) :
    runStepsFn seqTM (counterStartTape m, Bm m + 1, q106) (Xm m + 3) =
      (ctape m 1, pIm m + 1, q111) := by
  have hBm : Bm m = m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) := by
    have hT := tri_ge_ten (tri (m + 1))
    rw [Bm_eq]; omega
  have hx6 := Xm_ge_six m
  have hpI : pIm m = m + 4 + (tri (m + 1) + 4) + 1 := rfl
  have hpr : pIm m ≤ Bm m + 1 := by rw [Bm]; omega
  have hbase : ∀ i, pIm m < i → i ≤ Bm m + 1 → counterStartTape m i ≠ sI := by
    intro i h1 h2
    by_cases hlt : i < Bm m
    · have hw : counterStartTape m i = sW := by
        apply counterStartTape_W m (by omega) (by omega)
      rw [hw]; decide
    · by_cases heq : i = Bm m
      · subst heq
        have hm : counterStartTape m (Bm m) = sM := by
          rw [hBm]; exact counterStartTape_M m
        rw [hm]; decide
      · have hfar : counterStartTape m i = sZ := counterStartTape_far m (by omega)
        rw [hfar]; decide
  have hscan : runStepsFn seqTM (counterStartTape m, Bm m + 1, q106) (Bm m + 1 - pIm m) =
      (counterStartTape m, pIm m, q106) :=
    run_left_pred (q := q106) (P := fun a => a ≠ sI) hpr
      (fun a ha => d106_ni a ha) hbase
  have hlen : Bm m + 1 - pIm m = Xm m + 2 := by rw [Bm]; omega
  rw [hlen] at hscan
  have hI : counterStartTape m (pIm m) = sI := by
    rw [show pIm m = m + 4 + (tri (m + 1) + 4) + 1 from rfl]
    exact counterStartTape_I m
  have hstep : runStepsFn seqTM (counterStartTape m, pIm m, q106) 1 =
      (counterStartTape m, pIm m + 1, q111) := by
    rw [run_one_right (h := by rw [hI]; exact d106_i)]
    have hupd : Function.update (counterStartTape m) (pIm m) sI = counterStartTape m := by
      rw [← hI]; exact update_self_eq (counterStartTape m) (pIm m)
    rw [hupd]
  have htot : runStepsFn seqTM (counterStartTape m, Bm m + 1, q106) ((Xm m + 2) + 1) =
      (counterStartTape m, pIm m + 1, q111) := run_add hscan hstep
  have hcount : Xm m + 3 = Xm m + 2 + 1 := by omega
  rw [hcount, htot, ctape_one_eq]

lemma ctape_succ (m k : ℕ) (hk : 1 ≤ k) (hkB : pIm m + k ≤ Bm m) :
    Function.update (Function.update (Function.update (ctape m k) (pIm m + k) sWp)
      (Bm m + k - 1) sZ) (Bm m + k) sM = ctape m (k + 1) := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  have hx6 := Xm_ge_six m
  have hXB : Bm m = pIm m + Xm m + 1 := rfl
  funext i
  simp only [ctape, Function.update]
  split_ifs <;> first | rfl | omega | simp_all


lemma place_step (m k : ℕ) (hk : 1 ≤ k) (hkX : k ≤ Xm m) :
    runStepsFn seqTM (ctape m k, pIm m + k, q111) (2 * Xm m + 3) =
      (ctape m (k + 1), pIm m + k + 1, q111) := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  have hx6 := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hkB : pIm m + k ≤ Bm m := by omega
  -- 1. q111 在 pI+k 标记 sW → sWp
  have hcell1 : ctape m k (pIm m + k) = sW := by
    apply ctape_W m k hk (by omega) (by omega)
  have s1 : runStepsFn seqTM (ctape m k, pIm m + k, q111) 1 =
      (Function.update (ctape m k) (pIm m + k) sWp, pIm m + k + 1, q112) := by
    rw [run_one_right (h := by rw [hcell1]; exact d111_w)]
  set t1 := Function.update (ctape m k) (pIm m + k) sWp with ht1
  -- 2. q112 向右扫过 W/Z 到 M
  have ht1_eq : ∀ i, i ≠ pIm m + k → t1 i = ctape m k i := by
    intro i hne; rw [ht1]; simp [Function.update, hne]
  have hMpos : Bm m + k - 1 = pIm m + Xm m + k := by omega
  have ht1_M : t1 (Bm m + k - 1) = sM := by
    have hne : Bm m + k - 1 ≠ pIm m + k := by omega
    rw [ht1_eq _ hne]
    have hkM : pIm m + k ≤ Bm m + k - 1 := by omega
    exact ctape_M m k hk hkB
  have hbase2 : ∀ i, pIm m + k + 1 ≤ i → i < Bm m + k - 1 → t1 i ≠ sM := by
    intro i h1 h2
    have hne : i ≠ pIm m + k := by omega
    rw [ht1_eq i hne]
    by_cases hiB : i < Bm m
    · have hw : ctape m k i = sW := ctape_W m k hk (by omega) hiB
      rw [hw]; decide
    · have hz : ctape m k i = sZ := ctape_Z m k hk hkB (by omega) (by omega)
      rw [hz]; decide
  have s2 : runStepsFn seqTM (t1, pIm m + k + 1, q112) (Bm m - pIm m - 2) =
      (t1, Bm m + k - 1, q112) := by
    have h := run_right_pred (q := q112) (P := fun a => a ≠ sM) (by omega)
      (fun a ha => d112_nm a ha) hbase2
    have hlen : Bm m + k - 1 - (pIm m + k + 1) = Bm m - pIm m - 2 := by omega
    rwa [hlen] at h
  -- 3. q112 在 M 处写 z，右移；q115 写 M，左移
  have s3 : runStepsFn seqTM (t1, Bm m + k - 1, q112) 1 =
      (Function.update t1 (Bm m + k - 1) sZ, Bm m + k, q115) := by
    rw [run_one_right (h := by rw [ht1_M]; exact d112_m)]
    rw [show Bm m + k - 1 + 1 = Bm m + k by omega]
  set t2 := Function.update t1 (Bm m + k - 1) sZ with ht2
  have ht2_eq : ∀ i, i ≠ Bm m + k - 1 → t2 i = t1 i := by
    intro i hne; rw [ht2]; simp [Function.update, hne]
  have s4 : runStepsFn seqTM (t2, Bm m + k, q115) 1 =
      (Function.update t2 (Bm m + k) sM, Bm m + k - 1, q113) := by
    rw [run_one_left (h := d115)]
  set t3 := Function.update t2 (Bm m + k) sM with ht3
  have ht3_eq : ∀ i, i ≠ Bm m + k → t3 i = t2 i := by
    intro i hne; rw [ht3]; simp [Function.update, hne]
  -- 4. q113 向左扫过 Z/W 到 pI+k（sWp）
  have hbase5 : ∀ i, pIm m + k < i → i ≤ Bm m + k - 1 → t3 i ≠ sWp := by
    intro i h1 h2
    by_cases hlast : i = Bm m + k - 1
    · subst hlast
      have hne1 : Bm m + k - 1 ≠ Bm m + k := by omega
      rw [ht3_eq _ hne1, ht2]
      simp [Function.update]
      decide
    · have hBlt : i < Bm m + k - 1 := by omega
      have hne1 : i ≠ Bm m + k := by omega
      have hne2 : i ≠ Bm m + k - 1 := by omega
      by_cases hiB : i < Bm m
      · have hw : ctape m k i = sW := ctape_W m k hk (by omega) hiB
        have hne3 : i ≠ pIm m + k := by omega
        rw [ht3_eq i hne1, ht2_eq i hne2, ht1_eq i hne3, hw]; decide
      · have hz : ctape m k i = sZ := ctape_Z m k hk hkB (by omega) (by omega)
        have hne3 : i ≠ pIm m + k := by omega
        rw [ht3_eq i hne1, ht2_eq i hne2, ht1_eq i hne3, hz]; decide
  have s5 : runStepsFn seqTM (t3, Bm m + k - 1, q113) (Bm m - pIm m - 1) =
      (t3, pIm m + k, q113) := by
    have h := run_left_pred (q := q113) (P := fun a => a ≠ sWp) (by omega)
      (fun a ha => d113_nwp a ha) hbase5
    have hlen : Bm m + k - 1 - (pIm m + k) = Bm m - pIm m - 1 := by omega
    rwa [hlen] at h
  -- 5. q113 在 Wp 处右移
  have ht3_p : t3 (pIm m + k) = sWp := by
    have hne1 : pIm m + k ≠ Bm m + k := by omega
    have hne2 : pIm m + k ≠ Bm m + k - 1 := by omega
    rw [ht3_eq _ hne1, ht2_eq _ hne2, ht1]
    simp [Function.update]
  have s6 : runStepsFn seqTM (t3, pIm m + k, q113) 1 =
      (t3, pIm m + k + 1, q111) := by
    rw [run_one_right (h := by rw [ht3_p]; exact d113_wp)]
    have hupd : Function.update t3 (pIm m + k) sWp = t3 := by
      rw [← ht3_p]; exact update_self_eq t3 (pIm m + k)
    rw [hupd]
  -- 6. 组合
  have a1 : runStepsFn seqTM (ctape m k, pIm m + k, q111) (1 + (Bm m - pIm m - 2)) =
      (t1, Bm m + k - 1, q112) := run_add s1 s2
  have a2 : runStepsFn seqTM (ctape m k, pIm m + k, q111) (1 + (Bm m - pIm m - 2) + 1) =
      (t2, Bm m + k, q115) := run_add a1 s3
  have a3 : runStepsFn seqTM (ctape m k, pIm m + k, q111) (1 + (Bm m - pIm m - 2) + 1 + 1) =
      (t3, Bm m + k - 1, q113) := run_add a2 s4
  have a4 : runStepsFn seqTM (ctape m k, pIm m + k, q111)
      (1 + (Bm m - pIm m - 2) + 1 + 1 + (Bm m - pIm m - 1)) = (t3, pIm m + k, q113) := run_add a3 s5
  have a5 : runStepsFn seqTM (ctape m k, pIm m + k, q111)
      (1 + (Bm m - pIm m - 2) + 1 + 1 + (Bm m - pIm m - 1) + 1) = (t3, pIm m + k + 1, q111) :=
    run_add a4 s6
  have hcount : 2 * Xm m + 3 =
      1 + (Bm m - pIm m - 2) + 1 + 1 + (Bm m - pIm m - 1) + 1 := by omega
  rw [hcount, a5]
  -- t3 = ctape m (k+1)
  have ht3_eq_ctape : t3 = ctape m (k + 1) := by
    rw [ht3, ht2, ht1]
    exact ctape_succ m k hk hkB
  rw [ht3_eq_ctape]


lemma place_loop (m : ℕ) : ∀ d k, k + d = Xm m + 1 → 1 ≤ k →
    runStepsFn seqTM (ctape m k, pIm m + k, q111) (d * (2 * Xm m + 3)) =
      (ctape m (Xm m + 1), Bm m, q111) := by
  intro d
  induction d with
  | zero =>
      intro k hk hk1
      have hkEq : k = Xm m + 1 := by omega
      subst hkEq
      have hhead : pIm m + (Xm m + 1) = Bm m := by rw [Bm]; omega
      rw [hhead, Nat.zero_mul]
      rfl
  | succ d ih =>
      intro k hk hk1
      have hkX : k ≤ Xm m := by omega
      have hstep := place_step m k (by omega) hkX
      have hstep' : runStepsFn seqTM (ctape m k, pIm m + k, q111) (2 * Xm m + 3) =
          (ctape m (k + 1), pIm m + (k + 1), q111) := by
        simpa [Nat.add_assoc] using hstep
      have hih := ih (k + 1) (by omega) (by omega)
      have hcomp := run_add hstep' hih
      have hcount : (d + 1) * (2 * Xm m + 3) = (2 * Xm m + 3) + d * (2 * Xm m + 3) := by ring
      rw [hcount, hcomp]

lemma place_final (m : ℕ) :
    runStepsFn seqTM (ctape m (Xm m + 1), Bm m, q111) (3 * Xm m + 2) =
      (counterTape m, pIm m + 1, q122) := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  have hx6 := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hkB : pIm m + (Xm m + 1) ≤ Bm m := by omega
  have hR : Rm m = Bm m + Xm m := rfl
  have hpI : pIm m = E2m m + 1 := rfl
  have hE2 : E2m m = m + 4 + (tri (m + 1) + 4) := rfl
  have hBlower : m + 4 + (tri (m + 1) + 4) + 2 ≤ Bm m := by
    rw [Bm_eq]; have hT := tri_ge_ten (tri (m + 1)); omega
  -- 1. q111 向右扫过 z 到 R
  have hbase1 : ∀ i, Bm m ≤ i → i < Rm m → ctape m (Xm m + 1) i = sZ := by
    intro i h1 h2
    exact ctape_Z m (Xm m + 1) (by omega) (by omega) h1 (by omega)
  have s1 : runStepsFn seqTM (ctape m (Xm m + 1), Bm m, q111) (Xm m) =
      (ctape m (Xm m + 1), Rm m, q111) := by
    have h := run_right_pred (q := q111) (P := fun a => a = sZ) (by omega)
      (fun a ha => by rw [ha]; exact d111_z) hbase1
    have hlen : Rm m - Bm m = Xm m := by omega
    rwa [hlen] at h
  -- 2. q111 在 R（sM）写 sR，左移到 R-1
  have hcellR : ctape m (Xm m + 1) (Rm m) = sM := by
    have hpos : Rm m = Bm m + (Xm m + 1) - 1 := by omega
    rw [hpos]; exact ctape_M m (Xm m + 1) (by omega) hkB
  have s2 : runStepsFn seqTM (ctape m (Xm m + 1), Rm m, q111) 1 =
      (Function.update (ctape m (Xm m + 1)) (Rm m) sR, Rm m - 1, q121) := by
    rw [run_one_left (h := by rw [hcellR]; exact d111_m)]
  set t1 := Function.update (ctape m (Xm m + 1)) (Rm m) sR with ht1
  have ht1_eq : ∀ i, i ≠ Rm m → t1 i = ctape m (Xm m + 1) i := by
    intro i hne; rw [ht1]; simp [Function.update, hne]
  -- 3. q121 向左扫过 z（B..R-1）
  have hbase3 : ∀ i, Bm m ≤ i → i ≤ Rm m - 1 → t1 i = sZ := by
    intro i h1 h2
    have hne : i ≠ Rm m := by omega
    rw [ht1_eq i hne]
    exact ctape_Z m (Xm m + 1) (by omega) hkB h1 (by omega)
  have s3 : runStepsFn seqTM (t1, Rm m - 1, q121) (Xm m) = (t1, Bm m - 1, q121) := by
    have h := run_left_pred (q := q121) (P := fun a => a = sZ) (p := Rm m - 1) (r := Bm m - 1) (by omega)
      (fun a ha => by rw [ha]; exact d121_ni sZ (by decide) (by decide))
      (fun i hi hip => hbase3 i (by omega) (by omega))
    have hlen : Rm m - 1 - (Bm m - 1) = Xm m := by omega
    rwa [hlen] at h
  -- 4. q121 向左扫过 Wp（pI+1..B-1），恢复为 W
  have hbase4 : ∀ i, pIm m < i → i ≤ Bm m - 1 → t1 i = sWp := by
    intro i h1 h2
    have hne : i ≠ Rm m := by omega
    rw [ht1_eq i hne]
    have hltB : i < Bm m := by omega
    exact ctape_Wp m (Xm m + 1) h1 (by omega)
  have s4 : runStepsFn seqTM (t1, Bm m - 1, q121) (Xm m) =
      ((fun i => if pIm m < i ∧ i ≤ Bm m - 1 then sW else t1 i), pIm m, q121) := by
    have h := run_left_rewrite_uniform (q := q121) (src := sWp) (dst := sW) d121_wp
      t1 (pIm m) (Bm m - 1) (by omega) hbase4
    have hlen : Bm m - 1 - pIm m = Xm m := by omega
    rwa [hlen] at h
  set t2 := (fun i => if pIm m < i ∧ i ≤ Bm m - 1 then sW else t1 i) with ht2
  -- 5. q121 在 pI（sI）右移到 pI+1
  have ht2_pI : t2 (pIm m) = sI := by
    rw [ht2]; dsimp only
    rw [if_neg (by omega), ht1_eq _ (by omega)]
    exact ctape_I m (Xm m + 1)
  have s5 : runStepsFn seqTM (t2, pIm m, q121) 1 = (t2, pIm m + 1, q122) := by
    rw [run_one_right (h := by rw [ht2_pI]; exact d121_i)]
    have hupd : Function.update t2 (pIm m) sI = t2 := by
      rw [← ht2_pI]; exact update_self_eq t2 (pIm m)
    rw [hupd]
  -- 6. 组合
  have a1 : runStepsFn seqTM (ctape m (Xm m + 1), Bm m, q111) (Xm m + 1) =
      (t1, Rm m - 1, q121) := run_add s1 s2
  have a2 : runStepsFn seqTM (ctape m (Xm m + 1), Bm m, q111)
      (Xm m + 1 + Xm m) = (t1, Bm m - 1, q121) := run_add a1 s3
  have a3 : runStepsFn seqTM (ctape m (Xm m + 1), Bm m, q111)
      (Xm m + 1 + Xm m + Xm m) = (t2, pIm m, q121) := run_add a2 s4
  have a4 : runStepsFn seqTM (ctape m (Xm m + 1), Bm m, q111)
      (Xm m + 1 + Xm m + Xm m + 1) = (t2, pIm m + 1, q122) := run_add a3 s5
  have hcount : 3 * Xm m + 2 = Xm m + 1 + Xm m + Xm m + 1 := by omega
  rw [hcount, a4]
  -- t2 = counterTape
  have ht2_eq : t2 = counterTape m := by
    funext i
    rw [ht2]
    dsimp only
    by_cases hW : pIm m < i ∧ i ≤ Bm m - 1
    · rw [if_pos hW]
      simp only [counterTape]
      have h1 : ¬ (m + 4 ≤ i ∧ i < E2m m) := by omega
      have h2 : i ≠ E2m m := by omega
      have h3 : i ≠ pIm m := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos ⟨hW.1, by omega⟩]
    · rw [if_neg hW]
      by_cases hRcell : i = Rm m
      · rw [hRcell]
        rw [ht1]; simp [Function.update]
        simp only [counterTape]
        have h1 : ¬ (m + 4 ≤ Rm m ∧ Rm m < E2m m) := by omega
        have h2 : Rm m ≠ E2m m := by omega
        have h3 : Rm m ≠ pIm m := by omega
        have h4 : ¬ (pIm m < Rm m ∧ Rm m < Bm m) := by omega
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        simp
      · rw [ht1_eq i (by omega)]
        by_cases hiB : i < Bm m
        · by_cases hpI : i = pIm m
          · rw [hpI, ctape_I m (Xm m + 1)]
            simp only [counterTape]
            rw [if_neg (by omega), if_neg (by omega)]
            simp
          · have hi_lt_pI : i < pIm m := by omega
            by_cases hU : m + 4 ≤ i ∧ i < E2m m
            · rw [ctape_U m (Xm m + 1) hU.1 hU.2]
              simp only [counterTape]; rw [if_pos hU]
            · by_cases hE : i = E2m m
              · rw [hE, ctape_E2 m (Xm m + 1)]
                simp only [counterTape]
                rw [if_neg (by omega)]
                simp
              · rw [ctape_else m (Xm m + 1) (by omega) (by omega) (by omega)
                  (by intro hh; omega) (by intro hh; omega) (by intro hh; omega) (by omega)]
                simp only [counterTape]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (by omega), if_neg (by omega)]
        · have hge : Bm m ≤ i := by omega
          by_cases hz : i < Rm m
          · rw [ctape_Z m (Xm m + 1) (by omega) hkB hge (by omega)]
            simp only [counterTape]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by intro hh; omega), if_neg (by omega)]
            exact (sourceTape_far m (by omega)).symm
          · rw [ctape_else m (Xm m + 1) (by omega) (by omega) (by omega)
              (by intro hh; omega) (by intro hh; omega) (by intro hh; omega) (by omega)]
            simp only [counterTape]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by intro hh; omega), if_neg hRcell]
  rw [ht2_eq]


lemma counter_run (m : ℕ) :
    runStepsFn seqTM (counterStartTape m, Bm m + 1, q106)
      (2 * Xm m ^ 2 + 7 * Xm m + 5) =
      (counterTape m, pIm m + 1, q122) := by
  have hinit := place_init m
  have hloop := place_loop m (Xm m) 1 (by omega) (by omega)
  have hfin := place_final m
  have h1 : runStepsFn seqTM (counterStartTape m, Bm m + 1, q106)
      ((Xm m + 3) + Xm m * (2 * Xm m + 3)) =
      (ctape m (Xm m + 1), Bm m, q111) := by
    rw [run_add hinit hloop]
  have h2 : runStepsFn seqTM (counterStartTape m, Bm m + 1, q106)
      ((Xm m + 3) + Xm m * (2 * Xm m + 3) + (3 * Xm m + 2)) =
      (counterTape m, pIm m + 1, q122) := run_add h1 hfin
  have hcount : 2 * Xm m ^ 2 + 7 * Xm m + 5 =
      (Xm m + 3) + Xm m * (2 * Xm m + 3) + (3 * Xm m + 2) := by ring
  rw [hcount, h2]



/-! ### 二进制位表与进位引理 -/

/-- LSB-first 位表的数值。 -/
def valL : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valL bs

/-- LSB-first 位表加一（遇首个 false 置 true，前面的 true 置 false）。 -/
def incL : List Bool → List Bool
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: incL bs

/-- 前导 `true` 的个数。 -/
def carryLen : List Bool → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: rest => carryLen rest + 1

/-- LSB-first 的 `x` 位表示。 -/
def bitsL (x v : ℕ) : List Bool :=
  (List.range x).map (fun k => v.testBit k)

lemma valL_lt (l : List Bool) : valL l < 2 ^ l.length := by
  induction l with
  | nil => simp [valL]
  | cons b bs ih =>
      simp only [valL, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

lemma bitsToNat_reverse_valL (l : List Bool) :
    bitsToNat l.reverse = valL l := by
  induction l with
  | nil => simp [bitsToNat, valL]
  | cons b bs ih =>
      rw [List.reverse_cons, bitsToNat_append_singleton, ih]
      simp only [valL]
      cases b <;> simp <;> ring

lemma valL_replicate_true (x : ℕ) : valL (List.replicate x true) = 2 ^ x - 1 := by
  induction x with
  | zero => simp [valL]
  | succ x ih =>
      rw [List.replicate_succ, valL, ih, Nat.pow_succ]
      simp only [if_true]
      set a := 2 ^ x with ha_def
      have ha : 1 ≤ a := Nat.one_le_two_pow
      omega

lemma not_mem_false_eq_replicate_true (l : List Bool) (h : false ∉ l) :
    l = List.replicate l.length true := by
  induction l with
  | nil => simp
  | cons b bs ih =>
      cases b with
      | false => simp at h
      | true =>
          have hbs : false ∉ bs := by simpa using h
          rw [List.length_cons, List.replicate_succ]
          exact congrArg (List.cons true) (ih hbs)

lemma bitsL_succ (x v : ℕ) :
    bitsL (x + 1) v = (v.testBit 0) :: bitsL x (v / 2) := by
  simp only [bitsL, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [Function.comp_apply]
  rw [Nat.testBit_succ]

lemma bitsL_length (x v : ℕ) : (bitsL x v).length = x := by
  simp [bitsL]

lemma valL_cons_div2 (b : Bool) (bs : List Bool) : valL (b :: bs) / 2 = valL bs := by
  simp only [valL]
  cases b <;> simp <;> omega

lemma valL_cons_testBit0 (b : Bool) (bs : List Bool) : (valL (b :: bs)).testBit 0 = b := by
  rw [Nat.testBit_zero]
  simp only [valL]
  cases b <;> simp

lemma valL_bitsL (x v : ℕ) : valL (bitsL x v) = v % 2 ^ x := by
  induction x generalizing v with
  | zero => simp [bitsL, valL, Nat.mod_one]
  | succ x ih =>
      rw [bitsL_succ, valL, ih]
      have hv := Nat.div_add_mod v 2
      have hq := Nat.div_add_mod (v / 2) (2 ^ x)
      have hmod : v % 2 ^ (x + 1) = 2 * ((v / 2) % 2 ^ x) + v % 2 := by
        have hdecomp : v = 2 ^ (x + 1) * ((v / 2) / 2 ^ x) + (2 * ((v / 2) % 2 ^ x) + v % 2) := by
          rw [Nat.pow_succ]
          calc v = 2 * (v / 2) + v % 2 := by omega
            _ = 2 * (2 ^ x * ((v / 2) / 2 ^ x) + (v / 2) % 2 ^ x) + v % 2 := by rw [hq]
            _ = 2 ^ x * 2 * ((v / 2) / 2 ^ x) + (2 * ((v / 2) % 2 ^ x) + v % 2) := by ring
        have hrem : 2 * ((v / 2) % 2 ^ x) + v % 2 < 2 ^ (x + 1) := by
          have hlt1 : (v / 2) % 2 ^ x < 2 ^ x := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
          have hlt2 : v % 2 < 2 := Nat.mod_lt _ (by decide)
          rw [Nat.pow_succ]; omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
      rw [hmod]
      have hb : (if v.testBit 0 then (1 : ℕ) else 0) = v % 2 := by
        rw [Nat.testBit_zero]
        by_cases h : v % 2 = 1
        · simp [h]
        · have h0 : v % 2 = 0 := by omega
          simp [h0, h]
      rw [hb]
      ring

lemma valL_bitsL_eq (x v : ℕ) (hv : v < 2 ^ x) : valL (bitsL x v) = v := by
  rw [valL_bitsL, Nat.mod_eq_of_lt hv]

lemma bitsL_valL (l : List Bool) : bitsL l.length (valL l) = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      rw [List.length_cons, bitsL_succ, valL_cons_testBit0, valL_cons_div2, ih]

lemma incL_length (l : List Bool) : (incL l).length = l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp [incL, ih]

lemma valL_incL (l : List Bool) (h : false ∈ l) : valL (incL l) = valL l + 1 := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
      cases b with
      | false => simp [incL, valL]; omega
      | true =>
          have hbs : false ∈ bs := by simpa using h
          simp [incL, valL, ih hbs]
          omega

lemma bitsL_incL (x v : ℕ) (hv : v + 1 < 2 ^ x) :
    bitsL x (v + 1) = incL (bitsL x v) := by
  have hvx : v < 2 ^ x := by omega
  have hval : valL (bitsL x v) = v := valL_bitsL_eq x v hvx
  have hmem : false ∈ bitsL x v := by
    by_contra h
    have hrep := not_mem_false_eq_replicate_true (bitsL x v) h
    have hlen : (bitsL x v).length = x := bitsL_length x v
    rw [hrep, hlen] at hval
    rw [valL_replicate_true] at hval
    omega
  have hval2 : valL (incL (bitsL x v)) = v + 1 := by
    rw [valL_incL _ hmem, hval]
  calc bitsL x (v + 1) = bitsL (incL (bitsL x v)).length (valL (incL (bitsL x v))) := by
        rw [incL_length, bitsL_length, hval2]
    _ = incL (bitsL x v) := bitsL_valL _

lemma carryLen_le_length (l : List Bool) : carryLen l ≤ l.length := by
  induction l with
  | nil => simp [carryLen]
  | cons b bs ih =>
      cases b <;> simp [carryLen, ih] <;> omega

lemma exists_decomp_of_mem_false (l : List Bool) (h : false ∈ l) :
    ∃ t rest, l = List.replicate t true ++ false :: rest ∧ carryLen l = t := by
  induction l with
  | nil => simp at h
  | cons b bs ih =>
      cases b with
      | false => exact ⟨0, bs, rfl, rfl⟩
      | true =>
          have hbs : false ∈ bs := by simpa using h
          obtain ⟨t, rest, hdecomp, hcarry⟩ := ih hbs
          exact ⟨t + 1, rest, by simp [hdecomp, List.replicate_succ], by simp [carryLen, hcarry]⟩

lemma incL_prefix (t : ℕ) (rest : List Bool) :
    incL (List.replicate t true ++ false :: rest) =
      List.replicate t false ++ true :: rest := by
  induction t with
  | zero => simp [incL]
  | succ t ih => simp [List.replicate_succ, incL, ih]


/-! ### 里程表带与位表 -/

/-- 里程表阶段的带：`r` 个剩余 `sW`，计数器值 `v`（`x` 位，LSB 在 `R-1`）。 -/
def odoTape (m r v : ℕ) : ℕ → Fin 20 :=
  fun i => if m + 4 ≤ i ∧ i < E2m m then sUp
    else if i = E2m m then sE
    else if i = pIm m then sI
    else if pIm m < i ∧ i < pIm m + r + 1 then sW
    else if pIm m + r + 1 ≤ i ∧ i < Bm m then sZ
    else if Bm m ≤ i ∧ i < Rm m then (if v.testBit (Rm m - 1 - i) then sO else sZ)
    else if i = Rm m then sR
    else sourceTape m i

def zeroTape (m r : ℕ) : ℕ → Fin 20 := odoTape m r 0

def sCTape (m r j v : ℕ) : ℕ → Fin 20 := Function.update (odoTape m r v) j sC

def baseTape (m r j : ℕ) : ℕ → Fin 20 := Function.update (zeroTape m r) j sC

/-- 把 LSB-first 位表 `l` 放在 `p, p-1, ...`（其余取 `base`）。 -/
def bitsFromTape (base : ℕ → Fin 20) (p : ℕ) (l : List Bool) : ℕ → Fin 20 :=
  fun i => if i ≤ p ∧ p - i < l.length then
      (if l.getD (p - i) false then sO else sZ)
    else base i

lemma Bm_lt_Rm (m : ℕ) : Bm m < Rm m := by
  rw [Rm]; have hx := Xm_ge_six m; omega

lemma getD_bitsL (x v k : ℕ) (hk : k < x) : (bitsL x v).getD k false = v.testBit k := by
  rw [List.getD_eq_getElem?_getD]
  simp only [bitsL, List.getElem?_map, List.getElem?_range hk, Option.map_some]
  rfl

lemma odoTape_U (m r v : ℕ) {i : ℕ} (h1 : m + 4 ≤ i) (h2 : i < E2m m) : odoTape m r v i = sUp := by
  simp only [odoTape]; rw [if_pos ⟨h1, h2⟩]
lemma odoTape_E2 (m r v : ℕ) : odoTape m r v (E2m m) = sE := by
  simp only [odoTape]; rw [if_neg (by omega)]; simp
lemma odoTape_I (m r v : ℕ) : odoTape m r v (pIm m) = sI := by
  have h := E2m_lt_pIm m
  simp only [odoTape]; rw [if_neg (by omega), if_neg (by omega)]; simp
lemma odoTape_W (m r v : ℕ) {i : ℕ} (h1 : pIm m < i) (h2 : i < pIm m + r + 1) : odoTape m r v i = sW := by
  have h := E2m_lt_pIm m
  simp only [odoTape]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma odoTape_Z (m r v : ℕ) {i : ℕ} (h1 : pIm m + r + 1 ≤ i) (h2 : i < Bm m) : odoTape m r v i = sZ := by
  have h := E2m_lt_pIm m
  simp only [odoTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
lemma odoTape_bit (m r v : ℕ) {i : ℕ} (hr : r ≤ Xm m) (h1 : Bm m ≤ i) (h2 : i < Rm m) :
    odoTape m r v i = (if v.testBit (Rm m - 1 - i) then sO else sZ) := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  simp only [odoTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos ⟨h1, h2⟩]
lemma odoTape_R (m r v : ℕ) (hr : r ≤ Xm m) : odoTape m r v (Rm m) = sR := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  simp only [odoTape]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  simp
lemma odoTape_else (m r v : ℕ) {i : ℕ}
    (hU : ¬ (m + 4 ≤ i ∧ i < E2m m)) (hE : i ≠ E2m m) (hI : i ≠ pIm m)
    (hW : ¬ (pIm m < i ∧ i < pIm m + r + 1)) (hZ : ¬ (pIm m + r + 1 ≤ i ∧ i < Bm m))
    (hB : ¬ (Bm m ≤ i ∧ i < Rm m)) (hR : i ≠ Rm m) :
    odoTape m r v i = sourceTape m i := by
  simp only [odoTape]
  rw [if_neg hU, if_neg hE, if_neg hI, if_neg hW, if_neg hZ, if_neg hB, if_neg hR]

lemma odoTape_eq_zero_of_not_bit (m r v : ℕ) {i : ℕ}
    (h : ¬ (Bm m ≤ i ∧ i < Rm m)) : odoTape m r v i = odoTape m r 0 i := by
  simp only [odoTape]
  split_ifs <;> rfl

lemma zeroTape_bit (m r : ℕ) {i : ℕ} (hr : r ≤ Xm m) (h1 : Bm m ≤ i) (h2 : i < Rm m) :
    zeroTape m r i = sZ := by
  rw [zeroTape, odoTape_bit m r 0 hr h1 h2]
  simp

lemma bitsFromTape_cons_of_ne (base : ℕ → Fin 20) (p : ℕ) (b : Bool) (rest : List Bool) (i : ℕ)
    (hi : i ≠ p) :
    bitsFromTape base p (b :: rest) i = bitsFromTape base (p - 1) rest i := by
  by_cases hle : i ≤ p - 1
  · have hle' : i ≤ p := by omega
    have hd : p - i = (p - 1 - i) + 1 := by omega
    simp only [bitsFromTape]
    by_cases hlt : p - 1 - i < rest.length
    · have hcondL : i ≤ p ∧ p - i < (b :: rest).length := by
        constructor
        · omega
        · simp only [List.length_cons]; omega
      have hcondR : i ≤ p - 1 ∧ p - 1 - i < rest.length := ⟨hle, hlt⟩
      rw [if_pos hcondL]
      conv_rhs => rw [if_pos hcondR]
      rw [hd, List.getD_cons_succ]
    · have hcondL : ¬ (i ≤ p ∧ p - i < (b :: rest).length) := by
        intro hh; simp only [List.length_cons] at hh; omega
      have hcondR : ¬ (i ≤ p - 1 ∧ p - 1 - i < rest.length) := by
        intro hh; exact hlt hh.2
      rw [if_neg hcondL]
      conv_rhs => rw [if_neg hcondR]
  · have hcondL : ¬ (i ≤ p ∧ p - i < (b :: rest).length) := by omega
    have hcondR : ¬ (i ≤ p - 1 ∧ p - 1 - i < rest.length) := by omega
    simp only [bitsFromTape]
    rw [if_neg hcondL]
    conv_rhs => rw [if_neg hcondR]

lemma bitsFromTape_false (base : ℕ → Fin 20) (p : ℕ) (rest : List Bool) (hp : 1 ≤ p) (hbase : base p = sZ) :
    bitsFromTape base p (false :: rest) = bitsFromTape base (p - 1) rest := by
  funext i
  by_cases hi : i = p
  · rw [hi]
    have hcondL : p ≤ p ∧ p - p < (false :: rest).length := by
      constructor
      · omega
      · simp only [List.length_cons]; omega
    have hcondR : ¬ (p ≤ p - 1 ∧ p - 1 - p < rest.length) := by intro hh; omega
    simp only [bitsFromTape]
    rw [if_pos hcondL, if_neg hcondR]
    simp [hbase]
  · rw [bitsFromTape_cons_of_ne base p false rest i hi]

lemma bitsFromTape_true (base : ℕ → Fin 20) (p : ℕ) (rest : List Bool) (hp : 1 ≤ p) (hbase : base p = sZ) :
    Function.update (bitsFromTape base p (true :: rest)) p sZ = bitsFromTape base (p - 1) rest := by
  funext i
  by_cases hi : i = p
  · rw [hi]
    have hupd : Function.update (bitsFromTape base p (true :: rest)) p sZ p = sZ := by
      simp [Function.update]
    rw [hupd]
    have hcondR : ¬ (p ≤ p - 1 ∧ p - 1 - p < rest.length) := by intro hh; omega
    simp only [bitsFromTape]
    rw [if_neg hcondR, hbase]
  · have hupd : i ≠ p := hi
    rw [show Function.update (bitsFromTape base p (true :: rest)) p sZ i =
        bitsFromTape base p (true :: rest) i by simp [Function.update, hupd]]
    exact bitsFromTape_cons_of_ne base p true rest i hi

lemma bitsFromTape_prepend_false (base : ℕ → Fin 20) (p t : ℕ) (l : List Bool)
    (hbase : ∀ i, p < i → i ≤ p + t → base i = sZ) :
    bitsFromTape base (p + t) (List.replicate t false ++ l) = bitsFromTape base p l := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
      have hb : base (p + (t + 1)) = sZ := hbase (p + (t + 1)) (by omega) (by omega)
      rw [List.replicate_succ, List.cons_append]
      rw [bitsFromTape_false base (p + (t + 1)) (List.replicate t false ++ l) (by omega) hb]
      have hsub : p + (t + 1) - 1 = p + t := by omega
      rw [hsub]
      apply ih
      intro i h1 h2
      exact hbase i (by omega) (by omega)



/-! ### 里程表单步引理 -/

lemma d146_o : seqTM.delta q146 sO = some (sZ, Move.left, q146) := by decide
lemma d146_z : seqTM.delta q146 sZ = some (sO, Move.left, q147) := by decide
lemma d145_r : seqTM.delta q145 sR = some (sR, Move.left, q146) := by decide
lemma d145_nr : ∀ a : Fin 20, a ≠ sR → seqTM.delta q145 a = some (a, Move.right, q145) := by
  intro a ha; simp only [seqTM, q145]; rw [if_neg ha]
lemma d147_c : seqTM.delta q147 sC = some (sW, Move.right, q142) := by decide
lemma d147_nc : ∀ a : Fin 20, a ≠ sC → seqTM.delta q147 a = some (a, Move.left, q147) := by
  intro a ha; simp only [seqTM, q147]; rw [if_neg ha]

lemma bitsFromTape_false_setO (base : ℕ → Fin 20) (p : ℕ) (rest : List Bool)
    (hp : 1 ≤ p) (hbase : base p = sZ) :
    Function.update (bitsFromTape base p (false :: rest)) p sO =
      bitsFromTape base p (true :: rest) := by
  funext i
  by_cases hi : i = p
  · subst hi
    have h1 : ¬ (i ≤ i - 1) := by omega
    simp [Function.update, bitsFromTape, h1]
  · have hupd : i ≠ p := hi
    rw [show Function.update (bitsFromTape base p (false :: rest)) p sO i =
        bitsFromTape base p (false :: rest) i by simp [Function.update, hupd]]
    rw [bitsFromTape_cons_of_ne base p false rest i hi,
      bitsFromTape_cons_of_ne base p true rest i hi]

lemma q146_prefix (base : ℕ → Fin 20) :
    ∀ (t p : ℕ) (rest : List Bool), t + 2 ≤ p →
      (∀ i, p - t ≤ i → i ≤ p → base i = sZ) →
      runStepsFn seqTM (bitsFromTape base p (List.replicate t true ++ false :: rest), p, q146) (t + 1) =
        (bitsFromTape base p (List.replicate t false ++ true :: rest), p - (t + 1), q147) := by
  intro t
  induction t with
  | zero =>
      intro p rest hp hbase
      have hcell : bitsFromTape base p (false :: rest) p = sZ := by
        simp [bitsFromTape]
      have s1 : runStepsFn seqTM (bitsFromTape base p (false :: rest), p, q146) 1 =
          (Function.update (bitsFromTape base p (false :: rest)) p sO, p - 1, q147) := by
        rw [run_one_left (h := by rw [hcell]; exact d146_z)]
      have hupd := bitsFromTape_false_setO base p rest (by omega) (hbase p (by omega) (by omega))
      simp only [List.replicate_zero, List.nil_append]
      rw [s1, hupd]
  | succ t ih =>
      intro p rest htp hbase
      have hp1 : 1 ≤ p := by omega
      have hp := hbase p (by omega) (by omega)
      have hlist : List.replicate (t + 1) true ++ false :: rest =
          true :: (List.replicate t true ++ false :: rest) := by
        rw [List.replicate_succ, List.cons_append]
      -- 第一步：true 位，写 z，左移
      have hcell : bitsFromTape base p (true :: (List.replicate t true ++ false :: rest)) p = sO := by
        simp [bitsFromTape]
      have s1 : runStepsFn seqTM (bitsFromTape base p (List.replicate (t + 1) true ++ false :: rest), p, q146) 1 =
          (bitsFromTape base (p - 1) (List.replicate t true ++ false :: rest), p - 1, q146) := by
        rw [hlist]
        rw [run_one_left (h := by rw [hcell]; exact d146_o)]
        rw [← bitsFromTape_true base p (List.replicate t true ++ false :: rest) hp1 hp]
      -- 归纳
      have hih := ih (p - 1) rest (by omega) (by intro i hi hip; exact hbase i (by omega) (by omega))
      have hcomp := run_add s1 hih
      have hcount : t + 1 + 1 = 1 + (t + 1) := by omega
      rw [hcount, hcomp]
      -- 末带重写
      have hhead : p - 1 - (t + 1) = p - (t + 1 + 1) := by omega
      rw [hhead]
      have hlast : List.replicate (t + 1) false ++ true :: rest =
          false :: (List.replicate t false ++ true :: rest) := by
        rw [List.replicate_succ, List.cons_append]
      rw [hlast]
      rw [← bitsFromTape_false base p (List.replicate t false ++ true :: rest) hp1 hp]
      rw [show p - (t + 1 + 1) = p - (1 + (t + 1)) by omega]


lemma sourceTape_ne_sC (m i : ℕ) : sourceTape m i ≠ sC := by
  unfold sourceTape
  split_ifs <;> decide

lemma sourceTape_ne_sR (m i : ℕ) : sourceTape m i ≠ sR := by
  unfold sourceTape
  split_ifs <;> decide

lemma zeroTape_ne_sC (m r i : ℕ) : zeroTape m r i ≠ sC := by
  unfold zeroTape odoTape
  repeat split_ifs <;> first | decide | exact sourceTape_ne_sC m i

lemma odoTape_ne_sR_of_ne (m r v i : ℕ) (hr : r ≤ Xm m) (hi : i ≠ Rm m) :
    odoTape m r v i ≠ sR := by
  unfold odoTape
  repeat split_ifs <;> first | decide | exact sourceTape_ne_sR m i

lemma bitsFromTape_zeroTape_eq (m r v : ℕ) (hr : r ≤ Xm m) :
    bitsFromTape (zeroTape m r) (Rm m - 1) (bitsL (Xm m) v) = odoTape m r v := by
  have hx := Xm_ge_six m
  have hR : Rm m = Bm m + Xm m := rfl
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  funext i
  by_cases hbit : Bm m ≤ i ∧ i < Rm m
  · have hlen : Rm m - 1 - i < (bitsL (Xm m) v).length := by
      rw [bitsL_length]; omega
    have hle : i ≤ Rm m - 1 := by omega
    rw [show bitsFromTape (zeroTape m r) (Rm m - 1) (bitsL (Xm m) v) i =
        (if (bitsL (Xm m) v).getD (Rm m - 1 - i) false then sO else sZ) by
      simp only [bitsFromTape]; rw [if_pos ⟨hle, hlen⟩]]
    rw [getD_bitsL _ _ _ (by omega)]
    rw [odoTape_bit m r v hr hbit.1 hbit.2]
  · have hfalse : ¬ (i ≤ Rm m - 1 ∧ Rm m - 1 - i < (bitsL (Xm m) v).length) := by
      intro hh
      have hh2 : Rm m - 1 - i < Xm m := by
        simpa [bitsL_length] using hh.2
      have h1 : Bm m ≤ i := by omega
      have h2 : i < Rm m := by omega
      exact hbit ⟨h1, h2⟩
    rw [show bitsFromTape (zeroTape m r) (Rm m - 1) (bitsL (Xm m) v) i = zeroTape m r i by
      simp only [bitsFromTape]; rw [if_neg hfalse]]
    rw [odoTape_eq_zero_of_not_bit m r v hbit]
    rfl

lemma bitsFromTape_baseTape_eq (m r j v : ℕ) (hr : r ≤ Xm m)
    (hj : pIm m < j ∧ j ≤ pIm m + r) :
    bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL (Xm m) v) = sCTape m r j v := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have hjB : j < Bm m := by omega
  funext i
  by_cases hbit : Bm m ≤ i ∧ i < Rm m
  · have hneJ : i ≠ j := by omega
    have hlen : Rm m - 1 - i < (bitsL (Xm m) v).length := by
      rw [bitsL_length]; omega
    have hle : i ≤ Rm m - 1 := by omega
    rw [show bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL (Xm m) v) i =
        (if (bitsL (Xm m) v).getD (Rm m - 1 - i) false then sO else sZ) by
      simp only [bitsFromTape]; rw [if_pos ⟨hle, hlen⟩]]
    rw [getD_bitsL _ _ _ (by omega)]
    rw [show sCTape m r j v i = odoTape m r v i by
      simp [sCTape, Function.update, hneJ]]
    rw [odoTape_bit m r v hr hbit.1 hbit.2]
  · by_cases hij : i = j
    · rw [hij]
      have hltj : ¬ (Rm m - 1 - j < (bitsL (Xm m) v).length) := by
        rw [bitsL_length]; omega
      have hle : j ≤ Rm m - 1 := by omega
      rw [show bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL (Xm m) v) j = baseTape m r j j by
        simp only [bitsFromTape]
        rw [if_neg]
        intro hh; exact hltj hh.2]
      rw [show baseTape m r j j = sC by simp [baseTape, Function.update]]
      rw [show sCTape m r j v j = sC by simp [sCTape, Function.update]]
    · have hneJ : i ≠ j := hij
      have hfalse : ¬ (i ≤ Rm m - 1 ∧ Rm m - 1 - i < (bitsL (Xm m) v).length) := by
        intro hh
        have hh2 : Rm m - 1 - i < Xm m := by simpa [bitsL_length] using hh.2
        exact hbit ⟨by omega, by omega⟩
      rw [show bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL (Xm m) v) i = baseTape m r j i by
        simp only [bitsFromTape]
        rw [if_neg hfalse]]
      rw [show baseTape m r j i = zeroTape m r i by
        simp [baseTape, Function.update, hneJ]]
      rw [show sCTape m r j v i = odoTape m r v i by
        simp [sCTape, Function.update, hneJ]]
      exact (odoTape_eq_zero_of_not_bit m r v hbit).symm



lemma bitsL_mem_false (x v : ℕ) (hv : v + 1 < 2 ^ x) : false ∈ bitsL x v := by
  by_contra h
  have hrep := not_mem_false_eq_replicate_true (bitsL x v) h
  have hlen : (bitsL x v).length = x := bitsL_length x v
  have hvx : v < 2 ^ x := by omega
  have hval : valL (bitsL x v) = v := valL_bitsL_eq x v hvx
  rw [hrep, hlen, valL_replicate_true] at hval
  omega

lemma carryLen_bitsL_le (x v : ℕ) (hv : v + 1 < 2 ^ x) : carryLen (bitsL x v) + 1 ≤ x := by
  have hmem := bitsL_mem_false x v hv
  obtain ⟨t, rest, hdecomp, hcarry⟩ := exists_decomp_of_mem_false (bitsL x v) hmem
  have hlen := congrArg List.length hdecomp
  rw [bitsL_length] at hlen
  simp only [List.length_append, List.length_replicate, List.length_cons] at hlen
  omega

lemma q146_run (m r j v : ℕ) (hr : r ≤ Xm m) (hj : pIm m < j ∧ j ≤ pIm m + r)
    (hv : v + 1 < 2 ^ Xm m) :
    runStepsFn seqTM (sCTape m r j v, Rm m - 1, q146) (carryLen (bitsL (Xm m) v) + 1) =
      (bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL (Xm m) (v + 1)),
        Rm m - 1 - (carryLen (bitsL (Xm m) v) + 1), q147) := by
  set x := Xm m with hxdef
  set t := carryLen (bitsL x v) with htdef
  have hmem := bitsL_mem_false x v hv
  obtain ⟨t0, rest, hdecomp0, hcarry0⟩ := exists_decomp_of_mem_false (bitsL x v) hmem
  have ht0 : t0 = t := by rw [htdef, ← hcarry0]
  subst ht0
  have hle := carryLen_bitsL_le x v hv
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have hjB : j < Bm m := by omega
  have htp : t + 2 ≤ Rm m - 1 := by omega
  have hbase : ∀ i, Rm m - 1 - t ≤ i → i ≤ Rm m - 1 → baseTape m r j i = sZ := by
    intro i h1 h2
    have hgeB : Bm m ≤ i := by omega
    have hltR : i < Rm m := by omega
    have hneJ : i ≠ j := by omega
    rw [show baseTape m r j i = zeroTape m r i by
      simp [baseTape, Function.update, hneJ]]
    exact zeroTape_bit m r hr hgeB hltR
  have hq := q146_prefix (baseTape m r j) t (Rm m - 1) rest htp hbase
  have hin : bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x v) =
      bitsFromTape (baseTape m r j) (Rm m - 1) (List.replicate t true ++ false :: rest) := by
    rw [hdecomp0]
  have hout : List.replicate t false ++ true :: rest = bitsL x (v + 1) := by
    rw [← incL_prefix t rest, ← hdecomp0]
    exact (bitsL_incL x v hv).symm
  rw [← bitsFromTape_baseTape_eq m r j v hr hj]
  rw [hin]
  rw [← hout]
  exact hq

lemma q145_run (m r j v : ℕ) (hr : r ≤ Xm m) (hj : pIm m < j ∧ j ≤ pIm m + r) :
    runStepsFn seqTM (sCTape m r j v, j + 1, q145) (Rm m - j) =
      (sCTape m r j v, Rm m - 1, q146) := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have hpr : j + 1 ≤ Rm m := by omega
  have hbase : ∀ i, j + 1 ≤ i → i < Rm m → sCTape m r j v i ≠ sR := by
    intro i h1 h2
    have hneJ : i ≠ j := by omega
    have hneR : i ≠ Rm m := by omega
    rw [show sCTape m r j v i = odoTape m r v i by
      simp [sCTape, Function.update, hneJ]]
    exact odoTape_ne_sR_of_ne m r v i hr hneR
  have hscan : runStepsFn seqTM (sCTape m r j v, j + 1, q145) (Rm m - (j + 1)) =
      (sCTape m r j v, Rm m, q145) :=
    run_right_pred (q := q145) (P := fun a => a ≠ sR) hpr
      (fun a ha => d145_nr a ha) hbase
  have hcellR : sCTape m r j v (Rm m) = sR := by
    have hneJ : Rm m ≠ j := by omega
    rw [show sCTape m r j v (Rm m) = odoTape m r v (Rm m) by
      simp [sCTape, Function.update, hneJ]]
    exact odoTape_R m r v hr
  have hstep : runStepsFn seqTM (sCTape m r j v, Rm m, q145) 1 =
      (sCTape m r j v, Rm m - 1, q146) := by
    rw [run_one_left (h := by rw [hcellR]; exact d145_r)]
    have hupd : Function.update (sCTape m r j v) (Rm m) sR = sCTape m r j v := by
      rw [← hcellR]; exact update_self_eq (sCTape m r j v) (Rm m)
    rw [hupd]
  have htot := run_add hscan hstep
  have hcount : Rm m - (j + 1) + 1 = Rm m - j := by omega
  rwa [hcount] at htot


lemma q147_restore (m r j v : ℕ) (hr : r ≤ Xm m) (hj : pIm m < j ∧ j ≤ pIm m + r)
    (hv : v + 1 < 2 ^ Xm m) :
    runStepsFn seqTM (bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL (Xm m) (v + 1)),
        Rm m - 1 - (carryLen (bitsL (Xm m) v) + 1), q147)
      ((Rm m - 1 - (carryLen (bitsL (Xm m) v) + 1) - j) + 1) =
      (Function.update (bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL (Xm m) (v + 1))) j sW,
        j + 1, q142) := by
  set x := Xm m with hxdef
  set t := carryLen (bitsL x v) with htdef
  have hle := carryLen_bitsL_le x v hv
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have hjB : j < Bm m := by omega
  have hgej : j ≤ Rm m - 1 - (t + 1) := by omega
  set h := Rm m - 1 - (t + 1) with hhdef
  set tape := bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x (v + 1)) with htapedef
  -- 中间全不是 sC
  have hbase : ∀ i, j < i → i ≤ h → tape i ≠ sC := by
    intro i h1 h2
    have hleP : i ≤ Rm m - 1 := by omega
    have hiR : i < Rm m := by omega
    by_cases hbit : Bm m ≤ i ∧ i < Rm m
    · have hlen : Rm m - 1 - i < (bitsL x (v + 1)).length := by
        rw [bitsL_length]; omega
      rw [htapedef]
      rw [show bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x (v + 1)) i =
          (if (bitsL x (v + 1)).getD (Rm m - 1 - i) false then sO else sZ) by
        simp only [bitsFromTape]; rw [if_pos ⟨hleP, hlen⟩]]
      rw [getD_bitsL _ _ _ (by omega)]
      by_cases hb : (v + 1).testBit (Rm m - 1 - i) = true
      · simp [hb]; decide
      · simp [hb]; decide
    · have hfalse : ¬ (i ≤ Rm m - 1 ∧ Rm m - 1 - i < (bitsL x (v + 1)).length) := by
        intro hh
        have hh2 : Rm m - 1 - i < x := by simpa [bitsL_length] using hh.2
        have hgeB : Bm m ≤ i := by omega
        exact hbit ⟨hgeB, hiR⟩
      have hneJ : i ≠ j := by omega
      rw [htapedef]
      rw [show bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x (v + 1)) i = baseTape m r j i by
        simp only [bitsFromTape]; rw [if_neg hfalse]]
      rw [show baseTape m r j i = zeroTape m r i by
        simp [baseTape, Function.update, hneJ]]
      exact zeroTape_ne_sC m r i
  have hscan : runStepsFn seqTM (tape, h, q147) (h - j) = (tape, j, q147) :=
    run_left_pred (q := q147) (P := fun a => a ≠ sC) hgej
      (fun a ha => d147_nc a ha) hbase
  have hcellj : tape j = sC := by
    have hfalse : ¬ (j ≤ Rm m - 1 ∧ Rm m - 1 - j < (bitsL x (v + 1)).length) := by
      intro hh
      have hh2 : Rm m - 1 - j < x := by simpa [bitsL_length] using hh.2
      omega
    rw [htapedef]
    rw [show bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x (v + 1)) j = baseTape m r j j by
      simp only [bitsFromTape]; rw [if_neg hfalse]]
    simp [baseTape, Function.update]
  have hstep : runStepsFn seqTM (tape, j, q147) 1 =
      (Function.update tape j sW, j + 1, q142) := by
    rw [run_one_right (h := by rw [hcellj]; exact d147_c)]
  have htot := run_add hscan hstep
  have hcount : h - j + 1 = (h - j) + 1 := rfl
  rw [hcount]
  exact htot

lemma inc_unit (m r j v : ℕ) (hr : r ≤ Xm m) (hj : pIm m < j ∧ j ≤ pIm m + r)
    (hv : v + 1 < 2 ^ Xm m) :
    runStepsFn seqTM (sCTape m r j v, j + 1, q145) (2 * (Rm m - j)) =
      (odoTape m r (v + 1), j + 1, q142) := by
  set x := Xm m with hxdef
  set t := carryLen (bitsL x v) with htdef
  have hle := carryLen_bitsL_le x v hv
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have hjB : j < Bm m := by omega
  have hgej : j ≤ Rm m - 1 - (t + 1) := by omega
  have hq145 := q145_run m r j v hr hj
  have hq146 := q146_run m r j v hr hj hv
  have hq147 := q147_restore m r j v hr hj hv
  have a1 : runStepsFn seqTM (sCTape m r j v, j + 1, q145) (Rm m - j) =
      (sCTape m r j v, Rm m - 1, q146) := hq145
  have a2 : runStepsFn seqTM (sCTape m r j v, j + 1, q145)
      (Rm m - j + (t + 1)) =
      (bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x (v + 1)),
        Rm m - 1 - (t + 1), q147) := run_add a1 hq146
  have a3 : runStepsFn seqTM (sCTape m r j v, j + 1, q145)
      (Rm m - j + (t + 1) + ((Rm m - 1 - (t + 1) - j) + 1)) =
      (Function.update (bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x (v + 1))) j sW,
        j + 1, q142) := run_add a2 hq147
  have hcount : 2 * (Rm m - j) =
      Rm m - j + (t + 1) + ((Rm m - 1 - (t + 1) - j) + 1) := by omega
  rw [hcount, a3]
  -- 末带 = odoTape m r (v+1)
  have htape : Function.update (bitsFromTape (baseTape m r j) (Rm m - 1) (bitsL x (v + 1))) j sW =
      odoTape m r (v + 1) := by
    rw [bitsFromTape_baseTape_eq m r j (v + 1) hr hj]
    have hjW : odoTape m r (v + 1) j = sW := odoTape_W m r (v + 1) hj.1 (by omega)
    rw [sCTape]
    have hcomp : Function.update (Function.update (odoTape m r (v + 1)) j sC) j sW =
        Function.update (odoTape m r (v + 1)) j sW := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [Function.update]
      · simp [Function.update, hi]
    rw [hcomp, ← hjW]
    exact update_self_eq (odoTape m r (v + 1)) j
  rw [htape]


lemma d141_w : seqTM.delta q141 sW = some (sC, Move.right, q145) := by decide
lemma d141_z : seqTM.delta q141 sZ = some (sZ, Move.stay, q160) := by decide
lemma d142_w : seqTM.delta q142 sW = some (sC, Move.right, q145) := by decide
lemma d142_z : seqTM.delta q142 sZ = some (sZ, Move.left, q143) := by decide
lemma d143_w : seqTM.delta q143 sW = some (sZ, Move.left, q144) := by decide
lemma d144_i : seqTM.delta q144 sI = some (sI, Move.right, q141) := by decide
lemma d144_ni : ∀ a : Fin 20, a ≠ sI → seqTM.delta q144 a = some (a, Move.left, q144) := by
  intro a ha; simp only [seqTM, q144]; rw [if_neg ha]
lemma d160_sr : seqTM.delta q160 sR = none := by decide
lemma d160_nr : ∀ a : Fin 20, a ≠ sR → seqTM.delta q160 a = some (a, Move.right, q160) := by
  intro a ha; simp only [seqTM, q160]; rw [if_neg ha]

lemma odoTape_erase (m r v : ℕ) (hr : 1 ≤ r) (hrx : r ≤ Xm m) :
    Function.update (odoTape m r v) (pIm m + r) sZ = odoTape m (r - 1) v := by
  have hlt1 := E2m_lt_pIm m
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  funext i
  by_cases hi : i = pIm m + r
  · subst hi
    rw [show Function.update (odoTape m r v) (pIm m + r) sZ (pIm m + r) = sZ by simp [Function.update]]
    have h1 : pIm m + (r - 1) + 1 ≤ pIm m + r := by omega
    have h2 : pIm m + r < Bm m := by omega
    exact (odoTape_Z m (r - 1) v h1 h2).symm
  · rw [show Function.update (odoTape m r v) (pIm m + r) sZ i = odoTape m r v i by
      simp [Function.update, hi]]
    by_cases hU : m + 4 ≤ i ∧ i < E2m m
    · rw [odoTape_U m r v hU.1 hU.2, odoTape_U m (r - 1) v hU.1 hU.2]
    · by_cases hE : i = E2m m
      · subst hE
        rw [odoTape_E2 m r v, odoTape_E2 m (r - 1) v]
      · by_cases hI : i = pIm m
        · subst hI
          rw [odoTape_I m r v, odoTape_I m (r - 1) v]
        · by_cases hWr : pIm m < i ∧ i < pIm m + r + 1
          · have h2 : i < pIm m + (r - 1) + 1 := by omega
            rw [odoTape_W m r v hWr.1 hWr.2, odoTape_W m (r - 1) v hWr.1 h2]
          · by_cases hZr : pIm m + r + 1 ≤ i ∧ i < Bm m
            · rw [odoTape_Z m r v hZr.1 hZr.2]
              have h1 : pIm m + (r - 1) + 1 ≤ i := by omega
              rw [odoTape_Z m (r - 1) v h1 hZr.2]
            · by_cases hbit : Bm m ≤ i ∧ i < Rm m
              · rw [odoTape_bit m r v (by omega) hbit.1 hbit.2,
                  odoTape_bit m (r - 1) v (by omega) hbit.1 hbit.2]
              · by_cases hRcell : i = Rm m
                · subst hRcell
                  rw [odoTape_R m r v (by omega), odoTape_R m (r - 1) v (by omega)]
                · have hW' : ¬ (pIm m < i ∧ i < pIm m + (r - 1) + 1) := by
                    intro hh; exact hWr ⟨hh.1, by omega⟩
                  have hZ' : ¬ (pIm m + (r - 1) + 1 ≤ i ∧ i < Bm m) := by
                    intro hh; exact hZr ⟨by omega, hh.2⟩
                  rw [odoTape_else m r v hU hE hI hWr hZr hbit hRcell,
                    odoTape_else m (r - 1) v hU hE hI hW' hZ' hbit hRcell]



def unitCost (m k : ℕ) : ℕ := 1 + 2 * (Rm m - (pIm m + k))

/-- 从第 `k` 个单位连续做 `d+1` 个单位的步数。 -/
def loopCost (m : ℕ) : ℕ → ℕ → ℕ
  | k, 0 => unitCost m k
  | k, d + 1 => unitCost m k + loopCost m (k + 1) d

lemma unit_one (m r v : ℕ) (hr : 1 ≤ r) (hrx : r ≤ Xm m) (hv : v + r < 2 ^ Xm m) :
    runStepsFn seqTM (odoTape m r v, pIm m + 1, q141) (unitCost m 1) =
      (odoTape m r (v + 1), pIm m + 2, q142) := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hcell : odoTape m r v (pIm m + 1) = sW :=
    odoTape_W m r v (by omega) (by omega)
  have s1 : runStepsFn seqTM (odoTape m r v, pIm m + 1, q141) 1 =
      (sCTape m r (pIm m + 1) v, pIm m + 2, q145) := by
    rw [run_one_right (h := by rw [hcell]; exact d141_w)]
    simp [sCTape]
  have hinc := inc_unit m r (pIm m + 1) v hrx (by constructor <;> omega) (by omega)
  have htot := run_add s1 hinc
  have hcost : unitCost m 1 = 1 + 2 * (Rm m - (pIm m + 1)) := by
    rw [unitCost]
  rw [hcost, htot]

lemma unit_next (m r k v : ℕ) (hk2 : 2 ≤ k) (hkr : k ≤ r) (hrx : r ≤ Xm m)
    (hv : v + r < 2 ^ Xm m) :
    runStepsFn seqTM (odoTape m r (v + k - 1), pIm m + k, q142) (unitCost m k) =
      (odoTape m r (v + k), pIm m + k + 1, q142) := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hcell : odoTape m r (v + k - 1) (pIm m + k) = sW :=
    odoTape_W m r (v + k - 1) (by omega) (by omega)
  have s1 : runStepsFn seqTM (odoTape m r (v + k - 1), pIm m + k, q142) 1 =
      (sCTape m r (pIm m + k) (v + k - 1), pIm m + k + 1, q145) := by
    rw [run_one_right (h := by rw [hcell]; exact d142_w)]
    simp [sCTape]
  have hinc := inc_unit m r (pIm m + k) (v + k - 1) hrx (by constructor <;> omega) (by omega)
  have htot := run_add s1 hinc
  have hvk : v + k - 1 + 1 = v + k := by omega
  rw [hvk] at htot
  have hcost : unitCost m k = 1 + 2 * (Rm m - (pIm m + k)) := by
    rw [unitCost]
  rw [hcost, htot]

lemma loop_k (m : ℕ) : ∀ (d k v Rtot : ℕ), k + d = Rtot → 2 ≤ k → k ≤ Rtot → Rtot ≤ Xm m →
    v + Rtot < 2 ^ Xm m →
    runStepsFn seqTM (odoTape m Rtot (v + k - 1), pIm m + k, q142) (loopCost m k d) =
      (odoTape m Rtot (v + Rtot), pIm m + Rtot + 1, q142) := by
  intro d
  induction d with
  | zero =>
      intro k v Rtot hk hk2 hkR hRx hv
      have hkEq : k = Rtot := by omega
      subst hkEq
      have hu := unit_next m k k v hk2 (le_refl k) hRx hv
      have hcost : loopCost m k 0 = unitCost m k := rfl
      rw [hcost]
      have h1 : v + k - 1 + 1 = v + k := by omega
      have hhead : pIm m + k + 1 = pIm m + k + 1 := rfl
      simpa [h1] using hu
  | succ d ih =>
      intro k v Rtot hk hk2 hkR hRx hv
      have hklt : k < Rtot := by omega
      have hu := unit_next m Rtot k v hk2 (by omega) hRx hv
      have hih := ih (k + 1) v Rtot (by omega) (by omega) (by omega) hRx hv
      have hcomp := run_add hu hih
      have hcost : loopCost m k (d + 1) = unitCost m k + loopCost m (k + 1) d := rfl
      rw [hcost, hcomp]

lemma round_inner (m r v : ℕ) (hr : 1 ≤ r) (hrx : r ≤ Xm m) (hv : v + r < 2 ^ Xm m) :
    runStepsFn seqTM (odoTape m r v, pIm m + 1, q141) (loopCost m 1 (r - 1)) =
      (odoTape m r (v + r), pIm m + r + 1, q142) := by
  by_cases h1 : r = 1
  · subst h1
    have hcost : loopCost m 1 (1 - 1) = unitCost m 1 := rfl
    rw [hcost]
    have hu := unit_one m 1 v (le_refl 1) hrx (by simpa using hv)
    simpa using hu
  · have hr2 : 2 ≤ r := by omega
    have hcost : loopCost m 1 (r - 1) = unitCost m 1 + loopCost m 2 (r - 2) := by
      rw [show r - 1 = (r - 2) + 1 by omega]
      rfl
    rw [hcost]
    have hu := unit_one m r v hr hrx hv
    have hloop := loop_k m (r - 2) 2 v r (by omega) (by omega) (by omega) hrx hv
    have hloop' : runStepsFn seqTM (odoTape m r (v + 1), pIm m + 2, q142) (loopCost m 2 (r - 2)) =
        (odoTape m r (v + r), pIm m + r + 1, q142) := by
      simpa [show v + 2 - 1 = v + 1 by omega] using hloop
    exact run_add hu hloop'

lemma round_end (m r v : ℕ) (hr : 1 ≤ r) (hrx : r ≤ Xm m)
    (hcell : odoTape m r v (pIm m + r + 1) = sZ) :
    runStepsFn seqTM (odoTape m r v, pIm m + r + 1, q142) (r + 2) =
      (odoTape m (r - 1) v, pIm m + 1, q141) := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have s1 : runStepsFn seqTM (odoTape m r v, pIm m + r + 1, q142) 1 =
      (odoTape m r v, pIm m + r, q143) := by
    rw [run_one_left (h := by rw [hcell]; exact d142_z)]
    have hupd : Function.update (odoTape m r v) (pIm m + r + 1) sZ = odoTape m r v := by
      rw [← hcell]; exact update_self_eq (odoTape m r v) (pIm m + r + 1)
    rw [hupd, show pIm m + r + 1 - 1 = pIm m + r by omega]
  have hcellW : odoTape m r v (pIm m + r) = sW := by
    apply odoTape_W m r v (by omega) (by omega)
  have s2 : runStepsFn seqTM (odoTape m r v, pIm m + r, q143) 1 =
      (odoTape m (r - 1) v, pIm m + r - 1, q144) := by
    rw [run_one_left (h := by rw [hcellW]; exact d143_w)]
    rw [odoTape_erase m r v hr hrx]
  -- q144 向左扫到 pI
  have hbase : ∀ i, pIm m < i → i ≤ pIm m + r - 1 → odoTape m (r - 1) v i ≠ sI := by
    intro i h1 h2
    have hw : odoTape m (r - 1) v i = sW := by
      apply odoTape_W m (r - 1) v h1 (by omega)
    rw [hw]; decide
  have s3a : runStepsFn seqTM (odoTape m (r - 1) v, pIm m + r - 1, q144) (r - 1) =
      (odoTape m (r - 1) v, pIm m, q144) := by
    have h := run_left_pred (q := q144) (P := fun a => a ≠ sI) (by omega)
      (fun a ha => d144_ni a ha) hbase
    have hlen : pIm m + r - 1 - pIm m = r - 1 := by omega
    rwa [hlen] at h
  have hcellI : odoTape m (r - 1) v (pIm m) = sI := odoTape_I m (r - 1) v
  have s3b : runStepsFn seqTM (odoTape m (r - 1) v, pIm m, q144) 1 =
      (odoTape m (r - 1) v, pIm m + 1, q141) := by
    rw [run_one_right (h := by rw [hcellI]; exact d144_i)]
    have hupd : Function.update (odoTape m (r - 1) v) (pIm m) sI = odoTape m (r - 1) v := by
      rw [← hcellI]; exact update_self_eq (odoTape m (r - 1) v) (pIm m)
    rw [hupd]
  have s3 : runStepsFn seqTM (odoTape m (r - 1) v, pIm m + r - 1, q144) r =
      (odoTape m (r - 1) v, pIm m + 1, q141) := by
    have h := run_add s3a s3b
    have hcount : r - 1 + 1 = r := by omega
    rwa [hcount] at h
  have t1 := run_add s1 s2
  have t2 := run_add t1 s3
  have hcount : r + 2 = 1 + 1 + r := by omega
  rw [hcount]
  exact t2

lemma odo_round (m r v : ℕ) (hr : 1 ≤ r) (hrx : r ≤ Xm m) (hv : v + r < 2 ^ Xm m)
    (hMsb : r < Xm m ∨ (v + r).testBit (Xm m - 1) = false) :
    runStepsFn seqTM (odoTape m r v, pIm m + 1, q141) (loopCost m 1 (r - 1) + (r + 2)) =
      (odoTape m (r - 1) (v + r), pIm m + 1, q141) := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have hinner := round_inner m r v hr hrx hv
  have hcell : odoTape m r (v + r) (pIm m + r + 1) = sZ := by
    by_cases hlt : r < Xm m
    · apply odoTape_Z m r (v + r) (by omega) (by omega)
    · have hrx' : r = Xm m := by omega
      have hm := hMsb.resolve_left hlt
      have hpos : pIm m + r + 1 = Bm m := by omega
      rw [hpos]
      rw [odoTape_bit m r (v + r) hrx (by omega) (by omega)]
      have hidx : Rm m - 1 - Bm m = Xm m - 1 := by omega
      rw [hidx, hm]
      simp
  have hrend := round_end m r (v + r) hr hrx hcell
  exact run_add hinner hrend





lemma d122_r : seqTM.delta q122 sR = some (sR, Move.left, q131) := by decide
lemma d122_nr : ∀ a : Fin 20, a ≠ sR → seqTM.delta q122 a = some (a, Move.right, q122) := by
  intro a ha; simp only [seqTM, q122]; rw [if_neg ha]
lemma d131_z : seqTM.delta q131 sZ = some (sO, Move.left, q132) := by decide
lemma d132_i : seqTM.delta q132 sI = some (sI, Move.right, q141) := by decide
lemma d132_ni : ∀ a : Fin 20, a ≠ sI → seqTM.delta q132 a = some (a, Move.left, q132) := by
  intro a ha; simp only [seqTM, q132]; rw [if_neg ha]

lemma sourceTape_ne_sI_of_gt (m i : ℕ) (hi : pIm m < i) : sourceTape m i ≠ sI := by
  have hpI : pIm m = m + 4 + (tri (m + 1) + 4) + 1 := rfl
  unfold sourceTape
  split_ifs <;> first | decide | (exfalso; omega)

lemma odoTape_ne_sI_of_gt (m r v i : ℕ) (hi : pIm m < i) : odoTape m r v i ≠ sI := by
  have hpI : pIm m = m + 4 + (tri (m + 1) + 4) + 1 := rfl
  unfold odoTape
  repeat split_ifs <;> first | decide | (exfalso; omega) | exact sourceTape_ne_sI_of_gt m i hi

lemma testBit_one_of_pos (k : ℕ) (hk : 1 ≤ k) : (1 : ℕ).testBit k = false := by
  apply Nat.testBit_lt_two_pow
  calc (1 : ℕ) < 2 ^ 1 := by decide
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk

lemma counterTape_eq_odoTape_zero (m : ℕ) :
    counterTape m = odoTape m (Xm m) 0 := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  have hBfar : m + 4 + (tri (m + 1) + 4) + 2 ≤ Bm m := by
    rw [Bm_eq]; have := tri_ge_ten (tri (m + 1)); omega
  funext i
  by_cases hU : m + 4 ≤ i ∧ i < E2m m
  · rw [show counterTape m i = sUp by simp only [counterTape]; rw [if_pos hU],
      odoTape_U m (Xm m) 0 hU.1 hU.2]
  · by_cases hE : i = E2m m
    · subst hE
      rw [show counterTape m (E2m m) = sE by simp [counterTape], odoTape_E2 m (Xm m) 0]
    · by_cases hI : i = pIm m
      · subst hI
        rw [show counterTape m (pIm m) = sI by
          simp only [counterTape]; rw [if_neg (by omega), if_neg hE]; simp,
          odoTape_I m (Xm m) 0]
      · by_cases hW : pIm m < i ∧ i < Bm m
        · rw [show counterTape m i = sW by
            simp only [counterTape]; rw [if_neg hU, if_neg hE, if_neg hI, if_pos hW],
            odoTape_W m (Xm m) 0 hW.1 (by omega)]
        · by_cases hRcell : i = Rm m
          · subst hRcell
            rw [show counterTape m (Rm m) = sR by
              simp only [counterTape]; rw [if_neg hU, if_neg hE, if_neg hI, if_neg hW]
              simp,
              odoTape_R m (Xm m) 0 (le_refl (Xm m))]
          · by_cases hbit : Bm m ≤ i ∧ i < Rm m
            · have hsrc : sourceTape m i = sZ := sourceTape_far m (by have := hbit.1; omega)
              rw [show counterTape m i = sourceTape m i by
                simp only [counterTape]; rw [if_neg hU, if_neg hE, if_neg hI, if_neg hW, if_neg hRcell],
                hsrc, odoTape_bit m (Xm m) 0 (le_refl (Xm m)) hbit.1 hbit.2]
              simp
            · rw [show counterTape m i = sourceTape m i by
                simp only [counterTape]; rw [if_neg hU, if_neg hE, if_neg hI, if_neg hW, if_neg hRcell]]
              have hZ : ¬ (pIm m + Xm m + 1 ≤ i ∧ i < Bm m) := by omega
              have hB' : ¬ (Bm m ≤ i ∧ i < Rm m) := hbit
              have hW' : ¬ (pIm m < i ∧ i < pIm m + Xm m + 1) := by
                intro hh; exact hW ⟨hh.1, by omega⟩
              rw [odoTape_else m (Xm m) 0 hU hE hI hW' hZ hB' hRcell]

lemma update_odoTape_one (m : ℕ) :
    Function.update (odoTape m (Xm m) 0) (Rm m - 1) sO = odoTape m (Xm m) 1 := by
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  funext i
  by_cases hi : i = Rm m - 1
  · subst hi
    rw [show Function.update (odoTape m (Xm m) 0) (Rm m - 1) sO (Rm m - 1) = sO by
      simp [Function.update]]
    rw [odoTape_bit m (Xm m) 1 (le_refl (Xm m)) (by omega) (by omega)]
    have hidx : Rm m - 1 - (Rm m - 1) = 0 := by omega
    rw [hidx]
    simp
  · rw [show Function.update (odoTape m (Xm m) 0) (Rm m - 1) sO i = odoTape m (Xm m) 0 i by
      simp [Function.update, hi]]
    by_cases hbit : Bm m ≤ i ∧ i < Rm m
    · rw [odoTape_bit m (Xm m) 0 (le_refl (Xm m)) hbit.1 hbit.2,
        odoTape_bit m (Xm m) 1 (le_refl (Xm m)) hbit.1 hbit.2]
      have hk : 1 ≤ Rm m - 1 - i := by omega
      have h0 : (0 : ℕ).testBit (Rm m - 1 - i) = false := by simp
      rw [h0, testBit_one_of_pos _ hk]
    · exact (odoTape_eq_zero_of_not_bit m (Xm m) 1 hbit).symm


lemma inc_from_zero (m : ℕ) :
    runStepsFn seqTM (odoTape m (Xm m) 0, pIm m + 1, q122) (4 * Xm m + 2) =
      (odoTape m (Xm m) 1, pIm m + 1, q141) := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  -- 1. q122 向右扫描到 R
  have hpr : pIm m + 1 ≤ Rm m := by omega
  have hbase1 : ∀ i, pIm m + 1 ≤ i → i < Rm m → odoTape m (Xm m) 0 i ≠ sR := by
    intro i h1 h2
    exact odoTape_ne_sR_of_ne m (Xm m) 0 i (le_refl (Xm m)) (by omega)
  have s1 : runStepsFn seqTM (odoTape m (Xm m) 0, pIm m + 1, q122) (Rm m - (pIm m + 1)) =
      (odoTape m (Xm m) 0, Rm m, q122) :=
    run_right_pred (q := q122) (P := fun a => a ≠ sR) hpr
      (fun a ha => d122_nr a ha) hbase1
  -- 2. q122 在 R 左移到 R-1, q131
  have hRcell : odoTape m (Xm m) 0 (Rm m) = sR := odoTape_R m (Xm m) 0 (le_refl (Xm m))
  have s2 : runStepsFn seqTM (odoTape m (Xm m) 0, Rm m, q122) 1 =
      (odoTape m (Xm m) 0, Rm m - 1, q131) := by
    rw [run_one_left (h := by rw [hRcell]; exact d122_r)]
    have hupd : Function.update (odoTape m (Xm m) 0) (Rm m) sR = odoTape m (Xm m) 0 := by
      rw [← hRcell]; exact update_self_eq (odoTape m (Xm m) 0) (Rm m)
    rw [hupd]
  -- 3. q131 在最低位 z 写 O 到 R-1
  have hcell0 : odoTape m (Xm m) 0 (Rm m - 1) = sZ := by
    rw [odoTape_bit m (Xm m) 0 (le_refl (Xm m)) (by omega) (by omega)]
    have hidx : Rm m - 1 - (Rm m - 1) = 0 := by omega
    rw [hidx]; simp
  have s3 : runStepsFn seqTM (odoTape m (Xm m) 0, Rm m - 1, q131) 1 =
      (odoTape m (Xm m) 1, Rm m - 2, q132) := by
    rw [run_one_left (h := by rw [hcell0]; exact d131_z)]
    rw [update_odoTape_one m]
    congr 1
  -- 4. q132 向左扫描到 pI
  have hbase2 : ∀ i, pIm m < i → i ≤ Rm m - 2 → odoTape m (Xm m) 1 i ≠ sI := by
    intro i h1 h2
    exact odoTape_ne_sI_of_gt m (Xm m) 1 i h1
  have s4 : runStepsFn seqTM (odoTape m (Xm m) 1, Rm m - 2, q132) (Rm m - 2 - pIm m) =
      (odoTape m (Xm m) 1, pIm m, q132) :=
    run_left_pred (q := q132) (P := fun a => a ≠ sI) (by omega)
      (fun a ha => d132_ni a ha) hbase2
  -- 5. q132 在 pI 读到 I 右移到 pI+1, q141
  have hcellI : odoTape m (Xm m) 1 (pIm m) = sI := odoTape_I m (Xm m) 1
  have s5 : runStepsFn seqTM (odoTape m (Xm m) 1, pIm m, q132) 1 =
      (odoTape m (Xm m) 1, pIm m + 1, q141) := by
    rw [run_one_right (h := by rw [hcellI]; exact d132_i)]
    have hupd : Function.update (odoTape m (Xm m) 1) (pIm m) sI = odoTape m (Xm m) 1 := by
      rw [← hcellI]; exact update_self_eq (odoTape m (Xm m) 1) (pIm m)
    rw [hupd]
  have t12 := run_add s1 s2
  have t123 := run_add t12 s3
  have t1234 := run_add t123 s4
  have t12345 := run_add t1234 s5
  have hcount : Rm m - (pIm m + 1) + 1 + 1 + (Rm m - 2 - pIm m) + 1 = 4 * Xm m + 2 := by omega
  rw [← hcount]
  exact t12345

lemma tri_le_tri {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  induction b, h using Nat.le_induction with
  | base => exact le_refl _
  | succ b hb ih => rw [tri_succ]; omega

lemma add_one_lt_two_pow (x : ℕ) (hx : 2 ≤ x) : x + 1 < 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ x := Nat.one_le_two_pow
      omega

lemma tri_add_one_lt_two_pow (x : ℕ) (hx : 6 ≤ x) : tri x + 1 < 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num [tri]
  | succ x hx ih =>
      have htri : tri (x + 1) = tri x + (x + 1) := tri_succ x
      have hx1 := add_one_lt_two_pow x (by omega)
      rw [htri, Nat.pow_succ]
      omega

lemma x_add_one_lt_two_pow_pred (x : ℕ) (hx : 6 ≤ x) : x + 1 < 2 ^ (x - 1) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
      show x + 1 + 1 < 2 ^ (x + 1 - 1)
      rw [show x + 1 - 1 = x by omega]
      have hpow : 2 ^ x = 2 * 2 ^ (x - 1) := by
        conv_lhs => rw [show x = (x - 1) + 1 by omega]
        rw [Nat.pow_succ]
        ring
      omega

lemma msb_x_add_one (x : ℕ) (hx : 6 ≤ x) : (x + 1).testBit (x - 1) = false :=
  Nat.testBit_lt_two_pow (x_add_one_lt_two_pow_pred x hx)

def roundCost (m r : ℕ) : ℕ := loopCost m 1 (r - 1) + (r + 2)

def roundsCost (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => roundCost m (r + 1) + roundsCost m r

lemma odo_rounds (m : ℕ) : ∀ r, r ≤ Xm m →
    runStepsFn seqTM (odoTape m r (1 + tri (Xm m) - tri r), pIm m + 1, q141) (roundsCost m r) =
      (odoTape m 0 (1 + tri (Xm m)), pIm m + 1, q141) := by
  intro r
  induction r with
  | zero =>
      intro hr
      rfl
  | succ r ih =>
      intro hr
      have hrx : r + 1 ≤ Xm m := hr
      have hx := Xm_ge_six m
      have htm := tri_add_one_lt_two_pow (Xm m) hx
      have hTle : tri r ≤ tri (Xm m) := tri_le_tri (by omega)
      have hTsucc : tri (r + 1) = tri r + (r + 1) := tri_succ r
      have hTsucc_le : tri (r + 1) ≤ tri (Xm m) := tri_le_tri (by omega)
      have hval : 1 + tri (Xm m) - tri (r + 1) + (r + 1) = 1 + tri (Xm m) - tri r := by omega
      have hlt : 1 + tri (Xm m) - tri (r + 1) + (r + 1) < 2 ^ Xm m := by omega
      have hMsb : r + 1 < Xm m ∨ (1 + tri (Xm m) - tri (r + 1) + (r + 1)).testBit (Xm m - 1) = false := by
        by_cases hltx : r + 1 < Xm m
        · exact Or.inl hltx
        · have heq : r + 1 = Xm m := by omega
          exact Or.inr (by
            have hvalx' : 1 + tri (Xm m) - tri (r + 1) + (r + 1) = Xm m + 1 := by
              have : tri (r + 1) = tri (Xm m) := by rw [heq]
              omega
            rw [hvalx']
            exact msb_x_add_one (Xm m) hx)
      have hround := odo_round m (r + 1) (1 + tri (Xm m) - tri (r + 1)) (by omega) hrx hlt hMsb
      rw [hval] at hround
      have hih := ih (by omega)
      have hcomp := run_add hround hih
      have hcost : roundsCost m (r + 1) = roundCost m (r + 1) + roundsCost m r := rfl
      have hrc : roundCost m (r + 1) = loopCost m 1 (r + 1 - 1) + (r + 1 + 2) := rfl
      rw [hcost, hrc, hcomp]

lemma odo_run (m : ℕ) :
    runStepsFn seqTM (counterTape m, pIm m + 1, q122) (4 * Xm m + 2 + roundsCost m (Xm m) + (2 * Xm m + 1)) =
      (odoTape m 0 (1 + tri (Xm m)), Rm m, q160) := by
  have hlt2 := pIm_lt_Bm m
  have hx := Xm_ge_six m
  have hB : Bm m = pIm m + Xm m + 1 := rfl
  have hR : Rm m = Bm m + Xm m := rfl
  -- 初始加一
  have hinc : runStepsFn seqTM (counterTape m, pIm m + 1, q122) (4 * Xm m + 2) =
      (odoTape m (Xm m) 1, pIm m + 1, q141) := by
    rw [counterTape_eq_odoTape_zero m]
    exact inc_from_zero m
  -- 轮循环
  have hvalx : 1 + tri (Xm m) - tri (Xm m) = 1 := by omega
  have hrounds : runStepsFn seqTM (odoTape m (Xm m) 1, pIm m + 1, q141) (roundsCost m (Xm m)) =
      (odoTape m 0 (1 + tri (Xm m)), pIm m + 1, q141) := by
    simpa [hvalx] using odo_rounds m (Xm m) (le_refl (Xm m))
  -- 停机：q141 读到 z 停留到 q160，再扫到 R
  have hcellZ : odoTape m 0 (1 + tri (Xm m)) (pIm m + 1) = sZ :=
    odoTape_Z m 0 (1 + tri (Xm m)) (by omega) (by omega)
  have s1 : runStepsFn seqTM (odoTape m 0 (1 + tri (Xm m)), pIm m + 1, q141) 1 =
      (odoTape m 0 (1 + tri (Xm m)), pIm m + 1, q160) := by
    rw [run_one_stay (h := by rw [hcellZ]; exact d141_z)]
    have hupd : Function.update (odoTape m 0 (1 + tri (Xm m))) (pIm m + 1) sZ =
        odoTape m 0 (1 + tri (Xm m)) := by
      rw [← hcellZ]; exact update_self_eq (odoTape m 0 (1 + tri (Xm m))) (pIm m + 1)
    rw [hupd]
  have hpr : pIm m + 1 ≤ Rm m := by omega
  have hbase : ∀ i, pIm m + 1 ≤ i → i < Rm m → odoTape m 0 (1 + tri (Xm m)) i ≠ sR := by
    intro i h1 h2
    exact odoTape_ne_sR_of_ne m 0 (1 + tri (Xm m)) i (by omega) (by omega)
  have s2 : runStepsFn seqTM (odoTape m 0 (1 + tri (Xm m)), pIm m + 1, q160) (Rm m - (pIm m + 1)) =
      (odoTape m 0 (1 + tri (Xm m)), Rm m, q160) :=
    run_right_pred (q := q160) (P := fun a => a ≠ sR) hpr
      (fun a ha => d160_nr a ha) hbase
  have hfin := run_add s1 s2
  have hcount2 : Rm m - (pIm m + 1) = 2 * Xm m := by omega
  rw [hcount2] at hfin
  have h12 := run_add hinc hrounds
  have h123 := run_add h12 hfin
  have hcount : 4 * Xm m + 2 + roundsCost m (Xm m) + (2 * Xm m + 1) =
      4 * Xm m + 2 + roundsCost m (Xm m) + (1 + 2 * Xm m) := by omega
  rw [hcount]
  exact h123



/-- `seqTM` 完整运行的步数（从 `cStart` 到停机 `q160`）。 -/
def seqTime (m : ℕ) : ℕ :=
  (2 * m + 9 + triIters (m + 1) + 1) + (2 * tri (m + 1) + 17) +
    triIters (tri (m + 1) + 4) + (tri (tri (m + 1) + 4) + 9) +
    (2 * Xm m ^ 2 + 7 * Xm m + 5) +
    (4 * Xm m + 2 + roundsCost m (Xm m) + (2 * Xm m + 1))

lemma seqTM_run (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn seqTM (cStart seqTM seqInit (compilerInput m)) (seqTime m) =
      (odoTape m 0 (1 + tri (Xm m)), Rm m, q160) := by
  have h1 := phase0_run m hm
  have h2 := segment2_run m hm
  have h3 := phase1_run m hm
  have h4 := segment3_run m hm
  have hhead : m + 4 + (tri (m + 1) + 4) + 2 + (tri (tri (m + 1) + 4) - 4) + 1 =
      Bm m + 1 := by
    have hT := tri_ge_ten (tri (m + 1))
    rw [Bm_eq]; omega
  rw [hhead] at h4
  have h5 := counter_run m
  have h6 := odo_run m
  have t1 := run_add h1 h2
  have t2 := run_add t1 h3
  have t3 := run_add t2 h4
  have t4 := run_add t3 h5
  have t5 := run_add t4 h6
  simpa [seqTime, Nat.add_assoc] using t5

/-! ## 新增里程表/停机段公理审计 -/

#print axioms segment3_run
#print axioms counter_run
#print axioms q146_run
#print axioms q145_run
#print axioms inc_unit
#print axioms inc_from_zero
#print axioms round_inner
#print axioms round_end
#print axioms odo_rounds
#print axioms odo_run
#print axioms seqTM_run
#print axioms seqTM_m0_run

end QC.BQPAtmSep
