/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPRepair
import QC.LocPEquality
import Mp.ClassicalProjection
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# QC.BQPAtmFixed：BPP 型概率语义类 `BPP_atm_prob`（P 函数 check + 均匀一次选择概率）

本文件是路线图 **E2 主攻**；只新建 `QC/BQPAtmFixed.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，
不 commit），全文无 `sorry`/`admit`/自造 axiom/`native_decide`。内容在 namespace `QC.BQPAtmFixed`。

**v1.46 更名**：本类的语义是 **P 函数 check $+$ 均匀一次选择概率**（BPP 型），原名 `BQP_atm_prob`
已更名为 **`BPP_atm_prob`**（所有变体同步：`_eff`、`_nonempty`、`_ne_top`、`_neq_univ`、
`_neq_old_BQP_F_aligned`、`_not_subset_P_atm`、`containsImTrueAligned_in_*`、`P_atm_neq_*` 等）。
忠实 BQP（有限门电路 $+$ Born 振幅 $+$ 均匀有效编译器）见 `QC/BQPFaithful.lean`。

## 修复对象

`QC/Choice.lean` 的 `IsBQP_aligned`（以及 `BQP_F_aligned`）有两处模型退化：

1. `check : List Bool → List Bool → Bool` 是任意函数，无计算性/多项式时间约束；
2. 接受语义是 `∃ v : Fin (2^|w|)`（NP 型一次猜测），没有概率层。

`QC/BQPDegeneracy.lean` 机检了后果：`IsBQP_aligned = top`、`BQP_F_aligned = Set.univ`。

本文件按用户最新裁决，把 check 修为 **P 函数**（不是任意函数，也不是仅 Mathlib `Computable`）：
`EffectiveCheck C := QC.LocP.InP_LocalFin C`，其中 `C : List Bool → Prop` 是在 `pairWord w v : List Bool`
编码输入上的多项式时间谓词（`InP_LocalFin`：有限状态 + 有限字母表 + 多项式时间，已由
`QC.LocPEquality.InP_LocalFin_iff_InP_Classical` 与有限经典机等价）。`Mp.IsP_atm` 是受限 CBTM 口径的 P
类；本文件的 P-check 取 `InP_LocalFin`（对编码输入更直接，也便于显式构造见证机）。

## 编码、概率语义与修复后的类

* `pairWord w v := false^(2|w|) ++ [true,false] ++ toBits w ++ [true,false] ++ false^(v+1)`；
  `anyImBit (pairWord w v) = anyImBit (toBits w)`（`anyImBit_pairWord`），且对固定 `w`、`v` 单射
  （`pairWord_inj_v`）。第一个 `true` 的位置标记 `|w|`，两个 `[true,false]` 为分隔符，末尾一元段编码 `v`。
* `probAccept C w := (#{v : Fin (2^|w|) | C (pairWord w v)}) / (2^|w| : ℚ)`：**均匀一次选择**的接受概率。
* `BPP_atm_prob L := ∃ C, EffectiveCheck C ∧ ∀ w, IsSymbolAligned w → (L w ↔ 2/3 ≤ probAccept C w)`。
* `BPP_atm_prob_eff`：额外要求 `ComputablePred C` 的加强版（对照 Mathlib `Computable`；见下）。
* `ContainsImTrueAligned` 的见证 check 为 `imCheck x := anyImBit x = true`；`imScanner` 是一台显式
  3 状态 `FinLocTM`（偶位跳过、奇位读 `true` 即接受、遇终止符停机拒绝），机检 `imScanner_inP`。

## 主要结果（全部机检）

* 第 1 级：`EffectiveCheck`、`probAccept`、`BPP_atm_prob`、`BPP_atm_prob_eff` 定义；
  非空性 `BPP_atm_prob_nonempty`；`ContainsImTrueAligned` 在类中。
* 第 2 级：
  - `containsImTrueAligned_in_BPP_atm_prob`（以及加强版 `..._eff`）；
  - `containsImTrueAligned_not_in_P_atm`、`exists_BPP_atm_prob_not_P_atm`、
    `BPP_atm_prob_not_subset_P_atm`、`P_atm_neq_BPP_atm_prob`。
* 第 3 级（非退化）：
  - `BPP_atm_prob_ne_top : ∃ L, ¬ BPP_atm_prob L`；
  - `BPP_atm_prob_neq_univ : BPP_atm_prob ≠ Set.univ`；
  - `BPP_atm_prob_neq_old_BQP_F_aligned : BPP_atm_prob ≠ Mp.QChoice.BQP_F_aligned`
    （旧类 = top，新类 ≠ top）；
  - `BPP_atm_prob_eff_ne_top`（加强版也非 top）。
* 第 4 级：诚实边界见下；文末 `#print axioms`。

## 非退化性证明（计数/对角化，而非停机语言）

P-check 下每个 `InP_LocalFin` 谓词都等于某台有限经典机（`ClassicalLocTM`，有限转移表）在输入编码
上的接受语言 `accLang T e acc`（`inP_LocalFin_eq_accLang`）。`ClassicalLocTM` 的有限表编码是可数的
（`Countable ClassicalLocTM`、`Countable (CInit T)`、`Finset ℕ` 可数），故检查码
`CheckCode := Σ T, CInit T × Finset ℕ` 可数。于是对齐域上的阈值语言族
`threshOnAligned q := {x | 2/3 ≤ probAccept (pCheck q) x}` 的像 `Set.range threshOnAligned` 可数。
若 `BPP_atm_prob` 为 top，则每个对齐域子集都等于某个阈值语言；于是对齐域的幂集可数。但对齐域
无限（`alignedWord n = flat4F4 (replicate n Sym.data0)`，长度 `4n`），其幂集由 Cantor 定理不可数，
矛盾（`range_threshOnAligned_eq_univ_of_top` + `uncountable_alignedDomain_power`）。

因此非退化性**不依赖** P 机有效（转移表任意）这一事实，也不依赖 Mathlib `Computable` 桥或
`halting_problem`；它给出的是存在性反例，而不是某个显式非可计算语言。`BPP_atm_prob_eff` 是额外把
check 加强为 Lean 可计算的子类；`BPP_atm_prob_eq_eff_of_bridge` 说明若每个模型 P 谓词都 Lean 可计算，
则两类相等（该 bridge 未在本文件证明，也不需要用于非退化性）。

## 诚实边界（Level 4，必读）

1. **修的是两处**：`check` 任意与 `∃` 接受语义；概率语义是**均匀一次选择**（BPP 型/one-choice），
   不是 Born 振幅语义。本文件**未**构造有理振幅版 `BQP_atm_amp`，也未把 `amp : (w) → (v) → ℚ` 与
   均匀概率/电路族接起来；`QC/BQPRepair.lean` 的 `AmpVerifier`/`AmpAcceptSpec` 只是 schema，且其
   Shor 链的 Born 质量仍在另一条链上。Born 版若未接均匀电路族，仍不是经典 BQP。
2. **`P_atm` 的机器非有效**：`Mp.IsP_atm`（= `Mp.IsP_sym0` = `Mp.IsP_F`）的 `CBTM.transition` 是任意
   Lean 函数，不是有效对象。因此有效-check 的 `BPP_atm_prob` **未必包含** `P_atm`；本文件**不**声称
   也不证明 `P_atm ⊆ BPP_atm_prob`。第 2 级的分离只用 α-见证（`ContainsImTrueAligned ∈ BPP_atm_prob`
   且 `∉ P_atm`），不需要包含关系。
3. **与旧 `p_F_lt_bqp` 的关系**：旧 `BQP_F_aligned = Set.univ`（`QC.BQPDegeneracy.bqp_F_aligned_eq_univ`），
   所以旧 `p_F_lt_bqp : P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F)` 实际是 `P_F ⊊ univ`，不是
   P ≠ BQP 的证据。新类 `BPP_atm_prob` 已证非 top：`BPP_atm_prob_ne_top`、`BPP_atm_prob_neq_univ`、
   `BPP_atm_prob_neq_old_BQP_F_aligned`。注意 `P_atm` 与 `P_F` 同义（`Mp.isP_sym0_iff_isP_F`）。
4. **`ContainsImTrueAligned` 的成员性是结构性/读 token 的**（`anyImBit (toBits w)` 检查虚部位），
   不是 Shor/分解的非平凡量子优势；要接 Shor 需 `QC/BQPRepair`/`QC/ShorEnd` 的完整链与均匀电路族。
5. **经典 `{0,1}*` 表述与 `EncodingFaithful` 未证**：本文件在 ATM 字母表 / `List F4` 的框架内，
   语言定义域 = 符号对齐串 `IsSymbolAligned`；不声称与经典 `{0,1}*` 的编码忠实性。
6. **P-check 是模型内的**：`InP_LocalFin` 的 `FinLocTM`/`ClassicalLocTM` 转移是有限表但仍是 Lean
   函数（非有效对象）；`EffectiveCheck` 是定义层修复，不是 Lean 可计算性证明。`ComputablePred` 只在
   加强版 `BPP_atm_prob_eff` 中出现；`imCheck_computablePred` 用 `List.any` 公式显式机检。
7. **非退化性证明是计数/对角化**：它不构造显式非可计算语言，也未用 `halting_problem`；因为 P 机
   非有效，把"成员 ⇒ 可计算"的停机路线不是必要条件。本文件仍给出条件桥
   `BPP_atm_prob_eq_eff_of_bridge` 作为对照。
8. **`pairWord` 编码**：只机检了固定 `w` 对 `v` 的单射性与 `anyImBit` 关系；完整 `(w,v)` 单射性
   由"首个 `true` 位置 = 2|w|"可证但本文件未机检（结果不需要它）。概率计数的定义对每个 `w`
   按 `v` 计数，不依赖完整单射性。
9. `BQP_atm_amp`（有理振幅 Born 版）未实现；见第 1、4 条。
10. 未使用 `sorry`/`admit`/自造 axiom/`native_decide`；文末 `#print axioms` 审计。

## 定理一览

* 编码/概率：`falseRun`、`anyImBit_pairWord`、`anyImBit_pairWord_iff`、`pairWord_inj_v`、
  `card_filter_fin_eq_length_filter_range`、`primrec_pairWord`、`computable_pairWord`、`probAccept`、
  `probAccept_imCheck`、`probAccept_imCheck_ge_iff`。
* P 机与见证：`imScanner`、`imScanner_deterministic`、`imScanner_finiteAlphabet`、`scanCfg_step_*`、
  `imScanner_correct`、`imScanner_halts`、`imScanner_timeBounded`、`imScanner_decides`、
  `imScanner_inP`、`imCheck`、`imCheck_inP`、`imCheck_computablePred`。
* 类与见证：`EffectiveCheck`、`BPP_atm_prob`、`BPP_atm_prob_eff`、`containsImTrueAligned_in_BPP_atm_prob`、
  `containsImTrueAligned_in_BPP_atm_prob_eff`、`BPP_atm_prob_nonempty`。
* 分离：`containsImTrueAligned_not_in_P_atm`、`exists_BPP_atm_prob_not_P_atm`、
  `BPP_atm_prob_not_subset_P_atm`、`P_atm_neq_BPP_atm_prob`。
* 非退化：`Countable ClassicalLocTM`、`CheckCode`、`accLang`、`inP_LocalFin_eq_accLang`、
  `threshOnAligned`、`alignedWord`、`infinite_alignedDomain`、`uncountable_alignedDomain_power`、
  `range_threshOnAligned_eq_univ_of_top`、`BPP_atm_prob_ne_top`、`BPP_atm_prob_neq_univ`、
  `BPP_atm_prob_neq_old_BQP_F_aligned`、`BPP_atm_prob_eff_ne_top`、`BPP_atm_prob_eq_eff_of_bridge`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.nativeDecide false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

namespace QC.BQPAtmFixed

open Mp Mp.QChoice
open QC.LocP
open scoped BigOperators

/-! ### Encoding and basic lemmas -/

/-- `m` many `false` bits. -/
def falseRun (m : ℕ) : List Bool :=
  (List.range m).map (fun _ : ℕ => false)

lemma falseRun_length (m : ℕ) : (falseRun m).length = m := by
  simp [falseRun]

lemma anyImBit_false_of_all {l : List Bool} (h : ∀ b ∈ l, b = false) :
    Mp.QChoice.anyImBit l = false := by
  match l with
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys =>
      have hys : ∀ b ∈ ys, b = false := fun b hb => h b (by simp [hb])
      have ih := anyImBit_false_of_all hys
      simp [Mp.QChoice.anyImBit, h y (by simp), ih]

lemma anyImBit_falseRun (m : ℕ) : Mp.QChoice.anyImBit (falseRun m) = false := by
  apply anyImBit_false_of_all
  intro b hb
  simp [falseRun] at hb
  exact hb.2

lemma anyImBit_append_of_even (a b : List Bool) (ha : a.length % 2 = 0) :
    Mp.QChoice.anyImBit (a ++ b) = (Mp.QChoice.anyImBit a || Mp.QChoice.anyImBit b) := by
  match a with
  | [] => simp [Mp.QChoice.anyImBit]
  | [x] => simp at ha
  | x :: y :: ys =>
      have hy : ys.length % 2 = 0 := by simp at ha; omega
      have ih := anyImBit_append_of_even ys b hy
      simp only [List.cons_append, Mp.QChoice.anyImBit]
      rw [ih]
      simp [Bool.or_assoc]

/-- Pair encoding: `(w, v)` ↦ `false^(2|w|) ++ [true,false] ++ toBits w ++ [true,false] ++ false^(v+1)`.
The first block is a length prefix; the delimiters `[true,false]` have `true` at an even index, so
`anyImBit` ignores them; the last block is a unary encoding of the witness `v`. -/
def pairWord (w : List F4) (v : ℕ) : List Bool :=
  falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++ [true, false]
    ++ falseRun (v + 1)

lemma anyImBit_pairWord (w : List F4) (v : ℕ) :
    Mp.QChoice.anyImBit (pairWord w v) = Mp.QChoice.anyImBit (Mp.QChoice.toBits w) := by
  unfold pairWord
  simp only [List.append_assoc]
  have hpre : (falseRun (2 * w.length)).length % 2 = 0 := by simp [falseRun_length]
  have hdel : ([true, false] : List Bool).length % 2 = 0 := by decide
  have hd : Mp.QChoice.anyImBit ([true, false] : List Bool) = false := by decide
  have hbits : (Mp.QChoice.toBits w).length % 2 = 0 := by
    rw [QC.BQPRepair.toBits_length]; omega
  rw [anyImBit_append_of_even _ _ hpre, anyImBit_falseRun, Bool.false_or]
  rw [anyImBit_append_of_even _ _ hdel, hd, Bool.false_or]
  rw [anyImBit_append_of_even _ _ hbits]
  rw [anyImBit_append_of_even _ _ hdel, hd, anyImBit_falseRun]
  simp

/-- Pair encoding is injective in the witness for fixed `w`. -/
lemma pairWord_inj_v (w : List F4) {v v' : ℕ} (h : pairWord w v = pairWord w v') : v = v' := by
  have hlen := congrArg List.length h
  simp [pairWord, falseRun] at hlen
  omega

/-- `anyImBit (pairWord w v) = true` iff `w` contains a symbol with `im = true`. -/
lemma anyImBit_pairWord_iff (w : List F4) (v : ℕ) :
    Mp.QChoice.anyImBit (pairWord w v) = true ↔ ∃ s ∈ w, F4.im s = true := by
  rw [anyImBit_pairWord, Mp.QChoice.anyImBit_toBits_iff]

/-! ### Bridge between the `Fin`-indexed cardinality and the list count -/

lemma card_filter_fin_eq_length_filter_range (N : ℕ) (q : ℕ → Bool) :
    ((Finset.univ : Finset (Fin N)).filter (fun v : Fin N => q v.1 = true)).card
      = ((List.range N).filter q).length := by
  classical
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun (v : Fin N) _ => v.1) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_filter, List.mem_range] at hv ⊢
    exact ⟨v.2, hv⟩
  · intro v₁ _ v₂ _ h
    exact Fin.ext h
  · intro b hb
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hb
    exact ⟨⟨b, hb.1⟩, by simpa using hb.2, rfl⟩

/-! ### Primrec / Computable of the encoding -/

lemma primrec_toBits : Primrec (Mp.QChoice.toBits : List F4 → List Bool) := by
  -- toBits is flatMap of `fun s => [s.1, s.2]`
  have hflat : Primrec (fun w : List F4 => w.flatMap (fun s : F4 => [s.1, s.2])) := by
    refine Primrec.list_flatMap Primrec.id ?_
    -- g : List F4 → F4 → List Bool
    have h1 : Primrec₂ (fun (_ : List F4) (s : F4) => s.1) :=
      Primrec.fst.comp Primrec₂.right
    have h2 : Primrec₂ (fun (_ : List F4) (s : F4) => s.2) :=
      Primrec.snd.comp Primrec₂.right
    exact Primrec.list_cons.comp₂ h1 (Primrec.list_cons.comp₂ h2 (Primrec.const []))
  refine hflat.of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons s t ih =>
      simp only [List.flatMap_cons, Mp.QChoice.toBits]
      rw [ih]

lemma primrec_falseRun : Primrec falseRun := by
  unfold falseRun
  exact (Primrec.list_map Primrec.list_range (Primrec₂.const false)).of_eq fun m => rfl

lemma primrec_pairWord : Primrec₂ pairWord := by
  unfold pairWord
  -- expression in w and v
  have hlen : Primrec₂ (fun (w : List F4) (v : ℕ) => 2 * w.length) :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 2) (Primrec.list_length.comp (Primrec₂.left))
  have h1 : Primrec₂ (fun (w : List F4) (v : ℕ) => falseRun (2 * w.length)) :=
    primrec_falseRun.comp hlen
  have h2 : Primrec₂ (fun (w : List F4) (v : ℕ) => Mp.QChoice.toBits w) :=
    primrec_toBits.comp Primrec₂.left
  have h3 : Primrec₂ (fun (w : List F4) (v : ℕ) => falseRun (v + 1)) :=
    primrec_falseRun.comp (Primrec.succ.comp Primrec₂.right)
  have hcons1 : Primrec₂ (fun (w : List F4) (v : ℕ) => ([true, false] : List Bool)) :=
    Primrec₂.const _
  exact Primrec.list_append.comp₂
    (Primrec.list_append.comp₂
      (Primrec.list_append.comp₂ (Primrec.list_append.comp₂ h1 hcons1) h2) hcons1) h3

lemma computable_pairWord : Computable₂ pairWord :=
  primrec_pairWord.to_comp

/-! ### A `FinLocTM` deciding `anyImBit = true` -/

/-- Scanner states: `0` = at an even index (read a real bit), `1` = at an odd index
(read an imaginary bit), `2` = accept. -/
def scanEvenState : Fin 3 := ⟨0, by decide⟩
def scanOddState : Fin 3 := ⟨1, by decide⟩
def scanAccState : Fin 3 := ⟨2, by decide⟩

/-- The scanner: on even positions, skip the bit; on odd positions, accept if the bit is
`true`; halt at the end marker (reject). -/
def imScanner : FinLocTM where
  stateCount := 3
  hpos := by decide
  δ := fun q sym =>
    if q.val = 0 then
      if sym = QC.Local.endSym then []
      else [(scanOddState, sym, Move.right)]
    else if q.val = 1 then
      if sym = QC.Decision.bitSym true then [(scanAccState, sym, Move.right)]
      else if sym = QC.Local.endSym then []
      else [(scanEvenState, sym, Move.right)]
    else []

lemma imScanner_deterministic : FinDeterministic imScanner := by
  intro q sym
  fin_cases q <;> simp [imScanner] <;> split_ifs <;> simp

lemma endSym_ne_bitSym_true : QC.Local.endSym ≠ QC.Decision.bitSym true := by decide
lemma endSym_ne_bitSym_false : QC.Local.endSym ≠ QC.Decision.bitSym false := by decide
lemma bitSym_false_ne_true : QC.Decision.bitSym false ≠ QC.Decision.bitSym true := by decide

lemma imScanner_delta_even (b : Bool) :
    imScanner.δ scanEvenState (QC.Decision.bitSym b) =
      [(scanOddState, QC.Decision.bitSym b, Move.right)] := by
  simp [imScanner, scanEvenState, scanOddState, QC.Local.bitSym_ne_endSym]

lemma imScanner_delta_odd_true :
    imScanner.δ scanOddState (QC.Decision.bitSym true) =
      [(scanAccState, QC.Decision.bitSym true, Move.right)] := by
  simp [imScanner, scanOddState, scanAccState]

lemma imScanner_delta_odd_false :
    imScanner.δ scanOddState (QC.Decision.bitSym false) =
      [(scanEvenState, QC.Decision.bitSym false, Move.right)] := by
  simp [imScanner, scanOddState, scanEvenState, bitSym_false_ne_true,
    QC.Local.bitSym_ne_endSym]

/-- The scanner's finite alphabet. -/
noncomputable def imScannerAlphabet : FinAlphabet imScanner where
  K := 3
  hK := by decide
  α := singletonNilAlpha
  hα_inj := by decide
  bit_false := ⟨⟨0, by decide⟩, by decide⟩
  bit_true := ⟨⟨1, by decide⟩, by decide⟩
  end_mem := ⟨⟨2, by decide⟩, by decide⟩
  closed := by
    intro q i t ht
    fin_cases q <;> fin_cases i
    · -- q = 0, i = 0: write `bitSym false`
      simp [imScanner, singletonNilAlpha, QC.Decision.bitSym, QC.Local.endSym] at ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨⟨0, by decide⟩, by decide⟩
    · -- q = 0, i = 1: write `bitSym true`
      simp [imScanner, singletonNilAlpha, QC.Decision.bitSym, QC.Local.endSym] at ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨⟨1, by decide⟩, by decide⟩
    · -- q = 0, i = 2: halt
      simp [imScanner, singletonNilAlpha, QC.Decision.bitSym, QC.Local.endSym] at ht
      exact (List.not_mem_nil ht).elim
    · -- q = 1, i = 0: write `bitSym false`
      simp [imScanner, singletonNilAlpha, QC.Decision.bitSym, QC.Local.endSym] at ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨⟨0, by decide⟩, by decide⟩
    · -- q = 1, i = 1: accept, write `bitSym true`
      simp [imScanner, singletonNilAlpha, QC.Decision.bitSym, QC.Local.endSym] at ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨⟨1, by decide⟩, by decide⟩
    · -- q = 1, i = 2: halt
      simp [imScanner, singletonNilAlpha, QC.Decision.bitSym, QC.Local.endSym] at ht
      exact (List.not_mem_nil ht).elim
    · -- q = 2: accept state halts
      simp [imScanner] at ht
      exact (List.not_mem_nil ht).elim
    · simp [imScanner] at ht
      exact (List.not_mem_nil ht).elim
    · simp [imScanner] at ht
      exact (List.not_mem_nil ht).elim

lemma imScanner_finiteAlphabet : FiniteAlphabet imScanner :=
  ⟨imScannerAlphabet⟩

/-- State of the scanner at position `i` before reading. -/
def scanState (i : ℕ) : Fin 3 :=
  if i % 2 = 0 then scanEvenState else scanOddState

/-- Configuration of the scanner at position `i` on input `w`. -/
noncomputable def scanCfg (w : List Bool) (i : ℕ) : FinConfig imScanner :=
  { tape := QC.Local.encode' w, head := i, state := scanState i }

/-- Accepting configuration (head at `i`, accept state). -/
noncomputable def accCfg (w : List Bool) (i : ℕ) : FinConfig imScanner :=
  { tape := QC.Local.encode' w, head := i, state := scanAccState }

lemma scanState_zero : scanState 0 = scanEvenState := by
  simp [scanState, scanEvenState]

lemma scanState_eq_even {i : ℕ} (h : i % 2 = 0) : scanState i = scanEvenState := by
  simp [scanState, h]

lemma scanState_eq_odd {i : ℕ} (h : i % 2 = 1) : scanState i = scanOddState := by
  simp [scanState, h]

lemma scanState_succ_of_even {i : ℕ} (h : i % 2 = 0) :
    scanState (i + 1) = scanOddState := by
  apply scanState_eq_odd
  omega

lemma scanState_succ_of_odd {i : ℕ} (h : i % 2 = 1) :
    scanState (i + 1) = scanEvenState := by
  apply scanState_eq_even
  omega

lemma scanStart_eq (w : List Bool) : FinStart imScanner w = scanCfg w 0 := by
  apply finConfig_ext
  · rfl
  · rfl
  · show (⟨0, imScanner.hpos⟩ : Fin 3) = scanState 0
    rw [scanState_zero]; rfl

lemma finRead_scanCfg_of_lt {w : List Bool} {i : ℕ} (hi : i < w.length) :
    FinRead (scanCfg w i) = QC.Decision.bitSym (w.get ⟨i, hi⟩) := by
  unfold FinRead scanCfg
  exact QC.Local.encode'_get hi

lemma finRead_scanCfg_end (w : List Bool) :
    FinRead (scanCfg w w.length) = QC.Local.endSym := by
  unfold FinRead scanCfg
  exact QC.Local.encode'_end w

lemma update_encode_self (w : List Bool) (i : ℕ) :
    Function.update (QC.Local.encode' w) i (QC.Local.encode' w i) = QC.Local.encode' w := by
  funext n
  by_cases h : n = i
  · subst h; simp
  · simp [Function.update, h]

lemma scanCfg_step_of_even {w : List Bool} {i : ℕ} (hi : i < w.length) (he : i % 2 = 0) :
    FinStep imScanner (scanCfg w i) (scanCfg w (i + 1)) := by
  refine ⟨(scanOddState, QC.Decision.bitSym (w.get ⟨i, hi⟩), Move.right), ?_, ?_⟩
  · rw [show (scanCfg w i).state = scanEvenState from scanState_eq_even he,
        finRead_scanCfg_of_lt hi, imScanner_delta_even]
    exact List.mem_singleton.mpr rfl
  · apply finConfig_ext
    · show QC.Local.encode' w = Function.update (QC.Local.encode' w) i
          (QC.Decision.bitSym (w.get ⟨i, hi⟩))
      rw [← QC.Local.encode'_get hi]
      exact (update_encode_self w i).symm
    · show i + 1 = moveHead Move.right i
      rfl
    · show scanState (i + 1) = scanOddState
      exact scanState_succ_of_even he

lemma scanCfg_step_of_odd_false {w : List Bool} {i : ℕ} (hi : i < w.length)
    (ho : i % 2 = 1) (hf : w.get ⟨i, hi⟩ = false) :
    FinStep imScanner (scanCfg w i) (scanCfg w (i + 1)) := by
  refine ⟨(scanEvenState, QC.Decision.bitSym false, Move.right), ?_, ?_⟩
  · rw [show (scanCfg w i).state = scanOddState from scanState_eq_odd ho,
        finRead_scanCfg_of_lt hi, hf, imScanner_delta_odd_false]
    exact List.mem_singleton.mpr rfl
  · apply finConfig_ext
    · show QC.Local.encode' w = Function.update (QC.Local.encode' w) i
          (QC.Decision.bitSym false)
      rw [← hf, ← QC.Local.encode'_get hi]
      exact (update_encode_self w i).symm
    · show i + 1 = moveHead Move.right i
      rfl
    · show scanState (i + 1) = scanEvenState
      exact scanState_succ_of_odd ho

lemma scanCfg_step_of_odd_true {w : List Bool} {i : ℕ} (hi : i < w.length)
    (ho : i % 2 = 1) (ht : w.get ⟨i, hi⟩ = true) :
    FinStep imScanner (scanCfg w i) (accCfg w (i + 1)) := by
  refine ⟨(scanAccState, QC.Decision.bitSym true, Move.right), ?_, ?_⟩
  · rw [show (scanCfg w i).state = scanOddState from scanState_eq_odd ho,
        finRead_scanCfg_of_lt hi, ht, imScanner_delta_odd_true]
    exact List.mem_singleton.mpr rfl
  · apply finConfig_ext
    · show QC.Local.encode' w = Function.update (QC.Local.encode' w) i
          (QC.Decision.bitSym true)
      rw [← ht, ← QC.Local.encode'_get hi]
      exact (update_encode_self w i).symm
    · show i + 1 = moveHead Move.right i
      rfl
    · rfl

lemma scanCfg_end_halted (w : List Bool) : FinHalted imScanner (scanCfg w w.length) := by
  unfold FinHalted
  rw [finRead_scanCfg_end w]
  by_cases h : w.length % 2 = 0
  · rw [show (scanCfg w w.length).state = scanEvenState from scanState_eq_even h]
    simp [imScanner, scanEvenState]
  · have ho : w.length % 2 = 1 := by omega
    rw [show (scanCfg w w.length).state = scanOddState from scanState_eq_odd ho]
    simp [imScanner, scanOddState, endSym_ne_bitSym_true]

lemma accCfg_halted (w : List Bool) (i : ℕ) : FinHalted imScanner (accCfg w i) := by
  unfold FinHalted
  simp [imScanner, accCfg, scanAccState]

/-! ### Characterisation of `anyImBit` by odd-indexed true bits -/

lemma anyImBit_eq_true_iff (w : List Bool) :
    Mp.QChoice.anyImBit w = true ↔
      ∃ (i : ℕ) (hi : i < w.length), i % 2 = 1 ∧ w.get ⟨i, hi⟩ = true := by
  match w with
  | [] => simp [Mp.QChoice.anyImBit]
  | [b] => simp [Mp.QChoice.anyImBit]
  | b :: c :: rest =>
      have ih := anyImBit_eq_true_iff rest
      constructor
      · intro h
        change (c || Mp.QChoice.anyImBit rest) = true at h
        cases hc : c with
        | true =>
            refine ⟨1, by simp, by decide, ?_⟩
            simpa using hc
        | false =>
            have hrest : Mp.QChoice.anyImBit rest = true := by
              simpa [hc] using h
            obtain ⟨i, hi, hodd, hget⟩ := ih.mp hrest
            refine ⟨i + 2, by simp; omega, ?_, ?_⟩
            · omega
            · simpa using hget
      · rintro ⟨i, hi, hodd, hget⟩
        change (c || Mp.QChoice.anyImBit rest) = true
        rcases i with - | - | i
        · simp at hodd
        · have hc : c = true := by simpa using hget
          simp [hc]
        · have hi' : i < rest.length := by simp at hi; omega
          have hodd' : i % 2 = 1 := by omega
          have hget' : rest.get ⟨i, hi'⟩ = true := by simpa using hget
          have hrest : Mp.QChoice.anyImBit rest = true := ih.mpr ⟨i, hi', hodd', hget'⟩
          simp [hrest]

/-- No odd-indexed bit below position `i` is `true`. -/
def NoOddTrueBelow (w : List Bool) (i : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < w.length), j < i → j % 2 = 1 → w.get ⟨j, hj⟩ = false

lemma anyImBit_false_of_noOdd {w : List Bool} (h : NoOddTrueBelow w w.length) :
    Mp.QChoice.anyImBit w = false := by
  cases hb : Mp.QChoice.anyImBit w with
  | false => rfl
  | true =>
      obtain ⟨i, hi, hodd, hget⟩ := (anyImBit_eq_true_iff w).mp hb
      have hfalse := h i hi (by omega) hodd
      rw [hfalse] at hget
      simp at hget

/-! ### Reachability invariant for the scanner -/

/-- Invariant on configurations reachable from the scanner's start: either we are still
scanning at position `i` (with no odd `true` below `i`), or we have accepted at a `true`
odd position `i` and are in the accepting configuration at `i+1`. -/
def ReachInv (w : List Bool) (c : FinConfig imScanner) : Prop :=
  (∃ i, i ≤ w.length ∧ c = scanCfg w i ∧ NoOddTrueBelow w i) ∨
  (∃ (i : ℕ) (hi : i < w.length), i % 2 = 1 ∧ w.get ⟨i, hi⟩ = true ∧
    NoOddTrueBelow w i ∧ c = accCfg w (i + 1))

lemma reachInv_start (w : List Bool) : ReachInv w (FinStart imScanner w) := by
  left
  refine ⟨0, Nat.zero_le _, ?_, ?_⟩
  · exact (scanStart_eq w).symm
  · intro j hj hlt
    omega

/-- Every step from `scanCfg w i` (for `i < |w|`) either advances to `scanCfg w (i+1)` or
accepts at an odd `true` bit. -/
lemma scanCfg_step_cases {w : List Bool} {i : ℕ} (hi : i < w.length)
    {c' : FinConfig imScanner} (hs : FinStep imScanner (scanCfg w i) c') :
    (i % 2 = 0 ∧ c' = scanCfg w (i + 1)) ∨
    (i % 2 = 1 ∧ w.get ⟨i, hi⟩ = false ∧ c' = scanCfg w (i + 1)) ∨
    (i % 2 = 1 ∧ w.get ⟨i, hi⟩ = true ∧ c' = accCfg w (i + 1)) := by
  by_cases he : i % 2 = 0
  · left
    exact ⟨he, finStep_det_unique imScanner_deterministic hs (scanCfg_step_of_even hi he)⟩
  · have ho : i % 2 = 1 := by omega
    by_cases hw : w.get ⟨i, hi⟩ = true
    · right; right
      exact ⟨ho, hw, finStep_det_unique imScanner_deterministic hs
        (scanCfg_step_of_odd_true hi ho hw)⟩
    · have hf : w.get ⟨i, hi⟩ = false := by cases h : w.get ⟨i, hi⟩ <;> simp_all
      right; left
      exact ⟨ho, hf, finStep_det_unique imScanner_deterministic hs
        (scanCfg_step_of_odd_false hi ho hf)⟩

lemma reachInv_step (w : List Bool) {c c' : FinConfig imScanner}
    (hc : ReachInv w c) (hs : FinStep imScanner c c') : ReachInv w c' := by
  rcases hc with ⟨i, hle, rfl, hno⟩ | ⟨i, hi, ho, ht, hno, rfl⟩
  · by_cases hlt : i < w.length
    · rcases scanCfg_step_cases hlt hs with ⟨he, rfl⟩ | ⟨ho, hf, rfl⟩ | ⟨ho, ht, rfl⟩
      · left
        refine ⟨i + 1, by omega, rfl, ?_⟩
        intro j hj hji hodd
        exact hno j hj (by omega) hodd
      · left
        refine ⟨i + 1, by omega, rfl, ?_⟩
        intro j hj hji hodd
        by_cases hji' : j < i
        · exact hno j hj hji' hodd
        · have hjeq : j = i := by omega
          subst hjeq
          exact hf
      · right
        exact ⟨i, hlt, ho, ht, hno, rfl⟩
    · have hieq : i = w.length := by omega
      subst hieq
      exact False.elim ((finHalted_iff_no_step imScanner _).mp (scanCfg_end_halted w) c' hs)
  · exact False.elim ((finHalted_iff_no_step imScanner _).mp (accCfg_halted w (i + 1)) c' hs)

lemma reachInv_of_reach (w : List Bool) {c : FinConfig imScanner}
    (h : FinReach imScanner (FinStart imScanner w) c) : ReachInv w c := by
  induction h with
  | refl => exact reachInv_start w
  | tail _ hs ih => exact reachInv_step w ih hs

lemma reach_scanCfg_of_noOdd (w : List Bool) : ∀ i, i ≤ w.length → NoOddTrueBelow w i →
    FinReach imScanner (FinStart imScanner w) (scanCfg w i)
  | 0, _, _ => by
      rw [scanStart_eq]
      exact Reach.refl _
  | i + 1, hle, hno => by
      have hi : i < w.length := by omega
      have hno_i : NoOddTrueBelow w i := fun j hj hji hodd => hno j hj (by omega) hodd
      have hreach := reach_scanCfg_of_noOdd w i (by omega) hno_i
      have hstep : FinStep imScanner (scanCfg w i) (scanCfg w (i + 1)) := by
        by_cases he : i % 2 = 0
        · exact scanCfg_step_of_even hi he
        · have ho : i % 2 = 1 := by omega
          have hf : w.get ⟨i, hi⟩ = false := hno i hi (by omega) ho
          exact scanCfg_step_of_odd_false hi ho hf
      exact Reach.tail hreach hstep

lemma reach_accCfg_of_odd_true {w : List Bool} {i : ℕ} (hi : i < w.length)
    (ho : i % 2 = 1) (ht : w.get ⟨i, hi⟩ = true) (hno : NoOddTrueBelow w i) :
    FinReach imScanner (FinStart imScanner w) (accCfg w (i + 1)) := by
  have hreach := reach_scanCfg_of_noOdd w i (by omega) hno
  exact Reach.tail hreach (scanCfg_step_of_odd_true hi ho ht)

/-- If `anyImBit w = true`, there is a first (minimal) odd `true` position. -/
lemma exists_min_odd_true {w : List Bool} (h : Mp.QChoice.anyImBit w = true) :
    ∃ (i : ℕ) (hi : i < w.length), i % 2 = 1 ∧ w.get ⟨i, hi⟩ = true ∧
      NoOddTrueBelow w i := by
  let P : ℕ → Prop := fun j => ∃ hj : j < w.length, j % 2 = 1 ∧ w.get ⟨j, hj⟩ = true
  have hex : ∃ j, P j := by
    obtain ⟨i, hi, hodd, hget⟩ := (anyImBit_eq_true_iff w).mp h
    exact ⟨i, hi, hodd, hget⟩
  let i := Nat.find hex
  have hspec : P i := Nat.find_spec hex
  obtain ⟨hi, hodd, hget⟩ := hspec
  refine ⟨i, hi, hodd, hget, ?_⟩
  intro j hj hji hjodd
  by_contra hne
  have htrue : w.get ⟨j, hj⟩ = true := by cases hb : w.get ⟨j, hj⟩ <;> simp_all
  exact Nat.find_min hex hji ⟨hj, hjodd, htrue⟩

lemma reachInv_head_le (w : List Bool) {c : FinConfig imScanner} (h : ReachInv w c) :
    c.head ≤ w.length := by
  rcases h with ⟨i, hle, rfl, _⟩ | ⟨i, hi, _, _, _, rfl⟩
  · simp [scanCfg, hle]
  · simp [accCfg]; omega

lemma finStep_head_of_reachInv (w : List Bool) {c c' : FinConfig imScanner}
    (hc : ReachInv w c) (hs : FinStep imScanner c c') : c'.head = c.head + 1 := by
  rcases hc with ⟨i, hle, rfl, hno⟩ | ⟨i, hi, ho, ht, hno, rfl⟩
  · by_cases hlt : i < w.length
    · by_cases he : i % 2 = 0
      · have hstep := scanCfg_step_of_even hlt he
        have hEq := finStep_det_unique imScanner_deterministic hs hstep
        rw [hEq]; simp [scanCfg]
      · have ho : i % 2 = 1 := by omega
        by_cases hw : w.get ⟨i, hlt⟩ = true
        · have hstep := scanCfg_step_of_odd_true hlt ho hw
          have hEq := finStep_det_unique imScanner_deterministic hs hstep
          rw [hEq]; simp [accCfg, scanCfg]
        · have hf : w.get ⟨i, hlt⟩ = false := by cases h : w.get ⟨i, hlt⟩ <;> simp_all
          have hstep := scanCfg_step_of_odd_false hlt ho hf
          have hEq := finStep_det_unique imScanner_deterministic hs hstep
          rw [hEq]; simp [scanCfg]
    · have hieq : i = w.length := by omega
      subst hieq
      exact False.elim ((finHalted_iff_no_step imScanner _).mp (scanCfg_end_halted w) c' hs)
  · exact False.elim ((finHalted_iff_no_step imScanner _).mp (accCfg_halted w (i + 1)) c' hs)

/-! ### Correctness, halting and time bound of the scanner -/

lemma imScanner_correct (w : List Bool) :
    ∀ c, FinReach imScanner (FinStart imScanner w) c → FinHalted imScanner c →
      (Mp.QChoice.anyImBit w = true ↔ c.state = scanAccState) := by
  intro c hreach hhalt
  have hinv := reachInv_of_reach w hreach
  rcases hinv with ⟨i, hle, rfl, hno⟩ | ⟨i, hi, ho, ht, hno, rfl⟩
  · have hieq : i = w.length := by
      by_contra hne
      have hlt : i < w.length := by omega
      have hstep : ∃ c', FinStep imScanner (scanCfg w i) c' := by
        by_cases he : i % 2 = 0
        · exact ⟨_, scanCfg_step_of_even hlt he⟩
        · have ho : i % 2 = 1 := by omega
          by_cases hw : w.get ⟨i, hlt⟩ = true
          · exact ⟨_, scanCfg_step_of_odd_true hlt ho hw⟩
          · have hf : w.get ⟨i, hlt⟩ = false := by cases h : w.get ⟨i, hlt⟩ <;> simp_all
            exact ⟨_, scanCfg_step_of_odd_false hlt ho hf⟩
      obtain ⟨c', hc'⟩ := hstep
      exact (finHalted_iff_no_step imScanner _).mp hhalt c' hc'
    subst i
    have hfalse := anyImBit_false_of_noOdd hno
    have hstate : scanState w.length ≠ scanAccState := by
      by_cases hpar : w.length % 2 = 0
      · rw [scanState_eq_even hpar]; decide
      · have hpar' : w.length % 2 = 1 := by omega
        rw [scanState_eq_odd hpar']; decide
    constructor
    · intro h
      rw [hfalse] at h
      exact absurd h (by decide)
    · intro h
      exact absurd h hstate
  · constructor
    · intro _; rfl
    · intro _; exact (anyImBit_eq_true_iff w).mpr ⟨i, hi, ho, ht⟩

lemma imScanner_halts (w : List Bool) :
    ∃ c, FinReach imScanner (FinStart imScanner w) c ∧ FinHalted imScanner c := by
  by_cases h : Mp.QChoice.anyImBit w = true
  · obtain ⟨i, hi, ho, ht, hno⟩ := exists_min_odd_true h
    exact ⟨accCfg w (i + 1), reach_accCfg_of_odd_true hi ho ht hno, accCfg_halted w (i + 1)⟩
  · have hfalse : Mp.QChoice.anyImBit w = false := by
      cases hb : Mp.QChoice.anyImBit w <;> simp_all
    have hno : NoOddTrueBelow w w.length := by
      intro j hj hlt hodd
      by_contra hne
      have htrue : w.get ⟨j, hj⟩ = true := by cases hb : w.get ⟨j, hj⟩ <;> simp_all
      have hany : Mp.QChoice.anyImBit w = true :=
        (anyImBit_eq_true_iff w).mpr ⟨j, hj, hodd, htrue⟩
      rw [hfalse] at hany
      exact absurd hany (by decide)
    exact ⟨scanCfg w w.length,
      by simpa using reach_scanCfg_of_noOdd w w.length le_rfl hno, scanCfg_end_halted w⟩

lemma finRunSteps_head_from_reachInv (w : List Bool) :
    ∀ {c : FinConfig imScanner} {k : ℕ} {c' : FinConfig imScanner},
      ReachInv w c → FinRunSteps imScanner c k c' → c'.head = c.head + k := by
  intro c k
  induction k generalizing c with
  | zero =>
      intro c' hc h
      cases h with
      | refl => simp
  | succ k ih =>
      intro c' hc h
      obtain ⟨d, hstep, hrest⟩ := finRunSteps_succ_cases h
      have hhead := finStep_head_of_reachInv w hc hstep
      have hc' := reachInv_step w hc hstep
      have ih' := ih hc' hrest
      rw [ih', hhead]
      omega

lemma imScanner_timeBounded (w : List Bool) :
    FinTimeBoundedFrom imScanner (FinStart imScanner w) (w.length + 1) := by
  intro c k h
  have hhead := finRunSteps_head_from_reachInv w (reachInv_start w) h
  have hreach : FinReach imScanner (FinStart imScanner w) c :=
    (finReach_iff_exists_runSteps).mpr ⟨k, h⟩
  have hle := reachInv_head_le w (reachInv_of_reach w hreach)
  simp [FinStart] at hhead
  omega

/-- Acceptance predicate for the scanner: the machine is in the accepting state. -/
def imScannerAccept : FinConfig imScanner → Prop := fun c => c.state = scanAccState

theorem imScanner_decides :
    FinLocDecidesInPolyTime imScanner imScannerAccept (fun n => n + 1)
      (fun w : List Bool => Mp.QChoice.anyImBit w = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c c' h
    simp [imScannerAccept, h]
  · refine ⟨1, 1, ?_⟩
    intro n
    simp [pow_one]
  · intro w
    simpa using imScanner_timeBounded w
  · intro w
    refine ⟨imScanner_halts w, ?_⟩
    intro c hreach hhalt
    exact imScanner_correct w c hreach hhalt

theorem imScanner_inP :
    InP_LocalFin (fun w : List Bool => Mp.QChoice.anyImBit w = true) :=
  ⟨imScanner, imScannerAccept, fun n => n + 1, imScanner_deterministic,
    imScanner_finiteAlphabet, imScanner_decides⟩

/-- The effective check predicate for `ContainsImTrue`: accept exactly when the word has an
imaginary bit set at an odd position. -/
def imCheck : List Bool → Prop := fun x => Mp.QChoice.anyImBit x = true

lemma imCheck_inP : InP_LocalFin imCheck := imScanner_inP

/-! ### Lean-computability of `imCheck` (contrast/bridge for the strengthened class) -/

/-- Boolean form of `imCheck`, scanning the odd positions by `List.any`. -/
def imCheckB (x : List Bool) : Bool :=
  (List.range x.length).any (fun i => decide (i % 2 = 1) && x.getD i false)

lemma imCheckB_eq_true (x : List Bool) :
    imCheckB x = true ↔ Mp.QChoice.anyImBit x = true := by
  rw [anyImBit_eq_true_iff]
  constructor
  · intro h
    unfold imCheckB at h
    rw [List.any_eq_true] at h
    obtain ⟨i, hi, hcond⟩ := h
    rw [List.mem_range] at hi
    have hcond' : decide (i % 2 = 1) = true ∧ x.getD i false = true := by
      rw [← Bool.and_eq_true_eq_eq_true_and_eq_true]
      exact hcond
    refine ⟨i, hi, ?_, ?_⟩
    · simpa using hcond'.1
    · have hmem : x[i] = true := by
        rw [← List.getD_eq_getElem x false hi]
        exact hcond'.2
      simpa [List.get_eq_getElem] using hmem
  · rintro ⟨i, hi, hodd, hget⟩
    unfold imCheckB
    rw [List.any_eq_true]
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [Bool.and_eq_true_eq_eq_true_and_eq_true]
    constructor
    · simp [hodd]
    · rw [List.getD_eq_getElem x false hi]
      simpa [List.get_eq_getElem] using hget

lemma primrec_imCheckB : Primrec imCheckB := by
  have hany : ∀ (l : List ℕ) (f : ℕ → Bool),
      l.any f = l.foldr (fun a b => f a || b) false := by
    intro l f
    induction l with
    | nil => simp [List.any]
    | cons a t ih => simp [List.any, ih]
  have hp1 : Primrec₂ (fun (_ : List Bool) (p : ℕ × Bool) => p.1) :=
    Primrec.fst.comp Primrec₂.right
  have hp2 : Primrec₂ (fun (_ : List Bool) (p : ℕ × Bool) => p.2) :=
    Primrec.snd.comp Primrec₂.right
  have hmod : Primrec₂ (fun (_ : List Bool) (p : ℕ × Bool) => p.1 % 2) :=
    Primrec.nat_mod.comp₂ hp1 (Primrec₂.const 2)
  have hdec : Primrec₂ (fun (_ : List Bool) (p : ℕ × Bool) =>
      decide (p.1 % 2 = 1)) :=
    (Primrec.eq (α := ℕ)).decide.comp₂ hmod (Primrec₂.const 1)
  have hget : Primrec₂ (fun (x : List Bool) (p : ℕ × Bool) => x.getD p.1 false) :=
    (Primrec.list_getD (α := Bool) false).comp₂ Primrec₂.left hp1
  have hand : Primrec₂ (fun (x : List Bool) (p : ℕ × Bool) =>
      decide (p.1 % 2 = 1) && x.getD p.1 false) :=
    Primrec.and.comp₂ hdec hget
  have hor : Primrec₂ (fun (x : List Bool) (p : ℕ × Bool) =>
      (decide (p.1 % 2 = 1) && x.getD p.1 false) || p.2) :=
    Primrec.or.comp₂ hand hp2
  have hfold : Primrec (fun x : List Bool =>
      (List.range x.length).foldr
        (fun i acc => (decide (i % 2 = 1) && x.getD i false) || acc) false) :=
    Primrec.list_foldr (Primrec.list_range.comp Primrec.list_length)
      (Primrec.const false) hor
  refine hfold.of_eq ?_
  intro x
  exact (hany (List.range x.length)
    (fun i => decide (i % 2 = 1) && x.getD i false)).symm

lemma imCheck_computablePred : ComputablePred imCheck := by
  classical
  have hB : Computable imCheckB := primrec_imCheckB.to_comp
  refine Computable.computablePred ?_
  refine hB.of_eq ?_
  intro x
  cases hb : imCheckB x with
  | false =>
      have h : ¬ imCheck x := by
        intro hx
        have htrue : imCheckB x = true := (imCheckB_eq_true x).mpr hx
        rw [hb] at htrue
        exact absurd htrue (by decide)
      simp [h]
  | true =>
      have h : imCheck x := (imCheckB_eq_true x).mp hb
      simp [h]

/-! ### Probability semantics and the repaired class -/

/-- Uniform one-choice acceptance probability: count the witnesses `v < 2^|w|` accepted by
the P-check predicate `C` on the encoded pair `pairWord w v`. -/
noncomputable def probAccept (C : List Bool → Prop) (w : List F4) : ℚ := by
  classical
  exact ((Finset.univ.filter
      (fun v : Fin (2 ^ w.length) => C (pairWord w v.1))).card : ℚ) /
    (2 ^ w.length : ℚ)

/-- Effective check: the check predicate is a polynomial-time predicate in the finite-state
local model `QC.LocP.InP_LocalFin` (finite state, finite alphabet, polynomial time on `pairWord`). -/
def EffectiveCheck (C : List Bool → Prop) : Prop :=
  QC.LocP.InP_LocalFin C

/-- Strengthened effective check: a P-predicate that is additionally Lean-computable
(used as a bridge/contrast for non-degeneracy). -/
def EffectiveCheckEff (C : List Bool → Prop) : Prop :=
  EffectiveCheck C ∧ ComputablePred C

/-- **Repaired BQP class (uniform one-choice, P-time check)**:
`L w ↔ 2/3 ≤ Pr_{v < 2^|w|}[ C (pairWord w v) ]` on aligned words. -/
def BPP_atm_prob (L : Set (List F4)) : Prop :=
  ∃ C : List Bool → Prop, EffectiveCheck C ∧
    ∀ w : List F4, IsSymbolAligned w → (L w ↔ (2 / 3 : ℚ) ≤ probAccept C w)

/-- The same class with checks that are P-predicates and Lean-computable. -/
def BPP_atm_prob_eff (L : Set (List F4)) : Prop :=
  ∃ C : List Bool → Prop, EffectiveCheckEff C ∧
    ∀ w : List F4, IsSymbolAligned w → (L w ↔ (2 / 3 : ℚ) ≤ probAccept C w)

lemma BPP_atm_prob_eff_subset (L : Set (List F4)) :
    BPP_atm_prob_eff L → BPP_atm_prob L := by
  rintro ⟨C, ⟨hP, _⟩, hL⟩
  exact ⟨C, hP, hL⟩

lemma probAccept_imCheck (w : List F4) :
    probAccept imCheck w = if (∃ s ∈ w, F4.im s = true) then 1 else 0 := by
  classical
  by_cases h : ∃ s ∈ w, F4.im s = true
  · rw [if_pos h]
    have hfilt : (Finset.univ.filter
        (fun v : Fin (2 ^ w.length) => imCheck (pairWord w v.1))) = Finset.univ := by
      ext v
      simp [imCheck, anyImBit_pairWord_iff, h]
    simp only [probAccept]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  · rw [if_neg h]
    have hfilt : (Finset.univ.filter
        (fun v : Fin (2 ^ w.length) => imCheck (pairWord w v.1))) = ∅ := by
      ext v
      simp [imCheck, anyImBit_pairWord_iff, h]
    simp only [probAccept]
    rw [hfilt]
    simp

lemma probAccept_imCheck_ge_iff (w : List F4) :
    (2 / 3 : ℚ) ≤ probAccept imCheck w ↔ ∃ s ∈ w, F4.im s = true := by
  rw [probAccept_imCheck]
  by_cases h : ∃ s ∈ w, F4.im s = true <;> simp [h] <;> norm_num

/-- **Level 2 witness**: `ContainsImTrueAligned` is in the repaired P-check class. -/
theorem containsImTrueAligned_in_BPP_atm_prob :
    BPP_atm_prob ContainsImTrueAligned := by
  refine ⟨imCheck, imCheck_inP, ?_⟩
  intro w hal
  rw [probAccept_imCheck_ge_iff]
  constructor
  · intro hw
    exact hw.2
  · intro hex
    exact ⟨hal, hex⟩

/-- Roadmap-name alias for `containsImTrueAligned_in_BPP_atm_prob`. -/
theorem containsImTrue_in_BPP_atm_prob : BPP_atm_prob ContainsImTrueAligned :=
  containsImTrueAligned_in_BPP_atm_prob

/-- The witness also belongs to the strengthened class with a Lean-computable check. -/
theorem containsImTrueAligned_in_BPP_atm_prob_eff :
    BPP_atm_prob_eff ContainsImTrueAligned := by
  refine ⟨imCheck, ⟨imCheck_inP, imCheck_computablePred⟩, ?_⟩
  intro w hal
  rw [probAccept_imCheck_ge_iff]
  constructor
  · intro hw
    exact hw.2
  · intro hex
    exact ⟨hal, hex⟩

/-- The repaired class is nonempty (witnessed by `ContainsImTrueAligned`). -/
theorem BPP_atm_prob_nonempty : ∃ L : Set (List F4), BPP_atm_prob L :=
  ⟨ContainsImTrueAligned, containsImTrueAligned_in_BPP_atm_prob⟩

/-! ### P-side separation -/

/-- `ContainsImTrueAligned` is not in the (non-effective) P class `Mp.IsP_atm`. -/
theorem containsImTrueAligned_not_in_P_atm : ¬ Mp.IsP_atm ContainsImTrueAligned := by
  intro h
  exact Mp.QChoice.containsImTrueAligned_not_in_P_F
    ((Mp.isP_sym0_iff_isP_F ContainsImTrueAligned).mp h)

/-- **Level 2 separation witness**: a language in the repaired class but not in `P_atm`. -/
theorem exists_BPP_atm_prob_not_P_atm :
    ∃ L : Set (List F4), BPP_atm_prob L ∧ ¬ Mp.IsP_atm L :=
  ⟨ContainsImTrueAligned, containsImTrueAligned_in_BPP_atm_prob,
    containsImTrueAligned_not_in_P_atm⟩

/-- The repaired class is not contained in `P_atm`. -/
theorem BPP_atm_prob_not_subset_P_atm :
    ¬ (∀ L : Set (List F4), BPP_atm_prob L → Mp.IsP_atm L) := by
  intro h
  exact containsImTrueAligned_not_in_P_atm
    (h ContainsImTrueAligned containsImTrueAligned_in_BPP_atm_prob)

/-- **`P_atm ≠ BPP_atm_prob`** (as predicates on languages). -/
theorem P_atm_neq_BPP_atm_prob : Mp.IsP_atm ≠ BPP_atm_prob := by
  intro h
  have hmem : Mp.IsP_atm ContainsImTrueAligned := by
    rw [h]
    exact containsImTrueAligned_in_BPP_atm_prob
  exact containsImTrueAligned_not_in_P_atm hmem

/-! ### Level 3: non-degeneracy of the repaired class

The proof is a counting/diagonalisation argument. Every `InP_LocalFin` predicate is
(extensionally) the acceptance language of a finite classical machine with a finite table
(`InP_LocalFin_iff_InP_Classical`), and such machines are countable. Hence the possible
threshold languages `w ↦ (2/3 ≤ Pr_v[C(pairWord w v)])` are countably many, while there
are uncountably many subsets of the aligned domain. So the class is not everything. -/

instance : Countable QC.LocP.Move := by
  refine Function.Injective.countable (f := fun m : QC.LocP.Move => match m with
    | QC.LocP.Move.left => (0 : Fin 3)
    | QC.LocP.Move.stay => 1
    | QC.LocP.Move.right => 2) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Countable code for a finite classical machine: `k`, `m`, its finite transition table,
and its start state. -/
def ClassicalLocTM.toTuple (T : QC.LocP.ClassicalLocTM) :
    Σ k m : ℕ, (Fin m → Fin k → Option (Fin k × QC.LocP.Move × Fin m)) × Fin m :=
  ⟨T.k, T.m, (T.delta, T.q0)⟩

lemma ClassicalLocTM.toTuple_injective :
    Function.Injective ClassicalLocTM.toTuple := by
  rintro ⟨k₁, m₁, hk₁, hm₁, d₁, q₁⟩ ⟨k₂, m₂, hk₂, hm₂, d₂, q₂⟩ h
  simp only [ClassicalLocTM.toTuple, Sigma.mk.injEq] at h
  obtain ⟨hk, h⟩ := h
  subst hk
  have h' : (⟨m₁, (d₁, q₁)⟩ :
      Σ m : ℕ, (Fin m → Fin k₁ → Option (Fin k₁ × QC.LocP.Move × Fin m)) × Fin m) =
      ⟨m₂, (d₂, q₂)⟩ := eq_of_heq h
  simp only [Sigma.mk.injEq] at h'
  obtain ⟨hm, hd⟩ := h'
  subst hm
  have hd' : (d₁, q₁) = (d₂, q₂) := eq_of_heq hd
  simp only [Prod.mk.injEq] at hd'
  obtain ⟨hd, hq⟩ := hd'
  subst hd
  subst hq
  rfl

instance : Countable QC.LocP.ClassicalLocTM :=
  Function.Injective.countable ClassicalLocTM.toTuple_injective

/-- Countable code for an input encoding `CInit T`. -/
def CInit.toTuple {T : QC.LocP.ClassicalLocTM} (e : QC.LocP.CInit T) :
    Fin T.k × Fin T.k × Fin T.k :=
  (e.bitFalse, e.bitTrue, e.endSym)

lemma CInit.toTuple_injective {T : QC.LocP.ClassicalLocTM} :
    Function.Injective (@CInit.toTuple T) := by
  intro e₁ e₂ h
  simp only [CInit.toTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases e₁; cases e₂
  simp_all

instance {T : QC.LocP.ClassicalLocTM} : Countable (QC.LocP.CInit T) :=
  Function.Injective.countable (@CInit.toTuple_injective T)

/-- A countable code for a check predicate: a finite machine, an input encoding, and an
accepting state set. -/
abbrev CheckCode :=
  Σ T : QC.LocP.ClassicalLocTM, QC.LocP.CInit T × Finset ℕ

/-- Acceptance language of a finite machine code. -/
def accLang (T : QC.LocP.ClassicalLocTM) (e : QC.LocP.CInit T) (acc : Finset ℕ) :
    List Bool → Prop :=
  fun w => ∃ c' : QC.LocP.Cfg T,
    QC.LocP.CReach T (QC.LocP.cStart T e w) c' ∧ QC.LocP.CHalting T c' ∧
      c'.2.2.val ∈ acc

/-- Any P predicate is extensionally an acceptance language of a finite machine code. -/
lemma inP_LocalFin_eq_accLang {C : List Bool → Prop}
    (h : QC.LocP.InP_LocalFin C) :
    ∃ (T : QC.LocP.ClassicalLocTM) (e : QC.LocP.CInit T) (acc : Finset ℕ),
      ∀ w : List Bool, C w ↔ accLang T e acc w := by
  rcases (QC.LocP.InP_LocalFin_iff_InP_Classical C).mp h with
    ⟨T, e, acc, poly, hpoly, hq0, htime, hcorr⟩
  refine ⟨T, e, acc, ?_⟩
  intro w
  have hw := hcorr w
  constructor
  · intro hC
    obtain ⟨c', hreach, hhalt, hmem⟩ := hw.1
    exact ⟨c', hreach, hhalt, hmem.mpr hC⟩
  · rintro ⟨c', hreach, hhalt, hmem⟩
    exact (hw.2 c' hreach hhalt).mp hmem

/-- The check predicate attached to a machine code. -/
def pCheck (q : CheckCode) : List Bool → Prop :=
  accLang q.1 q.2.1 q.2.2

/-- Threshold language on the aligned domain induced by a check predicate. -/
noncomputable def threshOnAligned (q : CheckCode) :
    Set { w : List F4 // IsSymbolAligned w } :=
  { x | (2 / 3 : ℚ) ≤ probAccept (pCheck q) x.1 }

/-- An infinite family of aligned words: `n` copies of the aligned block `qFourZero`. -/
def alignedWord (n : ℕ) : List F4 :=
  Mp.SymToF4.flat4F4 (List.replicate n (Mp.Sym.data0 false))

lemma alignedWord_aligned (n : ℕ) : IsSymbolAligned (alignedWord n) :=
  ⟨List.replicate n (Mp.Sym.data0 false), rfl⟩

lemma alignedWord_length (n : ℕ) : (alignedWord n).length = 4 * n := by
  simp [alignedWord, Mp.flat4F4_length]

lemma alignedWord_injective : Function.Injective alignedWord := by
  intro n m h
  have hlen := congrArg List.length h
  simp [alignedWord_length] at hlen
  omega

/-- The aligned domain is infinite. -/
lemma infinite_alignedDomain :
    Infinite { w : List F4 // IsSymbolAligned w } :=
  Infinite.of_injective (fun n => (⟨alignedWord n, alignedWord_aligned n⟩ :
      { w : List F4 // IsSymbolAligned w })) (by
    intro n m h
    exact alignedWord_injective (congrArg Subtype.val h))

/-- The power set of the aligned domain is uncountable. -/
lemma uncountable_alignedDomain_power :
    Uncountable (Set { w : List F4 // IsSymbolAligned w }) := by
  rw [← not_countable_iff]
  intro hc
  haveI : Infinite { w : List F4 // IsSymbolAligned w } := infinite_alignedDomain
  have hle : Cardinal.mk (Set { w : List F4 // IsSymbolAligned w }) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hc
  have hge : Cardinal.aleph0 ≤ Cardinal.mk { w : List F4 // IsSymbolAligned w } :=
    Cardinal.aleph0_le_mk _
  have hcantor : Cardinal.mk { w : List F4 // IsSymbolAligned w } <
      Cardinal.mk (Set { w : List F4 // IsSymbolAligned w }) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  have hlt : Cardinal.aleph0 < Cardinal.aleph0 :=
    lt_of_le_of_lt hge (lt_of_lt_of_le hcantor hle)
  exact lt_irrefl _ hlt

/-- If the repaired class were everything, every subset of the aligned domain would be a
threshold language of a finite check code. -/
lemma range_threshOnAligned_eq_univ_of_top
    (htop : ∀ L : Set (List F4), BPP_atm_prob L) :
    Set.range threshOnAligned = Set.univ := by
  apply Set.eq_univ_of_forall
  intro S
  let L : Set (List F4) :=
    { w | ∃ h : IsSymbolAligned w,
      (⟨w, h⟩ : { w : List F4 // IsSymbolAligned w }) ∈ S }
  obtain ⟨C, hCeff, hCL⟩ := htop L
  obtain ⟨T, e, acc, hCeq⟩ := inP_LocalFin_eq_accLang hCeff
  refine ⟨⟨T, e, acc⟩, ?_⟩
  ext x
  have hLS : L x.1 ↔ x ∈ S := by
    constructor
    · rintro ⟨h, hmem⟩
      have hx : (⟨x.1, h⟩ : { w : List F4 // IsSymbolAligned w }) = x := Subtype.ext rfl
      rwa [hx] at hmem
    · intro hmem
      exact ⟨x.2, hmem⟩
  have hprob : probAccept C x.1 = probAccept (accLang T e acc) x.1 := by
    classical
    unfold probAccept
    have hf : (Finset.univ.filter
        (fun v : Fin (2 ^ x.1.length) => C (pairWord x.1 v.1))) =
        (Finset.univ.filter
        (fun v : Fin (2 ^ x.1.length) => accLang T e acc (pairWord x.1 v.1))) := by
      apply Finset.filter_congr
      intro v _
      exact hCeq (pairWord x.1 v.1)
    rw [hf]
  have hx := hCL x.1 x.2
  simp only [threshOnAligned, Set.mem_setOf_eq, pCheck]
  rw [← hprob]
  exact hx.symm.trans hLS

/-- **Level 3: the repaired class is not everything.** -/
theorem BPP_atm_prob_ne_top : ∃ L : Set (List F4), ¬ BPP_atm_prob L := by
  by_contra h
  have htop : ∀ L : Set (List F4), BPP_atm_prob L := by
    intro L
    by_contra hL
    exact h ⟨L, hL⟩
  have hrange := range_threshOnAligned_eq_univ_of_top htop
  have hcrange : (Set.range threshOnAligned).Countable := Set.countable_range threshOnAligned
  have huniv : (Set.univ : Set (Set { w : List F4 // IsSymbolAligned w })).Countable := by
    rw [← hrange]
    exact hcrange
  have hc : Countable (Set { w : List F4 // IsSymbolAligned w }) :=
    Set.countable_univ_iff.mp huniv
  exact uncountable_alignedDomain_power.not_countable hc

/-- The strengthened (Lean-computable check) class is also not everything. -/
theorem BPP_atm_prob_eff_ne_top : ∃ L : Set (List F4), ¬ BPP_atm_prob_eff L := by
  by_contra h
  have htop : ∀ L : Set (List F4), BPP_atm_prob L := by
    intro L
    have hEff : BPP_atm_prob_eff L := by
      by_contra hL
      exact h ⟨L, hL⟩
    exact BPP_atm_prob_eff_subset L hEff
  obtain ⟨L, hL⟩ := BPP_atm_prob_ne_top
  exact hL (htop L)

/-- **Conditional bridge**: if every model P-predicate is Lean-computable, then adding the
Lean-computability requirement to the check does not change the class. The main
non-degeneracy theorem `BPP_atm_prob_ne_top` does not need this hypothesis. -/
theorem BPP_atm_prob_eq_eff_of_bridge
    (hbridge : ∀ C : List Bool → Prop, EffectiveCheck C → ComputablePred C) :
    ∀ L : Set (List F4), BPP_atm_prob L ↔ BPP_atm_prob_eff L := by
  intro L
  constructor
  · rintro ⟨C, hC, hL⟩
    exact ⟨C, ⟨hC, hbridge C hC⟩, hL⟩
  · exact BPP_atm_prob_eff_subset L

/-- The repaired class is not the universe of languages. -/
theorem BPP_atm_prob_neq_univ : BPP_atm_prob ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := BPP_atm_prob_ne_top
  have hmem : BPP_atm_prob L := by
    rw [h]
    exact Set.mem_univ L
  exact hL hmem

/-- The old (degenerate) class is the universe; the repaired class is not. -/
theorem BPP_atm_prob_neq_old_BQP_F_aligned :
    BPP_atm_prob ≠ Mp.QChoice.BQP_F_aligned := by
  rw [QC.BQPDegeneracy.bqp_F_aligned_eq_univ]
  exact BPP_atm_prob_neq_univ

/-! ## 公理审计（`#print axioms`） -/

#print axioms imScanner_inP
#print axioms imCheck_computablePred
#print axioms probAccept_imCheck_ge_iff
#print axioms containsImTrueAligned_in_BPP_atm_prob
#print axioms containsImTrue_in_BPP_atm_prob
#print axioms containsImTrueAligned_in_BPP_atm_prob_eff
#print axioms BPP_atm_prob_nonempty
#print axioms containsImTrueAligned_not_in_P_atm
#print axioms exists_BPP_atm_prob_not_P_atm
#print axioms BPP_atm_prob_not_subset_P_atm
#print axioms P_atm_neq_BPP_atm_prob
#print axioms inP_LocalFin_eq_accLang
#print axioms uncountable_alignedDomain_power
#print axioms range_threshOnAligned_eq_univ_of_top
#print axioms BPP_atm_prob_ne_top
#print axioms BPP_atm_prob_eff_ne_top
#print axioms BPP_atm_prob_eq_eff_of_bridge
#print axioms BPP_atm_prob_neq_univ
#print axioms BPP_atm_prob_neq_old_BQP_F_aligned

end QC.BQPAtmFixed
