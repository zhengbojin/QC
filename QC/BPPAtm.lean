/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtmFixed
import QC.BQPRepair
import QC.LocPEquality
import QC.BQPDegeneracy
import Mp.ClassicalProjection
import Mathlib.Tactic

/-!
# QC.BPPAtm：BPP 的正式引入，及其与 `BPP_atm_prob` / `P_atm` / 振幅类的关系

本文件只新建 `QC/BPPAtm.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无 `sorry`/`admit`/自造 axiom/`native_decide`。内容在 namespace `QC.BPPAtm`。

## 0. 记号与两个概率类

`QC/BQPAtmFixed.lean`（v1.45）引入并机检了概率语义类；v1.46 已把它更名为
**`BPP_atm_prob`**（语义：P 函数 check + 均匀一次选择概率，**阈值版**，无 gap）：

* `EffectiveCheck C := QC.LocP.InP_LocalFin C`（`C : List Bool → Prop` 是 `pairWord` 编码输入上的
  多项式时间谓词；有限状态 + 有限字母表 + 双向 + 多项式时间）；
* `probAccept C w := #{v : Fin (2^|w|) | C (pairWord w v)} / 2^|w|`；
* `BPP_atm_prob L := ∃ C, EffectiveCheck C ∧ ∀ w, IsSymbolAligned w →
  (L w ↔ 2/3 ≤ probAccept C w)`（**阈值版**，可能把接受概率落在 `(1/3, 2/3)` 的 `w` 也判为 yes）。

**命名（2026-12-16 用户裁决：不正确的定义不占主名）**：

* **`BPP_atm`** = **忠实随机串版**（二元随机串 `r`、长度 `p|w|`、`randPairWord`、check 时间 `poly(|w|)`；gap）；
* **`BPP_atm_uni`** = 一元随机串版（`pairWord w v`，`v` 一元编码、check 时间按编码长度 ⇒ 对 `|w|` 可指数；见 §2 第 1 条）；
* `BPP_atm_linear` = `p n = n` 片段；`BPP_atm_unary` = 一元 check 编码的中间对照；
* 旧名迁移：`BPP_atm`（旧、一元）→ `BPP_atm_uni`；`BPP_atm_rand`（旧、忠实）→ `BPP_atm`。

* `BPP_atm_uni L := ∃ C, EffectiveCheck C ∧ ∀ w, IsSymbolAligned w →
  (L w → 2/3 ≤ probAccept C w) ∧ (¬ L w → probAccept C w ≤ 1/3)`（一元随机串版，**gap**）。

显然 `BPP_atm_uni L → BPP_atm_prob L`（`BPP_atm_uni_subset_BPP_atm_prob`），且 gap 形式等价于
"阈值形式 + 负例上界 `≤ 1/3`"（`BPP_atm_uni_gap_iff_threshold`）。反向不含：阈值版没有 gap，
可能把中间概率归为 yes；`BPP_atm_uni` 与 `BPP_atm_prob` 的严格分离未在本文件证明。

`BPP_atm_uni` 的语义就是：随机串/一次选择 `v ∈ {0,1}^{|w|}` 均匀，`C` 是 P 时间验证器，
是 ⇒ `Pr ≥ 2/3`，否 ⇒ `Pr ≤ 1/3`。`BPP_atm_prob` 是本框架 v1.45 的"BPP 型阈值版"，
不是带 gap 的精确 BPP。

## 1. 本文件的主要结果

### 第 1 级（定义与基本性质）

* `BPP_atm_uni`：一元随机串版（gap，one-choice 格式，复用 `EffectiveCheck`/`probAccept`）；
* **`BPP_atm`：忠实随机串版（主定义）**（多项式长 `p |w|`、二元随机串 `r : List Bool`、
  `InP_LocalFin` 对 `(w, r)` 的二元 pair 编码 `randPairWord`、gap）；
* `BPP_atm_linear`（`p n = n` 片段）与条件包含
  `BPP_atm_linear_subset_BPP_atm_uni_of_compiler`、`BPP_atm_uni_subset_BPP_atm_of_compiler`；
* `BPP_atm_uni_gap_iff_threshold`、`BPP_atm_uni_subset_BPP_atm_prob`；
* `BPP_atm_uni_empty`、`BPP_atm_uni_univ`、`BPP_atm_uni_nonempty`。

### 第 2 级（与 P / 互补 / 振幅类的关系）

* `BPP_atm_uni_complement`：`BPP_atm_uni L → BPP_atm_uni (fun w => ¬ L w)`（把 check 取反；
  用 `InP_LocalFin` 的补封闭 `InP_LocalFin_compl`，其证明经 `InP_Classical` 的接受状态集取补）；
* `BPP_atm_uni_subset_BQP_atm_amp`：每个 BPP 语言都在振幅 gap 类 `BQP_atm_amp` 中。
  取 `AmpVerifier` 的**均匀叠加**振幅 `1/√(2^|w|)`，接受区域 = `C`（在 `pairWord` 编码上），
  则 `AmpAcceptMass A accept w = (probAccept C w : ℝ)`（`ampAcceptMass_bppAmpVerifier`）；
  这是 `BQPRepair.amp_generalizes_prob` 的"归一化概率 → √ 概率振幅"实例在 BPP 侧的具体化；
* **诚实边界**：`BQP_atm_amp` 的 `accept`/`amp` 仍是**任意函数**（`BQPRepair.AmpAcceptSpec`
  的 schema），本文件机检它是 top（`BQP_atm_amp_top`）；因此 `BPP_atm_uni ⊆ BQP_atm_amp`
  只是语义嵌入，不能替代带均匀电路族与有效接受区域的 BQP；并且 `BPP_atm_uni ≠ BQP_atm_amp`
  （`BPP_atm_uni_neq_BQP_atm_amp`：前者非 top，后者 top）；
* **P 侧**：`P_atm` 机器非有效；`InP_LocalFin` 定义在 `Word = List Bool` 上而 `BPP_atm_uni`
  语言在 `List F4` 上，故 `P_localFin ⊆ BPP_atm_uni` 需要先补编码/解析器。本文件给出
  "check 独立于 v" 的充分条件（`BPP_atm_uni_of_check_indep_of_v`）与 P 侧条件形式
  （`P_localFin_atm_subset_BPP_atm_uni_of_check_compiler`），不声称无条件包含。

### 第 3 级（α-见证、分离、非退化）

* `containsImTrueAligned_in_BPP_atm_uni`：用 `imCheck`（`imScanner_inP`）作 check；
  是 ⇒ 概率 1；否 ⇒ 概率 0；
* `P_atm_neq_BPP_atm_uni`：`ContainsImTrueAligned ∈ BPP_atm_uni` 而 `∉ Mp.IsP_atm`；
* `BPP_atm_uni_ne_top`、`BPP_atm_uni_neq_univ`、`BPP_atm_uni_neq_old_BQP_F_aligned`（旧 BQP = top）；
* 随机串版：`containsImTrueAligned_in_BPP_atm`、`BPP_atm_nonempty`；
  辅助一元 check 编码版 `BPP_atm_unary` 满足 `BPP_atm_uni ⊆ BPP_atm_unary`，
  且其线性随机性片段与 `BPP_atm_uni` 等价（`BPP_atm_uni_iff_unary_linear`）；
  忠实随机串版还满足 `BPP_atm_linear ⊆ BPP_atm`，以及与 `BPP_atm_uni` 的双向
  条件包含（`BPP_atm_linear_subset_BPP_atm_uni_of_compiler`、
  `BPP_atm_uni_subset_BPP_atm_of_compiler`）。

## 2. 诚实边界（Level 4，必读）

1. **`BPP_atm_uni` 的时间口径**：`EffectiveCheck C := InP_LocalFin C` 的时间界是 `pairWord w v`
   **编码输入长度**的多项式，而 `|pairWord w v| = 4|w| + v + 5`，`v` 是一元编码。
   当 `v ~ 2^|w|` 时，check 允许的时间是 `poly(2^|w|)`（对 `|w|` 可能指数），且选择数只有
   `2^|w|`（线性随机性）。因此 `BPP_atm_uni` **不是**标准 BPP 的逐字翻译：它是"线性随机性 +
   一元见证编码 + 编码输入多项式时间"的 BPP 型类。要得到标准 BPP（多项式随机性、二元随机串、
   对 `|w|` 的多项式时间），应使用本文件的随机串版 `BPP_atm`；
2. **`BPP_atm`（忠实随机串版）与 `BPP_atm_uni` 的关系**：`BPP_atm` 的随机串 `r` 是二元编码、长度 `p |w|`；
   主定义 `BPP_atm_uni` 的 `v` 是一元编码、长度 `|w|`。二者之间的包含需要一个 P 时间
   二元/一元编码转换（以及 `pairWord` 的解析器），本文件**未**构造；因此忠实随机串版
   `BPP_atm` 与 `BPP_atm_uni` 的**无条件**包含关系是**待办**（"能证多少证多少"）。
   本文件机检了以下可证部分：
   * `BPP_atm_linear ⊆ BPP_atm`（无条件）；
   * `BPP_atm_linear ⊆ BPP_atm_uni`（条件：存在二元→一元 check 编译器，
     `BPP_atm_linear_subset_BPP_atm_uni_of_compiler`）；
   * `BPP_atm_uni ⊆ BPP_atm`（条件：存在一元→二元 check 编译器，
     `BPP_atm_uni_subset_BPP_atm_of_compiler`）；
   * 作为中间对照，`BPP_atm_unary` 把随机串在 check 输入中用一元 `pairWord` 编码，
     它与 `BPP_atm_uni` 的关系已无条件机检（`BPP_atm_uni ⊆ BPP_atm_unary`；线性片段等价）；
3. **BQP ≠ BPP**：BQP 的差别在 Born 振幅/干涉，不在 check。本文件只做 BPP 侧；
   `BQP_atm_amp` 用的是 `BQPRepair.AmpAcceptSpec` 的 schema（任意振幅、任意接受区域），
   不是带均匀电路族的 BQP。BQP 的振幅版（`AmpAcceptSpec`/`ShorEnd`）与均匀电路族仍待接；
   本文件机检 `BQP_atm_amp_top`，说明无约束的振幅 schema 是 top，不能当作 BQP 的类定义；
4. **标准 BPP 的随机性自适应 vs 非自适应等价**是标准事实；本文件按随机串形式定义，
   未形式化"随机化算法（自适应抛币）"版本；
5. **`P_atm` 机器非有效 / P-check 是模型内的**：`Mp.IsP_atm` 的 `CBTM.transition` 是任意
   Lean 函数，故不声称 `P_atm ⊆ BPP_atm_uni`。`EffectiveCheck := InP_LocalFin` 的有限转移表
   仍是 Lean 函数（模型内 P，不是 Lean 可计算性证明）；`ComputablePred` 只在
   `BQPAtmFixed.BPP_atm_prob_eff` 中出现。此外 `InP_LocalFin` 定义在 `List Bool`（`Word`）上，
   而 `BPP_atm_uni` 语言在 `List F4` 上；`P_localFin ⊆ BPP_atm_uni` 需 `toBits`/`pairWord` 解析器，
   本文件只给条件形式 `P_localFin_atm_subset_BPP_atm_uni_of_check_compiler`，
   以及 "check 独立于 v" 的充分条件 `BPP_atm_uni_of_check_indep_of_v`；
6. **经典 `{0,1}*` 表述与 `EncodingFaithful` 未证**：本框架仍在 ATM 字母表 / `List F4`
   的对齐域 `IsSymbolAligned` 内；不声称与经典 `{0,1}*` 的编码忠实性；
7. **非退化性**：`BPP_atm_uni_ne_top` 由 `BPP_atm_uni ⊆ BPP_atm_prob` 与已有机检的
   `BPP_atm_prob_ne_top`（计数/对角化）得到，不是停机语言论证；
8. **`BPP_atm_uni_complement` 用 check 取反**（不是同一个 `C`）：`probAccept (¬C) w = 1 - probAccept C w`
   （`probAccept_compl`）；原 `C` 在负例上只给 `≤ 1/3`，同一 `C` 不能直接判补语言；
9. 未使用 `sorry`/`admit`/自造 axiom/`native_decide`；文末 `#print axioms` 审计。

## 3. 定理一览

* 概率与编码：`pairWord_ne_nil`、`probAccept_of_all`、`probAccept_of_none`、
  `probAccept_compl`、`probAccept_cast_eq`、`sum_indicator_eq_probAccept`；
* P 补封闭：`InP_Classical_compl`、`InP_LocalFin_compl`、`EffectiveCheck_compl`；
* 类与基本性质：`BPP_atm_uni`、`BPP_atm_uni_class`、`BPP_atm_uni_gap_iff_threshold`、
  `BPP_atm_uni_subset_BPP_atm_prob`、`BPP_atm_uni_empty`、`BPP_atm_uni_univ`、`BPP_atm_uni_nonempty`、
  `BPP_atm_uni_complement`；
* 见证与分离：`containsImTrueAligned_in_BPP_atm_uni`、`exists_BPP_atm_uni_not_P_atm`、
  `BPP_atm_uni_not_subset_P_atm`、`P_atm_neq_BPP_atm_uni`、`BPP_atm_uni_ne_top`、`BPP_atm_uni_neq_univ`、
  `BPP_atm_uni_neq_old_BQP_F_aligned`、`BPP_atm_uni_ne_old_BQP`；
* 振幅：`uniformPointAmp`、`uniformPointAmp_normSq`、`uniformAmpVerifier`、
  `acceptOfCheck`、`acceptOfCheck_toBits_bitsOf`、`ampAcceptMass_bppAmpVerifier`、
  `BQP_atm_amp`、`BPP_atm_uni_subset_BQP_atm_amp`、`BQP_atm_amp_top`、`BPP_atm_uni_neq_BQP_atm_amp`；
* 随机串：`randPairWord`、`randProbAccept`、`randBits_length`、`BPP_atm`、
  `anyImBit_randPairWord_nil`、`randProbAccept_zero_of_true`、`randProbAccept_zero_of_false`、
  `containsImTrueAligned_in_BPP_atm`、`BPP_atm_nonempty`、
  `BPP_atm_linear`、`BPP_atm_linear_subset_BPP_atm`、
  `probAccept_eq_randProbAccept_of_agree`、
  `BPP_atm_linear_subset_BPP_atm_uni_of_compiler`、
  `BPP_atm_uni_subset_BPP_atm_of_compiler`、
  `randProbAcceptU`、`BPP_atm_unary`、`BPP_atm_unary_linear`、
  `randProbAcceptU_id`、`BPP_atm_uni_iff_unary_linear`、`BPP_atm_uni_subset_BPP_atm_unary`、
  `BPP_atm_unary_linear_subset_BPP_atm_uni`、`containsImTrueAligned_in_BPP_atm_unary`；
* P 侧条件形式：`BPP_atm_uni_of_check_indep_of_v`、`P_localFin_atm`、
  `P_localFin_subset_BPP_atm_uni_of_check_compiler`、
  `P_localFin_atm_subset_BPP_atm_uni_of_check_compiler`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.nativeDecide false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false

namespace QC.BPPAtm

open Mp Mp.QChoice QC.LocP QC.BQPAtmFixed QC.BQPRepair
open scoped BigOperators

/-! ## 第 1 级：概率与编码的基本引理 -/

/-- `pairWord w v` 永不为空（长度为 `4|w| + v + 5`）。 -/
lemma pairWord_ne_nil (w : List F4) (v : ℕ) : pairWord w v ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp [pairWord, falseRun_length, toBits_length] at hlen

/-- 若 check 对全部选择 `v` 都接受，则接受概率为 `1`。 -/
lemma probAccept_of_all {C : List Bool → Prop} {w : List F4}
    (h : ∀ v : Fin (2 ^ w.length), C (pairWord w v.1)) : probAccept C w = 1 := by
  classical
  unfold probAccept
  have hfilt : (Finset.univ.filter
      (fun v : Fin (2 ^ w.length) => C (pairWord w v.1))) = Finset.univ := by
    ext v
    simp [h v]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]
  push_cast
  exact div_self (by positivity)

/-- 若 check 对全部选择 `v` 都拒绝，则接受概率为 `0`。 -/
lemma probAccept_of_none {C : List Bool → Prop} {w : List F4}
    (h : ∀ v : Fin (2 ^ w.length), ¬ C (pairWord w v.1)) : probAccept C w = 0 := by
  classical
  unfold probAccept
  have hfilt : (Finset.univ.filter
      (fun v : Fin (2 ^ w.length) => C (pairWord w v.1))) = ∅ := by
    ext v
    simp [h v]
  rw [hfilt]
  simp

/-- 补 check 的接受概率是 `1 - p`（均匀选择下）。 -/
lemma probAccept_compl (C : List Bool → Prop) (w : List F4) :
    probAccept (fun x => ¬ C x) w = 1 - probAccept C w := by
  classical
  unfold probAccept
  dsimp only
  rw [Finset.filter_congr_decidable (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
    (p := fun v : Fin (2 ^ w.length) => ¬ C (pairWord w v.1))]
  set s := Finset.univ.filter (fun v : Fin (2 ^ w.length) => ¬ C (pairWord w v.1))
  set t := Finset.univ.filter (fun v : Fin (2 ^ w.length) => C (pairWord w v.1))
  have hcard : s.card = 2 ^ w.length - t.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
      (p := fun v : Fin (2 ^ w.length) => C (pairWord w v.1))
    rw [Finset.card_univ, Fintype.card_fin] at h
    have hs : s = Finset.univ.filter (fun v : Fin (2 ^ w.length) => ¬ C (pairWord w v.1)) := rfl
    have ht : t = Finset.univ.filter (fun v : Fin (2 ^ w.length) => C (pairWord w v.1)) := rfl
    rw [hs, ht]
    omega
  have hle : t.card ≤ 2 ^ w.length := by
    have h := Finset.card_filter_le
      (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
      (p := fun v : Fin (2 ^ w.length) => C (pairWord w v.1))
    simpa [t] using h
  have hcast : ((2 ^ w.length - t.card : ℕ) : ℚ) = (2 ^ w.length : ℚ) - (t.card : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  change (s.card : ℚ) / (2 ^ w.length : ℚ) = 1 - (t.card : ℚ) / (2 ^ w.length : ℚ)
  rw [hcard, hcast]
  have hN : ((2 : ℚ) ^ w.length) ≠ 0 := by positivity
  field_simp

/-- `probAccept` 的实数形式（用于与振幅质量比较）。 -/
lemma probAccept_cast_eq (C : List Bool → Prop) [DecidablePred C] (w : List F4) :
    (probAccept C w : ℝ) =
      ((Finset.univ.filter
        (fun v : Fin (2 ^ w.length) => C (pairWord w v.1))).card : ℝ) /
        ((2 : ℝ) ^ w.length) := by
  classical
  unfold probAccept
  rw [Finset.filter_congr_decidable (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
    (p := fun v : Fin (2 ^ w.length) => C (pairWord w v.1))]
  push_cast
  ring

/-- 接受指示函数之和等于 `probAccept`（实数形式）。 -/
lemma sum_indicator_eq_probAccept (C : List Bool → Prop) [DecidablePred C] (w : List F4) :
    (∑ v : Fin (2 ^ w.length),
        if C (pairWord w v.1) then (1 / ((2 : ℝ) ^ w.length)) else 0)
      = (probAccept C w : ℝ) := by
  classical
  have hcard : (∑ v : Fin (2 ^ w.length),
        if C (pairWord w v.1) then (1 / ((2 : ℝ) ^ w.length)) else 0)
      = ((Finset.univ.filter
            (fun v : Fin (2 ^ w.length) => C (pairWord w v.1))).card : ℝ) *
          (1 / ((2 : ℝ) ^ w.length)) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard, probAccept_cast_eq]
  have h2 : ((2 : ℝ) ^ w.length) ≠ 0 := by positivity
  field_simp

/-! ## 第 2 级预备：P 的补封闭（供 `BPP_atm_uni_complement` 与 `BPP_atm_uni_univ` 使用） -/

/-- 经典 P（`InP_Classical`）对补封闭：接受状态集取补。 -/
theorem InP_Classical_compl {L : List Bool → Prop} (h : InP_Classical L) :
    InP_Classical (fun w => ¬ L w) := by
  rcases h with ⟨T, e, acc, poly, hpoly, hq0, htime, hcorr⟩
  refine ⟨T, e, (Finset.range T.m).filter (fun q => q ∉ acc), poly, hpoly, hq0, htime, ?_⟩
  intro w
  have haccmem : ∀ q : Fin T.m,
      (q.val ∈ (Finset.range T.m).filter (fun q => q ∉ acc)) ↔ q.val ∉ acc := by
    intro q
    simp [q.isLt]
  have hneg : ∀ q : Fin T.m, (q.val ∈ acc ↔ L w) → (q.val ∉ acc ↔ ¬ L w) := by
    intro q hq
    constructor
    · intro hna hLw
      exact hna (hq.mpr hLw)
    · intro hnLw hm
      exact hnLw (hq.mp hm)
  constructor
  · obtain ⟨c', hreach, hhalt, hiff⟩ := (hcorr w).1
    refine ⟨c', hreach, hhalt, ?_⟩
    rw [haccmem c'.2.2]
    exact hneg c'.2.2 hiff
  · intro c' hreach hhalt
    rw [haccmem c'.2.2]
    exact hneg c'.2.2 ((hcorr w).2 c' hreach hhalt)

/-- 有限字母表局部 P 类 `InP_LocalFin` 对补封闭（经 `InP_Classical`）。 -/
theorem InP_LocalFin_compl {L : List Bool → Prop} (h : InP_LocalFin L) :
    InP_LocalFin (fun w => ¬ L w) := by
  rw [InP_LocalFin_iff_InP_Classical] at h ⊢
  exact InP_Classical_compl h

/-- `EffectiveCheck` 对补封闭。 -/
lemma EffectiveCheck_compl {C : List Bool → Prop} (h : EffectiveCheck C) :
    EffectiveCheck (fun x => ¬ C x) :=
  InP_LocalFin_compl h

/-! ## 第 1 级：BPP 定义 -/

/-- **BPP（gap 版，one-choice 格式）**：存在 P 时间 check `C`，使对齐词 `w` 上
"是" 的接受概率 `≥ 2/3`，"否" 的接受概率 `≤ 1/3`。 -/
def BPP_atm_uni (L : Set (List F4)) : Prop :=
  ∃ C : List Bool → Prop, EffectiveCheck C ∧
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℚ) ≤ probAccept C w) ∧
      (¬ L w → probAccept C w ≤ (1 / 3 : ℚ))

/-- BPP 类（语言集合）。 -/
def BPP_atm_uni_class : Set (Set (List F4)) := { L | BPP_atm_uni L }

/-- gap 版等价于 "阈值版 + 负例上界 `≤ 1/3`"。 -/
theorem BPP_atm_uni_gap_iff_threshold (L : Set (List F4)) :
    BPP_atm_uni L ↔
      ∃ C : List Bool → Prop, EffectiveCheck C ∧
        ∀ w : List F4, IsSymbolAligned w →
          ((L w ↔ (2 / 3 : ℚ) ≤ probAccept C w) ∧
            (¬ L w → probAccept C w ≤ (1 / 3 : ℚ))) := by
  constructor
  · rintro ⟨C, hC, hgap⟩
    refine ⟨C, hC, fun w hal => ?_⟩
    have hg := hgap w hal
    refine ⟨?_, hg.2⟩
    constructor
    · exact hg.1
    · intro hge
      by_contra hnot
      have hle := hg.2 hnot
      linarith
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun w hal => ?_⟩
    have hg := h w hal
    exact ⟨hg.1.mp, hg.2⟩

/-- **BPP ⊆ 阈值版 `BPP_atm_prob`**（v1.45 的类，v1.46 更名）。 -/
theorem BPP_atm_uni_subset_BPP_atm_prob {L : Set (List F4)} (h : BPP_atm_uni L) :
    BPP_atm_prob L := by
  rcases h with ⟨C, hC, hgap⟩
  refine ⟨C, hC, fun w hal => ?_⟩
  have hg := hgap w hal
  constructor
  · exact hg.1
  · intro hge
    by_contra hnot
    have hle := hg.2 hnot
    linarith

/-- 空语言属于 BPP：取 check `x ↦ x = []`，`pairWord` 永不为空。 -/
theorem BPP_atm_uni_empty : BPP_atm_uni (∅ : Set (List F4)) := by
  refine ⟨fun x : List Bool => x = [], inP_LocalFin_singleton_nil, ?_⟩
  intro w _hal
  have hnone : ∀ v : Fin (2 ^ w.length), ¬ (fun x : List Bool => x = []) (pairWord w v.1) := by
    intro v h
    exact pairWord_ne_nil w v.1 h
  rw [probAccept_of_none hnone]
  constructor
  · intro hw
    exact absurd hw (Set.notMem_empty w)
  · intro _
    norm_num

/-- 全语言属于 BPP：取 check `x ↦ x ≠ []`（单点 `{[]}` 的补，仍是 P）。 -/
theorem BPP_atm_uni_univ : BPP_atm_uni (fun _ : List F4 => True) := by
  refine ⟨fun x : List Bool => ¬ (x = []), ?_, ?_⟩
  · exact InP_LocalFin_compl (L := fun x : List Bool => x = []) inP_LocalFin_singleton_nil
  · intro w _hal
    have hall : ∀ v : Fin (2 ^ w.length),
        (fun x : List Bool => ¬ (x = [])) (pairWord w v.1) := by
      intro v h
      exact pairWord_ne_nil w v.1 h
    rw [probAccept_of_all hall]
    constructor
    · intro _
      norm_num
    · intro h
      exact absurd trivial h

/-- BPP 类非空（空语言见证）。 -/
theorem BPP_atm_uni_nonempty : ∃ L : Set (List F4), BPP_atm_uni L :=
  ⟨∅, BPP_atm_uni_empty⟩

/-- **BPP 对补封闭**：把 check 取反，概率变为 `1 - p`，gap 对称。 -/
theorem BPP_atm_uni_complement {L : Set (List F4)} (h : BPP_atm_uni L) :
    BPP_atm_uni (fun w => ¬ L w) := by
  rcases h with ⟨C, hC, hgap⟩
  refine ⟨fun x => ¬ C x, EffectiveCheck_compl hC, ?_⟩
  intro w hal
  have hg := hgap w hal
  rw [probAccept_compl]
  constructor
  · intro hnL
    have hle := hg.2 hnL
    linarith
  · intro hn
    have hL : L w := by
      by_contra hnot
      exact hn hnot
    have hge := hg.1 hL
    linarith

/-! ## 第 3 级：α-见证、分离、非退化 -/

/-- **α-见证在 BPP 中**：`ContainsImTrueAligned ∈ BPP_atm_uni`（用 `imCheck` 作 check）。 -/
theorem containsImTrueAligned_in_BPP_atm_uni : BPP_atm_uni ContainsImTrueAligned := by
  refine ⟨imCheck, imCheck_inP, ?_⟩
  intro w hal
  rw [probAccept_imCheck]
  constructor
  · intro hL
    rw [if_pos hL.2]
    norm_num
  · intro hnotL
    have hno : ¬ ∃ s ∈ w, F4.im s = true := by
      rintro ⟨s, hs, him⟩
      exact hnotL ⟨hal, s, hs, him⟩
    rw [if_neg hno]
    norm_num

/-- `ContainsImTrueAligned ∉ P_atm`（引用既有机检事实）。 -/
theorem containsImTrueAligned_not_in_P_atm : ¬ Mp.IsP_atm ContainsImTrueAligned :=
  BQPAtmFixed.containsImTrueAligned_not_in_P_atm

/-- **Level 3 分离见证**：`ContainsImTrueAligned ∈ BPP_atm_uni` 但 `∉ P_atm`。 -/
theorem exists_BPP_atm_uni_not_P_atm :
    ∃ L : Set (List F4), BPP_atm_uni L ∧ ¬ Mp.IsP_atm L :=
  ⟨ContainsImTrueAligned, containsImTrueAligned_in_BPP_atm_uni,
    containsImTrueAligned_not_in_P_atm⟩

/-- BPP 不包含于 `P_atm`。 -/
theorem BPP_atm_uni_not_subset_P_atm :
    ¬ (∀ L : Set (List F4), BPP_atm_uni L → Mp.IsP_atm L) := by
  intro h
  exact containsImTrueAligned_not_in_P_atm
    (h ContainsImTrueAligned containsImTrueAligned_in_BPP_atm_uni)

/-- **`P_atm ≠ BPP_atm_uni`**（作为语言谓词）。 -/
theorem P_atm_neq_BPP_atm_uni : Mp.IsP_atm ≠ BPP_atm_uni := by
  intro h
  have hmem : Mp.IsP_atm ContainsImTrueAligned := by
    rw [h]
    exact containsImTrueAligned_in_BPP_atm_uni
  exact containsImTrueAligned_not_in_P_atm hmem

/-- **BPP 非 top**：由 `BPP_atm_uni ⊆ BPP_atm_prob` 与 `BPP_atm_prob_ne_top` 得到。 -/
theorem BPP_atm_uni_ne_top : ∃ L : Set (List F4), ¬ BPP_atm_uni L := by
  obtain ⟨L, hL⟩ := BPP_atm_prob_ne_top
  refine ⟨L, ?_⟩
  intro hB
  exact hL (BPP_atm_uni_subset_BPP_atm_prob hB)

/-- BPP 不等于全语言类。 -/
theorem BPP_atm_uni_neq_univ : BPP_atm_uni ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := BPP_atm_uni_ne_top
  have hmem : BPP_atm_uni L := by
    rw [h]
    exact Set.mem_univ L
  exact hL hmem

/-- BPP 不等于旧的（退化的）`BQP_F_aligned`（旧类 = top）。 -/
theorem BPP_atm_uni_neq_old_BQP_F_aligned : BPP_atm_uni ≠ Mp.QChoice.BQP_F_aligned := by
  rw [QC.BQPDegeneracy.bqp_F_aligned_eq_univ]
  exact BPP_atm_uni_neq_univ

/-- 别名：旧 BQP 类 = `BQP_F_aligned`。 -/
theorem BPP_atm_uni_ne_old_BQP : BPP_atm_uni ≠ Mp.QChoice.BQP_F_aligned :=
  BPP_atm_uni_neq_old_BQP_F_aligned

/-! ## 第 2 级：BPP 的振幅嵌入（`BPP_atm_uni ⊆ BQP_atm_amp`） -/

/-- 均匀叠加振幅：对编码输入 `x = toBits w`，`amp x y = 1 / sqrt(2^{|w|})`。
这是 `BQPRepair.amp_generalizes_prob` 的"归一化概率 → √概率振幅"构造在 BPP 侧的具体实例
（均匀概率 `1/2^{|w|}` 的平方根）。 -/
noncomputable def uniformPointAmp (x : List Bool) (_y : List Bool) : ℂ :=
  (((1 / Real.sqrt ((2 : ℝ) ^ (x.length / 2))) : ℝ) : ℂ)

/-- 均匀叠加振幅的 Born 质量：`1 / 2^{|x|/2}`。 -/
lemma uniformPointAmp_normSq (x : List Bool) (y : List Bool) :
    Complex.normSq (uniformPointAmp x y) = 1 / ((2 : ℝ) ^ (x.length / 2)) := by
  unfold uniformPointAmp
  rw [Complex.normSq_ofReal]
  have hpos : 0 < (2 : ℝ) ^ (x.length / 2) := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ (x.length / 2)) *
      Real.sqrt ((2 : ℝ) ^ (x.length / 2)) = (2 : ℝ) ^ (x.length / 2) := by
    rw [← sq, Real.sq_sqrt (le_of_lt hpos)]
  rw [div_mul_div_comm, hsq]
  norm_num

/-- 均匀叠加振幅验证器（归一化：`2^{|w|}` 个选择各得 `1/2^{|w|}`）。 -/
noncomputable def uniformAmpVerifier : AmpVerifier where
  amp := uniformPointAmp
  normalized := by
    intro w
    have hlen : (Mp.QChoice.toBits w).length / 2 = w.length := by
      rw [toBits_length]
      omega
    have hterm : ∀ v : Fin (2 ^ w.length),
        Complex.normSq (uniformPointAmp (Mp.QChoice.toBits w)
          (Mp.QChoice.bitsOf w.length v)) = 1 / ((2 : ℝ) ^ w.length) := by
      intro v
      rw [uniformPointAmp_normSq, hlen]
    calc
      (∑ v : Fin (2 ^ w.length),
          Complex.normSq (uniformPointAmp (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v)))
          = ∑ v : Fin (2 ^ w.length), (1 / ((2 : ℝ) ^ w.length)) :=
            Finset.sum_congr rfl (fun v _ => hterm v)
      _ = ((2 ^ w.length : ℕ) : ℝ) * (1 / ((2 : ℝ) ^ w.length)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp [nsmul_eq_mul]
      _ = 1 := by
            push_cast
            field_simp

/-- 由 check `C` 诱导的接受区域：在 `(toBits w, bitsOf |w| v)` 上判定 `C (pairWord w v)`。 -/
noncomputable def acceptOfCheck (C : List Bool → Prop) : List Bool → List Bool → Bool :=
  fun x y => @decide (C (pairWord (Mp.QChoice.fromBits x) (bitsToNat y)))
    (Classical.propDecidable _)

/-- 接受区域在 `(toBits w, bitsOf |w| v)` 上恰为 `C (pairWord w v)`。 -/
lemma acceptOfCheck_toBits_bitsOf (C : List Bool → Prop) (w : List F4)
    (v : Fin (2 ^ w.length)) :
    acceptOfCheck C (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = true ↔
      C (pairWord w v.1) := by
  simp [acceptOfCheck, Mp.QChoice.fromBits_toBits, bitsToNat_bitsOf]

/-- **核心语义等式**：均匀振幅 + `C` 的接受区域，其 Born 接受质量恰为 `probAccept C w`。 -/
lemma ampAcceptMass_bppAmpVerifier (C : List Bool → Prop) (w : List F4) :
    AmpAcceptMass uniformAmpVerifier (acceptOfCheck C) w = (probAccept C w : ℝ) := by
  classical
  have hlen : (Mp.QChoice.toBits w).length / 2 = w.length := by
    rw [toBits_length]
    omega
  have hnorm : ∀ v : Fin (2 ^ w.length),
      Complex.normSq (uniformAmpVerifier.amp (Mp.QChoice.toBits w)
        (Mp.QChoice.bitsOf w.length v)) = 1 / ((2 : ℝ) ^ w.length) := by
    intro v
    change Complex.normSq (uniformPointAmp (Mp.QChoice.toBits w)
      (Mp.QChoice.bitsOf w.length v)) = 1 / ((2 : ℝ) ^ w.length)
    rw [uniformPointAmp_normSq, hlen]
  have hterm : ∀ v : Fin (2 ^ w.length),
      (if acceptOfCheck C (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) then
          Complex.normSq (uniformAmpVerifier.amp (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v)) else 0)
        = (if C (pairWord w v.1) then (1 / ((2 : ℝ) ^ w.length)) else 0) := by
    intro v
    have hacc := acceptOfCheck_toBits_bitsOf C w v
    by_cases h : C (pairWord w v.1)
    · have hb : acceptOfCheck C (Mp.QChoice.toBits w)
          (Mp.QChoice.bitsOf w.length v) = true := hacc.mpr h
      simp [hb, hnorm v, h]
    · have hb : acceptOfCheck C (Mp.QChoice.toBits w)
          (Mp.QChoice.bitsOf w.length v) = false := by
        cases hb' : acceptOfCheck C (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v) with
        | false => rfl
        | true => exact absurd (hacc.mp hb') h
      simp [hb, h]
  unfold AmpAcceptMass
  rw [Finset.sum_congr rfl (fun v _ => hterm v)]
  exact sum_indicator_eq_probAccept C w

/-- **振幅 gap 类 `BQP_atm_amp`**（schema 级）：存在振幅验证器 `A` 与接受区域 `accept`，
使对齐词上"是"的 Born 接受质量 `≥ 2/3`、"否"的 Born 接受质量 `≤ 1/3`。
直接使用 `BQPRepair.AmpVerifier`/`AmpAcceptSpec`/`AmpAcceptMass`。 -/
def BQP_atm_amp (L : Set (List F4)) : Prop :=
  ∃ (A : AmpVerifier) (accept : List Bool → List Bool → Bool),
    ∀ w : List F4, IsSymbolAligned w →
      (L w → AmpAcceptSpec A accept w) ∧
      (¬ L w → AmpAcceptMass A accept w ≤ (1 / 3 : ℝ))

/-- **BPP ⊆ 振幅 gap 类**（BPP ⊆ BQP 的语义嵌入）：均匀叠加 + `C` 的接受区域。 -/
theorem BPP_atm_uni_subset_BQP_atm_amp {L : Set (List F4)} (h : BPP_atm_uni L) :
    BQP_atm_amp L := by
  rcases h with ⟨C, hC, hgap⟩
  refine ⟨uniformAmpVerifier, acceptOfCheck C, ?_⟩
  intro w hal
  have hmass := ampAcceptMass_bppAmpVerifier C w
  have hg := hgap w hal
  constructor
  · intro hL
    unfold AmpAcceptSpec
    rw [hmass]
    have hq : ((2 / 3 : ℚ) : ℝ) ≤ (probAccept C w : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr (hg.1 hL)
    norm_num at hq ⊢
    exact hq
  · intro hnot
    rw [hmass]
    have hq : ((probAccept C w : ℚ) : ℝ) ≤ ((1 / 3 : ℚ) : ℝ) :=
      (Rat.cast_le (K := ℝ)).mpr (hg.2 hnot)
    norm_num at hq ⊢
    exact hq

/-- 由任意语言 `L` 定义接受区域：`(toBits w, y) ↦ [L w]`（用 `toBits` 单射恢复 `w`）。 -/
noncomputable def acceptOfLanguage (L : Set (List F4)) : List Bool → List Bool → Bool :=
  fun x _ => @decide (∃ w : List F4, Mp.QChoice.toBits w = x ∧ L w)
    (Classical.propDecidable _)

/-- **无约束振幅 schema 的退化性**：若 `accept` 与 `amp` 任意（`BQPRepair.AmpAcceptSpec`
的 schema 没有有效接受区域/均匀电路族约束），则每个语言都在 `BQP_atm_amp` 中。
因此 `BPP_atm_uni ⊆ BQP_atm_amp` 只是 schema 层的语义嵌入，不能当作 BQP 的类定义。 -/
theorem BQP_atm_amp_top (L : Set (List F4)) : BQP_atm_amp L := by
  classical
  refine ⟨uniformAmpVerifier, acceptOfLanguage L, ?_⟩
  intro w _hal
  have hlen : (Mp.QChoice.toBits w).length / 2 = w.length := by
    rw [toBits_length]
    omega
  have hacc : ∀ v : Fin (2 ^ w.length),
      acceptOfLanguage L (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = true ↔
        L w := by
    intro v
    unfold acceptOfLanguage
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨w', hw', hL⟩
      have hw : w' = w := toBits_injective hw'
      simpa [hw] using hL
    · intro hL
      exact ⟨w, rfl, hL⟩
  have hnorm : ∀ v : Fin (2 ^ w.length),
      Complex.normSq (uniformAmpVerifier.amp (Mp.QChoice.toBits w)
        (Mp.QChoice.bitsOf w.length v)) = 1 / ((2 : ℝ) ^ w.length) := by
    intro v
    change Complex.normSq (uniformPointAmp (Mp.QChoice.toBits w)
      (Mp.QChoice.bitsOf w.length v)) = 1 / ((2 : ℝ) ^ w.length)
    rw [uniformPointAmp_normSq, hlen]
  have hmass : AmpAcceptMass uniformAmpVerifier (acceptOfLanguage L) w =
      if L w then 1 else 0 := by
    unfold AmpAcceptMass
    by_cases hL : L w
    · have hb : ∀ v : Fin (2 ^ w.length),
          acceptOfLanguage L (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v) = true := by
        intro v
        exact (hacc v).mpr hL
      have hterm : ∀ v : Fin (2 ^ w.length),
          (if acceptOfLanguage L (Mp.QChoice.toBits w)
                (Mp.QChoice.bitsOf w.length v) then
              Complex.normSq (uniformAmpVerifier.amp (Mp.QChoice.toBits w)
                (Mp.QChoice.bitsOf w.length v)) else 0)
            = (1 / ((2 : ℝ) ^ w.length)) := by
        intro v
        simp [hb v, hnorm v]
      rw [Finset.sum_congr rfl (fun v _ => hterm v)]
      rw [if_pos hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    · have hb : ∀ v : Fin (2 ^ w.length),
          acceptOfLanguage L (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v) = false := by
        intro v
        cases hb' : acceptOfLanguage L (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v) with
        | false => rfl
        | true => exact absurd ((hacc v).mp hb') hL
      simp [hb, hL]
  constructor
  · intro hL
    unfold AmpAcceptSpec
    rw [hmass, if_pos hL]
    norm_num
  · intro hnot
    rw [hmass, if_neg hnot]
    norm_num

/-- `BPP_atm_uni` 严格包含于无约束振幅 schema：`BQP_atm_amp` 是 top，而 `BPP_atm_uni` 非 top。 -/
theorem BPP_atm_uni_neq_BQP_atm_amp : BPP_atm_uni ≠ BQP_atm_amp := by
  intro h
  obtain ⟨L, hL⟩ := BPP_atm_uni_ne_top
  have hmem : BQP_atm_amp L := BQP_atm_amp_top L
  rw [← h] at hmem
  exact hL hmem

/-! ## 第 1 级（对照）：随机串版 BPP（多项式随机性、二元随机串） -/

/-- 二元 pair 编码 `(w, r)`：长度前缀 `false^(2|w|)`、分隔符、`toBits w`、分隔符、
二元随机串 `r`、终止分隔符。与一元见证编码 `pairWord` 不同，`r` 不被一元展开。 -/
def randPairWord (w : List F4) (r : List Bool) : List Bool :=
  falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++ [true, false] ++ r
    ++ [true, false]

/-- 随机串版的均匀接受概率：`r` 取遍长度 `p |w|` 的二元串（用 `bitsOf` 枚举 `Fin (2^{p|w|})`）。 -/
noncomputable def randProbAccept (p : ℕ → ℕ) (V : List Bool → Prop) (w : List F4) : ℚ := by
  classical
  exact ((Finset.univ.filter
      (fun v : Fin (2 ^ p w.length) =>
        V (randPairWord w (Mp.QChoice.bitsOf (p w.length) v)))).card : ℚ)
    / (2 ^ p w.length : ℚ)

/-- 随机串的显式长度条件：`bitsOf (p |w|) v` 是长度 `p |w|` 的二元串。 -/
lemma randBits_length (p : ℕ → ℕ) (w : List F4) (v : Fin (2 ^ p w.length)) :
    (Mp.QChoice.bitsOf (p w.length) v).length = p w.length :=
  bitsOf_length (p w.length) v

/-- **随机串版 BPP（gap）**：存在多项式 `p`、P 时间谓词 `V`（对二元 pair 编码 `randPairWord`），
使对齐词上 `Pr_{r ∈ {0,1}^{p|w|}}[V(w,r)]` 满足 gap。随机串长度 `r.length = p |w|`
由 `bitsOf_length` 保证（`bitsOf (p |w|) v` 的长度为 `p |w|`）。 -/
def BPP_atm (L : Set (List F4)) : Prop :=
  ∃ (p : ℕ → ℕ), CBTMPoly.IsPolynomial p ∧
  ∃ (V : List Bool → Prop), InP_LocalFin V ∧
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℚ) ≤ randProbAccept p V w) ∧
      (¬ L w → randProbAccept p V w ≤ (1 / 3 : ℚ))

/-- `p = 0` 时 `randProbAccept` 只取决于空随机串上的 check 值。 -/
lemma randProbAccept_zero_of_true (V : List Bool → Prop) (w : List F4)
    (h : V (randPairWord w [])) : randProbAccept (fun _ : ℕ => 0) V w = 1 := by
  classical
  simp [randProbAccept, Mp.QChoice.bitsOf, h]

/-- `p = 0` 时（拒绝情形）`randProbAccept` 为 `0`。 -/
lemma randProbAccept_zero_of_false (V : List Bool → Prop) (w : List F4)
    (h : ¬ V (randPairWord w [])) : randProbAccept (fun _ : ℕ => 0) V w = 0 := by
  classical
  simp [randProbAccept, Mp.QChoice.bitsOf, h]

/-- 空随机串时 `randPairWord w []` 的 `anyImBit` 等于 `anyImBit (toBits w)`。 -/
lemma anyImBit_randPairWord_nil (w : List F4) :
    Mp.QChoice.anyImBit (randPairWord w []) = Mp.QChoice.anyImBit (Mp.QChoice.toBits w) := by
  unfold randPairWord
  simp only [List.append_nil, List.append_assoc]
  have hpre : (falseRun (2 * w.length)).length % 2 = 0 := by simp [falseRun_length]
  have hdel : ([true, false] : List Bool).length % 2 = 0 := by decide
  have hd : Mp.QChoice.anyImBit ([true, false] : List Bool) = false := by decide
  have hbits : (Mp.QChoice.toBits w).length % 2 = 0 := by
    rw [toBits_length]
    omega
  rw [anyImBit_append_of_even _ _ hpre, anyImBit_falseRun, Bool.false_or]
  rw [anyImBit_append_of_even _ _ hdel, hd, Bool.false_or]
  rw [anyImBit_append_of_even _ _ hbits]
  rw [anyImBit_append_of_even _ _ hdel]
  simp [hd]

/-- `ContainsImTrueAligned ∈ BPP_atm`（取 `p = 0`、`V = imCheck`）。 -/
theorem containsImTrueAligned_in_BPP_atm :
    BPP_atm ContainsImTrueAligned := by
  refine ⟨fun _ => 0, CBTMPoly.isPolynomial_const 0, imCheck, imCheck_inP, ?_⟩
  intro w hal
  have hV : imCheck (randPairWord w []) ↔ ∃ s ∈ w, F4.im s = true := by
    simp [imCheck, anyImBit_randPairWord_nil, Mp.QChoice.anyImBit_toBits_iff]
  by_cases h : ∃ s ∈ w, F4.im s = true
  · have hVt : imCheck (randPairWord w []) := hV.mpr h
    rw [randProbAccept_zero_of_true imCheck w hVt]
    constructor
    · intro _
      norm_num
    · intro hnot
      exact absurd ⟨hal, h⟩ hnot
  · have hVf : ¬ imCheck (randPairWord w []) := fun hc => h (hV.mp hc)
    rw [randProbAccept_zero_of_false imCheck w hVf]
    constructor
    · intro hL
      exact absurd hL.2 h
    · intro _
      norm_num

/-- 随机串版 BPP 非空。 -/
theorem BPP_atm_nonempty : ∃ L : Set (List F4), BPP_atm L :=
  ⟨ContainsImTrueAligned, containsImTrueAligned_in_BPP_atm⟩

/-- 线性随机性的忠实随机串版（`p n = n`）。 -/
def BPP_atm_linear (L : Set (List F4)) : Prop :=
  ∃ (V : List Bool → Prop), InP_LocalFin V ∧
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℚ) ≤ randProbAccept (fun n => n) V w) ∧
      (¬ L w → randProbAccept (fun n => n) V w ≤ (1 / 3 : ℚ))

/-- 线性随机性片段包含于随机串版。 -/
theorem BPP_atm_linear_subset_BPP_atm {L : Set (List F4)}
    (h : BPP_atm_linear L) : BPP_atm L := by
  rcases h with ⟨V, hV, hgap⟩
  refine ⟨fun n => n, ⟨1, 1, ?_⟩, V, hV, hgap⟩
  intro n
  simp

/-- 两个均匀概率相等：若 check 在两种编码下逐点一致。 -/
lemma probAccept_eq_randProbAccept_of_agree (C : List Bool → Prop)
    (V : List Bool → Prop) (w : List F4)
    (h : ∀ v : Fin (2 ^ w.length),
      C (pairWord w v.1) ↔ V (randPairWord w (Mp.QChoice.bitsOf w.length v))) :
    probAccept C w = randProbAccept (fun n => n) V w := by
  classical
  unfold probAccept randProbAccept
  dsimp only
  rw [Finset.filter_congr_decidable (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
    (p := fun v : Fin (2 ^ w.length) => C (pairWord w v.1))]
  rw [Finset.filter_congr_decidable (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
    (p := fun v : Fin (2 ^ w.length) =>
      V (randPairWord w (Mp.QChoice.bitsOf w.length v)))]
  have hf : (Finset.univ.filter (fun v : Fin (2 ^ w.length) => C (pairWord w v.1))) =
      (Finset.univ.filter (fun v : Fin (2 ^ w.length) =>
        V (randPairWord w (Mp.QChoice.bitsOf w.length v)))) := by
    apply Finset.filter_congr
    intro v _
    exact h v
  rw [hf]

/-- **忠实随机串版线性片段 ⊆ `BPP_atm_uni`**（条件：存在二元→一元 check 编译器，
把 `randPairWord w (bitsOf |w| v)` 上的 check 转成 `pairWord w v` 上的 check）。 -/
theorem BPP_atm_linear_subset_BPP_atm_uni_of_compiler
    (hcomp : ∀ (V : List Bool → Prop), InP_LocalFin V →
      ∃ C : List Bool → Prop, InP_LocalFin C ∧
        ∀ (w : List F4) (v : Fin (2 ^ w.length)),
          C (pairWord w v.1) ↔ V (randPairWord w (Mp.QChoice.bitsOf w.length v)))
    {L : Set (List F4)} (h : BPP_atm_linear L) : BPP_atm_uni L := by
  rcases h with ⟨V, hV, hgap⟩
  obtain ⟨C, hC, hCeq⟩ := hcomp V hV
  refine ⟨C, hC, ?_⟩
  intro w hal
  have hprob := probAccept_eq_randProbAccept_of_agree C V w (hCeq w)
  rw [hprob]
  exact hgap w hal

/-- **`BPP_atm_uni` ⊆ 忠实随机串版**（条件：存在一元→二元 check 编译器，
把 `pairWord w v` 上的 check 转成 `randPairWord w (bitsOf |w| v)` 上的 check）。 -/
theorem BPP_atm_uni_subset_BPP_atm_of_compiler
    (hcomp : ∀ (C : List Bool → Prop), InP_LocalFin C →
      ∃ V : List Bool → Prop, InP_LocalFin V ∧
        ∀ (w : List F4) (v : Fin (2 ^ w.length)),
          V (randPairWord w (Mp.QChoice.bitsOf w.length v)) ↔ C (pairWord w v.1))
    {L : Set (List F4)} (h : BPP_atm_uni L) : BPP_atm L := by
  rcases h with ⟨C, hC, hgap⟩
  obtain ⟨V, hV, hVeq⟩ := hcomp C hC
  refine ⟨fun n => n, ⟨1, 1, ?_⟩, V, hV, ?_⟩
  · intro n
    simp
  · intro w hal
    have hprob := probAccept_eq_randProbAccept_of_agree C V w (fun v => (hVeq w v).symm)
    rw [← hprob]
    exact hgap w hal

/-- 辅助随机串版：随机串在 check 输入中仍用一元 `pairWord` 编码（作为与 `BPP_atm_uni`
的中间对照；忠实二元版是上面的 `BPP_atm`）。 -/
noncomputable def randProbAcceptU (p : ℕ → ℕ) (V : List Bool → Prop) (w : List F4) : ℚ := by
  classical
  exact ((Finset.univ.filter
      (fun v : Fin (2 ^ p w.length) =>
        V (pairWord w (bitsToNat (Mp.QChoice.bitsOf (p w.length) v))))).card : ℚ)
    / (2 ^ p w.length : ℚ)

/-- 辅助随机串版 BPP（定义域为 `List F4` 对齐词）。 -/
def BPP_atm_unary (L : Set (List F4)) : Prop :=
  ∃ (p : ℕ → ℕ), CBTMPoly.IsPolynomial p ∧
  ∃ (V : List Bool → Prop), InP_LocalFin V ∧
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℚ) ≤ randProbAcceptU p V w) ∧
      (¬ L w → randProbAcceptU p V w ≤ (1 / 3 : ℚ))

/-- 辅助随机串版的线性片段（`p n = n`）。 -/
def BPP_atm_unary_linear (L : Set (List F4)) : Prop :=
  ∃ (V : List Bool → Prop), InP_LocalFin V ∧
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℚ) ≤ randProbAcceptU (fun n => n) V w) ∧
      (¬ L w → randProbAcceptU (fun n => n) V w ≤ (1 / 3 : ℚ))

/-- 线性随机性的辅助随机串版与 `BPP_atm_uni` 等价：`bitsOf |w|` 枚举全部 `2^|w|` 个选择。 -/
lemma randProbAcceptU_id (V : List Bool → Prop) (w : List F4) :
    randProbAcceptU (fun n => n) V w = probAccept V w := by
  classical
  unfold randProbAcceptU probAccept
  dsimp only
  rw [Finset.filter_congr_decidable (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
    (p := fun v : Fin (2 ^ w.length) =>
      V (pairWord w (bitsToNat (Mp.QChoice.bitsOf w.length v))))]
  rw [Finset.filter_congr_decidable (s := (Finset.univ : Finset (Fin (2 ^ w.length))))
    (p := fun v : Fin (2 ^ w.length) => V (pairWord w v.1))]
  have hf : (Finset.univ.filter (fun v : Fin (2 ^ w.length) =>
        V (pairWord w (bitsToNat (Mp.QChoice.bitsOf w.length v))))) =
      (Finset.univ.filter (fun v : Fin (2 ^ w.length) => V (pairWord w v.1))) := by
    apply Finset.filter_congr
    intro v _
    rw [bitsToNat_bitsOf]
  rw [hf]

/-- **`BPP_atm_uni` 与线性辅助随机串版等价**（`BPP_atm_uni` 是它的 `p n = n` 情形）。 -/
theorem BPP_atm_uni_iff_unary_linear (L : Set (List F4)) :
    BPP_atm_uni L ↔ BPP_atm_unary_linear L := by
  constructor
  · rintro ⟨C, hC, hgap⟩
    refine ⟨C, hC, ?_⟩
    intro w hal
    rw [randProbAcceptU_id]
    exact hgap w hal
  · rintro ⟨V, hV, hgap⟩
    refine ⟨V, hV, ?_⟩
    intro w hal
    rw [← randProbAcceptU_id]
    exact hgap w hal

/-- 辅助随机串版是 `BPP_atm_uni` 的超集（`p n = n` 片段给出包含）。 -/
theorem BPP_atm_uni_subset_BPP_atm_unary {L : Set (List F4)} (h : BPP_atm_uni L) :
    BPP_atm_unary L := by
  rcases h with ⟨C, hC, hgap⟩
  refine ⟨fun n => n, ?_, C, hC, ?_⟩
  · refine ⟨1, 1, ?_⟩
    intro n
    simp
  · intro w hal
    rw [randProbAcceptU_id]
    exact hgap w hal

/-- 线性辅助随机串版包含于 `BPP_atm_uni`。 -/
theorem BPP_atm_unary_linear_subset_BPP_atm_uni {L : Set (List F4)}
    (h : BPP_atm_unary_linear L) : BPP_atm_uni L :=
  (BPP_atm_uni_iff_unary_linear L).mpr h

/-- 辅助随机串版中的 α-见证。 -/
theorem containsImTrueAligned_in_BPP_atm_unary :
    BPP_atm_unary ContainsImTrueAligned :=
  BPP_atm_uni_subset_BPP_atm_unary containsImTrueAligned_in_BPP_atm_uni

/-! ## 第 2 级（条件形式）：`InP_LocalFin` 的 P 侧与 `BPP_atm_uni` -/

/-- **充分条件**：若 check 独立于选择 `v`（即 `C (pairWord w v) ↔ L w`），则接受概率
在 yes 上恒为 `1`、在 no 上恒为 `0`，于是 `L ∈ BPP_atm_uni`。 -/
theorem BPP_atm_uni_of_check_indep_of_v {L : Set (List F4)} {C : List Bool → Prop}
    (hC : EffectiveCheck C)
    (hind : ∀ w : List F4, IsSymbolAligned w → ∀ v : ℕ, C (pairWord w v) ↔ L w) :
    BPP_atm_uni L := by
  refine ⟨C, hC, ?_⟩
  intro w hal
  by_cases hL : L w
  · have hall : ∀ v : Fin (2 ^ w.length), C (pairWord w v.1) := by
      intro v
      exact (hind w hal v.1).mpr hL
    rw [probAccept_of_all hall]
    exact ⟨fun _ => by norm_num, fun hnot => absurd hL hnot⟩
  · have hnone : ∀ v : Fin (2 ^ w.length), ¬ C (pairWord w v.1) := by
      intro v hCv
      exact hL ((hind w hal v.1).mp hCv)
    rw [probAccept_of_none hnone]
    exact ⟨fun h => absurd h hL, fun _ => by norm_num⟩

/-- P 侧在 `List F4` 对齐域上的对应物：`L` 的 `toBits` 编码属于 `InP_LocalFin`。
注意 `InP_LocalFin` 的 `Word = List Bool`，故与 `BPP_atm_uni`（语言在 `List F4` 上）之间
需要这个编码桥；无条件包含未证，见文件头诚实边界。 -/
def P_localFin_atm (L : Set (List F4)) : Prop :=
  ∃ Lb : List Bool → Prop, InP_LocalFin Lb ∧
    ∀ w : List F4, IsSymbolAligned w → (L w ↔ Lb (Mp.QChoice.toBits w))

/-- **P 侧条件形式**：若存在 P 时间"pairWord 解析器/编译器"
`Lb ∈ InP_LocalFin ↦ C ∈ InP_LocalFin` 使 `C (pairWord w v) ↔ Lb (toBits w)`，
则 `L ∈ BPP_atm_uni`。解析器（从 `pairWord` 还原 `toBits w`）本文件未构造，
故这是条件形式而非无条件 `P_localFin ⊆ BPP_atm_uni`。 -/
theorem P_localFin_subset_BPP_atm_uni_of_check_compiler
    (hcomp : ∀ (Lb : List Bool → Prop), InP_LocalFin Lb →
      ∃ C : List Bool → Prop, InP_LocalFin C ∧
        ∀ (w : List F4) (v : ℕ), C (pairWord w v) ↔ Lb (Mp.QChoice.toBits w))
    {L : Set (List F4)} {Lb : List Bool → Prop} (hLb : InP_LocalFin Lb)
    (hcode : ∀ w : List F4, IsSymbolAligned w → (L w ↔ Lb (Mp.QChoice.toBits w))) :
    BPP_atm_uni L := by
  obtain ⟨C, hC, hCeq⟩ := hcomp Lb hLb
  refine BPP_atm_uni_of_check_indep_of_v hC ?_
  intro w hal v
  rw [hCeq w v]
  exact (hcode w hal).symm

/-- `P_localFin_atm ⊆ BPP_atm_uni` 的显式条件形式。 -/
theorem P_localFin_atm_subset_BPP_atm_uni_of_check_compiler
    (hcomp : ∀ (Lb : List Bool → Prop), InP_LocalFin Lb →
      ∃ C : List Bool → Prop, InP_LocalFin C ∧
        ∀ (w : List F4) (v : ℕ), C (pairWord w v) ↔ Lb (Mp.QChoice.toBits w)) :
    ∀ L : Set (List F4), P_localFin_atm L → BPP_atm_uni L := by
  intro L hL
  rcases hL with ⟨Lb, hLb, hcode⟩
  exact P_localFin_subset_BPP_atm_uni_of_check_compiler hcomp hLb hcode

/-! ## 公理审计（当前部分） -/

#print axioms pairWord_ne_nil
#print axioms probAccept_of_all
#print axioms probAccept_of_none
#print axioms probAccept_compl
#print axioms probAccept_cast_eq
#print axioms sum_indicator_eq_probAccept
#print axioms BPP_atm_uni_gap_iff_threshold
#print axioms BPP_atm_uni_subset_BPP_atm_prob
#print axioms BPP_atm_uni_empty
#print axioms BPP_atm_uni_univ
#print axioms BPP_atm_uni_nonempty
#print axioms InP_Classical_compl
#print axioms InP_LocalFin_compl
#print axioms EffectiveCheck_compl
#print axioms BPP_atm_uni_complement
#print axioms containsImTrueAligned_in_BPP_atm_uni
#print axioms containsImTrueAligned_not_in_P_atm
#print axioms exists_BPP_atm_uni_not_P_atm
#print axioms BPP_atm_uni_not_subset_P_atm
#print axioms P_atm_neq_BPP_atm_uni
#print axioms BPP_atm_uni_ne_top
#print axioms BPP_atm_uni_neq_univ
#print axioms BPP_atm_uni_neq_old_BQP_F_aligned
#print axioms BPP_atm_uni_ne_old_BQP
#print axioms uniformPointAmp_normSq
#print axioms acceptOfCheck_toBits_bitsOf
#print axioms ampAcceptMass_bppAmpVerifier
#print axioms BPP_atm_uni_subset_BQP_atm_amp
#print axioms BQP_atm_amp_top
#print axioms BPP_atm_uni_neq_BQP_atm_amp
#print axioms randProbAccept_zero_of_true
#print axioms randProbAccept_zero_of_false
#print axioms anyImBit_randPairWord_nil
#print axioms containsImTrueAligned_in_BPP_atm
#print axioms BPP_atm_nonempty
#print axioms BPP_atm_linear_subset_BPP_atm
#print axioms probAccept_eq_randProbAccept_of_agree
#print axioms BPP_atm_linear_subset_BPP_atm_uni_of_compiler
#print axioms BPP_atm_uni_subset_BPP_atm_of_compiler
#print axioms randProbAcceptU_id
#print axioms BPP_atm_uni_iff_unary_linear
#print axioms BPP_atm_uni_subset_BPP_atm_unary
#print axioms BPP_atm_unary_linear_subset_BPP_atm_uni
#print axioms containsImTrueAligned_in_BPP_atm_unary
#print axioms BPP_atm_uni_of_check_indep_of_v
#print axioms P_localFin_subset_BPP_atm_uni_of_check_compiler
#print axioms P_localFin_atm_subset_BPP_atm_uni_of_check_compiler

end QC.BPPAtm
