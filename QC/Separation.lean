/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib.Data.Nat.Pairing
import QC.PTime
import QC.BQPClass
import QC.FactorArith
import QC.PrimeAtom
import QC.ShorEnd
import QC.Choice
import QC.Padding
import QC.PTrivial
import QC.RestrictedNext

/-!
# QC.Separation：分离证明的逻辑骨架、二分归约与 AKS 更正

本文件为"整数分解 ∉ FP ⟹ P ≠ BQP"这一论证建立**逻辑骨架**的 Lean 4 + Mathlib 机检，
并记录 AKS 2002 对"分解判定版 ∈ P"的更正。全部内容在 namespace `QC.Separation`。

## 结论速览（先读这一节）

1. **类与搜索类**：`P_eq_BQP`、`SearchFP R polyComp`、`SearchBQP R`；机检定义展开、
   `P_eq_BQP` 的对称形式、`SearchFP` 对 `polyComp`/`R` 的单调性、唯一解时搜索函数唯一、
   非空洞性。
2. **二分归约**：`Prefix`、`BinaryLang R M`、`binarySearch`；`binarySearch_spec` 机检
   "正确判定前缀谓词 ⇒ 搜索正确"；`BinarySearchReduction` 把计算层（编码、判定器执行、
   二分搜索的复杂度、搜索→判定桥）显式打包；`binary_search_reduces` 由 P 判定器得
   `SearchFP`；`binarySearchReduction_nonvacuous` 机检该结构非空洞。
3. **主定理**：`P_eq_BQP_imp_search_in_FP`（P=BQP 把 BQP 判定换成 P 判定，再用二分归约）；
   `search_not_FP_imp_P_ne_BQP`（逆否）；`factoring_search_not_FP_imp_P_ne_BQP`
   （取 `FactorSearch`，在 `SearchBQP FactorSearch` 与二分归约下，搜索版分解 ∉ FP ⇒
   P≠BQP）。**骨架的唯一未证前提（在忠实模型中）是 `¬ SearchFP FactorSearch polyComp`
   ——搜索版分解 ∉ FP**。
4. **AKS 更正**：`Composite`/`CompositeLang`（分解判定版，见 `HasNontrivialFactor`）；
   `AKSInterface` 为"素性判定在 P"的显式接口；`composite_in_P_aks` 给出
   `InPUniform CompositeLang`；`composite_cannot_separate` 机检判定版不能作分离见证。
   AKS 2002 表明素性判定 ∈ P，故分解的**判定版**在 P 中；"分解 ∉ P"的正确目标只能是
   **搜索版** `FactorSearch ∉ FP`。
5. **框架内分离（引用，已完成）**：`framework_separation` 引用
   `Mp.QChoice.p_F_lt_bqp`（`P_F ⊊ BQP_F_aligned`）；`encoding_relativity_citation`、
   `markerLang_in_P_0_citation` 机检范围限定。框架内分离（MP 受限/对齐域语义）已完成，
   经典分离（忠实 P/BQP 类）未完成，两者不可混同。
6. **当前框架的退化（诚实边界，§6）**：本框架的 `BQPClass.InBQP` 是 top
   （`inBQP_any`），`PTime.InPUniform` 恰是 `StartInvariant`（引用 `PTrivial`），
   于是 `P_eq_BQP` **可被证伪**（`not_P_eq_BQP`），`SearchBQP R` 对一切 `R` 成立
   （`searchBQP_any`），`BinaryLang R M` 无条件在 P 中（`binaryLang_inP_framework`）。
   因此第 3 级的条件定理在当前框架内是空真的；其价值是在忠实模型中它们构成真实归约。
   另外 `SearchFP` 的 `polyComp` 必须是真正的函数可计算性/时间谓词，不能取
   `CBTMPoly.IsPolynomial` 这样的增长界（`searchFP_factorSearch_isPolynomial` 机检了
   取增长界时搜索版分解反而平凡可解）。`¬ SearchFP FactorSearch polyComp`（搜索版分解
   ∉ FP）在当前框架中仍未被证明，且 `SearchBQP`/`InBQP`/`InPUniform` 的退化使经典分离
   不能由本文件直接得出。

## 分级内容（对应任务）

- 第 1 级：`P_eq_BQP`、`p_eq_bqp_iff`、`P_eq_BQP_symm`、`P_eq_BQP_iff_set_eq`、
  `P_eq_BQP.inP_of_inBQP`/`inBQP_of_inP`；`SearchFP`、`searchFP_iff`、`SearchFP.mono_poly`、`SearchFP_mono`、
  `SearchFP_eq_of_unique`、`SearchFP_eq_of_unique_fun`、`SearchFP_unique`、
  `SearchFP_unique_fun`、`SearchFP_nonvacuous`、`SearchFP_nonvacuous_poly`；
  `SearchBQP`、`searchBQPWith_iff`、`searchBQP_any`、
  `searchBQP_factorSearch`。
- 第 2 级：编码 `wordToNat`/`natToWord`/`pairWord`/`decodePair`；`Prefix`、`prefix_mono`、
  `BinaryLang`、`binaryLang_pairWord`；`binarySearch`、`binarySearch_spec`、
  `binarySearch_le_bound`；`binary_search_of_decider`；`BinarySearchReduction`、
  `binary_search_reduces`、`binarySearchReduction_nonvacuous`。
- 第 3 级：`P_eq_BQP_imp_search_in_FP`、`search_not_FP_imp_P_ne_BQP`、
  `search_not_FP_all_imp_P_ne_BQP`、`factoring_search_not_FP_imp_P_ne_BQP`
  （及 `_canonical`）。
- 第 4 级：`Composite`、`CompositeLang`、`compositeLang_eq_restrictedFactorLang`、
  `compositeLang_ne_binaryLang_factorSearch`、`composite_iff_not_prime`、
  `composite_iff_two_le_and_not_prime`、`PrimeLang`、`AKSInterface`、
  `composite_in_P_aks`、`composite_in_P`、`composite_cannot_separate`、
  `composite_not_separation_witness`、`aks_correction_summary`；以及
  `PrimeAtom`/`FactorArith` 引用（`aks_verifies_only_citation`、
  `aksSelection_decides_primes_citation`、`selection_necessary_citation`、
  `factoring_iff_selection_citation`、`factorSearch_spf_solution`、`spf_min_citation`、
  `shor_end_to_end_citation`）。
- 第 5 级：`framework_separation`、`p_F_lt_bqp_citation`、`framework_p_F_ne_bqp_F`、
  `framework_bqp_not_subset_P_F`、`encoding_relativity_citation`、
  `markerLang_in_P_0_citation`、`framework_separation_scope`。
- 第 6 级（诚实边界）：`startInvariant_iff_inPUniform`、
  `P_eq_BQP_imp_all_startInvariant`、`not_P_eq_BQP`、`SearchFP_any`、
  `SearchFP_isPolynomial_of_bounded`、`searchFP_factorSearch_isPolynomial`、
  `searchFP_factorSearch_top`、`startInvariant_binaryLang`、
  `binaryLang_inP_framework`、`framework_degeneracy`。

## 接口核对（`#check` 结果摘要）

- `QC.PTime.InPUniform : (Decision.Word → Prop) → Prop`；
  `QC.BQPClass.InBQP : (Decision.Word → Prop) → Prop`；`Decision.Word = List Bool`。
- `QC.Restricted.wordToNat : Decision.Word → ℕ`（复用）；`QC.Restricted.FactorLang`
  就是 `Fun w => HasNontrivialFactor (wordToNat w)`，本文件的 `CompositeLang` 与之相等。
- `Mp.QChoice.p_F_lt_bqp : Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧
  ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F)`。注意 `P_F` 的完整名是 `Mp.P_F`
  （`Mp.QChoice.P_F` 不存在）。
- `QC.PrimeAtom.aksVerifiesOnly` 不存在；实际为结构
  `QC.PrimeAtom.AKSVerifiesOnly` 与定理 `QC.PrimeAtom.aks_verifies_only`。
- `QC.PrimeAtom.selection_necessary`、`QC.PrimeAtom.aksSelection_decides_primes`、
  `QC.FactorArith.factoring_iff_selection`、`QC.FactorArith.spf_prime/spf_dvd/spf_min`
  均已核对并在第 4 级引用。
- `QC.Padding.markerLang_in_P_0 : QC.Padding.IsP_0 QC.Padding.MarkerLang`；
  `QC.KappaEncoding.encoding_relativity` 给出相对/全局最小 κ 的四分量结论。
- `QC.ShorEnd.HasNontrivialFactor N := ∃ d, 1 < d ∧ d < N ∧ d ∣ N`；
  `QC.ShorEnd.end_to_end` 的结论含 `HasNontrivialFactor (p*q)`（本文件不重复 Shor 端到端
  机检，只引用其语言层谓词与算术归约）。

## 关于 AKS 与"分离目标"的说明

- **AKS 2002**：素性判定在多项式时间内可完成（确定性）。因此"`N` 是否合数/有非平凡因子"
  这一**判定版**也在 P 中（取补；`N ∈ {0,1}` 的例外由 `SmallLang` 吸收）。
  `CompositeLang` 正是这个判定版；`composite_in_P_aks` 机检了它。
- 因此 `¬ PTime.InPUniform CompositeLang` 是一个**假**的分离目标；`composite_cannot_separate`
  说明它不能作为 `BQP \ P` 的见证。
- 分离目标应改为**搜索版**：给定 `N`，输出一个非平凡因子 `p`；形式化为
  `SearchFP FactorSearch polyComp`。在忠实模型中，唯一未证前提是
  `¬ SearchFP FactorSearch polyComp`；结合 `SearchBQP FactorSearch`（Shor）与二分归约，
  它蕴含 `¬ P_eq_BQP`（`factoring_search_not_FP_imp_P_ne_BQP`）。
- **注意**：`CompositeLang ∈ P` 本身**不**给出 `FactorSearch` 的搜索算法；判定版与搜索版
  是不同的计算任务（`CompositeLang` 判定的是"是否存在因子"，而 `BinaryLang FactorSearch M`
  判定的是前缀存在性"是否存在 `p ≤ m` 的因子"）。二分归约需要的正是后者。

## 诚实边界（重要）

1. **`P_eq_BQP` 在当前框架内已被证伪**：`inBQP_any`（`InBQP` 是 top）+
   `PTrivial.not_inPUniform_singleton_nil`（`{[]} ∉ InPUniform`）给出 `not_P_eq_BQP`。
   故第 3 级条件定理是空真的；它们作为"归约骨架"在忠实模型中才有非平凡内容。
2. **`InPUniform` 退化**：由 `PTrivial.startInvariant_iff_InPUniform`，
   `InPUniform L ↔ StartInvariant L`；任何 `wordToNat`-拉回语言（包括 `CompositeLang`、
   `BinaryLang R M`、`PrimeLang`）都自动在 P 中。因此 `AKSInterface` 当前也可证
   （`aksInterface_framework`），`composite_in_P` 无条件成立。**这不是 AKS 的证明**，
   而是当前 P 定义（`next` 任意 + 有损编码）的后果。
3. **`InBQP` 与 `SearchBQP` 是抽象过近似**：`InBQP` 的验证器 `V` 无计算约束且可取 `n=0`，
   故 `InBQP` 是 top；`SearchBQP` 的输出选择函数 `out` 同样无约束，故 `searchBQP_any`
   对所有 `R` 成立。它们只承载接口，不表示真实量子算法。
4. **`SearchFP` 的 `polyComp` 必须是函数可计算性/时间谓词**：若取增长界
   `CBTMPoly.IsPolynomial`，则对任何有解上界 `M` 的搜索问题（包括 `FactorSearch`，
   `M N = N`）`SearchFP` 自动成立（`SearchFP_isPolynomial_of_bounded`、
   `searchFP_factorSearch_isPolynomial`）。因此 `¬ SearchFP FactorSearch IsPolynomial`
   为假；"搜索版分解 ∉ FP"中的 FP 必须解释为真正的多项式时间可计算性（本工程未形式化
   函数级计算模型；`QC.CanonicalSelection.any_function_computable_in_one_step` 表明
   机器模型还会退化）。
5. **二分归约的计算内容未形式化**：`BinarySearchReduction` 显式包含
   `decide_of_P`（由 P 判定器构造多项式时间预言机）、`extract_poly`（二分搜索的复杂度
   分析）、`search_to_binary`（搜索→判定桥）。纯逻辑正确性由 `binarySearch_spec` 机检；
   其余字段是显式假设，不能当作已证定理。`binary_search_reduces` 的结论依赖它们。
6. **框架内分离与经典分离不可混同**：`Mp.QChoice.p_F_lt_bqp` 是 MP 框架
   （`Mp.P_F`/`BQP_F_aligned`，磁带/受限域语义）内的严格包含；`QC.PTime.InPUniform`/
   `QC.BQPClass.InBQP` 是本工程 `Decision`/`CBTM` 语义；二者定义不同。
   `markerLang_in_P_0` 表明旧标记见证在受限域上为空、不能传递经典分离；
   `encoding_relativity` 表明相对 κ 下界依赖编码。框架内分离已完成；经典分离
   （忠实 P/BQP）未完成。
7. **`aksVerifiesOnly` 名字**：任务提示中的 `aksVerifiesOnly` 在本工程中不存在；
   实际为结构 `QC.PrimeAtom.AKSVerifiesOnly` 与定理 `QC.PrimeAtom.aks_verifies_only`，
   本文件以 `aks_verifies_only_citation` 引用。
8. **不使用占位证明、原生判定或自造公理**；文件末 `#print axioms` 审计。

## 文件结构

§0 编码；§1 类、搜索类与基础引理；§2 二分归约；§3 主定理；§4 AKS 更正与接口引用；
§5 框架内分离引用；§6 诚实边界；§7 公理审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC
namespace Separation

open QC.Decision
open QC.Restricted

/-! ## 0. Encoding -/

/-- `wordToNat` 的求和表示：它是全部为 `true` 的位权之和。 -/
theorem wordToNat_eq_sum (w : QC.Decision.Word) :
    QC.Restricted.wordToNat w =
      ∑ i ∈ Finset.range w.length, (if w.getD i false then 2 ^ i else 0) := by
  induction w with
  | nil => simp [QC.Restricted.wordToNat]
  | cons b t ih =>
      rw [QC.Restricted.wordToNat]
      rw [List.length_cons, Finset.sum_range_succ']
      have h0 : (if (b :: t).getD 0 false then 2 ^ 0 else 0) =
          (if b then 1 else 0) := by
        simp
      have hshift :
          ∑ k ∈ Finset.range t.length,
              (if (b :: t).getD (k + 1) false then 2 ^ (k + 1) else 0) =
            2 * ∑ k ∈ Finset.range t.length, (if t.getD k false then 2 ^ k else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hget : (b :: t).getD (k + 1) false = t.getD k false := by
          simp
        rw [hget, pow_succ]
        split_ifs <;> ring
      rw [hshift, h0, ih]
      ring

/-- `wordToNat` 只依赖逐位 `getD`。 -/
theorem wordToNat_eq_of_getD_eq {w w' : QC.Decision.Word}
    (h : ∀ i : ℕ, w.getD i false = w'.getD i false) :
    QC.Restricted.wordToNat w = QC.Restricted.wordToNat w' := by
  rw [wordToNat_eq_sum, wordToNat_eq_sum]
  let N := max w.length w'.length
  have hw :
      ∑ i ∈ Finset.range w.length, (if w.getD i false then 2 ^ i else 0) =
        ∑ i ∈ Finset.range N, (if w.getD i false then 2 ^ i else 0) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
    intro i hi hni
    have hge : w.length ≤ i := by
      by_contra hlt
      exact hni (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
    rw [List.getD_eq_default w false hge]
    simp
  have hw' :
      ∑ i ∈ Finset.range w'.length, (if w'.getD i false then 2 ^ i else 0) =
        ∑ i ∈ Finset.range N, (if w'.getD i false then 2 ^ i else 0) := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
    intro i hi hni
    have hge : w'.length ≤ i := by
      by_contra hlt
      exact hni (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
    rw [List.getD_eq_default w' false hge]
    simp
  rw [hw, hw']
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i]

/-- `wordToNat` 在 `Decision.start` 的纤维上常值。 -/
theorem wordToNat_eq_of_start_eq {w w' : QC.Decision.Word}
    (h : QC.Decision.start w = QC.Decision.start w') :
    QC.Restricted.wordToNat w = QC.Restricted.wordToNat w' := by
  have he : QC.Decision.encode w = QC.Decision.encode w' :=
    (PTrivial.start_eq_iff_encode w w').mp h
  exact wordToNat_eq_of_getD_eq (PTrivial.getD_eq_of_encode_eq he)

/-- 自然数的低位在前二进制词编码（`wordToNat` 的右逆）。 -/
def natToWord : ℕ → Decision.Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToWord ((n + 1) / 2)

/-- `natToWord` 是 `wordToNat` 的右逆。 -/
theorem wordToNat_natToWord (N : ℕ) : wordToNat (natToWord N) = N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
      cases N with
      | zero => simp [natToWord, wordToNat]
      | succ n =>
          rw [natToWord, wordToNat]
          have hlt : (n + 1) / 2 < n + 1 :=
            Nat.div_lt_self (by omega) (by norm_num)
          rw [ih ((n + 1) / 2) hlt]
          rcases Nat.mod_two_eq_zero_or_one (n + 1) with h | h
          · have hb : ((n + 1) % 2 == 1) = false := by simp [h]
            simp [hb]
            have hdm := Nat.div_add_mod (n + 1) 2
            omega
          · have hb : ((n + 1) % 2 == 1) = true := by simp [h]
            simp [hb]
            have hdm := Nat.div_add_mod (n + 1) 2
            omega

/-- 把有序对 `(N, m)` 编码成输入词：先 `Nat.pair`，再低位在前二进制。 -/
def pairWord (N m : ℕ) : Decision.Word := natToWord (Nat.pair N m)

/-- 输入词解码成有序对 `(N, m)`。 -/
def decodePair (w : Decision.Word) : ℕ × ℕ := Nat.unpair (wordToNat w)

/-- 编码/解码往返。 -/
theorem decodePair_pairWord (N m : ℕ) : decodePair (pairWord N m) = (N, m) := by
  simp [decodePair, pairWord, wordToNat_natToWord, Nat.unpair_pair]

/-! ## 1. Classes, search classes, and basic lemmas -/

/-- **`P_eq_BQP`**：框架内 `PTime.InPUniform` 与 `BQPClass.InBQP` 作为语言谓词相等。 -/
def P_eq_BQP : Prop :=
  ∀ L : QC.Decision.Word → Prop, QC.PTime.InPUniform L ↔ QC.BQPClass.InBQP L

/-- `P_eq_BQP` 的定义展开。 -/
theorem p_eq_bqp_iff :
    P_eq_BQP ↔
      ∀ L : QC.Decision.Word → Prop, QC.PTime.InPUniform L ↔ QC.BQPClass.InBQP L :=
  Iff.rfl

/-- **对称形式**：`P_eq_BQP` 等价于反向逐语言等价。 -/
theorem P_eq_BQP_symm :
    P_eq_BQP ↔
      ∀ L : QC.Decision.Word → Prop, QC.BQPClass.InBQP L ↔ QC.PTime.InPUniform L :=
  ⟨fun h L => (h L).symm, fun h L => (h L).symm⟩

/-- **类等式形式**：`P_eq_BQP` 等价于两个语言类（作为 `Set`）相等。 -/
theorem P_eq_BQP_iff_set_eq :
    P_eq_BQP ↔
      ({L : QC.Decision.Word → Prop | QC.PTime.InPUniform L} =
        {L : QC.Decision.Word → Prop | QC.BQPClass.InBQP L}) := by
  constructor
  · intro h
    exact Set.ext (fun L => h L)
  · intro h L
    exact Set.ext_iff.mp h L

/-- 从 `P_eq_BQP` 与 `BQP` 判定推出 `P` 判定。 -/
theorem P_eq_BQP.inP_of_inBQP (h : P_eq_BQP) {L : QC.Decision.Word → Prop}
    (hL : QC.BQPClass.InBQP L) : QC.PTime.InPUniform L :=
  (h L).mpr hL

/-- 从 `P_eq_BQP` 与 `P` 判定推出 `BQP` 判定。 -/
theorem P_eq_BQP.inBQP_of_inP (h : P_eq_BQP) {L : QC.Decision.Word → Prop}
    (hL : QC.PTime.InPUniform L) : QC.BQPClass.InBQP L :=
  (h L).mp hL

/-- **`SearchFP R polyComp`**：搜索问题 `R` 有解函数 `f`，且 `f` 满足抽象函数复杂度谓词
`polyComp`。`R N p` 解释为"`p` 是 `N` 的解"；只在 `N` 有解时要求 `f N` 是解。 -/
def SearchFP (R : ℕ → ℕ → Prop) (polyComp : (ℕ → ℕ) → Prop) : Prop :=
  ∃ f : ℕ → ℕ, polyComp f ∧ ∀ N, (∃ p, R N p) → R N (f N)

/-- `SearchFP` 的定义展开。 -/
theorem searchFP_iff (R : ℕ → ℕ → Prop) (polyComp : (ℕ → ℕ) → Prop) :
    SearchFP R polyComp ↔
      ∃ f : ℕ → ℕ, polyComp f ∧ ∀ N, (∃ p, R N p) → R N (f N) :=
  Iff.rfl

/-- **`SearchFP` 对复杂度谓词的单调性**：若 `polyComp ⊆ polyComp'`，则搜索在 `polyComp`
中可解蕴含在 `polyComp'` 中可解。 -/
theorem SearchFP.mono_poly {R : ℕ → ℕ → Prop} {polyComp polyComp' : (ℕ → ℕ) → Prop}
    (hmono : ∀ f : ℕ → ℕ, polyComp f → polyComp' f)
    (h : SearchFP R polyComp) : SearchFP R polyComp' := by
  obtain ⟨f, hf, hsol⟩ := h
  exact ⟨f, hmono f hf, hsol⟩

/-- **`SearchFP` 对搜索关系的单调性**：若 `R ⊆ R'` 且 `R'` 的每个可解输入也可被 `R` 解，
则 `SearchFP R` 蕴含 `SearchFP R'`。 -/
theorem SearchFP_mono {R R' : ℕ → ℕ → Prop} {polyComp : (ℕ → ℕ) → Prop}
    (hsub : ∀ N p, R N p → R' N p)
    (hpre : ∀ N, (∃ p, R' N p) → (∃ p, R N p))
    (h : SearchFP R polyComp) : SearchFP R' polyComp := by
  obtain ⟨f, hf, hsol⟩ := h
  refine ⟨f, hf, fun N hN => hsub N (f N) (hsol N (hpre N hN))⟩

/-- **解唯一性**：若 `R N` 至多一个解，则任意两个 `SearchFP` 见证在可解输入上相等。 -/
theorem SearchFP_eq_of_unique {R : ℕ → ℕ → Prop} {polyComp : (ℕ → ℕ) → Prop}
    {f g : ℕ → ℕ}
    (hf : polyComp f ∧ ∀ N, (∃ p, R N p) → R N (f N))
    (hg : polyComp g ∧ ∀ N, (∃ p, R N p) → R N (g N))
    (huniq : ∀ N p q : ℕ, R N p → R N q → p = q) :
    ∀ N : ℕ, (∃ p, R N p) → f N = g N := by
  intro N hN
  exact huniq N (f N) (g N) (hf.2 N hN) (hg.2 N hN)

/-- 若 `R` 有唯一解函数 `s`，则任何 `SearchFP` 见证都在可解输入上等于 `s`。 -/
theorem SearchFP_eq_of_unique_fun {R : ℕ → ℕ → Prop} {s : ℕ → ℕ}
    (huniq : ∀ N p q : ℕ, R N p → R N q → p = q)
    (hs : ∀ N, (∃ p, R N p) → R N (s N))
    {f : ℕ → ℕ} (hf : ∀ N, (∃ p, R N p) → R N (f N)) :
    ∀ N : ℕ, (∃ p, R N p) → f N = s N := by
  intro N hN
  exact huniq N (f N) (s N) (hf N hN) (hs N hN)

/-- **唯一解 ⇒ 搜索函数唯一**（全定义域版本）：若 `R N` 对每个 `N` 都有唯一解，则任意
两个 `SearchFP` 见证作为函数相等。 -/
theorem SearchFP_unique {R : ℕ → ℕ → Prop} {polyComp : (ℕ → ℕ) → Prop}
    {f g : ℕ → ℕ}
    (hf : polyComp f ∧ ∀ N, (∃ p, R N p) → R N (f N))
    (hg : polyComp g ∧ ∀ N, (∃ p, R N p) → R N (g N))
    (huniq : ∀ N p q : ℕ, R N p → R N q → p = q)
    (htotal : ∀ N : ℕ, ∃ p, R N p) : f = g :=
  funext (fun N => SearchFP_eq_of_unique hf hg huniq N (htotal N))

/-- **唯一解函数 ⇒ 搜索函数等于它**（全定义域版本）。 -/
theorem SearchFP_unique_fun {R : ℕ → ℕ → Prop} {s : ℕ → ℕ}
    (huniq : ∀ N p q : ℕ, R N p → R N q → p = q)
    (hs : ∀ N, (∃ p, R N p) → R N (s N))
    {f : ℕ → ℕ} (hf : ∀ N, (∃ p, R N p) → R N (f N))
    (htotal : ∀ N : ℕ, ∃ p, R N p) : f = s :=
  funext (fun N => SearchFP_eq_of_unique_fun huniq hs hf N (htotal N))

/-- 多项式恒等函数（用于 `SearchFP` 的非空洞性检查）。 -/
theorem isPolynomial_id : QC.CBTMPoly.IsPolynomial (fun n : ℕ => n) := by
  refine ⟨1, 1, fun n => ?_⟩
  rw [Nat.pow_one, Nat.one_mul]
  change n ≤ n + 1
  omega

/-- **`SearchFP` 非空洞（最弱复杂度谓词）**：恒等搜索 `p = N` 在"任意函数"类中可解。 -/
theorem SearchFP_nonvacuous :
    SearchFP (fun N p : ℕ => p = N) (fun _ : ℕ → ℕ => True) :=
  ⟨fun N => N, trivial, fun N _ => rfl⟩

/-- **`SearchFP` 非空洞（多项式增长版）**：恒等搜索在 `CBTMPoly.IsPolynomial` 下可解。 -/
theorem SearchFP_nonvacuous_poly :
    SearchFP (fun N p : ℕ => p = N) QC.CBTMPoly.IsPolynomial :=
  ⟨fun N => N, isPolynomial_id, fun N _ => rfl⟩

/-- **参数化搜索版 BQP 接口**：给定函数复杂度谓词 `BQPSearch`（解释为"函数 `f` 可由
BQP 搜索算法计算"），`SearchBQPWith BQPSearch R` 表示搜索问题 `R` 在该模型下可解。
它按定义就是 `SearchFP R BQPSearch`；本文件的具体 `SearchBQP` 是取一次选择模型的实例。 -/
def SearchBQPWith (BQPSearch : (ℕ → ℕ) → Prop) (R : ℕ → ℕ → Prop) : Prop :=
  SearchFP R BQPSearch

/-- `SearchBQPWith` 的定义展开：它就是 `SearchFP`。 -/
theorem searchBQPWith_iff (BQPSearch : (ℕ → ℕ) → Prop) (R : ℕ → ℕ → Prop) :
    SearchBQPWith BQPSearch R ↔ SearchFP R BQPSearch :=
  Iff.rfl

/-- **`SearchBQP R`**：搜索问题 `R` 的**搜索版**在 BQP 中（抽象一次选择模型）。

数据：层数 `n`、多项式时间界 `time`、输出选择函数 `out : ℕ → Fin (2^n) → ℕ`，以及对
每个有解输入 `N`，至少 `2/3` 的选项输出 `R`-解。

诚实边界：与 `BQPClass.InBQP` 的验证器 `V` 一样，`out` 与 `time` 都**没有**计算复杂度
约束；故这是对 BQP 搜索的抽象过近似。非空洞性见 `searchBQP_any`（每个搜索问题都满足此
定义），因此它只承载"搜索版 BQP"接口，不声称刻画真实量子搜索算法。 -/
def SearchBQP (R : ℕ → ℕ → Prop) : Prop :=
  ∃ (n : ℕ) (time : ℕ → ℕ) (out : ℕ → Fin (2 ^ n) → ℕ),
    QC.CBTMPoly.IsPolynomial time ∧
      ∀ N : ℕ, (∃ p, R N p) →
        2 * 2 ^ n ≤ 3 * Nat.card {v : Fin (2 ^ n) // R N (out N v)}

/-- **抽象模型中每个搜索问题都在 `SearchBQP` 中**：取 `n = 0`（唯一选项）与
`out N _ = Classical.choose`。这与 `inBQP_any`（`InBQP` 是 top）同源，是模型退化的
诚实记录，不是真实量子搜索定理。 -/
theorem searchBQP_any (R : ℕ → ℕ → Prop) : SearchBQP R := by
  classical
  let out : ℕ → Fin (2 ^ 0) → ℕ := fun N _ =>
    if h : ∃ p, R N p then Classical.choose h else 0
  refine ⟨0, fun _ => 0, out, QC.CBTMPoly.isPolynomial_const 0, ?_⟩
  intro N hN
  have hout : R N (out N 0) := by
    dsimp [out]
    rw [dif_pos hN]
    exact Classical.choose_spec hN
  have huniq : ∀ k : Fin (2 ^ 0), k = 0 := by
    intro k
    apply Fin.ext
    have hlt := k.isLt
    norm_num at hlt
    omega
  have hcard : Nat.card {v : Fin (2 ^ 0) // R N (out N v)} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨0, hout⟩⟩⟩
    exact Subtype.ext (by rw [huniq a.1, huniq b.1])
  rw [hcard]
  norm_num

/-- 分解搜索关系：`p` 是 `N` 的非平凡真因子。 -/
def FactorSearch (N p : ℕ) : Prop := 1 < p ∧ p < N ∧ p ∣ N

/-- `FactorSearch` 的存在性与 `ShorEnd.HasNontrivialFactor` 是同一命题。 -/
theorem factorSearch_iff_hasNontrivialFactor (N : ℕ) :
    (∃ p, FactorSearch N p) ↔ QC.ShorEnd.HasNontrivialFactor N :=
  Iff.rfl

/-- `SearchBQP FactorSearch`（Shor 侧接口）在抽象模型中可证；作为假设保留以记录逻辑依赖。 -/
theorem searchBQP_factorSearch : SearchBQP FactorSearch :=
  searchBQP_any FactorSearch

/-- **框架内 `InBQP` 是 top**：验证器 `V` 不受计算约束且可取 `n = 0`，所以任意语言
都在 `InBQP` 中（`V w _ = decide (L w)`）。与 `BQPClass` 的抽象过近似一致。 -/
theorem inBQP_any (L : QC.Decision.Word → Prop) : QC.BQPClass.InBQP L := by
  classical
  refine ⟨0, fun _ => 0, QC.CBTMPoly.isPolynomial_const 0, ?_⟩
  refine ⟨fun w _ => decide (L w), ?_, ?_⟩
  · intro w hw
    have h1 : QC.BQPClass.acceptProb (fun _ : Fin (2 ^ 0) => decide (L w)) = 1 := by
      show QC.Shor.successProb
        (⟨fun _ : Fin (2 ^ 0) => decide (L w)⟩ : QC.Shor.ShorOneChoice 0) = 1
      rw [QC.ShorMinimal.successProb_eq_one_iff]
      intro k
      have hlt := k.isLt
      have hk : k = 0 := Fin.ext (by norm_num at hlt; omega)
      subst hk
      simp [hw]
    rw [h1]
    norm_num
  · intro w hw
    have h0 : QC.BQPClass.acceptProb (fun _ : Fin (2 ^ 0) => decide (L w)) = 0 := by
      show QC.Shor.successProb
        (⟨fun _ : Fin (2 ^ 0) => decide (L w)⟩ : QC.Shor.ShorOneChoice 0) = 0
      rw [QC.ShorMinimal.successProb_eq_zero_iff_forall_false]
      intro k
      have hlt := k.isLt
      have hk : k = 0 := Fin.ext (by norm_num at hlt; omega)
      subst hk
      simp [hw]
    exact h0

/-! ## 2. Binary search reduction -/

/-- 前缀谓词：`N` 有解 `p ≤ m`。 -/
def Prefix (R : ℕ → ℕ → Prop) (N m : ℕ) : Prop := ∃ p, p ≤ m ∧ R N p

/-- 前缀谓词的定义展开。 -/
theorem prefix_iff (R : ℕ → ℕ → Prop) (N m : ℕ) :
    Prefix R N m ↔ ∃ p, p ≤ m ∧ R N p := Iff.rfl

/-- 前缀谓词对 `m` 单调。 -/
theorem prefix_mono {R : ℕ → ℕ → Prop} {N m m' : ℕ}
    (h : Prefix R N m) (hmm : m ≤ m') : Prefix R N m' := by
  obtain ⟨p, hpm, hpR⟩ := h
  exact ⟨p, le_trans hpm hmm, hpR⟩

/-- 任一解都给出前缀谓词。 -/
theorem prefix_of_solution {R : ℕ → ℕ → Prop} {N p : ℕ} (h : R N p) : Prefix R N p :=
  ⟨p, le_rfl, h⟩

/-- **二分搜索用的判定语言**：输入词编码 `(N, m)`；判定
`m ≤ M N` 且 `∃ p ≤ m, R N p`。 -/
def BinaryLang (R : ℕ → ℕ → Prop) (M : ℕ → ℕ) : QC.Decision.Word → Prop :=
  fun w =>
    (decodePair w).2 ≤ M (decodePair w).1 ∧
      Prefix R (decodePair w).1 (decodePair w).2

/-- `BinaryLang` 的定义展开。 -/
theorem binaryLang_iff (R : ℕ → ℕ → Prop) (M : ℕ → ℕ) (w : QC.Decision.Word) :
    BinaryLang R M w ↔
      (decodePair w).2 ≤ M (decodePair w).1 ∧
        Prefix R (decodePair w).1 (decodePair w).2 :=
  Iff.rfl

/-- 在编码词 `pairWord N m` 上，`BinaryLang` 恰是 `m ≤ M N ∧ Prefix R N m`。 -/
theorem binaryLang_pairWord (R : ℕ → ℕ → Prop) (M : ℕ → ℕ) (N m : ℕ) :
    BinaryLang R M (pairWord N m) ↔ m ≤ M N ∧ Prefix R N m := by
  simp [BinaryLang, decodePair_pairWord]

/-- **二分搜索的提取函数**：给定布尔预言机 `D`，返回最小的使 `D N m = true` 的 `m`
（不存在时为 `0`）。 -/
noncomputable def binarySearch (D : ℕ → ℕ → Bool) (N : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, D N m = true then Nat.find h else 0

/-- **二分搜索正确性（纯逻辑部分）**：若 `D` 正确判定带界的 `BinaryLang`（即
`D N m = true ↔ m ≤ M N ∧ Prefix R N m`），`M` 是 `R N` 所有解的上界，且 `R N` 有解，
则 `binarySearch D N` 是 `R N` 的解。 -/
theorem binarySearch_spec {R : ℕ → ℕ → Prop} {M : ℕ → ℕ} {D : ℕ → ℕ → Bool}
    (hD : ∀ N m : ℕ, D N m = true ↔ (m ≤ M N ∧ Prefix R N m))
    (hbound : ∀ N p : ℕ, R N p → p ≤ M N)
    {N : ℕ} (h : ∃ p, R N p) : R N (binarySearch D N) := by
  have hN : Prefix R N (M N) := by
    obtain ⟨p, hp⟩ := h
    exact ⟨p, hbound N p hp, hp⟩
  have hpre : ∃ m, D N m = true :=
    ⟨M N, (hD N (M N)).mpr ⟨le_rfl, hN⟩⟩
  have hb : binarySearch D N = Nat.find hpre := by
    unfold binarySearch
    exact dif_pos hpre
  rw [hb]
  have hspec : D N (Nat.find hpre) = true := Nat.find_spec hpre
  have hfind_le : Nat.find hpre ≤ M N :=
    Nat.find_min' hpre ((hD N (M N)).mpr ⟨le_rfl, hN⟩)
  have hpref : Prefix R N (Nat.find hpre) :=
    ((hD N (Nat.find hpre)).mp hspec).2
  obtain ⟨p, hpm, hpR⟩ := hpref
  have hpeq : p = Nat.find hpre := by
    by_contra hne
    have hlt : p < Nat.find hpre := lt_of_le_of_ne hpm hne
    have hDp : D N p = true :=
      (hD N p).mpr ⟨le_trans (le_of_lt hlt) hfind_le, ⟨p, le_rfl, hpR⟩⟩
    exact (Nat.find_min hpre hlt) hDp
  rwa [← hpeq]

/-- **二分搜索的输出不超过上界**：在上述假设下，`binarySearch D N ≤ M N` 对所有 `N`
成立（无解时取 `0`）。 -/
theorem binarySearch_le_bound {R : ℕ → ℕ → Prop} {M : ℕ → ℕ} {D : ℕ → ℕ → Bool}
    (hD : ∀ N m : ℕ, D N m = true ↔ (m ≤ M N ∧ Prefix R N m))
    (hbound : ∀ N p : ℕ, R N p → p ≤ M N) :
    ∀ N : ℕ, binarySearch D N ≤ M N := by
  intro N
  by_cases h : ∃ p, R N p
  · have hN : Prefix R N (M N) := by
      obtain ⟨p, hp⟩ := h
      exact ⟨p, hbound N p hp, hp⟩
    have hpre : ∃ m, D N m = true :=
      ⟨M N, (hD N (M N)).mpr ⟨le_rfl, hN⟩⟩
    unfold binarySearch
    rw [dif_pos hpre]
    exact Nat.find_min' hpre ((hD N (M N)).mpr ⟨le_rfl, hN⟩)
  · have hfalse : ¬ ∃ m, D N m = true := by
      rintro ⟨m, hm⟩
      obtain ⟨_, hpref⟩ := (hD N m).mp hm
      obtain ⟨p, _, hpR⟩ := hpref
      exact h ⟨p, hpR⟩
    unfold binarySearch
    rw [dif_neg hfalse]
    exact Nat.zero_le _

/-- **显式二分归约假设**：把"由 `BinaryLang R M` 的判定器构造多项式时间搜索函数"的
计算内容显式打包。纯逻辑部分（`binarySearch_spec`）已机检；以下字段是本工程没有形式化
的计算层：

* `decide_of_P`：从 `InPUniform (BinaryLang R M)` 得到正确且具有多项式时间界 `t` 的
  布尔预言机 `D`（编码/解码、机器执行时间的抽取）；
* `extract_poly`：二分搜索的查询次数与运行时间分析——若判定器运行时间多项式，则搜索
  函数多项式；
* `search_to_binary`：搜索版 BQP 算法给出 `BinaryLang R M` 的 BQP 判定器（搜索到判定的
  桥；在 `InBQP` 为 top 的当前框架中它由 `inBQP_any` 自动成立）。

这里的 `polyComp` 是**抽象的函数复杂度谓词**（不是 `CBTMPoly.IsPolynomial` 那样的增长
界；后者对搜索函数的"可计算性"不适用，见文件末诚实边界）。 -/
structure BinarySearchReduction (R : ℕ → ℕ → Prop) (M : ℕ → ℕ)
    (polyComp : (ℕ → ℕ) → Prop) : Prop where
  /-- 上界族 `M` 被 `polyComp` 接受 -/
  bound_poly : polyComp M
  /-- `M N` 是 `R N` 全体解的上界 -/
  hbound : ∀ N p : ℕ, R N p → p ≤ M N
  /-- 由 `BinaryLang R M` 的 P 判定器提取多项式时间布尔预言机 -/
  decide_of_P : QC.PTime.InPUniform (BinaryLang R M) →
    ∃ (D : ℕ → ℕ → Bool) (t : ℕ → ℕ),
      (∀ N m : ℕ, D N m = true ↔ (m ≤ M N ∧ Prefix R N m)) ∧ polyComp t
  /-- 二分搜索的复杂度转移 -/
  extract_poly : ∀ (D : ℕ → ℕ → Bool) (t : ℕ → ℕ),
    (∀ N m : ℕ, D N m = true ↔ (m ≤ M N ∧ Prefix R N m)) →
    polyComp t → polyComp (fun N => binarySearch D N)
  /-- 搜索版 BQP ⇒ 前缀判定语言的 BQP 判定器 -/
  search_to_binary : SearchBQP R → QC.BQPClass.InBQP (BinaryLang R M)

/-- **纯逻辑二分归约（给定判定器数据）**：若 `D` 正确判定带界前缀谓词且其运行时间界
`t` 属于 `polyComp`，`M` 是解的上界，且二分搜索的输出 `fun N => binarySearch D N` 属于
`polyComp`，则 `SearchFP R polyComp`。这里没有 `InPUniform`/`P=BQP`，只是把逻辑与复杂度
假设分开，便于审查。 -/
theorem binary_search_of_decider (R : ℕ → ℕ → Prop) (M : ℕ → ℕ)
    (polyComp : (ℕ → ℕ) → Prop) (D : ℕ → ℕ → Bool) (t : ℕ → ℕ)
    (hD : ∀ N m : ℕ, D N m = true ↔ (m ≤ M N ∧ Prefix R N m))
    (ht : polyComp t)
    (hbound : ∀ N p : ℕ, R N p → p ≤ M N)
    (hext : polyComp (fun N => binarySearch D N)) :
    SearchFP R polyComp :=
  ⟨fun N => binarySearch D N, hext, fun N hN => binarySearch_spec hD hbound hN⟩

/-- **`binary_search_reduces`**：若二分归约假设成立，且 `BinaryLang R M` 有确定性
多项式判定器，则 `SearchFP R polyComp`。

证明：由 `decide_of_P` 得到布尔预言机 `D`；`binarySearch_spec` 给出其正确性，
`extract_poly` 给出多项式复杂度；合起来即 `SearchFP`。 -/
theorem binary_search_reduces (R : ℕ → ℕ → Prop) (M : ℕ → ℕ)
    (polyComp : (ℕ → ℕ) → Prop) (hred : BinarySearchReduction R M polyComp)
    (horacle : QC.PTime.InPUniform (BinaryLang R M)) :
    SearchFP R polyComp := by
  obtain ⟨D, t, hD, ht⟩ := hred.decide_of_P horacle
  refine ⟨fun N => binarySearch D N, hred.extract_poly D t hD ht, ?_⟩
  intro N hN
  exact binarySearch_spec hD hred.hbound hN

/-- **`BinarySearchReduction` 非空洞性**：取 `R N p := (p = N)`、`M N := N`、
`polyComp := fun _ => True`，其余字段均可机检。 -/
theorem binarySearchReduction_nonvacuous :
    BinarySearchReduction (fun N p : ℕ => p = N) (fun N => N) (fun _ : ℕ → ℕ => True) where
  bound_poly := trivial
  hbound := by
    intro N p hp
    rw [hp]
  decide_of_P := by
    classical
    intro _
    refine ⟨fun N m => decide (m ≤ (fun N => N) N ∧ Prefix (fun N p : ℕ => p = N) N m),
      fun _ => 0, ?_, trivial⟩
    intro N m
    exact decide_eq_true_iff
  extract_poly := by
    intro _ _ _ _
    trivial
  search_to_binary := by
    intro _
    exact inBQP_any _

/-! ## 3. Main theorem: `P = BQP` ⇒ search in FP -/

/-- **主定理（条件形式）**：若 `P_eq_BQP`，且 `BinaryLang R M` 有 BQP 判定器，且二分归约
假设成立，则搜索问题 `R` 在 `polyComp` 中有解。

核心两步：(i) `P_eq_BQP` 把 `BinaryLang R M` 的 BQP 判定器换成 P 判定器；
(ii) `binary_search_reduces` 把 P 判定器换成搜索函数。 -/
theorem P_eq_BQP_imp_search_in_FP
    (R : ℕ → ℕ → Prop) (M : ℕ → ℕ) (polyComp : (ℕ → ℕ) → Prop)
    (hEq : P_eq_BQP)
    (hBQP : QC.BQPClass.InBQP (BinaryLang R M))
    (hred : BinarySearchReduction R M polyComp) :
    SearchFP R polyComp :=
  binary_search_reduces R M polyComp hred ((hEq (BinaryLang R M)).mpr hBQP)

/-- **逆否形式（主结论）**：在二分归约假设与 `BinaryLang R M` 的 BQP 判定器下，
若搜索问题 `R` 不在 `polyComp` 中，则 `P_eq_BQP` 不成立。 -/
theorem search_not_FP_imp_P_ne_BQP
    (R : ℕ → ℕ → Prop) (M : ℕ → ℕ) (polyComp : (ℕ → ℕ) → Prop)
    (hred : BinarySearchReduction R M polyComp)
    (hBQP : QC.BQPClass.InBQP (BinaryLang R M))
    (hnot : ¬ SearchFP R polyComp) : ¬ P_eq_BQP :=
  fun hEq => hnot (P_eq_BQP_imp_search_in_FP R M polyComp hEq hBQP hred)

/-- **逆否形式（全搜索版）**：若对**所有**搜索问题 `R`，`SearchBQP R` 都推出
`¬ SearchFP R polyComp`，且所有 `R` 的二分归约假设成立，则 `P_eq_BQP` 不成立。
（取 `R N p := (p = N)` 即可；`SearchBQP` 与 `InBQP` 一侧由抽象模型自动满足。） -/
theorem search_not_FP_all_imp_P_ne_BQP
    (polyComp : (ℕ → ℕ) → Prop)
    (hred : ∀ (R : ℕ → ℕ → Prop) (M : ℕ → ℕ), BinarySearchReduction R M polyComp)
    (hnot : ∀ R : ℕ → ℕ → Prop, SearchBQP R → ¬ SearchFP R polyComp) :
    ¬ P_eq_BQP := by
  intro hEq
  let R : ℕ → ℕ → Prop := fun N p => p = N
  let M : ℕ → ℕ := fun N => N
  have hFP : SearchFP R polyComp :=
    P_eq_BQP_imp_search_in_FP R M polyComp hEq (inBQP_any (BinaryLang R M)) (hred R M)
  exact hnot R (searchBQP_any R) hFP

/-- 分解搜索的自然上界 `M N := N`：任何解 `p` 满足 `p < N`，故 `p ≤ N`。 -/
theorem factorSearch_bound (N p : ℕ) (hp : FactorSearch N p) : p ≤ N :=
  le_of_lt hp.2.1

/-- **`factoring_search_not_FP_imp_P_ne_BQP`**（主结论）：在
`SearchBQP FactorSearch`（Shor 搜索侧）、二分归约假设、以及搜索版分解
`¬ SearchFP FactorSearch polyComp` 之下，`P_eq_BQP` 不成立。

逻辑链：
`P_eq_BQP` + `SearchBQP FactorSearch` ⇒ `InBQP (BinaryLang FactorSearch M)`（搜索→判定桥）
⇒ `InPUniform (BinaryLang FactorSearch M)`（`P_eq_BQP`）
⇒ `SearchFP FactorSearch polyComp`（二分归约）⇒ 与 `hnot` 矛盾。 -/
theorem factoring_search_not_FP_imp_P_ne_BQP
    {M : ℕ → ℕ} {polyComp : (ℕ → ℕ) → Prop}
    (hred : BinarySearchReduction FactorSearch M polyComp)
    (hSearch : SearchBQP FactorSearch)
    (hnot : ¬ SearchFP FactorSearch polyComp) : ¬ P_eq_BQP := by
  intro hEq
  have hBQP : QC.BQPClass.InBQP (BinaryLang FactorSearch M) :=
    hred.search_to_binary hSearch
  have hFP : SearchFP FactorSearch polyComp :=
    P_eq_BQP_imp_search_in_FP FactorSearch M polyComp hEq hBQP hred
  exact hnot hFP

/-- 主结论的自然上界版本：`M N := N`（由 `factorSearch_bound` 自动满足解的上界）。 -/
theorem factoring_search_not_FP_imp_P_ne_BQP_canonical
    {polyComp : (ℕ → ℕ) → Prop}
    (hred : BinarySearchReduction FactorSearch (fun N => N) polyComp)
    (hSearch : SearchBQP FactorSearch)
    (hnot : ¬ SearchFP FactorSearch polyComp) : ¬ P_eq_BQP :=
  factoring_search_not_FP_imp_P_ne_BQP hred hSearch hnot

/-! ## 4. AKS correction: the decision version is in P -/

/-- **合数/非平凡因子谓词（数值版）**：`N` 有非平凡真因子。 -/
def Composite (N : ℕ) : Prop := ∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N

/-- `Composite` 与 `QC.ShorEnd.HasNontrivialFactor` 是同一命题。 -/
theorem composite_iff_hasNontrivialFactor (N : ℕ) :
    Composite N ↔ QC.ShorEnd.HasNontrivialFactor N :=
  Iff.rfl

/-- 合数 ⇔ `2 ≤ N` 且非素数。 -/
theorem composite_iff_not_prime {N : ℕ} (hN : 2 ≤ N) :
    Composite N ↔ ¬ Nat.Prime N := by
  have h := Nat.not_prime_iff_exists_dvd_lt hN
  constructor
  · rintro ⟨d, hd1, hdN, hdvd⟩
    exact h.mpr ⟨d, hdvd, by omega, hdN⟩
  · intro hnp
    obtain ⟨d, hdvd, hd2, hdN⟩ := h.mp hnp
    exact ⟨d, by omega, hdN, hdvd⟩

/-- 合数 ⇔ `2 ≤ N ∧ ¬ Nat.Prime N`（对一切 `N`，包括 `N = 0, 1`）。 -/
theorem composite_iff_two_le_and_not_prime (N : ℕ) :
    Composite N ↔ 2 ≤ N ∧ ¬ Nat.Prime N := by
  constructor
  · rintro ⟨d, hd1, hdN, hdvd⟩
    have hN2 : 2 ≤ N := by omega
    exact ⟨hN2, (composite_iff_not_prime hN2).mp ⟨d, hd1, hdN, hdvd⟩⟩
  · rintro ⟨hN2, hnp⟩
    exact (composite_iff_not_prime hN2).mpr hnp

/-- **`CompositeLang`**：分解的**判定版**（词级）：输入词编码 `N`，判定 `N` 是否有
非平凡真因子。（它是 `QC.Restricted.FactorLang` 的同一语言，见
`compositeLang_eq_restrictedFactorLang`。） -/
def CompositeLang : QC.Decision.Word → Prop := fun w => Composite (wordToNat w)

/-- `CompositeLang` 的语言层展开。 -/
theorem compositeLang_iff_hasNontrivialFactor (w : QC.Decision.Word) :
    CompositeLang w ↔ QC.ShorEnd.HasNontrivialFactor (wordToNat w) :=
  composite_iff_hasNontrivialFactor (wordToNat w)

/-- `CompositeLang` 就是已有的 `QC.Restricted.FactorLang`。 -/
theorem compositeLang_eq_restrictedFactorLang :
    CompositeLang = QC.Restricted.FactorLang := by
  funext w
  exact propext (compositeLang_iff_hasNontrivialFactor w)

/-- **判定版与二分判定语言是不同的语言**：`CompositeLang`（判定"是否存在非平凡因子"）
不等于 `BinaryLang FactorSearch M`（判定"是否存在 `p ≤ m` 的因子"）。

反例：词 `natToWord 6` 的 `wordToNat` 为 `6`，`CompositeLang` 为真（因子 `2`）；但
`decodePair (natToWord 6) = (2, 0)`，故 `BinaryLang FactorSearch M` 要求
`Prefix FactorSearch 2 0`，即存在 `p ≤ 0` 的因子，为假。这说明 AKS 给出的
`CompositeLang ∈ P` 不能直接用于二分归约所需的 `BinaryLang FactorSearch M`。 -/
theorem compositeLang_ne_binaryLang_factorSearch (M : ℕ → ℕ) :
    CompositeLang ≠ BinaryLang FactorSearch M := by
  intro h
  have hcomp : CompositeLang (natToWord 6) := by
    show Composite (wordToNat (natToWord 6))
    rw [wordToNat_natToWord]
    exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  have hbin : BinaryLang FactorSearch M (natToWord 6) := h ▸ hcomp
  have hp20 : Nat.pair 2 0 = 6 := by decide
  have hd : decodePair (natToWord 6) = (2, 0) := by
    simp only [decodePair, wordToNat_natToWord]
    rw [← hp20, Nat.unpair_pair]
  rw [BinaryLang, hd] at hbin
  obtain ⟨_, hpref⟩ := hbin
  unfold Prefix FactorSearch at hpref
  obtain ⟨p, hp0, hp1, _hp2, _hp3⟩ := hpref
  omega

/-- `wordToNat w < 2` 的语言（小输入 `N ∈ {0, 1}`）。 -/
def SmallLang : QC.Decision.Word → Prop := fun w => wordToNat w < 2

/-- 素性判定语言（词级，AKS 的对象）。 -/
def PrimeLang : QC.Decision.Word → Prop := fun w => Nat.Prime (wordToNat w)

/-- "素数或 `N < 2`"语言；它是 `CompositeLang` 的补。 -/
def PrimeOrSmallLang : QC.Decision.Word → Prop := fun w => PrimeLang w ∨ SmallLang w

/-- **AKS 接口（显式假设）**：素性判定在统一 P 类 `PTime.InPUniform` 中（AKS 2002）。 -/
def AKSInterface : Prop := QC.PTime.InPUniform PrimeLang

/-- AKS 接口的定义展开。 -/
theorem aksInterface_iff : AKSInterface ↔ QC.PTime.InPUniform PrimeLang := Iff.rfl

/-- `SmallLang` 在 `start` 纤维上常值（`wordToNat` 在纤维上常值）。 -/
theorem startInvariant_smallLang : QC.PTrivial.StartInvariant SmallLang := by
  intro w w' hs
  unfold SmallLang
  rw [wordToNat_eq_of_start_eq hs]

/-- `PrimeLang` 在 `start` 纤维上常值。 -/
theorem startInvariant_primeLang : QC.PTrivial.StartInvariant PrimeLang := by
  intro w w' hs
  unfold PrimeLang
  rw [wordToNat_eq_of_start_eq hs]

/-- **`InPUniform` 对并封闭（借 `PTrivial` 的刻画）**：若 `L, L' ∈ InPUniform`，则
`L ∨ L' ∈ InPUniform`。在当前框架中这是 `StartInvariant` 对并封闭的直接推论。 -/
theorem inPUniform_or {L L' : QC.Decision.Word → Prop}
    (hL : QC.PTime.InPUniform L) (hL' : QC.PTime.InPUniform L') :
    QC.PTime.InPUniform (fun w => L w ∨ L' w) := by
  have h1 := QC.PTrivial.startInvariant_of_inPUniform hL
  have h2 := QC.PTrivial.startInvariant_of_inPUniform hL'
  refine QC.PTrivial.all_startInvariant_inPUniform _ ?_
  intro w w' hs
  constructor
  · rintro (h | h)
    · exact Or.inl ((h1 w w' hs).mp h)
    · exact Or.inr ((h2 w w' hs).mp h)
  · rintro (h | h)
    · exact Or.inl ((h1 w w' hs).mpr h)
    · exact Or.inr ((h2 w w' hs).mpr h)

/-- `SmallLang` 在 P 中（经 `PTrivial.startInvariant_iff_InPUniform`）。 -/
theorem smallLang_inP : QC.PTime.InPUniform SmallLang :=
  QC.PTrivial.all_startInvariant_inPUniform _ startInvariant_smallLang

/-- 若素性判定在 P（AKS），则"素数或 `N < 2`"在 P。 -/
theorem primeOrSmall_inP (hAKS : AKSInterface) :
    QC.PTime.InPUniform PrimeOrSmallLang :=
  inPUniform_or hAKS smallLang_inP

/-- **`CompositeLang` 是 `PrimeOrSmallLang` 的补**（逐词等价）。这给出了
`¬ Prime / N < 2` ⇒ 合数（`2 ≤ N` 且非素数）的算术内容。 -/
theorem compositeLang_iff_not_primeOrSmall (w : QC.Decision.Word) :
    CompositeLang w ↔ ¬ PrimeOrSmallLang w := by
  unfold CompositeLang Composite PrimeOrSmallLang PrimeLang SmallLang
  constructor
  · rintro ⟨d, hd1, hdN, hdvd⟩ hPS
    rcases hPS with hprime | hlt
    · have hN2 : 2 ≤ wordToNat w := by omega
      exact (composite_iff_not_prime hN2).mp ⟨d, hd1, hdN, hdvd⟩ hprime
    · omega
  · intro h
    have hN2 : 2 ≤ wordToNat w := by
      by_contra hlt
      exact h (Or.inr (by omega))
    have hnp : ¬ Nat.Prime (wordToNat w) := fun hp => h (Or.inl hp)
    exact (composite_iff_not_prime hN2).mpr hnp

/-- **`composite_in_P_aks`**：以显式 AKS 接口（素性判定在 P）为假设，分解的**判定版**
`CompositeLang` 在 P 中。

证明结构：AKS 给出 `PrimeLang ∈ P`；加上 `SmallLang ∈ P`（`PTrivial`），得到
`PrimeOrSmallLang ∈ P`；取补得到 `CompositeLang ∈ P`。注意在当前框架中
`AKSInterface` 本身也由 `PTrivial` 可证（`aksInterface_framework`），故该结论实际上
无条件成立（`composite_in_P`）。在忠实模型中，AKS 假设与补/有限例外的处理是实质的。 -/
theorem composite_in_P_aks (hAKS : AKSInterface) :
    QC.PTime.InPUniform CompositeLang := by
  classical
  have hPS : QC.PTime.InPUniform PrimeOrSmallLang := primeOrSmall_inP hAKS
  have hNot : QC.PTime.InPUniform (fun w : QC.Decision.Word => ¬ PrimeOrSmallLang w) :=
    QC.PTime.InPUniform_compl hPS
  refine QC.PTime.InPUniform_congr ?_ hNot
  intro w
  exact (compositeLang_iff_not_primeOrSmall w).symm

/-- **当前框架中 AKS 接口可证**：`PrimeLang` 是 `wordToNat`-拉回语言，由 `PTrivial`
（`InPUniform ↔ StartInvariant`）自动属于 P。这是框架 P 退化的直接后果，**不是**对
AKS 的重新证明。 -/
theorem aksInterface_framework : AKSInterface :=
  QC.PTrivial.all_startInvariant_inPUniform _ startInvariant_primeLang

/-- **`CompositeLang ∈ P`（无条件，当前框架）**：由 `composite_in_P_aks` 与
`aksInterface_framework`。 -/
theorem composite_in_P : QC.PTime.InPUniform CompositeLang :=
  composite_in_P_aks aksInterface_framework

/-- **`composite_cannot_separate`**：判定版 `CompositeLang` 若在 P 中，则它不可能成为
"在 BQP 中但不在 P 中"的分离见证。这是命题逻辑的直接结论，也正是 AKS 更正的形式内容：
把 `CompositeLang` 当分离目标时，待证命题 `¬ InPUniform CompositeLang` 已被 AKS 否定。 -/
theorem composite_cannot_separate (hP : QC.PTime.InPUniform CompositeLang) :
    ¬ (QC.BQPClass.InBQP CompositeLang ∧ ¬ QC.PTime.InPUniform CompositeLang) :=
  fun h => h.2 hP

/-- **判定版不能作分离见证（无条件形式）**：在当前框架中 `CompositeLang ∈ P` 无条件
成立，故 `¬ (InBQP CompositeLang ∧ ¬ InPUniform CompositeLang)`。 -/
theorem composite_not_separation_witness :
    ¬ (QC.BQPClass.InBQP CompositeLang ∧ ¬ QC.PTime.InPUniform CompositeLang) :=
  composite_cannot_separate composite_in_P

/-- AKS 更正的打包形式：AKS 接口 ⇒ 判定版在 P 且不能作分离见证。 -/
theorem aks_correction_summary (hAKS : AKSInterface) :
    QC.PTime.InPUniform CompositeLang ∧
      ¬ (QC.BQPClass.InBQP CompositeLang ∧ ¬ QC.PTime.InPUniform CompositeLang) :=
  ⟨composite_in_P_aks hAKS, composite_cannot_separate (composite_in_P_aks hAKS)⟩

/-! ### PrimeAtom / FactorArith 接口引用（AKS 验证层与选择层的区分） -/

/-- AKS 选择语言恰是素数集（`QC.PrimeAtom.aksSelection_decides_primes`）。注意这是
"选择层 + AKS 验证层"的并置，不是 P 成员性证明。 -/
theorem aksSelection_decides_primes_citation :
    QC.PrimeAtom.aksSelection.decidesBySelection = Nat.Prime :=
  QC.PrimeAtom.aksSelection_decides_primes

/-- **AKS 只验证单一候选**（`QC.PrimeAtom.aks_verifies_only`，类型
`AKSVerifiesOnly`）。任务提示中的名字 `aksVerifiesOnly` 在本工程中不存在；实际结构名为
`AKSVerifiesOnly`，定理名为 `aks_verifies_only`。 -/
theorem aks_verifies_only_citation : QC.PrimeAtom.AKSVerifiesOnly :=
  QC.PrimeAtom.aks_verifies_only

/-- `selection_necessary` 的引用：若验证通过蕴含整除 `N`，则任何选择定义的接受都有
一个被选出的原子见证（选择层与验证层的分离）。 -/
theorem selection_necessary_citation {P : QC.PrimeAtom.SelectionProblem}
    (h : ∀ N p : ℕ, P.V.verify N p = true → p ∣ N) (N : ℕ)
    (hN : P.decidesBySelection N) :
    ∃ i : ℕ, P.V.verify N (P.atom.sel i) = true ∧
      P.atom.atom (P.atom.sel i) ∧ P.atom.sel i ∣ N :=
  QC.PrimeAtom.selection_necessary h N hN

/-- `factoring_iff_selection` 的引用：非平凡真因子 ↔ 素数真因子。 -/
theorem factoring_iff_selection_citation {N : ℕ} (hN : 2 ≤ N) :
    (∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N) ↔
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ N ∧ p < N :=
  QC.FactorArith.factoring_iff_selection hN

/-- 最小素因子给出合数的一个规范 `FactorSearch` 解（引用 `spf_prime`、`spf_lt_self`、
`spf_dvd`）。 -/
theorem factorSearch_spf_solution {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    FactorSearch N (QC.FactorArith.smallestPrimeFactor N) :=
  ⟨(QC.FactorArith.spf_prime hN).one_lt,
    QC.FactorArith.spf_lt_self hN hcomp,
    QC.FactorArith.spf_dvd hN⟩

/-- `spf_min` 的引用：最小素因子不超过任何素因子。 -/
theorem spf_min_citation {N p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ N) (hN : 2 ≤ N) :
    QC.FactorArith.smallestPrimeFactor N ≤ p :=
  QC.FactorArith.spf_min hp hdvd hN

/-- `QC.ShorEnd.end_to_end` 的引用：在 Shor 端到端假设下，`p*q` 有非平凡真因子。
本文件只从 `end_to_end` 取语言层结论 `HasNontrivialFactor`，不重证 Shor 的分析。 -/
theorem shor_end_to_end_citation {p q n : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] (a : (ZMod (p * q))ˣ)
    (hgood : QC.ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    QC.ShorEnd.HasNontrivialFactor (p * q) := by
  obtain ⟨_, k, _hk, _hrec, hfac⟩ :=
    QC.ShorEnd.end_to_end hp hq hp2 hq2 a hgood h2r2
  exact hfac

/-! ## 5. Framework-internal separation (citation) -/

/-- **框架内分离（引用 `Mp.QChoice.p_F_lt_bqp`）**：`P_F ⊊ BQP_F`（严格包含），其中
`P_F` 是 MP 框架的受限磁带语义 P 类，`BQP_F_aligned` 是对齐域上的一次选择 BQP 类。 -/
theorem framework_separation :
    Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧
      ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F) :=
  Mp.QChoice.p_F_lt_bqp

/-- 直接别名：`Mp.QChoice.p_F_lt_bqp`。 -/
theorem p_F_lt_bqp_citation :
    Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧
      ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F) :=
  Mp.QChoice.p_F_lt_bqp

/-- **框架内分离的 `≠` 形式（引用 `Mp.QChoice.framework_p_neq_bqp`）**：
`P_F ≠ BQP_F_aligned`。 -/
theorem framework_p_F_ne_bqp_F :
    Mp.P_F ≠ Mp.QChoice.BQP_F_aligned :=
  Mp.QChoice.framework_p_neq_bqp

/-- **框架内分离的显式见证形式（引用 `Mp.QChoice.bqp_ne_P_F`）**：存在对齐域语言
`L ∈ BQP_F_aligned` 且 `L ∉ P_F`（见证 = 含 `α` 的符号对齐串）。 -/
theorem framework_bqp_not_subset_P_F :
    ∃ L : Set (List Mp.F4), Mp.QChoice.IsBQP_aligned L ∧ ¬ Mp.IsP_F L :=
  Mp.QChoice.bqp_ne_P_F

/-- **编码相对性（引用 `QC.KappaEncoding.encoding_relativity`）**：相对最小 κ 依赖编码
（`e1` 为 `1`、`e2` 为 `0`），故 κ ≥ 1 不能直接推出经典分离。 -/
theorem encoding_relativity_citation :
    QC.KappaEncoding.MinKappaRelative QC.KappaEncoding.e1 1 ∧
      QC.KappaEncoding.MinKappaRelative QC.KappaEncoding.e2 0 ∧
        QC.KappaEncoding.MinKappaGlobal QC.KappaEncoding.e1 1 ∧
          QC.KappaEncoding.MinKappaGlobal QC.KappaEncoding.e2 1 :=
  QC.KappaEncoding.encoding_relativity

/-- **旧标记见证属于受限域 P 类（引用 `QC.Padding.markerLang_in_P_0`）**：
`MarkerLang`（受限域内含标记的串）在受限域上为空语言，故 `IsP_0 MarkerLang`；它没有
计算内容，不能作为"BQP 中但不在 P 中"的经典分离见证去传递。 -/
theorem markerLang_in_P_0_citation :
    QC.Padding.IsP_0 QC.Padding.MarkerLang :=
  QC.Padding.markerLang_in_P_0

/-- 框架内分离与两条范围限定引用的打包。 -/
theorem framework_separation_scope :
    (Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧
        ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F)) ∧
      QC.Padding.IsP_0 QC.Padding.MarkerLang ∧
        (QC.KappaEncoding.MinKappaRelative QC.KappaEncoding.e1 1 ∧
          QC.KappaEncoding.MinKappaRelative QC.KappaEncoding.e2 0) :=
  ⟨Mp.QChoice.p_F_lt_bqp, QC.Padding.markerLang_in_P_0,
    QC.KappaEncoding.encoding_relativity.1,
    QC.KappaEncoding.encoding_relativity.2.1⟩

/-! ## 6. Honest boundary: current framework degeneracies -/

/-- **`InPUniform` 的精确刻画（引用 `PTrivial`）**：当前有损编码下
`PTime.InPUniform L ↔ StartInvariant L`。 -/
theorem startInvariant_iff_inPUniform (L : QC.Decision.Word → Prop) :
    QC.PTime.InPUniform L ↔ QC.PTrivial.StartInvariant L :=
  QC.PTrivial.startInvariant_iff_InPUniform L

/-- 若 `P_eq_BQP`，则所有语言都是 `StartInvariant`（因为 `InBQP` 是 top）。 -/
theorem P_eq_BQP_imp_all_startInvariant (h : P_eq_BQP)
    (L : QC.Decision.Word → Prop) : QC.PTrivial.StartInvariant L :=
  QC.PTrivial.startInvariant_of_inPUniform ((h L).mpr (inBQP_any L))

/-- **当前框架中 `P_eq_BQP` 可被证伪**：`InBQP` 是 top，而 `{[]}` 不在 `InPUniform`。
因此第 3 级的条件定理在此框架中是空真的；它们的形式仍记录了一般模型中的归约骨架。 -/
theorem not_P_eq_BQP : ¬ P_eq_BQP := by
  intro h
  exact QC.PTrivial.not_startInvariant_singleton_nil
    (P_eq_BQP_imp_all_startInvariant h (fun w : QC.Decision.Word => w = []))

/-- **`SearchFP` 对任意搜索关系在 top 复杂度谓词下成立**（与 `SearchBQP` 的弱模型平行）。 -/
theorem SearchFP_any (R : ℕ → ℕ → Prop) :
    SearchFP R (fun _ : ℕ → ℕ => True) := by
  classical
  let f : ℕ → ℕ := fun N => if h : ∃ p, R N p then Classical.choose h else 0
  refine ⟨f, trivial, ?_⟩
  intro N hN
  dsimp [f]
  rw [dif_pos hN]
  exact Classical.choose_spec hN

/-- **`SearchFP` 的 `IsPolynomial` 实例是增长界而非可计算性**：若搜索问题的解有一个
多项式上界 `M`，则选择函数可取为逐点 `≤ M`，从而按 `CBTMPoly.IsPolynomial` 是"多项式"
的。这说明 `polyComp := CBTMPoly.IsPolynomial` **不能**当作"多项式时间可计算"来用；
`polyComp` 必须是真正的函数复杂度/可计算性谓词。 -/
theorem SearchFP_isPolynomial_of_bounded {R : ℕ → ℕ → Prop} {M : ℕ → ℕ}
    (hbound : ∀ N p : ℕ, R N p → p ≤ M N)
    (hM : QC.CBTMPoly.IsPolynomial M) :
    SearchFP R QC.CBTMPoly.IsPolynomial := by
  classical
  let f : ℕ → ℕ := fun N => if h : ∃ p, R N p then Classical.choose h else 0
  have hf_le : ∀ N : ℕ, f N ≤ M N := by
    intro N
    by_cases h : ∃ p, R N p
    · dsimp [f]
      rw [dif_pos h]
      exact hbound N (Classical.choose h) (Classical.choose_spec h)
    · dsimp [f]
      rw [dif_neg h]
      exact Nat.zero_le _
  refine ⟨f, QC.CBTMPoly.isPolynomial_of_le hf_le hM, ?_⟩
  intro N hN
  dsimp [f]
  rw [dif_pos hN]
  exact Classical.choose_spec hN

/-- **分解搜索在 `IsPolynomial` 下可解**：因为解 `p < N`，增长界 `M N = N` 是多项式的。
这是"不要用增长界当 `polyComp`"的具体警示：`¬ SearchFP FactorSearch IsPolynomial` 为假。 -/
theorem searchFP_factorSearch_isPolynomial :
    SearchFP FactorSearch QC.CBTMPoly.IsPolynomial :=
  SearchFP_isPolynomial_of_bounded (M := fun N => N) factorSearch_bound isPolynomial_id

/-- 分解搜索在 top 复杂度谓词下可解（最弱实例）。 -/
theorem searchFP_factorSearch_top :
    SearchFP FactorSearch (fun _ : ℕ → ℕ => True) :=
  SearchFP_any FactorSearch

/-- `BinaryLang R M` 在 `start` 纤维上常值（它只依赖 `wordToNat`/`decodePair`）。 -/
theorem startInvariant_binaryLang (R : ℕ → ℕ → Prop) (M : ℕ → ℕ) :
    QC.PTrivial.StartInvariant (BinaryLang R M) := by
  intro w w' hs
  have hw : wordToNat w = wordToNat w' := wordToNat_eq_of_start_eq hs
  have hd : decodePair w = decodePair w' := by
    simp [decodePair, hw]
  unfold BinaryLang
  rw [hd]

/-- **二分判定语言的 P 成员性在当前框架中自动成立**：`BinaryLang R M` 是
`wordToNat`-拉回语言，由 `PTrivial` 无条件属于 `InPUniform`。因此二分归约的
"P 判定器"前提在此框架中不构成障碍；实质假设只剩 `BinarySearchReduction` 中的
复杂度转移与 `¬ SearchFP FactorSearch polyComp`。 -/
theorem binaryLang_inP_framework (R : ℕ → ℕ → Prop) (M : ℕ → ℕ) :
    QC.PTime.InPUniform (BinaryLang R M) :=
  QC.PTrivial.all_startInvariant_inPUniform _ (startInvariant_binaryLang R M)

/-- **当前框架退化总结**（全部机检）：
1. `InBQP` 是 top；
2. `InPUniform` 恰是 `StartInvariant`；
3. `SearchBQP` 对一切搜索关系成立；
4. `SearchFP` 在 top 复杂度谓词下对一切搜索关系成立；
5. 二分判定语言 `BinaryLang R M` 无条件在 P 中；
6. `P_eq_BQP` 可被证伪。
因此当前框架中的"分离"结论必须区分：框架内 `P_F ⊊ BQP_F`（§5，已完成）与真实经典
`P ≠ BQP`（未完成，本文件只给逻辑骨架）。 -/
theorem framework_degeneracy :
    (∀ L : QC.Decision.Word → Prop, QC.BQPClass.InBQP L) ∧
      (∀ L : QC.Decision.Word → Prop,
        QC.PTime.InPUniform L ↔ QC.PTrivial.StartInvariant L) ∧
        (∀ R : ℕ → ℕ → Prop, SearchBQP R) ∧
          (∀ R : ℕ → ℕ → Prop, SearchFP R (fun _ : ℕ → ℕ => True)) ∧
            (∀ (R : ℕ → ℕ → Prop) (M : ℕ → ℕ),
              QC.PTime.InPUniform (BinaryLang R M)) ∧
              ¬ P_eq_BQP :=
  ⟨inBQP_any, QC.PTrivial.startInvariant_iff_InPUniform, searchBQP_any,
    SearchFP_any, binaryLang_inP_framework, not_P_eq_BQP⟩

/-! ## 7. Axiom audit -/

#print axioms wordToNat_eq_sum
#print axioms P_eq_BQP_iff_set_eq
#print axioms wordToNat_eq_of_start_eq
#print axioms inBQP_any
#print axioms SearchFP_mono
#print axioms SearchFP_eq_of_unique
#print axioms SearchFP_unique
#print axioms searchBQP_any
#print axioms searchBQPWith_iff
#print axioms binarySearch_spec
#print axioms binarySearch_le_bound
#print axioms binarySearchReduction_nonvacuous
#print axioms binary_search_of_decider
#print axioms binary_search_reduces
#print axioms P_eq_BQP_imp_search_in_FP
#print axioms search_not_FP_imp_P_ne_BQP
#print axioms search_not_FP_all_imp_P_ne_BQP
#print axioms factoring_search_not_FP_imp_P_ne_BQP
#print axioms composite_in_P_aks
#print axioms compositeLang_ne_binaryLang_factorSearch
#print axioms composite_in_P
#print axioms composite_cannot_separate
#print axioms aksInterface_framework
#print axioms framework_separation
#print axioms p_F_lt_bqp_citation
#print axioms framework_p_F_ne_bqp_F
#print axioms encoding_relativity_citation
#print axioms markerLang_in_P_0_citation
#print axioms aks_verifies_only_citation
#print axioms aksSelection_decides_primes_citation
#print axioms shor_end_to_end_citation
#print axioms not_P_eq_BQP
#print axioms SearchFP_isPolynomial_of_bounded
#print axioms searchFP_factorSearch_isPolynomial
#print axioms binaryLang_inP_framework
#print axioms framework_degeneracy

end Separation
end QC
