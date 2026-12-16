/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Separation
import QC.ShorEnd
import QC.ShorKappa
import QC.InputFormat
import QC.BQPDegeneracy
import QC.FactorArith
import QC.Shor
import QC.PTime
import QC.BQPClass

/-!
# QC.FactorWitness：以合数分解为见证的正确形式——阈值语言 `FactorLe`

本文件在 namespace `QC.FactorWitness` 中，把"以合数分解为见证"的**正确形式**机检化。
正确形式**不是**判定版"`N` 是合数"，而是**阈值语言**

```
FactorLe w := Separation.BinaryLang Separation.FactorSearch (fun N => N)
```

输入词编码一对 `(N, m)`（`w = Separation.pairWord N m`）。`FactorLe (pairWord N m)` 展开为

```
m ≤ N ∧ ∃ d, 1 < d ∧ d ≤ m ∧ d < N ∧ d ∣ N
```

即"`N` 存在不超过阈值 `m` 的非平凡真因子"。当 `m = N` 时该谓词退化为"`N` 有非平凡
因子"（与 `Separation.Composite` 一致）；但作为**语言**，它携带阈值 `m`，正是二分归约
所需的**前缀判定**语言。

## 为什么不是判定版？

* 判定版 `Separation.CompositeLang` 判定"`N` 是否有非平凡真因子"。AKS 2002 表明素性
  判定在 P，因此判定版在 P（`Separation.composite_in_P_aks`；在当前框架中更是无条件成立
  `Separation.composite_in_P`），不能作为 `BQP \ P` 的分离见证
  （`Separation.composite_cannot_separate`）。
* 阈值语言的**搜索版**是 `Separation.SearchFP Separation.FactorSearch polyComp`：给定
  `N`，输出一个非平凡真因子。仅有判定版（"存在因子"）不能直接给出搜索算法；二分归约
  需要的是判定"是否存在 `p ≤ m` 的因子"，即 `FactorLe`。
* 因此本文件机检的分离骨架是：
  `FactorLe ∈ P` ⟹ `SearchFP FactorSearch polyComp`（二分归约）；
  若搜索版分解 ∉ FP，则 `FactorLe ∉ P`，结合 Shor 搜索与搜索→判定桥即得 `P ≠ BQP`。

## 分级内容（对应任务）

**第 1 级（阈值语言定义与展开）**
* `FactorLe`（定义）；`factorLe_eq_binaryLang`、`factorLe_iff`、`factorLe_iff_exists`
  （展开）；`factorLe_pairWord`；`factorLe_prefix_mono`、`factorLe_mono`（阈值单调）；
  `factorLe_iff_search_iff`（`m = N` 退化为存在因子）；`factorSearch_exists_iff_composite`、
  `factorLe_pairWord_self_iff_composite`（`m = N` 时与判定版一致）；
* 具体例子：`factorLe_pairWord_six_three`、`not_factorLe_pairWord_six_one`、
  `compositeLang_six`（阈值依赖；判定版为真而阈值 `m = 1` 为假）。

**第 2 级（判定 → 搜索：二分归约）**
* `factorLe_in_P_imp_search_FP`：在 `BinarySearchReduction FactorSearch (fun N => N)
  polyComp` 与 `InPUniform FactorLe` 下得 `SearchFP FactorSearch polyComp`（直接引用
  `Separation.binary_search_reduces`）；
* `factorSearchReduction`：`FactorSearch` 与 `M := fun N => N` 的**非空洞实例**
  （`polyComp := fun _ => True`）；`searchFP_of_factorSearchReduction`
  （当前框架中 `hred` 自动给出 `SearchFP`，见诚实边界）；
* `factorLe_in_P_iff_search_FP`（当前框架，仅需 `hred`；反向用退化
  `binaryLang_inP_framework`）与 `factorLe_in_P_iff_search_FP_of_bridge`
  （忠实模型：显式搜索→判定桥 `SearchToThresholdP`）；
* `SearchToThresholdP`、`searchToThresholdP_framework`；`searchBQPWith_factorSearch_iff`
  （`SearchBQPWith` 的接口核对）。

**第 3 级（逆否：搜索 ∉ FP → 阈值语言 ∉ P）**
* `search_not_FP_imp_factorLe_not_P`；
* `factoring_witness_separation`：与 `Separation.factoring_search_not_FP_imp_P_ne_BQP`
  合取，同一个未证前提 `¬ SearchFP FactorSearch polyComp` 同时给出
  `¬ InPUniform FactorLe` 与 `¬ P_eq_BQP`；
* `factoring_witness_separation_canonical`（用 `Separation.searchBQP_factorSearch`）、
  `factoring_witness_separation_applied`、`factoring_witness_separation_canonical_applied`、
  `factoring_witness_separation_of_open`（用公开问题谓词 `FactoringSearchNotFP`）；
* `not_searchFP_imp_not_factorSearchReduction`（当前框架中 `hred` 与 `¬ SearchFP`
  不相容的诚实记录）。

**第 4 级（BQP 侧：Shor 给出阈值语言在 BQP）**
* 平凡版：`factorLe_in_BQP_trivial`（引 `Separation.inBQP_any`）；
* 条件版：`SearchToThresholdBQP`、`factorLe_in_BQP_of_bridge`、`factorLe_in_BQP_of_shor`、
  `searchToThresholdBQP_of_reduction`、`factorLe_in_BQP_conditional`
  （`FactorLeBQPConditional` 的 `Prop` 形式）、`factorLe_in_BQP_conditionalReduction`
  （`FactorLeBQPConditionalReduction`）；
* Shor 侧引用：`shor_end_to_end_gives_factorSearch`（引 `ShorEnd.end_to_end`）、
  `shor_mass_ge_phi_over_r_citation`（引 `ShorEnd.mass_ge_phi_over_r`）、
  `shor_kappa_eq_one_citation`、`shor_kappa_one_machine`、`shor_successProb_citation`
  （引 `ShorKappa.shor_kappa_eq_one` 与 `Shor.successProb`）、
  `shor_searchBQP_citation`。
* 算术接口：`factoring_iff_selection_citation`、`factorSearch_spf`、`spf_min_citation`
  （引 `FactorArith.factoring_iff_selection`、`spf_prime`、`spf_dvd`、`spf_min`）。

**第 5 级（判定版不能作见证：AKS）**
* `composite_not_witness`（引 `Separation.composite_cannot_separate`）、
  `composite_not_witness_aks`（引 `composite_in_P_aks`）、
  `composite_not_witness_unconditional`（引 `composite_not_separation_witness`）；
* `compositeLang_ne_factorLe`（判定版 ≠ 阈值版）、`compositeLang_six`；
* `composite_in_P_citation`、`aksInterface_framework_citation`（注明是框架退化，不是 AKS 证明）。

**第 6 级（诚实边界）** 见下文"诚实边界"一节与 §6 的边界定理。

## 结论速览

1. **正确形式**：`FactorLe`（阈值语言）= `BinaryLang FactorSearch id`；不是 `CompositeLang`
   （判定版）。`CompositeLang ≠ FactorLe`（`compositeLang_ne_factorLe`）。
2. **判定 ↔ 搜索**：在 `BinarySearchReduction` 假设下，
   * 判定 → 搜索：`factorLe_in_P_imp_search_FP`；
   * 搜索 → 判定（忠实模型）：`factorLe_in_P_iff_search_FP_of_bridge` 需要显式桥
     `SearchToThresholdP`；当前框架中的反向由退化 `binaryLang_inP_framework` 自动给出
     （`factorLe_in_P_iff_search_FP`）。
3. **逆否**：`search_not_FP_imp_factorLe_not_P` 与 `factoring_witness_separation`
   （与 `Separation.factoring_search_not_FP_imp_P_ne_BQP` 合取）。
4. **BQP 侧**：`factorLe_in_BQP_trivial` 平凡成立（`InBQP` 是 top）；忠实模型中需要
   "Shor 搜索 (`SearchBQP FactorSearch`) + 搜索→阈值判定桥 (`SearchToThresholdBQP`)"，
   见 `factorLe_in_BQP_of_shor`、`factorLe_in_BQP_conditional`。
5. **AKS 更正**：`CompositeLang ∈ P`，不能作分离见证；`composite_not_witness`。
6. **未证前提**：`¬ SearchFP FactorSearch polyComp`（搜索版分解 ∉ FP）仍是公开问题；
   经典 `P ≠ BQP` 仍未证。本文件只机检逻辑骨架，不声称证明它们。

## 诚实边界（重要，先读）

1. **阈值语言 vs 判定版**：`FactorLe (pairWord N m)` 含阈值 `m`。`m = N` 时它恰是
   "存在非平凡因子"（`factorLe_iff_search_iff`、`factorLe_pairWord_self_iff_composite`），
   但 `m < N` 时它可能为假而 `N` 仍合数：`FactorLe (pairWord 6 1)` 为假
   （`not_factorLe_pairWord_six_one`），而 `Composite 6` 为真（`compositeLang_six`）。
   因此不能把 `FactorLe` 当作"`N` 合数"判定版。
2. **`FactorLe ∈ P ↔ 搜索版 ∈ FP` 的方向性**：
   * `→` 方向由二分归约给出（`factorLe_in_P_imp_search_FP`，需 `BinarySearchReduction`）；
   * `←` 方向在忠实模型中需要"对搜索输出 `f N` 检查是否 `≤ m` 且验证因子"的搜索→判定
     归约。`BinarySearchReduction` 只打包了 BQP 侧的 `search_to_binary`，没有打包 P 侧
     的这一方向，故本文件把它显式记为 `SearchToThresholdP`，并在
     `factorLe_in_P_iff_search_FP_of_bridge` 中作为假设；当前框架中因为
     `InPUniform` 退化为 `StartInvariant`，`FactorLe` 无条件在 P 中
     （`Separation.binaryLang_inP_framework`），故反向自动成立
     （`factorLe_in_P_iff_search_FP`）。
3. **未证的公开问题**：`¬ SearchFP FactorSearch polyComp`（搜索版分解不在 FP）没有被
   证明，也不可能由本文件推出；`factoring_witness_separation` 只给出条件结论。
   经典 `P ≠ BQP` 仍未证。
4. **当前框架退化（与 `Separation` 一致）**：
   * `InBQP` 是 top（`Separation.inBQP_any`），`SearchBQP R` 对一切 `R` 成立
     （`Separation.searchBQP_any`），故 `factorLe_in_BQP_trivial` 无条件成立，
     第 4 级条件版在当前框架中空真；
   * `InPUniform L ↔ StartInvariant L`（`PTrivial`），任何 `wordToNat`-拉回语言
     （包括 `FactorLe`、`BinaryLang R M`、`CompositeLang`）都自动在 P 中；
   * 于是 `hred : BinarySearchReduction FactorSearch (fun N => N) polyComp` 在当前
     框架中自动给出 `SearchFP FactorSearch polyComp`（`searchFP_of_factorSearchReduction`），
     从而 `hred` 与 `¬ SearchFP` **不相容**（`not_searchFP_imp_not_factorSearchReduction`）；
     第 2/3 级条件定理在当前框架中是空真的，只作为忠实模型中的归约骨架；
   * `SearchFP FactorSearch` 对弱谓词可证：`SearchFP FactorSearch (fun _ => True)`
     （`Separation.searchFP_factorSearch_top`）与
     `SearchFP FactorSearch CBTMPoly.IsPolynomial`
     （`Separation.searchFP_factorSearch_isPolynomial`）；这正说明目标
     `polyComp` 必须是真正的函数复杂度/可计算性谓词，不能取增长界；
   * `Separation.not_P_eq_BQP` 证伪的是当前框架的 `P_eq_BQP`（`InBQP` 为 top），
     不是经典 `P ≠ BQP`。
5. **符号层（aligned/token 格式）的分解见证是结构性的**：框架内分离
   `Mp.QChoice.p_F_lt_bqp` 的见证是含 `im = true` 符号的对齐串
   （`Mp.QChoice.ContainsImTrueAligned`），其"P 侧不可读"来自受限机字母表
   `⊆ {zero, one}`，故不能读 token `#`（`QC.InputFormat.p_cannot_read_hash`）；
   而当前 `BQP_F_aligned = Set.univ`（`QC.BQPDegeneracy.bqp_F_aligned_eq_univ`）。
   这是关于输入格式/分支结构的**结构性**结论，不是经典分离证据；分解输入格式
   `InputFormat.factorInput N` 的末位恰是 `#`（`factorInput_ends_with_hash`），
   且 `InputFormat.no_separation_from_format_alone` 机检了"仅凭格式像上的 token 恒真
   不能给出分离"。
6. **`SearchBQPWith` 不是搜索→判定桥**：`SearchBQPWith BQPSearch R` 按定义就是
   `SearchFP R BQPSearch`（`Separation.searchBQPWith_iff`），是函数复杂度版的搜索接口；
   搜索→判定桥是 `BinarySearchReduction.search_to_binary`（BQP 侧）与显式的
   `SearchToThresholdBQP`/`SearchToThresholdP`。
7. **`factorSearchReduction` 只是非空洞性**：它取 `polyComp := fun _ => True`，其中
   `decide_of_P` 用 `classical` 的 `decide` 构造布尔预言机（不是从 `InPUniform` 抽取
   机器），`extract_poly` 与 `search_to_binary` 因谓词为 `True`/`InBQP` 为 top 而平凡。
   对真正的 `polyComp`，`BinarySearchReduction` 的字段仍是显式假设，不能当作已证定理。
8. **AKS 不是本文件证明的**：`AKSInterface` 是显式假设；`composite_in_P_aks` 以它为
   前提，`aksInterface_framework` 表明当前框架中它由 `PTrivial` 退化自动成立，**不是**
   对 AKS 的重新证明。`composite_not_witness` 是命题逻辑 + AKS 更正的形式化。
9. **不使用 `sorry`/`admit`/自造 `axiom`/`native_decide`**；文件末 `#print axioms`
   审计（`classical` 仅用于 `factorSearchReduction` 中构造可判定布尔预言机，打印出的
   是 Lean 标准经典公理）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace FactorWitness

open QC.Decision

/-! ## 第 1 级：阈值语言 `FactorLe` 的定义、展开与单调性 -/

/-- **阈值语言（`FactorLe`）**：输入词编码 `(N, m)`，判定"`N` 存在不超过 `m` 的非平凡
真因子"。按定义它就是二分判定语言 `Separation.BinaryLang FactorSearch (fun N => N)`。

这是"以合数分解为见证"的**正确形式**：它不是判定"`N` 合数"的 `CompositeLang`，而是
携带阈值 `m` 的前缀判定语言；二分搜索所需的正是它。 -/
def FactorLe : QC.Decision.Word → Prop :=
  Separation.BinaryLang Separation.FactorSearch (fun N => N)

/-- `FactorLe` 与 `BinaryLang FactorSearch id` 的定义等式（便于改写）。 -/
theorem factorLe_eq_binaryLang :
    FactorLe = Separation.BinaryLang Separation.FactorSearch (fun N => N) :=
  rfl

/-- **`FactorLe` 的展开**：输入词的解码对 `(N, m) = decodePair w` 满足
`m ≤ N` 且存在 `p ≤ m` 的 `FactorSearch` 解。 -/
theorem factorLe_iff (w : QC.Decision.Word) :
    FactorLe w ↔
      (Separation.decodePair w).2 ≤ (Separation.decodePair w).1 ∧
        Separation.Prefix Separation.FactorSearch (Separation.decodePair w).1
          (Separation.decodePair w).2 :=
  Iff.rfl

/-- **`FactorLe` 的完全展开（存在量词形式）**：`m ≤ N` 且存在 `d` 满足
`1 < d`、`d ≤ m`、`d < N`、`d ∣ N`。 -/
theorem factorLe_iff_exists (w : QC.Decision.Word) :
    FactorLe w ↔
      (Separation.decodePair w).2 ≤ (Separation.decodePair w).1 ∧
        ∃ d : ℕ, d ≤ (Separation.decodePair w).2 ∧
          (1 < d ∧ d < (Separation.decodePair w).1 ∧
            d ∣ (Separation.decodePair w).1) :=
  Iff.rfl

/-- **`factorLe_pairWord`**：在编码词 `pairWord N m` 上，`FactorLe` 恰是
`m ≤ N` 且存在不超过 `m` 的非平凡真因子 `d`。

注意 `FactorSearch N d` 展开为 `1 < d ∧ d < N ∧ d ∣ N`，而这里的阈值条件是 `d ≤ m`；
`m ≤ N` 是 `BinaryLang` 自带的阈值上界。 -/
theorem factorLe_pairWord (N m : ℕ) :
    FactorLe (Separation.pairWord N m) ↔
      m ≤ N ∧ ∃ d : ℕ, 1 < d ∧ d ≤ m ∧ d < N ∧ d ∣ N := by
  unfold FactorLe
  rw [Separation.binaryLang_pairWord]
  simp only [Separation.Prefix, Separation.FactorSearch]
  constructor
  · rintro ⟨hmN, d, hdm, hd1, hdN, hdvd⟩
    exact ⟨hmN, d, hd1, hdm, hdN, hdvd⟩
  · rintro ⟨hmN, d, hd1, hdm, hdN, hdvd⟩
    exact ⟨hmN, d, hdm, hd1, hdN, hdvd⟩

/-- **前缀单调性（`Prefix` 层）**：`m ≤ m'` 时，`N` 有 `≤ m` 的因子蕴含 `N` 有 `≤ m'`
的因子。直接引用 `Separation.prefix_mono`。 -/
theorem factorLe_prefix_mono {N m m' : ℕ}
    (h : Separation.Prefix Separation.FactorSearch N m) (hmm : m ≤ m') :
    Separation.Prefix Separation.FactorSearch N m' :=
  Separation.prefix_mono h hmm

/-- **`factorLe_mono`（阈值单调性）**：若 `m ≤ m' ≤ N`，且 `FactorLe (pairWord N m)` 成立，
则 `FactorLe (pairWord N m')` 成立。

证明：去掉阈值后由 `Separation.prefix_mono` 保持"存在 ≤ 阈值因子"；`m' ≤ N` 是语言中的
阈值上界条件。若 `m' > N`，语言本身为假，故该条件是必要的。 -/
theorem factorLe_mono {N m m' : ℕ} (hmm : m ≤ m') (hm'N : m' ≤ N) :
    FactorLe (Separation.pairWord N m) → FactorLe (Separation.pairWord N m') := by
  intro h
  unfold FactorLe at h
  have hpref : Separation.Prefix Separation.FactorSearch N m :=
    ((Separation.binaryLang_pairWord Separation.FactorSearch (fun N => N) N m).mp h).2
  unfold FactorLe
  exact (Separation.binaryLang_pairWord Separation.FactorSearch (fun N => N) N m').mpr
    ⟨hm'N, Separation.prefix_mono hpref hmm⟩

/-- **`m = N` 时退化为"存在因子"**：`FactorLe (pairWord N N)` 等价于
`∃ p, FactorSearch N p`（即 `N` 有非平凡真因子）。这解释了为什么阈值语言在 `m = N`
时与判定版谓词一致，但作为语言它仍带阈值。 -/
theorem factorLe_iff_search_iff (N : ℕ) :
    FactorLe (Separation.pairWord N N) ↔
      ∃ p : ℕ, Separation.FactorSearch N p := by
  rw [factorLe_pairWord]
  constructor
  · rintro ⟨_, d, hd1, _, hdN, hdvd⟩
    exact ⟨d, hd1, hdN, hdvd⟩
  · rintro ⟨d, hd1, hdN, hdvd⟩
    exact ⟨le_rfl, d, hd1, le_of_lt hdN, hdN, hdvd⟩

/-- `∃ p, FactorSearch N p` 与判定版谓词 `Composite N` 是同一命题（定义展开）。 -/
theorem factorSearch_exists_iff_composite (N : ℕ) :
    (∃ p : ℕ, Separation.FactorSearch N p) ↔ Separation.Composite N :=
  Iff.rfl

/-- `FactorSearch` 的存在性与 `ShorEnd.HasNontrivialFactor` 是同一命题（引用
`Separation.factorSearch_iff_hasNontrivialFactor`）。 -/
theorem factorSearch_iff_hasNontrivialFactor_citation (N : ℕ) :
    (∃ p : ℕ, Separation.FactorSearch N p) ↔ QC.ShorEnd.HasNontrivialFactor N :=
  Separation.factorSearch_iff_hasNontrivialFactor N

/-- **`m = N` 时 `FactorLe` 与判定版谓词一致**：`FactorLe (pairWord N N) ↔ Composite N`。
注意这只是 `m = N` 的特例；作为语言，`FactorLe` 对所有 `(N, m)` 定义。 -/
theorem factorLe_pairWord_self_iff_composite (N : ℕ) :
    FactorLe (Separation.pairWord N N) ↔ Separation.Composite N :=
  (factorLe_iff_search_iff N).trans (factorSearch_exists_iff_composite N)

/-- 具体例子：`6` 在阈值 `m = 3` 下有因子 `2`，故 `FactorLe (pairWord 6 3)` 成立。 -/
theorem factorLe_pairWord_six_three : FactorLe (Separation.pairWord 6 3) := by
  rw [factorLe_pairWord]
  exact ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 具体例子：`6` 是合数，但阈值 `m = 1` 时不存在 `1 < d ≤ 1` 的因子，故
`FactorLe (pairWord 6 1)` 为假。这直接说明阈值语言不是判定版。 -/
theorem not_factorLe_pairWord_six_one : ¬ FactorLe (Separation.pairWord 6 1) := by
  rw [factorLe_pairWord]
  rintro ⟨_, d, hd1, hdm, _, _⟩
  omega

/-- 具体例子：判定版在 `6` 上为真（`6` 有非平凡真因子 `2`）。 -/
theorem composite_six : Separation.Composite 6 :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩

/-- 具体例子：`CompositeLang` 在编码词 `natToWord 6` 上为真。 -/
theorem compositeLang_six : Separation.CompositeLang (Separation.natToWord 6) := by
  show Separation.Composite (QC.Restricted.wordToNat (Separation.natToWord 6))
  rw [Separation.wordToNat_natToWord]
  exact composite_six

/-! ## 第 2 级：判定 → 搜索（二分归约） -/

/-- **`factorLe_in_P_imp_search_FP`**：若 `FactorLe` 有统一多项式时间判定器
（`InPUniform FactorLe`），且二分归约假设
`BinarySearchReduction FactorSearch (fun N => N) polyComp` 成立，则搜索版分解在
`polyComp` 中可解（`SearchFP FactorSearch polyComp`）。

这是 `Separation.binary_search_reduces` 在 `R := FactorSearch`、`M := fun N => N` 上的
直接实例。注意本定理本身不构造判定器：`InPUniform FactorLe` 是假设。 -/
theorem factorLe_in_P_imp_search_FP {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hP : QC.PTime.InPUniform FactorLe) :
    Separation.SearchFP Separation.FactorSearch polyComp := by
  unfold FactorLe at hP
  exact Separation.binary_search_reduces Separation.FactorSearch (fun N => N) polyComp hred hP

/-- **`factorSearchReduction`（非空洞实例）**：取 `polyComp := fun _ => True`，
`BinarySearchReduction FactorSearch (fun N => N) polyComp` 的五个字段均可机检。

* `bound_poly`：`True`；
* `hbound`：`FactorSearch N p → p ≤ N`（`Separation.factorSearch_bound`）；
* `decide_of_P`：用 `classical` 的 `decide` 直接给出正确布尔预言机（`D N m := decide
  (m ≤ N ∧ Prefix FactorSearch N m)`），运行时间界取 `0`；注意这是**经典可判定性**，
  不是从 `InPUniform` 抽取机器；
* `extract_poly`、`search_to_binary`：因 `True` 与 `InBQP` 为 top 而平凡。

这个实例只证明 `BinarySearchReduction` 结构非空洞（与
`Separation.binarySearchReduction_nonvacuous` 同源）。对真正的 `polyComp`，这些字段仍是
显式假设；并且弱谓词 `polyComp := fun _ => True` 下 `SearchFP` 本来就成立
（`Separation.searchFP_factorSearch_top`），不能用来作分离。 -/
theorem factorSearchReduction :
    Separation.BinarySearchReduction Separation.FactorSearch (fun N => N)
      (fun _ : ℕ → ℕ => True) where
  bound_poly := trivial
  hbound := by
    intro N p hp
    exact Separation.factorSearch_bound N p hp
  decide_of_P := by
    classical
    intro _
    refine ⟨fun N m => decide (m ≤ (fun N => N) N ∧
        Separation.Prefix Separation.FactorSearch N m), fun _ => 0, ?_, trivial⟩
    intro N m
    exact decide_eq_true_iff
  extract_poly := by
    intro _ _ _ _
    trivial
  search_to_binary := by
    intro _
    exact Separation.inBQP_any _

/-- 当前框架中 `BinarySearchReduction` 自动给出 `SearchFP`：因为 `FactorLe` 是
`wordToNat`-拉回语言，由 `Separation.binaryLang_inP_framework` 无条件在 P 中。
这是退化事实，也是第 3 级在当前框架中空真的原因（见
`not_searchFP_imp_not_factorSearchReduction`）。 -/
theorem searchFP_of_factorSearchReduction {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp) :
    Separation.SearchFP Separation.FactorSearch polyComp := by
  refine factorLe_in_P_imp_search_FP hred ?_
  unfold FactorLe
  exact Separation.binaryLang_inP_framework Separation.FactorSearch (fun N => N)

/-- **搜索 → 阈值判定桥（P 侧，显式假设）**：由 `FactorSearch` 的 `polyComp` 搜索函数
构造 `FactorLe` 的统一多项式时间判定器。

在忠实模型中这是标准归约（运行搜索函数 `f N`，检查 `f N ≤ m` 且 `f N` 是因子）；
`BinarySearchReduction` 没有打包这一方向（它只有 BQP 侧的 `search_to_binary`），故这里
把它显式记为假设。 -/
def SearchToThresholdP (polyComp : (ℕ → ℕ) → Prop) : Prop :=
  Separation.SearchFP Separation.FactorSearch polyComp → QC.PTime.InPUniform FactorLe

/-- **`factorLe_in_P_iff_search_FP_of_bridge`（忠实模型的双向归约骨架）**：
在 `BinarySearchReduction` 假设与显式搜索→阈值判定桥 `SearchToThresholdP` 下，
`FactorLe ∈ P` 与搜索版分解 ∈ `polyComp` 等价。

* `→`：`factorLe_in_P_imp_search_FP`（二分归约）；
* `←`：显式桥 `hbridge`。 -/
theorem factorLe_in_P_iff_search_FP_of_bridge {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hbridge : SearchToThresholdP polyComp) :
    QC.PTime.InPUniform FactorLe ↔ Separation.SearchFP Separation.FactorSearch polyComp :=
  ⟨fun hP => factorLe_in_P_imp_search_FP hred hP, hbridge⟩

/-- 当前框架中搜索→阈值判定桥自动成立：`FactorLe` 无条件在 P 中（退化）。 -/
theorem searchToThresholdP_framework (polyComp : (ℕ → ℕ) → Prop) :
    SearchToThresholdP polyComp :=
  fun _ => by
    unfold FactorLe
    exact Separation.binaryLang_inP_framework Separation.FactorSearch (fun N => N)

/-- **`factorLe_in_P_iff_search_FP`（当前框架版本）**：在 `BinarySearchReduction` 假设下，
`FactorLe ∈ P ↔ 搜索版 ∈ polyComp`。反向在本框架中由上述退化自动成立；忠实模型中的
非退化版本见 `factorLe_in_P_iff_search_FP_of_bridge`。 -/
theorem factorLe_in_P_iff_search_FP {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp) :
    QC.PTime.InPUniform FactorLe ↔ Separation.SearchFP Separation.FactorSearch polyComp :=
  factorLe_in_P_iff_search_FP_of_bridge hred (searchToThresholdP_framework polyComp)

/-- 接口核对：`SearchBQPWith` 按定义就是 `SearchFP`（`Separation.searchBQPWith_iff`）。
它是函数复杂度版的**搜索**接口，本身不是搜索→判定桥；搜索→判定桥是
`BinarySearchReduction.search_to_binary`（BQP 侧）或 `SearchToThresholdBQP`。 -/
theorem searchBQPWith_factorSearch_iff (BQPSearch : (ℕ → ℕ) → Prop) :
    Separation.SearchBQPWith BQPSearch Separation.FactorSearch ↔
      Separation.SearchFP Separation.FactorSearch BQPSearch :=
  Separation.searchBQPWith_iff BQPSearch Separation.FactorSearch

/-! ## 第 3 级：逆否——搜索 ∉ FP → 阈值语言 ∉ P -/

/-- **`search_not_FP_imp_factorLe_not_P`**：在 `BinarySearchReduction` 假设下，若搜索版
分解不在 `polyComp` 中，则阈值语言 `FactorLe` 不在 P 中。

证明：`FactorLe ∈ P` + 二分归约给出 `SearchFP FactorSearch polyComp`，与 `hnot` 矛盾。 -/
theorem search_not_FP_imp_factorLe_not_P {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hnot : ¬ Separation.SearchFP Separation.FactorSearch polyComp) :
    ¬ QC.PTime.InPUniform FactorLe :=
  fun hP => hnot (factorLe_in_P_imp_search_FP hred hP)

/-- **`factoring_witness_separation`**：同一个未证前提
`¬ SearchFP FactorSearch polyComp` 同时给出

* `¬ InPUniform FactorLe`（阈值语言不在 P；`search_not_FP_imp_factorLe_not_P`）；
* `¬ P_eq_BQP`（由 `Separation.factoring_search_not_FP_imp_P_ne_BQP`）。

这就是"以合数分解为见证"的分离骨架：`FactorLe` 是正确见证（阈值语言），而唯一未证
前提是搜索版分解 ∉ FP。`hSearch : SearchBQP FactorSearch` 显式记录 Shor 搜索侧。 -/
theorem factoring_witness_separation {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hSearch : Separation.SearchBQP Separation.FactorSearch) :
    (¬ Separation.SearchFP Separation.FactorSearch polyComp → ¬ QC.PTime.InPUniform FactorLe) ∧
      (¬ Separation.SearchFP Separation.FactorSearch polyComp → ¬ Separation.P_eq_BQP) :=
  ⟨search_not_FP_imp_factorLe_not_P hred,
    Separation.factoring_search_not_FP_imp_P_ne_BQP hred hSearch⟩

/-- `factoring_witness_separation` 的规范版本：用当前框架中无条件可证的
`Separation.searchBQP_factorSearch` 代替显式 `hSearch`。注意这是当前抽象模型
（`SearchBQP` 是 `.any`）的退化便利；忠实模型中应保留显式 `hSearch`。 -/
theorem factoring_witness_separation_canonical {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp) :
    (¬ Separation.SearchFP Separation.FactorSearch polyComp → ¬ QC.PTime.InPUniform FactorLe) ∧
      (¬ Separation.SearchFP Separation.FactorSearch polyComp → ¬ Separation.P_eq_BQP) :=
  factoring_witness_separation hred Separation.searchBQP_factorSearch

/-- `factoring_witness_separation` 的应用形式：在未证前提 `¬ SearchFP` 下同时得到
`¬ FactorLe ∈ P` 与 `¬ P_eq_BQP`。 -/
theorem factoring_witness_separation_applied {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hSearch : Separation.SearchBQP Separation.FactorSearch)
    (hnot : ¬ Separation.SearchFP Separation.FactorSearch polyComp) :
    ¬ QC.PTime.InPUniform FactorLe ∧ ¬ Separation.P_eq_BQP :=
  ⟨(factoring_witness_separation hred hSearch).1 hnot,
    (factoring_witness_separation hred hSearch).2 hnot⟩

/-- 应用形式的规范版本（用 `Separation.searchBQP_factorSearch`）。 -/
theorem factoring_witness_separation_canonical_applied {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hnot : ¬ Separation.SearchFP Separation.FactorSearch polyComp) :
    ¬ QC.PTime.InPUniform FactorLe ∧ ¬ Separation.P_eq_BQP :=
  factoring_witness_separation_applied hred Separation.searchBQP_factorSearch hnot

/-- **公开问题谓词（未证）**：搜索版分解不在目标函数复杂度谓词 `polyComp` 中。
`factoring_witness_separation` 的唯一未证前提就是它；本文件不证明它。 -/
def FactoringSearchNotFP (polyComp : (ℕ → ℕ) → Prop) : Prop :=
  ¬ Separation.SearchFP Separation.FactorSearch polyComp

/-- 用公开问题谓词表述的应用形式：`hopen : FactoringSearchNotFP polyComp` 同时给出
`¬ FactorLe ∈ P` 与 `¬ P_eq_BQP`。 -/
theorem factoring_witness_separation_of_open {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hSearch : Separation.SearchBQP Separation.FactorSearch)
    (hopen : FactoringSearchNotFP polyComp) :
    ¬ QC.PTime.InPUniform FactorLe ∧ ¬ Separation.P_eq_BQP :=
  factoring_witness_separation_applied hred hSearch hopen

/-- **当前框架的不相容性（诚实边界）**：`hred : BinarySearchReduction` 自动给出
`SearchFP`（`searchFP_of_factorSearchReduction`），故 `¬ SearchFP` 蕴含 `¬ hred`。
因此在当前退化框架中，第 3 级的两个前提 `hred` 与 `¬ SearchFP` 不可能同时成立；
第 3 级定理只作为忠实模型中的归约骨架。 -/
theorem not_searchFP_imp_not_factorSearchReduction {polyComp : (ℕ → ℕ) → Prop}
    (hnot : ¬ Separation.SearchFP Separation.FactorSearch polyComp) :
    ¬ Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp :=
  fun hred => hnot (searchFP_of_factorSearchReduction hred)

/-! ## 第 4 级：BQP 侧——Shor 给出阈值语言在 BQP -/

/-- **平凡版（当前框架）**：`InBQP` 是 top（`Separation.inBQP_any`），故 `FactorLe`
无条件在 `InBQP` 中。如实记录：这一条在当前抽象模型中没有计算内容。 -/
theorem factorLe_in_BQP_trivial : QC.BQPClass.InBQP FactorLe :=
  Separation.inBQP_any FactorLe

/-- **搜索 → 阈值判定桥（BQP 侧，忠实模型真正需要的归约假设）**：由 Shor 的搜索算法
`SearchBQP FactorSearch` 得到 `FactorLe` 的 BQP 判定器。

当前框架中 `InBQP` 是 top 使这个桥自动成立；在忠实模型中它是"搜索⇒判定"的实质归约
（例如需要搜索算法给出最小因子，或把阈值判定归约到搜索）。 -/
def SearchToThresholdBQP : Prop :=
  Separation.SearchBQP Separation.FactorSearch → QC.BQPClass.InBQP FactorLe

/-- **条件版（桥接口）**：给定 Shor 搜索与搜索→阈值判定桥，得 `FactorLe ∈ BQP`。 -/
theorem factorLe_in_BQP_of_bridge
    (hshor : Separation.SearchBQP Separation.FactorSearch)
    (hbridge : SearchToThresholdBQP) :
    QC.BQPClass.InBQP FactorLe :=
  hbridge hshor

/-- 搜索→阈值判定桥的一个来源：`BinarySearchReduction` 的 `search_to_binary` 字段。
注意该字段本身也是 `BinarySearchReduction` 的显式假设（当前框架中由 `inBQP_any` 自动
满足），不是已证的 Shor 归约。 -/
theorem searchToThresholdBQP_of_reduction {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp) :
    SearchToThresholdBQP := by
  intro hshor
  unfold FactorLe
  exact hred.search_to_binary hshor

/-- **`factorLe_in_BQP_of_shor`（条件版，含 `BinarySearchReduction`）**：
在 Shor 搜索 `SearchBQP FactorSearch` 与带有搜索→判定桥的二分归约结构下，
`FactorLe ∈ BQP`。

注意当前框架中该结论由 `factorLe_in_BQP_trivial` 无条件成立；本定理的价值是显式记录
忠实模型真正需要的两个假设：Shor 搜索与搜索→阈值判定归约。 -/
theorem factorLe_in_BQP_of_shor {polyComp : (ℕ → ℕ) → Prop}
    (hred : Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp)
    (hshor : Separation.SearchBQP Separation.FactorSearch) :
    QC.BQPClass.InBQP FactorLe :=
  factorLe_in_BQP_of_bridge hshor (searchToThresholdBQP_of_reduction hred)

/-- **条件版的 `Prop` 形式（桥接口）**：Shor 搜索 + 搜索→阈值判定桥 ⇒ `FactorLe ∈ BQP`。 -/
def FactorLeBQPConditional : Prop :=
  Separation.SearchBQP Separation.FactorSearch → SearchToThresholdBQP →
    QC.BQPClass.InBQP FactorLe

/-- **`factorLe_in_BQP_conditional`**：`FactorLeBQPConditional` 的机检证明。 -/
theorem factorLe_in_BQP_conditional : FactorLeBQPConditional :=
  fun hshor hbridge => hbridge hshor

/-- **条件版的 `Prop` 形式（归约结构版）**：对任意 `polyComp`，给定
`BinarySearchReduction FactorSearch (fun N => N) polyComp`（提供 `search_to_binary`）
与 Shor 搜索，则 `FactorLe ∈ BQP`。 -/
def FactorLeBQPConditionalReduction : Prop :=
  ∀ (polyComp : (ℕ → ℕ) → Prop),
    Separation.BinarySearchReduction Separation.FactorSearch (fun N => N) polyComp →
      Separation.SearchBQP Separation.FactorSearch → QC.BQPClass.InBQP FactorLe

/-- **`factorLe_in_BQP_conditionalReduction`**：`FactorLeBQPConditionalReduction` 的
机检证明。 -/
theorem factorLe_in_BQP_conditionalReduction : FactorLeBQPConditionalReduction :=
  fun _ hred hshor => factorLe_in_BQP_of_shor hred hshor

/-! ### Shor 侧引用：`ShorEnd.end_to_end`、`mass_ge_phi_over_r`、`ShorKappa.shor_kappa_eq_one` -/

/-- **Shor 端到端主定理给出 `FactorSearch` 解**：引用 `QC.ShorEnd.end_to_end`。
在 `N = p·q`（`p, q` 奇素数）、好样本 `a` 与 `2·(orderOf a)² ≤ 2^n` 下，`end_to_end`
给出窗口质量下界、可恢复的测量值与非平凡因子 `HasNontrivialFactor (p*q)`；经
`Separation.factorSearch_iff_hasNontrivialFactor` 即得 `∃ d, FactorSearch (p*q) d`。

这是 Shor 侧"搜索版分解有解"的实质来源；它本身不形式化 Shor 的电路/均匀复杂度，
后者见 `ShorEnd`/`ShorKappa`。 -/
theorem shor_end_to_end_gives_factorSearch {p q n : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp2 : 2 < p) (hq2 : 2 < q)
    [NeZero (p * q)] (a : (ZMod (p * q))ˣ)
    (hgood : QC.ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ∃ d : ℕ, Separation.FactorSearch (p * q) d := by
  obtain ⟨_, k, _hk, _hrec, hfac⟩ :=
    QC.ShorEnd.end_to_end hp hq hp2 hq2 a hgood h2r2
  exact (Separation.factorSearch_iff_hasNontrivialFactor (p * q)).mpr hfac

/-- **Shor 真实 Born 窗口质量下界**：引用 `QC.ShorEnd.mass_ge_phi_over_r`，即
`φ(r)/(3π²·r) ≤ mass n N a`（`r = orderOf a`，`2r² ≤ 2^n`）。这是 `end_to_end` 的
第一级内容。 -/
theorem shor_mass_ge_phi_over_r_citation (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) ≤
      QC.ShorEnd.mass n N a :=
  QC.ShorEnd.mass_ge_phi_over_r n N a hr h2r2

/-- **Shor 过程的机器识别（引用 `ShorKappa.shor_kappa_eq_one`）**：Shor 求阶过程被
识别为一次选择机器 `oneMachine` 的一次运行加确定性后处理，其 κ⃗ 恰为 1，且其全部
概率内容等于 `Shor.successProb`。 -/
theorem shor_kappa_eq_one_citation : QC.ShorKappa.ShorHasKappaOne :=
  QC.ShorKappa.shor_kappa_eq_one

/-- `shor_kappa_eq_one` 的机器层结论：`oneMachine` 的 `κ⃗ = 1`（上界 + 下界）。 -/
theorem shor_kappa_one_machine :
    QC.Kappa.KappaLe QC.ShorKappa.oneMachine 1 ∧
      ¬ QC.Kappa.KappaLe QC.ShorKappa.oneMachine 0 :=
  QC.ShorKappa.shor_kappa_eq_one.machine_kappa_one

/-- `shor_kappa_eq_one` 的概率内容：对每个一次选择实例 `S : ShorOneChoice n`，
`∑ k, [S.good k] · Pr[k] = Shor.successProb S`。这给出 `Shor.successProb` 与
Born 概率层的接口。 -/
theorem shor_successProb_citation (n : ℕ) (S : QC.Shor.ShorOneChoice n) :
    (∑ k, if S.good k = true then
        QC.Quantum.probAt (QC.Quantum.uniform n (QC.ArbN.hAmp n)) k else 0) =
      QC.Shor.successProb S :=
  QC.ShorKappa.shor_kappa_eq_one.shor_one_choice n S

/-- 当前抽象模型中的 Shor 搜索接口 `SearchBQP FactorSearch`（引用
`Separation.searchBQP_factorSearch`）。如 `SearchBQP` 的诚实边界所示，它是
`searchBQP_any` 的实例，本身不带真实量子计算内容；真实内容在 `ShorEnd` 的端到端
质量分析与 `ShorKappa` 的机器识别中。 -/
theorem shor_searchBQP_citation : Separation.SearchBQP Separation.FactorSearch :=
  Separation.searchBQP_factorSearch

/-! ### 算术接口（`FactorArith`） -/

/-- 非平凡真因子 ↔ 素数真因子（引用 `FactorArith.factoring_iff_selection`）。 -/
theorem factoring_iff_selection_citation {N : ℕ} (hN : 2 ≤ N) :
    (∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N) ↔
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ N ∧ p < N :=
  QC.FactorArith.factoring_iff_selection hN

/-- 最小素因子给出 `FactorSearch` 的规范解（引用 `spf_prime`、`spf_lt_self`、`spf_dvd`）。 -/
theorem factorSearch_spf {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    Separation.FactorSearch N (QC.FactorArith.smallestPrimeFactor N) :=
  ⟨(QC.FactorArith.spf_prime hN).one_lt,
    QC.FactorArith.spf_lt_self hN hcomp,
    QC.FactorArith.spf_dvd hN⟩

/-- `spf_min`：最小素因子不超过任何素因子（引用 `FactorArith.spf_min`）。 -/
theorem spf_min_citation {N p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ N) (hN : 2 ≤ N) :
    QC.FactorArith.smallestPrimeFactor N ≤ p :=
  QC.FactorArith.spf_min hp hdvd hN

/-! ## 第 5 级：判定版不能作见证（AKS 更正） -/

/-- **`composite_not_witness`**：若判定版 `CompositeLang` 在 P 中
（`PTime.InPUniform CompositeLang`），则它不可能成为"在 BQP 中但不在 P 中"的分离见证。
直接引用 `Separation.composite_cannot_separate`。

结合 AKS 2002（`AKSInterface`）与 `composite_in_P_aks`，判定版在 P 中；因此正确见证
必须是阈值语言 `FactorLe` 的**搜索版**，而不是合成数判定版。 -/
theorem composite_not_witness (hP : QC.PTime.InPUniform Separation.CompositeLang) :
    ¬ (QC.BQPClass.InBQP Separation.CompositeLang ∧
      ¬ QC.PTime.InPUniform Separation.CompositeLang) :=
  Separation.composite_cannot_separate hP

/-- **`composite_not_witness_aks`**：以显式 AKS 接口（素性判定在 P）为假设，判定版
`CompositeLang ∈ P`（`composite_in_P_aks`），故不能作分离见证。 -/
theorem composite_not_witness_aks (hAKS : Separation.AKSInterface) :
    ¬ (QC.BQPClass.InBQP Separation.CompositeLang ∧
      ¬ QC.PTime.InPUniform Separation.CompositeLang) :=
  Separation.composite_cannot_separate (Separation.composite_in_P_aks hAKS)

/-- **`composite_not_witness_unconditional`**：当前框架中 `CompositeLang ∈ P` 无条件成立
（`Separation.composite_in_P`），故判定版不能作分离见证（无条件形式）。注意这依赖当前
框架的 P 退化，并非 AKS 的独立证明。 -/
theorem composite_not_witness_unconditional :
    ¬ (QC.BQPClass.InBQP Separation.CompositeLang ∧
      ¬ QC.PTime.InPUniform Separation.CompositeLang) :=
  Separation.composite_not_separation_witness

/-- **判定版 ≠ 阈值版**：`CompositeLang` 与 `FactorLe` 是不同的语言
（引用 `Separation.compositeLang_ne_binaryLang_factorSearch`）。因此
`CompositeLang ∈ P`（AKS）不能直接用于二分归约所需的阈值判定。 -/
theorem compositeLang_ne_factorLe : Separation.CompositeLang ≠ FactorLe := by
  unfold FactorLe
  exact Separation.compositeLang_ne_binaryLang_factorSearch (fun N => N)

/-- 判定版在 P 中（引用 `Separation.composite_in_P`；当前框架无条件成立）。 -/
theorem composite_in_P_citation : QC.PTime.InPUniform Separation.CompositeLang :=
  Separation.composite_in_P

/-- 当前框架中 AKS 接口由 P 退化自动成立（引用 `Separation.aksInterface_framework`）。
**这不是对 AKS 的证明**；`AKSInterface` 在忠实模型中仍是显式假设。 -/
theorem aksInterface_framework_citation : Separation.AKSInterface :=
  Separation.aksInterface_framework

/-! ## 第 6 级：诚实边界与结构性见证 -/

/-- **经典 `P ≠ BQP` 仍未证**：当前框架的 `not_P_eq_BQP` 是模型退化事实
（`InBQP` 为 top），不能当作经典分离。这里重述该退化事实以示区分。 -/
theorem framework_not_P_eq_BQP : ¬ Separation.P_eq_BQP :=
  Separation.not_P_eq_BQP

/-- 在当前框架中 `FactorLe` 无条件在 P 中（因为它是 `wordToNat`-拉回语言）。这是
第 2/3 级在当前框架空真的直接原因。 -/
theorem factorLe_in_P_framework : QC.PTime.InPUniform FactorLe := by
  unfold FactorLe
  exact Separation.binaryLang_inP_framework Separation.FactorSearch (fun N => N)

/-- `InBQP` 是 top（引用 `Separation.inBQP_any`）的显式记录。 -/
theorem inBQP_any_citation : ∀ L : QC.Decision.Word → Prop, QC.BQPClass.InBQP L :=
  Separation.inBQP_any

/-- `SearchFP FactorSearch` 对弱谓词 `fun _ => True` 可证（引用
`Separation.searchFP_factorSearch_top`）。这警示分离所需的
`¬ SearchFP FactorSearch polyComp` 必须针对真正的函数复杂度谓词。 -/
theorem searchFP_factorSearch_top_citation :
    Separation.SearchFP Separation.FactorSearch (fun _ : ℕ → ℕ => True) :=
  Separation.searchFP_factorSearch_top

/-- `SearchFP FactorSearch` 对增长界 `CBTMPoly.IsPolynomial` 也可证（引用
`Separation.searchFP_factorSearch_isPolynomial`）：增长界不是可计算性，不能当
`polyComp`。 -/
theorem searchFP_factorSearch_isPolynomial_citation :
    Separation.SearchFP Separation.FactorSearch QC.CBTMPoly.IsPolynomial :=
  Separation.searchFP_factorSearch_isPolynomial

/-- **结构性见证 1：受限机读不到 token `#`**（引用 `InputFormat.p_cannot_read_hash`）。
分解输入格式 `factorInput N` 的末位恰是 `#`（`InputFormat.factorInput_last`）；
`#` 的虚部为 `true`（`InputFormat.hash_not_classical`），而受限（P 侧）机器的字母表
`⊆ {zero, one}`，故 `F4.beta ∉ M.alphabet`。这是符号层/格式层的结构性事实。 -/
theorem restricted_machine_cannot_read_hash (M : Mp.CBTM) (hM : M.IsRestricted) :
    Mp.F4.beta ∉ M.alphabet :=
  QC.InputFormat.p_cannot_read_hash M hM

/-- 分解输入格式 `factorInput N` 的末位恰是 token `#`。 -/
theorem factorInput_ends_with_hash (N : ℕ) :
    (QC.InputFormat.factorInput N).getLast? = some QC.InputFormat.separator :=
  QC.InputFormat.factorInput_last N

/-- `#` 的虚部为 `true`：它不是经典分隔符，读到即触发分支/选择。 -/
theorem hash_token_not_classical : Mp.F4.beta.im = true :=
  QC.InputFormat.hash_not_classical

/-- **结构性见证打包**：框架内分离 `P_F ⊊ BQP_F_aligned`、`BQP_F_aligned = univ`、
受限机不能读 `#`、分解输入格式以 `#` 结尾。四项并置说明符号层分解见证是结构性的：
其 P 侧不可读性来自受限字母表，而不是经典 `P ≠ BQP`。 -/
theorem structural_witness_summary :
    (Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧
        ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F)) ∧
      Mp.QChoice.BQP_F_aligned = Set.univ ∧
        (∀ (M : Mp.CBTM), M.IsRestricted → Mp.F4.beta ∉ M.alphabet) ∧
          (∀ N : ℕ, (QC.InputFormat.factorInput N).getLast? =
            some QC.InputFormat.separator) :=
  ⟨Separation.framework_separation, QC.BQPDegeneracy.bqp_F_aligned_eq_univ,
    fun M hM => QC.InputFormat.p_cannot_read_hash M hM,
    fun N => QC.InputFormat.factorInput_last N⟩

/-- 框架内分离的见证 `ContainsImTrueAligned` 不在 `P_F` 中，且 `BQP_F_aligned` 是全集
（引用 `BQPDegeneracy.witness_not_in_P_F`、`bqp_F_aligned_eq_univ`）。这再次说明框架内
分离是"受限机类 ⊊ 全集"的结构性结论。 -/
theorem framework_witness_not_classical :
    ¬ Mp.IsP_F Mp.QChoice.ContainsImTrueAligned ∧
      Mp.QChoice.BQP_F_aligned = Set.univ :=
  ⟨QC.BQPDegeneracy.witness_not_in_P_F, QC.BQPDegeneracy.bqp_F_aligned_eq_univ⟩

/-- **格式像上的 token 恒真不能给出分离**：引用
`InputFormat.no_separation_from_format_alone`。在分解输入格式的像上"含 token"恒真，
去掉 `#` 的数据串恒假，且旧标记见证 `MarkerLang` 属于受限域 P 类；故仅凭符号层
aligned/token 格式不能得到经典分离。 -/
theorem no_separation_from_format_alone_citation :
    QC.InputFormat.FormatTokenLang = QC.InputFormat.FormatImage ∧
      (∀ w ∈ QC.InputFormat.FormatImage, w ∈ Mp.QChoice.ContainsImTrue) ∧
        (∀ N : ℕ, QC.InputFormat.encodeC4 (QC.InputFormat.bitsOfNat N) ∉
            Mp.QChoice.ContainsImTrue) ∧
          QC.Padding.IsP_0 QC.Padding.MarkerLang :=
  QC.InputFormat.no_separation_from_format_alone

/-- 当前框架中 `P_eq_BQP` 可被证伪（退化），与经典 `P ≠ BQP` 未证并不矛盾：前者是
`InBQP` 为 top 的模型内事实。 -/
theorem framework_degeneracy_summary :
    (∀ L : QC.Decision.Word → Prop, QC.BQPClass.InBQP L) ∧
      (∀ L : QC.Decision.Word → Prop,
        QC.PTime.InPUniform L ↔ QC.PTrivial.StartInvariant L) ∧
        (∀ R : ℕ → ℕ → Prop, Separation.SearchBQP R) ∧
          (∀ (R : ℕ → ℕ → Prop) (M : ℕ → ℕ),
            QC.PTime.InPUniform (Separation.BinaryLang R M)) ∧
            ¬ Separation.P_eq_BQP :=
  ⟨Separation.inBQP_any, QC.PTrivial.startInvariant_iff_InPUniform,
    Separation.searchBQP_any, Separation.binaryLang_inP_framework,
    Separation.not_P_eq_BQP⟩

/-! ## 公理审计 -/

#print axioms factorLe_eq_binaryLang
#print axioms factorLe_iff
#print axioms factorLe_iff_exists
#print axioms factorLe_pairWord
#print axioms factorLe_prefix_mono
#print axioms factorLe_mono
#print axioms factorLe_iff_search_iff
#print axioms factorSearch_exists_iff_composite
#print axioms factorSearch_iff_hasNontrivialFactor_citation
#print axioms factorLe_pairWord_self_iff_composite
#print axioms not_factorLe_pairWord_six_one
#print axioms composite_six
#print axioms compositeLang_six
#print axioms factorLe_in_P_imp_search_FP
#print axioms factorSearchReduction
#print axioms searchFP_of_factorSearchReduction
#print axioms factorLe_in_P_iff_search_FP_of_bridge
#print axioms searchToThresholdP_framework
#print axioms factorLe_in_P_iff_search_FP
#print axioms searchBQPWith_factorSearch_iff
#print axioms search_not_FP_imp_factorLe_not_P
#print axioms factoring_witness_separation
#print axioms factoring_witness_separation_canonical
#print axioms factoring_witness_separation_applied
#print axioms factoring_witness_separation_canonical_applied
#print axioms factoring_witness_separation_of_open
#print axioms not_searchFP_imp_not_factorSearchReduction
#print axioms factorLe_in_BQP_trivial
#print axioms factorLe_in_BQP_of_bridge
#print axioms searchToThresholdBQP_of_reduction
#print axioms factorLe_in_BQP_of_shor
#print axioms factorLe_in_BQP_conditional
#print axioms factorLe_in_BQP_conditionalReduction
#print axioms shor_end_to_end_gives_factorSearch
#print axioms shor_mass_ge_phi_over_r_citation
#print axioms shor_kappa_eq_one_citation
#print axioms shor_kappa_one_machine
#print axioms shor_successProb_citation
#print axioms shor_searchBQP_citation
#print axioms factoring_iff_selection_citation
#print axioms factorSearch_spf
#print axioms spf_min_citation
#print axioms composite_not_witness
#print axioms composite_not_witness_aks
#print axioms composite_not_witness_unconditional
#print axioms compositeLang_ne_factorLe
#print axioms composite_in_P_citation
#print axioms aksInterface_framework_citation
#print axioms framework_not_P_eq_BQP
#print axioms factorLe_in_P_framework
#print axioms inBQP_any_citation
#print axioms searchFP_factorSearch_top_citation
#print axioms searchFP_factorSearch_isPolynomial_citation
#print axioms restricted_machine_cannot_read_hash
#print axioms factorInput_ends_with_hash
#print axioms hash_token_not_classical
#print axioms structural_witness_summary
#print axioms framework_witness_not_classical
#print axioms no_separation_from_format_alone_citation
#print axioms framework_degeneracy_summary

end FactorWitness
end QC
