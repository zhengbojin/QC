/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.InputFormat
import QC.FactorKappaOne
import QC.ShorKappa
import QC.SelectionNondet
import QC.ShorEnd
import QC.BQPDegeneracy
import QC.Separation

/-!
# QC.HashChoice：`#` 是一次 `r` 元不确定选择；Shor 也是一次选择——κ 相同、语义不同

本文件把下面这句话做成可机检的定理链：

> **`#`（`F4.beta`）是素数集合中的一次 `r` 元不确定选择（计算树分叉）；Shor 求阶也对应
> 一次选择；二者 `κ⃗ = 1` 相同，但成功语义不同（存在量词 vs 概率）。**

## 结论速览（第 5 级文档）

1. **`#` = 一次 `r` 元不确定选择（计算树分叉）。**
   `#` 的 F₄ 解释是 `F4.beta = (true, true)`，虚部标记为 `true`（`hash_is_branch_point`）。
   在 CBTM 中，读到 `#` 时转移集恰有两个元素（`hash_branches`；精确条件是
   `# ∈ M.alphabet`，见 `hash_branches_iff`）；在 `r` 元模型 `RTrigger.RMachine r` 中，
   读到非零标签恰有 `r` 个互异后继（`hash_r_ary`，即 `RMachine.trigger` 字段；
   `hash_r_ary_oneR` 是 `RTrigger.oneRMachine` 的 `oneRNext_trigger` 形式）。
   **`r = 2 ^ n` 时，`Fin (2 ^ n)` 就是 `2 ^ n` 个候选（素数）的编号集合**：
   一次 `2 ^ n` 元分支恰有 `2 ^ n` 个互异后继，可按任意候选族编号（`prime_candidate_selection`），
   其 `κ⃗` 恰为 1（`wide_branch_kappa_one`、`wide_branch_kappa_one_pow2`）。
   对分解，`factorBranchMachine` 在扫描末端一步给出 `N` 个候选 `p < N`
   （`prime_selection_wide_branch`：宽分支、`κ ≤ 1`、存在接受 run 当且仅当存在因子
   `∃ p < N, VerifySpec N p`）；候选可限制为素数（`factorLang_iff_prime_selection`）。
   `prime_selection_one_branch` 给出 `2 ^ n` 元一次选择机器（`κ = 1`）的上述形式。

2. **Shor 的一次测量也是一次选择（`κ⃗ = 1`）。**
   `ShorKappa.shor_kappa_eq_one` 把 Shor 求阶识别为"一次选择机器 `oneMachine` 的一次运行 +
   确定性后处理"：`oneMachine` 的 `κ⃗` 恰为 1，初始格局恰有一次选择，之后整条带无虚部标记、
   全部确定性。`shor_one_choice` 重述该包；`shor_one_choice_global` 是全局 `KappaLe` 版本。
   Shor 的选择空间是 `Fin (2 ^ n)`：`shor_choice_space` 展开 `Shor.ShorOneChoice n` 的
   `good : Fin (2 ^ n) → Bool`，给出基数 `2 ^ n` 与每个测量结果的均匀概率 `2^{-n}`。
   `shor_vs_branch_structure` 给出 `KappaRelative.KappaLeFrom` 的两条 `κ = 1` 实例
   （NP 型分支机器与 Shor 一次选择机器，`SelectionNondet.two_semantics_same_kappa`）。

3. **κ 相同、语义不同：存在 vs 概率。**
   `#` 分支的接受语义是**存在量词**（NP 型）：`factorBranch_decides` 的接受是"存在一条
   到达接受格局的 run"，等价于 `∃ p < N, VerifySpec N p`；`factorBranch_not_all_runs_agree`
   机检了它**不是**所有 run 一致的判定器。`hash_choice_exists_semantics` 打包这一层。
   Shor 的成功语义是**概率**：`shor_probabilistic_semantics` 给出 `successProb` 的
   "命中数 / `2 ^ n`"定义、Born 概率求和恒等式（`Shor.shor_is_one_choice'`）、
   概率有界 `[0, 1]`、重复放大公式，以及 `ShorEnd.end_to_end` 的端到端真实 Born 质量
   下界与非平凡因子结论。`both_kappa_one_but_differ` 把"同一 `κ = 1`、两种成功语义"打包
   （`SelectionNondet.kappa_one_not_enough`、`semantics_not_equivalent`、
   `success_semantics_needed`）。`hash_not_shor` 给出具体反例：存在层通过而概率层不通过
   （`npStyleData`），且两谓词在任何统一载体上都不等价。

4. **"`#` 分叉 = Shor" 只在 κ 计数层成立，在成功语义层不成立。**
   `κ⃗ = 1` 只数"发生了一次选择"（分支步数），它不包含"哪条分支算成功、成功概率多大"的
   信息。`ShorKappa.oneMachine` 与 `SelectionNondet.npMachine` 的 `κ⃗` 同为 1，但前者配
   概率层、后者配存在层；`semantics_not_equivalent` 与 `semantics_independent` 说明两层
   谓词相互独立。**不能从 `κ⃗ = 1` 推出两种语义等价，也不能从 `κ⃗ = 1` 推出任何分离。**

5. **`P ≠ BQP` 仍需搜索版分解 `∉ FP`。**
   `kappa_one_not_separation` 打包：
   * `κ⃗ = 1` 不够（`SelectionNondet.kappa_one_not_enough`）；
   * 当前框架 `IsBQP_aligned` 与 `BQPClass.InBQP` 都是 top（`BQPDegeneracy.bqp_aligned_top`、
     `BQPDegeneracy.bqp_F_aligned_eq_univ`、`Separation.inBQP_any`），`BQP_F_aligned = univ`；
   * 于是框架内 `P_F ⊊ BQP_F_aligned = univ` 只是 `P_F ⊊ univ`，**不是**经典 `P ≠ BQP`；
   * 经典 `P ≠ BQP` 的归约骨架：若搜索版分解 `¬ SearchFP FactorSearch polyComp` 且二分
     归约成立，则 `¬ P_eq_BQP`（`Separation.factoring_search_not_FP_imp_P_ne_BQP`；
     本文件在 `kappa_one_not_separation` 的最后一个合取项中引用它）。
   当前框架内 `Separation.not_P_eq_BQP` 是 `InBQP` 为 top 的退化事实，不能当作分离证据。

## 诚实边界（逐条）

1. **`hash_branches` 的无条件字面版为假。** 工程中实际字段名是 `Mp.CBTM.h_branch_rule`
   （本工程没有 `h_trigger` 字段），且它需要 `F4.beta ∈ M.alphabet`；受限机（`M.IsRestricted`）
   的字母表不含 `F4.beta`，此时
   `(M.transition (q, F4.beta, i)).card = 0`（`hash_branches_restricted`），故
   `card ≠ 2`。本文件给出最强真版本：条件版 `hash_branches` 与充要条件
   `hash_branches_iff`，并显式机检 `hash_branches_not_unconditional`（受限机上不成立）。
   同时 `hash_is_branch_point` 给出 `im = true` 与"读到即分叉"的打包。
2. **`r = 2 ^ n` 的"素数候选"是编号层对应，不是素数搜索算法。** `RTrigger.oneRMachine`
   的 `2 ^ n` 个后继由 `Fin (2 ^ n)` 编号；`prime_candidate_selection` 说明任意
   `2 ^ n` 个素数的候选族可按此编号，分支提供"每个候选一个后继"且 `κ = 1`。它**不**声称
   这些候选在一个给定输入上可计算地枚举出来。分解侧的真实宽分支机器是
   `factorBranchMachine`：候选是全部 `p < N`（`branchEndList N` 长度恰为 `N`），素数限制
   经 `FactorArith.factoring_iff_selection` 得到（`factorBranch_decides` ↔ 素数因子形式）；
   其 `δ` 是任意转移表，搜索与验证都可藏进表里（见 `FactorKappaOne` 的边界说明）。
3. **`#` 与 Shor 不是同一台机器的过程等式。** `hash_branches` 是 `Mp.CBTM`/`F4` 层的
   分支触发；`ShorKappa.oneMachine` 是 `QC.Machine` 的一次选择机器；`ShorEnd.end_to_end`
   是求阶+Bron 概率链。三者由"一次选择、`κ = 1`"这一**结构层**对应相连，而不是构造性的
   过程同构。`factorBranchMachine` 的分支符号是 `Local.endSym`，不是字面的 `F4.beta`；
   二者的对应是"读 token/结束标记后一步宽分支"的语义同型。
4. **概率层不从 `QC.Machine` 的后继关系导出。** 与 `SelectionNondet` 一致：概率层使用
   `Shor.ShorOneChoice` / `Shor.successProb` / `ShorEnd.mass`；本文件没有构造从
   `Machine.next` 到概率测度的桥。因此"同一 κ、两种语义"是并列的机检结论，而非同一台
   机器的概率差构造。
5. **`P ≠ BQP` 未被证明。** 归约骨架的唯一未证前提是搜索版分解不在 `FP`
   （`¬ SearchFP FactorSearch polyComp`）。本文件不声称任何复杂性分离，也不声称
   `κ⃗ = 1` 的计数层结论能推出分离。
6. **无 `sorry` / `admit` / 自造 `axiom` / `native_decide`。** 文件末 `#print axioms` 审计。
   本文件只创建/修改自身，未改动 `lakefile.toml` / `QC.lean` / `Main.lean`，未 commit。

## 分级定理索引

* **第 1 级（`#` = 分叉点）**：`hash_im_true`、`hash_branches`、`hash_branches_iff`、
  `hash_branches_restricted`、`hash_branches_not_unconditional`、`hash_is_branch_point`、
  `hash_is_branch_point_qc`、`hash_r_ary`、`hash_r_ary_oneR`、`wide_branch_kappa_one`、
  `wide_branch_kappa_one_pow2`、`wide_branch_pow2_successors`。
* **第 2 级（素数选择 = 一次宽分支）**：`PrimeCandidateFamily`、`factorBranch_end_wide_branch`、
  `prime_selection_wide_branch`、`prime_selection_one_branch`、`prime_candidate_selection`。
* **第 3 级（Shor = 一次选择）**：`shor_one_choice`、`shor_one_choice_global`、
  `shor_choice_space`、`shor_vs_branch_structure`。
* **第 4 级（语义分歧，主结论）**：`hash_choice_exists_semantics`、
  `shor_end_to_end_probabilistic`、`ShorEndToEnd`、`shor_probabilistic_semantics`、
  `SameKappaDifferSemantics`、`both_kappa_one_but_differ`、`hash_not_shor`、
  `kappa_one_not_separation`。
* **第 5 级**：本节与文件头。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace HashChoice

open QC

/-! ## 第 1 级：`#` 是分叉点 -/

/-- `#`（`F4.beta = (true, true)`）的虚部标记为 `true`：它是 token，不是经典分隔符。 -/
theorem hash_im_true : Mp.F4.im Mp.F4.beta = true :=
  Mp.F4.im_beta

/-- **`hash_branches`（条件版，最强真版本）**：若 `#`（`F4.beta`）在机器字母表中，
则读到 `#` 的转移结果集恰有两个元素——`#` 是计算树的一个二元分叉点。

说明：字面无条件版对受限机为假（`hash_branches_restricted`）；精确充要条件见
`hash_branches_iff`。 -/
theorem hash_branches (M : Mp.CBTM) (q : ℕ) (i : ℤ) (hβ : Mp.F4.beta ∈ M.alphabet) :
    (M.transition (q, Mp.F4.beta, i)).card = 2 :=
  QC.InputFormat.hash_forces_branch M q i hβ

/-- **`#` 分支的充要条件**：`card = 2` 当且仅当 `#` 在机器字母表中。 -/
theorem hash_branches_iff (M : Mp.CBTM) (q : ℕ) (i : ℤ) :
    (M.transition (q, Mp.F4.beta, i)).card = 2 ↔ Mp.F4.beta ∈ M.alphabet :=
  QC.InputFormat.hash_card_two_iff M q i

/-- 受限机读到 `#` 的转移集为空：`card = 0`（不是 2）。 -/
theorem hash_branches_restricted (M : Mp.CBTM) (hM : M.IsRestricted) (q : ℕ) (i : ℤ) :
    (M.transition (q, Mp.F4.beta, i)).card = 0 := by
  rw [QC.InputFormat.restricted_transition_hash_empty M hM q i]
  simp

/-- **字面无条件版为假**：对受限机，`#` 的转移集基数是 0，不是 2。 -/
theorem hash_branches_not_unconditional (M : Mp.CBTM) (hM : M.IsRestricted) (q : ℕ) (i : ℤ) :
    (M.transition (q, Mp.F4.beta, i)).card ≠ 2 := by
  rw [hash_branches_restricted M hM q i]
  decide

/-- **`hash_is_branch_point`：`#` 是分叉点。**
`F4.im F4.beta = true`，且对任何读到 `#` 的 CBTM，转移集恰有两个元素、并存在两个相异
转移结果（真正的分叉）。 -/
theorem hash_is_branch_point :
    Mp.F4.im Mp.F4.beta = true ∧
      ∀ (M : Mp.CBTM) (q : ℕ) (i : ℤ), Mp.F4.beta ∈ M.alphabet →
        (M.transition (q, Mp.F4.beta, i)).card = 2 ∧
          ∃ r₁ r₂ : Mp.CBTMTransResult,
            r₁ ∈ M.transition (q, Mp.F4.beta, i) ∧
              r₂ ∈ M.transition (q, Mp.F4.beta, i) ∧ r₁ ≠ r₂ :=
  ⟨Mp.F4.im_beta, fun M q i hβ =>
    ⟨hash_branches M q i hβ, QC.InputFormat.hash_two_results M q i hβ⟩⟩

/-- 模型层的对照：在 `QC.Machine` 中，读到 `im = true` 的符号 ⇔ 是选择点 ⇔ 有多个相异
后继（`SelectionNondet.selection_iff_multiple`）。 -/
theorem hash_is_branch_point_qc (M : QC.Machine) (c : QC.Config)
    (h : (QC.Read c).im = true) :
    SelectionNondet.SelectionStep M c ∧ SelectionNondet.HasMultipleSucc M c :=
  QC.InputFormat.hash_branch_is_selection M c h

/-- **`hash_r_ary`**：在任意 `r` 元机器 `M : RTrigger.RMachine r` 中，读到非零标签
（选择点）恰有 `r` 个互异后继：存在单射 `f : Fin r → RConfig r`，覆盖全部一步后继。
这就是 `RMachine.trigger` 公理字段的直接形式。 -/
theorem hash_r_ary (r : ℕ) (M : RTrigger.RMachine r) (c : RTrigger.RConfig r)
    (hc : (RTrigger.RRead c).lab ≠ 0) :
    ∃ f : Fin r → RTrigger.RConfig r,
      (∀ i, M.next c (f i)) ∧ Function.Injective f ∧
        (∀ c', M.next c c' → ∃ i, f i = c') :=
  M.trigger c hc

/-- **`hash_r_ary_oneR`**：`RTrigger.oneRMachine` 后继关系上的 `r` 元 trigger 公理：
读到非零标签恰有 `r` 个互异后继（`RTrigger.oneRNext_trigger`）。 -/
theorem hash_r_ary_oneR (r : ℕ) (c : RTrigger.RConfig r)
    (hc : (RTrigger.RRead c).lab ≠ 0) :
    ∃ f : Fin r → RTrigger.RConfig r,
      (∀ i, RTrigger.oneRNext c (f i)) ∧ Function.Injective f ∧
        (∀ c', RTrigger.oneRNext c c' → ∃ i, f i = c') :=
  RTrigger.oneRNext_trigger c hc

/-- 算术引理：`n ≥ 1 ⇒ 2 ≤ 2 ^ n`。 -/
theorem two_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 ≤ 2 ^ n := by
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn

/-- **`wide_branch_kappa_one`**：一次 `r` 元分支步的 `κ⃗` 恰为 1
（`RTrigger.oneR_kappa_eq_one`）。分支宽度 `r` 只影响后继个数，不改变分支步数。 -/
theorem wide_branch_kappa_one (r : ℕ) (hr : 2 ≤ r) :
    RTrigger.RLeFrom (RTrigger.oneRMachine hr) (RTrigger.oneRCfg : RTrigger.RConfig r) 1 ∧
      ¬ RTrigger.RLeFrom (RTrigger.oneRMachine hr) (RTrigger.oneRCfg : RTrigger.RConfig r) 0 :=
  RTrigger.oneR_kappa_eq_one hr

/-- **`wide_branch_kappa_one_pow2`**：`r = 2 ^ n`（`n ≥ 1`）时一次 `2 ^ n` 元选择
的 `κ⃗` 恰为 1。`2 ^ n` 可表示"从 `2 ^ n` 个候选（素数）中选一个"的宽度。 -/
theorem wide_branch_kappa_one_pow2 (n : ℕ) (hn : 1 ≤ n) :
    RTrigger.RLeFrom (RTrigger.oneRMachine (r := 2 ^ n) (two_le_two_pow hn))
        (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) 1 ∧
      ¬ RTrigger.RLeFrom (RTrigger.oneRMachine (r := 2 ^ n) (two_le_two_pow hn))
        (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) 0 :=
  RTrigger.oneR_kappa_eq_one (two_le_two_pow hn)

/-- `r = 2 ^ n` 的一次选择机器在初始格局上恰有 `2 ^ n` 个互异后继，且枚举覆盖全部后继；
后继可视为 `Fin (2 ^ n)` 个候选（素数）的编号。 -/
theorem wide_branch_pow2_successors (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : Fin (2 ^ n) → RTrigger.RConfig (2 ^ n),
      (∀ i, RTrigger.oneRNext (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) (f i)) ∧
        Function.Injective f ∧
        (∀ c', RTrigger.oneRNext (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) c' →
          ∃ i, f i = c') :=
  RTrigger.oneRNext_trigger RTrigger.oneRCfg
    (RTrigger.oneRCfg_read_ne_zero (two_le_two_pow hn))

/-! ## 第 2 级：选素数的分叉 = 一次宽分支 -/

/-- `2^n` 个候选（如素数）的编号：候选族是 `Fin (2 ^ n) → ℕ`，每个候选都是素数。 -/
def PrimeCandidateFamily (n : ℕ) (cand : Fin (2 ^ n) → ℕ) : Prop :=
  ∀ i, Nat.Prime (cand i)

/-- 扫描末端格局处的转移表就是 `branchEndList (wordToNat w)`。 -/
theorem factorBranch_end_delta (w : QC.Decision.Word) :
    QC.FactorKappa.factorBranchMachine.δ (QC.FactorKappa.endCfg w).state
        (QC.Read (QC.FactorKappa.endCfg w)) =
      QC.FactorKappa.branchEndList (QC.Restricted.wordToNat w) := by
  change (QC.FactorKappa.factorScanMachine QC.FactorKappa.branchEndList).δ
    (QC.FactorKappa.endCfg w).state (QC.Read (QC.FactorKappa.endCfg w)) = _
  have hstate : (QC.FactorKappa.endCfg w).state =
      QC.FactorKappa.codeScan w.length (QC.Restricted.wordToNat w) := by
    simp [QC.FactorKappa.endCfg, QC.FactorKappa.scanCfg]
  rw [hstate, QC.FactorKappa.endCfg_read w,
    QC.FactorKappa.factorScanMachine_delta_scan_end]

/-- **`factorBranch_end_wide_branch`**：分解分支机器 `factorBranchMachine` 在扫描末端
格局处一步给出 `branchEndList N`（`N = wordToNat w`）：这是 `N` 个互异候选的宽分支，
当 `N ≥ 2` 时满足 `WideBranch`。 -/
theorem factorBranch_end_wide_branch (w : QC.Decision.Word)
    (hN : 2 ≤ QC.Restricted.wordToNat w) :
    QC.FactorKappa.WideBranch QC.FactorKappa.factorBranchMachine (QC.FactorKappa.endCfg w)
        (QC.FactorKappa.branchEndList (QC.Restricted.wordToNat w)) ∧
      (QC.FactorKappa.branchEndList (QC.Restricted.wordToNat w)).length =
        QC.Restricted.wordToNat w ∧
      (QC.FactorKappa.branchEndList (QC.Restricted.wordToNat w)).Nodup := by
  refine ⟨⟨factorBranch_end_delta w, QC.FactorKappa.branchEndList_nodup_all _,
    ?_⟩, QC.FactorKappa.branchEndList_length_pos (by omega),
    QC.FactorKappa.branchEndList_nodup_all _⟩
  rw [QC.FactorKappa.branchEndList_length_pos (by omega)]
  exact hN

/-- **`prime_selection_wide_branch`**：分解分支机器 `factorBranchMachine` 在扫描末端
一步宽分支，候选为所有 `p < N`（`N = wordToNat w`，共 `N` 个，互异、长度恰为 `N`，
且 `N < 2^|w|`）：

* `κ ≤ 1`（`factorBranch_kappa_le_one`），且 `N ≥ 2` 时 `κ` 恰为 1；
* "存在接受 run"当且仅当 `∃ p < N, VerifySpec N p`（等价于 `FactorLang w`，即存在非平凡
  因子；也等价于存在素数因子候选 `∃ p, Prime p ∧ p ∣ N ∧ p < N`）；
* 该接受语义是存在量词（NP 型），不是所有 run 一致（见 `hash_choice_exists_semantics`）。 -/
theorem prime_selection_wide_branch (w : QC.Decision.Word)
    (hN : 2 ≤ QC.Restricted.wordToNat w) :
    QC.Restricted.LocKappaLeFrom QC.FactorKappa.factorBranchMachine (QC.Local.start' w) 1 ∧
      ¬ QC.Restricted.LocKappaLeFrom QC.FactorKappa.factorBranchMachine (QC.Local.start' w) 0 ∧
      (QC.FactorKappa.LocAcceptsFrom QC.FactorKappa.factorBranchMachine
          (fun c => c.state = QC.FactorKappa.accState) (QC.Local.start' w) ↔
        ∃ p < QC.Restricted.wordToNat w,
          QC.FactorKappa.VerifySpec (QC.Restricted.wordToNat w) p) ∧
      (QC.FactorKappa.LocAcceptsFrom QC.FactorKappa.factorBranchMachine
          (fun c => c.state = QC.FactorKappa.accState) (QC.Local.start' w) ↔
        QC.Restricted.FactorLang w) ∧
      (QC.FactorKappa.LocAcceptsFrom QC.FactorKappa.factorBranchMachine
          (fun c => c.state = QC.FactorKappa.accState) (QC.Local.start' w) ↔
        ∃ p, Nat.Prime p ∧ p ∣ QC.Restricted.wordToNat w ∧
          p < QC.Restricted.wordToNat w) ∧
      QC.FactorKappa.WideBranch QC.FactorKappa.factorBranchMachine
        (QC.FactorKappa.endCfg w) (QC.FactorKappa.branchEndList (QC.Restricted.wordToNat w)) ∧
      (QC.FactorKappa.branchEndList (QC.Restricted.wordToNat w)).length =
        QC.Restricted.wordToNat w ∧
      QC.Restricted.wordToNat w < 2 ^ w.length := by
  have hw := factorBranch_end_wide_branch w hN
  refine ⟨QC.FactorKappa.factorBranch_kappa_le_one w,
    (QC.FactorKappa.factorBranch_kappa_eq_one hN).2,
    QC.FactorKappa.factorBranch_accepts_iff_verifySpec w,
    QC.FactorKappa.factorBranch_decides w, ?_, hw.1, hw.2.1, ?_⟩
  · exact (QC.FactorKappa.factorBranch_decides w).trans
      (QC.FactorKappa.factorLang_iff_prime_selection w)
  · have hlt := QC.FactorKappa.factorBranch_width_lt w hN
    rw [factorBranch_end_delta w, hw.2.1] at hlt
    exact hlt

/-- **`prime_selection_one_branch`**：从 `2 ^ n` 个候选（素数）中选一个的一次选择机器
`RTrigger.oneRMachine`（元数 `r = 2 ^ n`，`n ≥ 1`）提供 `2 ^ n` 个互异后继，且 `κ⃗ = 1`。
`Fin (2 ^ n)` 正是候选编号集合。 -/
theorem prime_selection_one_branch (n : ℕ) (hn : 1 ≤ n) :
    (∃ f : Fin (2 ^ n) → RTrigger.RConfig (2 ^ n),
      (∀ i, RTrigger.oneRNext (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) (f i)) ∧
        Function.Injective f) ∧
      RTrigger.RLeFrom (RTrigger.oneRMachine (r := 2 ^ n) (two_le_two_pow hn))
          (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) 1 ∧
        ¬ RTrigger.RLeFrom (RTrigger.oneRMachine (r := 2 ^ n) (two_le_two_pow hn))
          (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) 0 := by
  refine ⟨?_, RTrigger.oneR_kappa_eq_one (two_le_two_pow hn)⟩
  obtain ⟨f, hf, hinj, _⟩ := RTrigger.oneRNext_trigger
    (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n))
    (RTrigger.oneRCfg_read_ne_zero (two_le_two_pow hn))
  exact ⟨f, hf, hinj⟩

/-- **`prime_candidate_selection`**：对任意 `2 ^ n` 个素数的候选族
`cand : Fin (2 ^ n) → ℕ`，`2 ^ n` 元一次选择机器给出每个候选一个互异分支后继，
且 `κ⃗ = 1`。这是"从 `2 ^ n` 个候选素数中选一个"的编号层形式化。 -/
theorem prime_candidate_selection (n : ℕ) (hn : 1 ≤ n)
    (cand : Fin (2 ^ n) → ℕ) (hcand : PrimeCandidateFamily n cand) :
    (∃ f : Fin (2 ^ n) → RTrigger.RConfig (2 ^ n),
      (∀ i, RTrigger.oneRNext (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) (f i)) ∧
        Function.Injective f ∧
        (∀ i, Nat.Prime (cand i))) ∧
      RTrigger.RLeFrom (RTrigger.oneRMachine (r := 2 ^ n) (two_le_two_pow hn))
          (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) 1 ∧
        ¬ RTrigger.RLeFrom (RTrigger.oneRMachine (r := 2 ^ n) (two_le_two_pow hn))
          (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n)) 0 := by
  obtain ⟨f, hf, hinj, _⟩ := RTrigger.oneRNext_trigger
    (RTrigger.oneRCfg : RTrigger.RConfig (2 ^ n))
    (RTrigger.oneRCfg_read_ne_zero (two_le_two_pow hn))
  exact ⟨⟨f, hf, hinj, hcand⟩, RTrigger.oneR_kappa_eq_one (two_le_two_pow hn)⟩

/-! ## 第 3 级：Shor = 一次选择 -/

/-- **`shor_one_choice`**：Shor 求阶被识别为"一次选择机器 `oneMachine` 的一次运行 +
确定性后处理"（重述 `ShorKappa.shor_kappa_eq_one`）。其中打包了 `oneMachine` 的 `κ⃗ = 1`、
初始格局恰好一次选择、选择之后全确定性、以及 `ShorOneChoice` 的全部概率内容。 -/
theorem shor_one_choice : ShorKappa.ShorHasKappaOne :=
  ShorKappa.shor_kappa_eq_one

/-- `ShorKappa.oneMachine` 的全局选择层数恰为 1（`ShorKappa.one_kappa_eq_one` 的重述）。 -/
theorem shor_one_choice_global :
    Kappa.KappaLe ShorKappa.oneMachine 1 ∧ ¬ Kappa.KappaLe ShorKappa.oneMachine 0 :=
  ShorKappa.one_kappa_eq_one

/-- **`shor_choice_space`**：Shor 一次选择模型 `Shor.ShorOneChoice n` 的选择空间是
`Fin (2 ^ n)`。第一条按定义展开 `good : Fin (2 ^ n) → Bool`（`S.good = fun k => S.good k`）；
每个 `k : Fin (2 ^ n)` 给出成功/失败；空间基数为 `2 ^ n`，且每个测量结果的 Born 概率为
`2^{-n}`（`Shor.shor_outcome_uniform`）。 -/
theorem shor_choice_space (n : ℕ) :
    (∀ S : Shor.ShorOneChoice n, S.good = (fun k : Fin (2 ^ n) => S.good k)) ∧
      (∀ S : Shor.ShorOneChoice n, ∀ k : Fin (2 ^ n),
        S.good k = true ∨ S.good k = false) ∧
      (Fintype.card (Fin (2 ^ n)) = 2 ^ n) ∧
      (∀ k : Fin (2 ^ n),
        Quantum.probAt (Quantum.uniform n (ArbN.hAmp n)) k = (1 / 2 : ℝ) ^ n) := by
  refine ⟨fun S => rfl, ?_, Fintype.card_fin _, fun k => Shor.shor_outcome_uniform k⟩
  intro S k
  cases S.good k <;> simp

/-- **`shor_vs_branch_structure`**：结构对应——分支机器（NP 型 `npMachine`）与 Shor
一次选择机器（`ShorKappa.oneMachine`）都是一次选择：二者各自从起点取得
`KappaRelative.KappaLeFrom _ _ 1` 且不是 0 层（`SelectionNondet.two_semantics_same_kappa`）。
这仅在 κ 计数层对应，成功语义不同见第 4 级。 -/
theorem shor_vs_branch_structure :
    (KappaRelative.KappaLeFrom SelectionNondet.npMachine SelectionNondet.npStart 1 ∧
      ¬ KappaRelative.KappaLeFrom SelectionNondet.npMachine SelectionNondet.npStart 0) ∧
    (KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 1 ∧
      ¬ KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 0) :=
  SelectionNondet.two_semantics_same_kappa

/-! ## 第 4 级：语义分歧（主结论） -/

/-- **`hash_choice_exists_semantics`**：`#` 分支的接受是**存在量词**（NP 型）。

* NP 型一次选择机器 `npMachine` 存在到达"验证位 = 1"格局的可达路径；
* 分解分支机器 `factorBranchMachine` 的接受是"存在一条到达接受格局的 run"，等价于
  `∃ p < N, VerifySpec N p`，也等价于 `FactorLang w` 与"存在素数因子候选"；
* 它**不是**"所有 run 一致"的判定器（`factorBranch_not_all_runs_agree`）。 -/
theorem hash_choice_exists_semantics :
    (SelectionNondet.ExistsAccept SelectionNondet.npMachine SelectionNondet.npStart
        (fun c => (c.tape 0).re = 1)) ∧
      (∀ w : QC.Decision.Word,
        (QC.FactorKappa.LocAcceptsFrom QC.FactorKappa.factorBranchMachine
            (fun c => c.state = QC.FactorKappa.accState) (QC.Local.start' w) ↔
          ∃ p < QC.Restricted.wordToNat w,
            QC.FactorKappa.VerifySpec (QC.Restricted.wordToNat w) p)) ∧
      (∀ w : QC.Decision.Word,
        (QC.FactorKappa.LocAcceptsFrom QC.FactorKappa.factorBranchMachine
            (fun c => c.state = QC.FactorKappa.accState) (QC.Local.start' w) ↔
          QC.Restricted.FactorLang w)) ∧
      (∀ w : QC.Decision.Word,
        (QC.FactorKappa.LocAcceptsFrom QC.FactorKappa.factorBranchMachine
            (fun c => c.state = QC.FactorKappa.accState) (QC.Local.start' w) ↔
          ∃ p, Nat.Prime p ∧ p ∣ QC.Restricted.wordToNat w ∧
            p < QC.Restricted.wordToNat w)) ∧
      (¬ ∀ (w : QC.Decision.Word) (c : QC.Config),
        QC.Reach (QC.Restricted.LocStep QC.FactorKappa.factorBranchMachine)
            (QC.Local.start' w) c →
          QC.Restricted.LocHalted QC.FactorKappa.factorBranchMachine c →
            (QC.Restricted.FactorLang w ↔ c.state = QC.FactorKappa.accState)) := by
  refine ⟨SelectionNondet.np_style_exists_accept,
    QC.FactorKappa.factorBranch_accepts_iff_verifySpec,
    QC.FactorKappa.factorBranch_decides, ?_,
    QC.FactorKappa.factorBranch_not_all_runs_agree⟩
  intro w
  exact (QC.FactorKappa.factorBranch_decides w).trans
    (QC.FactorKappa.factorLang_iff_prime_selection w)

/-- **`ShorEndToEnd`**：`ShorEnd.end_to_end` 的命题内容（作为可引用的 `Prop`）。
在 `N = p·q`（奇素数）、好样本 `a`、`2·(orderOf a)² ≤ 2^n` 下，真实 Born 窗口质量有
正下界，且存在可恢复的测量值 `k` 并给出非平凡因子。 -/
def ShorEndToEnd : Prop :=
  ∀ (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q)
    [NeZero (p * q)] (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n),
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) ≤
        ShorEnd.mass n (p * q) a ∧
      ∃ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
        (∃ s : ℕ, s < orderOf a ∧ Nat.Coprime s (orderOf a) ∧ ∃ m : ℕ,
          ((s : ℚ) / (orderOf a : ℚ)) =
            ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (orderOf a : ℚ)).den = orderOf a) ∧
        ShorEnd.HasNontrivialFactor (p * q)

/-- **`shor_end_to_end_probabilistic`**：直接引用 `ShorEnd.end_to_end`。
Shor 的成功由真实 Born 概率质量下界与窗口测量值刻画，是概率语义而非存在量词。 -/
theorem shor_end_to_end_probabilistic : ShorEndToEnd := by
  intro p q n hp hq hp2 hq2 _ a hgood h2r2
  exact ShorEnd.end_to_end hp hq hp2 hq2 a hgood h2r2

/-- **`shor_probabilistic_semantics`**：Shor 的成功是**概率**。

1. `successProb S` 按定义是"命中数 / `2 ^ n`"；
2. 成功概率等于成功结果集合上的 Born 概率之和（`Shor.shor_is_one_choice'`）；
3. 成功概率在 `[0, 1]`；
4. 重复 `t` 次按 `1 - (1 - p) ^ t` 放大（`BQPClass.successProb_repeat`）；
5. 端到端：真实 Born 窗口质量下界 + 可恢复测量值 + 非平凡因子（`ShorEnd.end_to_end`，
   经 `ShorEndToEnd` 打包）。
   这些信息全部不在 `κ⃗` 中。 -/
theorem shor_probabilistic_semantics :
    (∀ (n : ℕ) (S : Shor.ShorOneChoice n),
      Shor.successProb S = (Quantum.successCount n S.good : ℝ) / (2 : ℝ) ^ n) ∧
      (∀ (n : ℕ) (S : Shor.ShorOneChoice n),
        (∑ k, (if S.good k = true then
            Quantum.probAt (Quantum.uniform n (ArbN.hAmp n)) k else 0)) =
          Shor.successProb S) ∧
      (∀ (n : ℕ) (S : Shor.ShorOneChoice n),
        0 ≤ Shor.successProb S ∧ Shor.successProb S ≤ 1) ∧
      (∀ (n : ℕ) (S : Shor.ShorOneChoice n) (t : ℕ),
        Shor.successProb (BQPClass.repeatChoice S t) =
          1 - BQPClass.errProb (Shor.successProb S) t) ∧
      ShorEndToEnd := by
  refine ⟨fun n S => rfl, fun n S => Shor.shor_is_one_choice' S,
    fun n S => ⟨ShorMinimal.successProb_nonneg S, ShorMinimal.successProb_le_one S⟩,
    fun n S t => BQPClass.successProb_repeat S t,
    shor_end_to_end_probabilistic⟩

/-- `SelectionNondet.success_semantics_needed` 的命题内容：成功语义层是必需的——
存在层与概率层不可等价、概率层有上界 `1`、重复按 `1 - (1-p)^t` 变化。 -/
def SuccessSemanticsNeeded : Prop :=
  (¬ ∀ d : SelectionNondet.PassData,
    SelectionNondet.NPPass d ↔ SelectionNondet.BQPPass d) ∧
    (∀ (n : ℕ) (S : Shor.ShorOneChoice n), Shor.successProb S ≤ 1) ∧
      (∀ (n : ℕ) (S : Shor.ShorOneChoice n) (t : ℕ),
        Shor.successProb (BQPClass.repeatChoice S t) =
          1 - BQPClass.errProb (Shor.successProb S) t)

/-- **`SameKappaDifferSemantics`**："同一 `κ⃗ = 1`、两种成功语义"的打包命题。
包含 `SelectionNondet.kappa_one_not_enough`（两台机器 `κ = 1`、一台存在层通过、
另一台概率层不通过）、`semantics_not_equivalent`（存在层与概率层不可等价）、
`success_semantics_needed`（成功语义层必需）。 -/
def SameKappaDifferSemantics : Prop :=
  (∃ (M₁ : QC.Machine) (c₁ : QC.Config) (M₂ : QC.Machine) (c₂ : QC.Config),
    KappaRelative.KappaLeFrom M₁ c₁ 1 ∧
      KappaRelative.KappaLeFrom M₂ c₂ 1 ∧
        SelectionNondet.ExistsAccept M₁ c₁ (fun c => (c.tape 0).re = 1) ∧
          ShorKappa.ShorHasKappaOne ∧
            (∃ S : Shor.ShorOneChoice 1,
              Shor.successProb S = 1 / 2 ∧
                ¬ SelectionNondet.ProbAccept (Shor.successProb S))) ∧
    (¬ ∀ d : SelectionNondet.PassData,
      SelectionNondet.NPPass d ↔ SelectionNondet.BQPPass d) ∧
    SuccessSemanticsNeeded

/-- **`both_kappa_one_but_differ`**：`κ⃗ = 1` 相同、成功语义不同（主结论）。
直接引用 `SelectionNondet.kappa_one_not_enough`、`semantics_not_equivalent`、
`success_semantics_needed`；`#` 分支（存在层）与 Shor（概率层）在 κ 上相同，在语义上不同。 -/
theorem both_kappa_one_but_differ : SameKappaDifferSemantics :=
  ⟨SelectionNondet.kappa_one_not_enough,
    SelectionNondet.semantics_not_equivalent,
    SelectionNondet.success_semantics_needed⟩

/-- **`hash_not_shor`**：存在层 ≠ 概率层。

具体反例 `npStyleData`：`#` 分支对应的 NP 型存在层通过（存在验证位为 1 的可达格局），
而对应的一次选择装置 `halfDevice` 的成功概率为 `1/2 < 2/3`，在 BQP 概率层不通过；
且 `NPPass` 与 `BQPPass` 作为统一载体上的谓词不可等价
（`SelectionNondet.semantics_not_equivalent`）。 -/
theorem hash_not_shor :
    (SelectionNondet.NPPass SelectionNondet.npStyleData ∧
        ¬ SelectionNondet.BQPPass SelectionNondet.npStyleData) ∧
      (¬ ∀ d : SelectionNondet.PassData,
        SelectionNondet.NPPass d ↔ SelectionNondet.BQPPass d) := by
  refine ⟨⟨?_, ?_⟩, SelectionNondet.semantics_not_equivalent⟩
  · exact SelectionNondet.np_style_exists_accept
  · exact SelectionNondet.halfDevice_rejected

/-- **`kappa_one_not_separation`**：`κ⃗ = 1` 本身不构成 `P ≠ BQP`。

打包：
* `SameKappaDifferSemantics`：`κ = 1` 下有存在/概率两种成功语义，`κ = 1` 不够；
* 当前框架 `IsBQP_aligned` 与 `BQPClass.InBQP` 都是 top，`BQP_F_aligned = univ`、
  `P_F ≠ univ`——框架内的 `P_F ⊊ BQP_F_aligned` 退化为 `P_F ⊊ univ`；
* 经典 `P ≠ BQP` 需要搜索版分解 `¬ SearchFP FactorSearch polyComp` 与二分归约
  （`Separation.factoring_search_not_FP_imp_P_ne_BQP`）。
因此 `κ⃗ = 1` 的计数相同、以及当前框架内 `P ≠ BQP` 的退化定理，都不是经典分离证据。 -/
theorem kappa_one_not_separation :
    SameKappaDifferSemantics ∧
      (∀ L : Set (List Mp.F4), Mp.QChoice.IsBQP_aligned L) ∧
      (∀ L : QC.Decision.Word → Prop, QC.BQPClass.InBQP L) ∧
      (Mp.QChoice.BQP_F_aligned = Set.univ) ∧
      (Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧ ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F)) ∧
      (Mp.P_F ≠ Set.univ) ∧
      (∀ (M : ℕ → ℕ) (polyComp : (ℕ → ℕ) → Prop),
        QC.Separation.BinarySearchReduction QC.Separation.FactorSearch M polyComp →
          ¬ QC.Separation.SearchFP QC.Separation.FactorSearch polyComp →
            ¬ QC.Separation.P_eq_BQP) := by
  refine ⟨both_kappa_one_but_differ, QC.BQPDegeneracy.bqp_aligned_top,
    QC.Separation.inBQP_any, QC.BQPDegeneracy.bqp_F_aligned_eq_univ,
    QC.BQPDegeneracy.p_F_lt_top, QC.BQPDegeneracy.p_F_ne_top, ?_⟩
  intro M polyComp hred hnot
  exact QC.Separation.factoring_search_not_FP_imp_P_ne_BQP hred
    QC.Separation.searchBQP_factorSearch hnot

/-! ## 公理审计 -/

#print axioms hash_branches
#print axioms hash_branches_iff
#print axioms hash_branches_restricted
#print axioms hash_branches_not_unconditional
#print axioms hash_is_branch_point
#print axioms hash_is_branch_point_qc
#print axioms hash_r_ary
#print axioms hash_r_ary_oneR
#print axioms wide_branch_kappa_one
#print axioms wide_branch_kappa_one_pow2
#print axioms wide_branch_pow2_successors
#print axioms factorBranch_end_wide_branch
#print axioms prime_selection_wide_branch
#print axioms prime_selection_one_branch
#print axioms prime_candidate_selection
#print axioms shor_one_choice
#print axioms shor_one_choice_global
#print axioms shor_choice_space
#print axioms shor_vs_branch_structure
#print axioms hash_choice_exists_semantics
#print axioms shor_end_to_end_probabilistic
#print axioms shor_probabilistic_semantics
#print axioms both_kappa_one_but_differ
#print axioms hash_not_shor
#print axioms kappa_one_not_separation

end HashChoice
end QC
