/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.RestrictedNext
import QC.RTrigger
import QC.RTriggerAtLeast
import QC.ShorKappa
import QC.FactorArith
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.Range

/-!
# QC.FactorKappaOne：分解的 `min κ ≤ 1` 上界、宽分支与 κ 计数的宽度边界

本文件围绕 `QC.RestrictedNext` 的局部转移模型 `LocTM`，完成"分解的局部 `min κ`
上界"并机检 **κ 计的是"发生分支的步数"，不是"分支宽度"**。同时，机检过程中发现并
如实报告了当前 `LocTM` 定义中一个比"宽度"更严重的模型层退化。

## 0. 结论速览（先读这一节）

1. **宽分支一步只计 1 个分支点（第 1 级）**。
   `WideBranch` 定义为 `δ c.state (Read c) = L`、`L.Nodup` 且 `2 ≤ L.length`。
   `wide_branch_is_one_step` 机检：宽分支处存在 `LocBranchStep`，每个选项对应一条
   恰有 1 个分支点的 run，且分支点数为 0 的 run 只能停在原地。
   `kappa_counts_steps_not_width` 机检：对任意宽度 `r ≥ 2`，存在一台一步分支机器，
   其 κ 恰为 1、宽度恰为 `r`（`oneStepWideMachine`）。
2. **`r` 元一次选择与元数无关（对照）**。`r_trigger_kappa_eq_one` 重述
   `RTrigger.oneR_kappa_eq_one`：`r` 元分支的 `κ⃗` 恰为 1、与 `r` 无关；
   `atLeast_kappa_preserved_restated`、`shor_one_kappa_eq_one_restated` 分别重述
   `RTriggerAtLeast.kappa_preserved_atLeast` 与 `ShorKappa.one_kappa_eq_one`。
3. **分解的宽分支上界：`minLocKappa FactorLang ≤ 1` 无条件成立（第 2 级）**。
   定义 `VerifySpec N p := 1 < p ∧ p < N ∧ p ∣ N` 与局部验证接口 `VerifyMachine`。
   `factorBranchMachine` 是统一的扫描 + 末端一步宽分支机器：扫描输入把
   `N = wordToNat w` 编入状态，读到结束标记时给出 `N` 个候选 `p < N`
   （`N = 0` 时用一条 fallback 拒绝转移，见 §2.1），每个候选进入验证状态。机检：
   * `factorBranch_kappa_le_one`：`LocKappaLeFrom factorBranchMachine (Local.start' w) 1`
     （对所有输入词 `w`；`N = wordToNat w`）；`factorBranch_kappa_le_one_at N` 是
     `factorStart N := Local.start' (natToWord N)` 上的任务记法版本；
   * `factorBranch_decides`：存在接受 run ↔ `∃ p < N, VerifySpec N p` ↔ `FactorLang w`；
     `factorBranch_decides_at N` 给出 `HasNontrivialFactor N` 版本；
   * `minLocKappa_factor_le_one`：`minLocKappa FactorLang ≤ 1`；
   * `kappa_width_gap`：`N ≥ 2` 时该机器 κ = 1、分支宽度 = `N`、宽度可指数大于输入
     长度（`N < 2^|w|`），而时间界仅 `|w| + 2`。
4. **但上界远强于 `≤ 1`，实际是 `minLocKappa FactorLang = 0`**。
   与 `factorBranchMachine` 共享扫描阶段、只把末端转移表换成单条接受/拒绝转移的
   `factorDetMachine` 是确定性的（`factorDet_deterministic`），在 `|w| + 2` 步内判定
   `FactorLang`（`factorDet_decides`）。因此：
   * `locDetPolyDecides_factorLang : LocDetPolyDecides FactorLang`；
   * `not_factorNotInLocalP : ¬ FactorNotInLocalP`；
   * `minLocKappa_factor_eq_zero : minLocKappa FactorLang = 0`；
   * `not_factorKappaGeOne : ¬ FactorKappaGeOne`；
   * `not_restricted_question_open : ¬ restricted_question_open`。
5. **对任务预期叙事的修正**。任务预期的"上界 ≤ 1 已补，故 `min κ = 1` 的内容全部落在
   下界 `∉ P_local`"在本模型的 `LocTM` 定义下**不能成立**：
   `min_kappa_one_iff_notInLocalP` 机检了 `min κ = 1 ↔ ¬ LocDetPolyDecides FactorLang`，
   但该等价两边在此模型中**同为假**（`minLocKappa_factor_ne_one` 与
   `not_factorNotInLocalP`）。因此本文件不写"内容全部落在下界"，而是如实报告：
   在 `LocTM` 的当前定义下，下界 `FactorLang ∉ P_local` 可被否证，公开问题接口
   `restricted_question_open` 可证为假。这是比"宽度"更深的模型层边界，详见第 4 节。
6. **κ 的宽度边界仍然成立（任务核心结论之一）**。`kappa_width_gap` 与
   `factorBranch_kappa_one_width_gap` 机检：宽分支把搜索/验证藏进转移表——一步、`N`
   个选项、时间 `|w| + 2`、κ = 1。因此若不额外限制转移表宽度（或把表大小计入资源），
   κ（以及步数时间）不能度量计算难度。这是 κ 作为复杂度度量的**第二处边界**；第一处是
   `QC.PTrivial`：`next` 任意导致 P 类退化（`PTrivial`），以及
   `QC.CanonicalSelection` 已机检的"任意函数一步可算"（`any_function_computable_in_one_step`）。
7. **第三处（本文件发现的）边界**：`LocTM` 的状态空间是 `ℕ`、`stateCount` 只是元数据、
   转移表 `δ` 是任意函数。机器可以把整个输入编码进控制状态，在末端一步查表判定，于是
   连 `∉ P_local` 这种下界也退化。这与第一处边界（`next` 任意）同源：**非一致/任意表
   把计算藏进了"机器描述"本身**。修复方向见第 7 节（限制状态数/状态空间、要求 `δ`
   可计算或对表大小计费、或改用双向/有限状态模型）。

## 1. 第 1 级：宽分支是一步，κ 数步数不数宽度

* `WideBranchAt` / `WideBranch`：`δ` 列表恰为 `L`、`L.Nodup`、`2 ≤ L.length`。
  **`Nodup` 不可省**：`wide_length_two_not_branch` 机检了转移表为 `[t, t]`（长度 2）
  却无分支的机器。任务字面只写 `L.length ≥ 2`；本文件把"选项"理解为互异转移规则，
  这与 `locBranch_iff_exists_two_transitions` 一致。第 2 级的所有候选列表均由
  `List.range N` 经单射映射得到，自动无重复（`branchEndList_nodup`、
  `branchEndList_nodup_all`）。
* `wide_branch_branch`：宽分支蕴含 `LocBranch`。
* `wide_branch_step`：任一选项 `t ∈ L` 给出 `LocBranchStep M c (applyTransition c t)`。
* `wide_branch_counts_one`：每个选项对应 `LocRunsExact M c 1 (applyTransition c t)`。
* `locRunsExact_zero_eq_of_branch` / `wide_branch_no_zero_run`：分支点处分支点数为 0 的
  run 只能停在原地——该步确实被计入 1 个分支点。
* `wide_branch_is_one_step`：打包上述事实（`LocBranchStep` 存在 + 每个选项计 1 点 +
  0 点 run 不前进）。
* `oneStepWideMachine` / `wideStart`：一步宽分支机器（状态 `i+1` 为停机后继）；
  `oneStepWideMachine_kappa_le_one`（与 `r` 无关）、`oneStepWideMachine_kappa_eq_one`
  （`r ≥ 2` 时恰为 1）、`oneStepWideMachine_width`（宽度 `r`）、
  `oneStepWideMachine_options_nodup`。
* **`kappa_counts_steps_not_width`**：∀ `r ≥ 2`，存在机器与初始格局，转移表无重复、
  长度 `r`、κ = 1 且不是 0 层。

## 2. 第 2 级：分解的宽分支机器与 `min κ ≤ 1`

### 2.1 统一的分解机器

`factorScanMachine (endList : ℕ → List (ℕ × Symbol × Bool))` 是统一的扫描框架：

* 状态编码 `codeScan i v = 4 * pair i v`（`i` = 已读位数，`v` = 已读前缀的
  `wordToNat`）；初态 `codeScan 0 0 = 0`；
* 扫描步（`factorScanMachine_delta_scan_true/false`）把位写入状态并右移，读写头
  始终在 `i` 处，**带不变**；
* 读到 `Local.endSym` 时按 `endList v`（此时 `v = N`）给出末端一步转移表
  （`factorScanMachine_delta_scan_end`）；
* 候选验证状态 `codeCand N p = 4 * pair N p + 1` 一步走向 `verdictState N p`；
* `accState = 2`、`rejState = 3` 为唯一停机状态；其余转移表为空。

`factorBranchMachine := factorScanMachine branchEndList`，其中
`branchEndList N = if N = 0 then [(rejState, endSym, true)] else (List.range N).map
(fun p => (codeCand N p, endSym, true))`。
**关于 `N = 0` 的 fallback**：`N = 0` 时没有候选，但状态级停机 `LocHalted` 要求
`δ` 对所有符号为空；因此扫描结束状态必须走一步到真正的停机状态 `rejState`。
故 `branchEndList 0` 有一条 fallback 拒绝转移（长度 1），`N ≥ 1` 时长度恰为 `N`
（`branchEndList_length`、`branchEndList_length_le`；`N ≥ 2` 时就是 `N` 个候选）。
`branchEndList` 全无重复（`branchEndList_nodup_all`）。
`factorDetMachine := factorScanMachine detEndList` 与分支机器共享整个扫描阶段，
只把末端转移表换成单条接受/拒绝转移（`detEndList N` 长度为 1）。

### 2.2 上界与接受判定

* `factorBranch_kappa_le_one (w : Word)`：
  `LocKappaLeFrom factorBranchMachine (Local.start' w) 1`。
  证明：扫描阶段每步唯一（`scanCfg_step_iff`），故不增加分支点；末端在 `N = 0` 时
  唯一走向 `rejEndCfg`，`N = 1` 时唯一走向候选 `0`，`N ≥ 2` 时一步宽分支后每个
  候选的 κ 为 0（`candCfg_kappa_le_zero`），由 `locKappaLeFrom_succ_of_all_steps`
  得末端 κ ≤ 1；沿扫描链回推（`scanCfg_kappa_le_one`）即得。
  任务记法 `start' N` 的具体化：`natToWord N` 是 `wordToNat` 的右逆
  （`wordToNat_natToWord`），`factorStart N := Local.start' (natToWord N)`；
  `factorBranch_kappa_le_one_at N` 给出
  `LocKappaLeFrom factorBranchMachine (factorStart N) 1`，
  `factorBranch_accepts_at_iff_verifySpec N` 与 `factorBranch_decides_at N` 给出
  对应的接受等价（`∃ p < N, VerifySpec N p` / `HasNontrivialFactor N`）。
  `factorBranch_kappa_eq_one`：`N ≥ 2` 时 κ 恰为 1（不是 0 层）。
* `factorBranch_width`：`N ≥ 2` 时末端转移表长度恰为 `N`；`factorBranch_width_lt`：
  宽度 `N < 2^|w|`；`branch_timeBound`：时间 ≤ `|w| + 2`。
* `LocAcceptsFrom M F c₀ := ∃ c, Reach (LocStep M) c₀ c ∧ LocHalted M c ∧ F c`
  是**存在接受 run** 的接受语义。`factorBranch_decides`：
  `LocAcceptsFrom factorBranchMachine (fun c => c.state = accState) (Local.start' w)
   ↔ FactorLang w`（中间等价 `factorBranch_accepts_iff_verifySpec` 与
  `factorLang_iff_exists_verifySpec`）。
* **重要区分**：`LocDecidesInPolyTimeAt` 要求**所有**可达停机格局都与语言真值一致。
  自然的分支机器不满足这一点：`N = 12` 时既有接受分支（`p = 2`）也有拒绝分支
  （`p = 0`）。`factorBranch_not_all_runs_agree` 机检该反例。因此
  `factorBranchMachine` 是"存在接受 run"的**非确定性识别器**，不能直接作为
  `minLocKappa` 定义中的 `LocDecidesInPolyTimeAt` 判定器。`minLocKappa` 的上界由
  确定性机器 `factorDetMachine` 给出（更强，`= 0`）；宽分支机器的贡献是
  `LocKappaLeFrom _ _ 1` 与宽度边界。
* `minLocKappa_factor_le_one`：`minLocKappa FactorLang ≤ 1`；更强地
  `minLocKappa_factor_eq_zero` 与 `minLocKappa_factor_le_zero`。
  `min_kappa_one_is_cheap` 是任务命名的 `≤ 1` 版本。

### 2.3 `VerifySpec` 与 `VerifyMachine`

* `VerifySpec N p := 1 < p ∧ p < N ∧ p ∣ N`。
* `VerifyMachine` 是"局部验证机器"的显式 `Prop`：存在 `V` 与只依赖控制状态的 `F`，
  使得对每个候选 `(N,p)`，任何控制状态为 `codeCand N p` 的格局一步到达停机接受/拒绝
  格局，且接受 ↔ `VerifySpec N p`。
* **`verifyMachine_holds : VerifyMachine`**：取 `verifyOnlyMachine :=
  factorScanMachine (fun _ => [])`、`F c := c.state = accState` 即证。验证结论直接
  存放在转移表中（候选状态一步查表）；因此第 2 级所有定理**无条件**成立，条件形式
  （"给定 `VerifyMachine` 与分支列表"）自动满足。这里没有实现"逐位计算 `p ∣ N`"的
  算法——在 `LocTM` 中 `δ` 本来就是任意函数，验证与搜索都可以藏进表里（见第 4 节）。
* 与 `FactorArith` 的衔接：`factorLang_iff_prime_selection` 用
  `FactorArith.factoring_iff_selection` 把候选限制到素数；`verifySpec_spf` 用
  `spf_prime`、`spf_dvd`、`spf_lt_self` 把最小素因子列为规范候选。

## 3. 第 3 级：`min κ = 1` 不是分离；本模型中的更强事实

* `min_kappa_one_iff_notInLocalP`：`minLocKappa FactorLang = 1 ↔ ¬ LocDetPolyDecides
  FactorLang`（由 `restricted_min_kappa_is_P_question'` 与本文件的 `≤ 1` 上界合成）。
* `not_factorKappaGeOne` / `not_restricted_question_open`：`FactorKappaGeOne` 与公开
  问题接口 `restricted_question_open` 均为假。
* 因此在本模型中：
  * `minLocKappa FactorLang = 0`（`minLocKappa_factor_eq_zero`）；
  * `FactorLang ∈ P_local`（`locDetPolyDecides_factorLang`）；
  * 等价 `min κ = 1 ↔ ∉ P_local` 的两边同为假，不能作为分离。
* 若只看宽分支机器，则 κ = 1 确实是"一步宽分支"的廉价上界；但 `minLocKappa` 是
  **所有 run 一致**的判定器的最小 κ，确定性查表机器把 min 压到 0。故"存在 1-分支
  判定器"与"`min κ = 1`"之间还差"不存在 0-分支判定器"；而这后一命题在 `LocTM` 中
  为假。任务预期的"分离在于不存在 κ=0 判定器"在**修复后的模型**中才可能有意义。

## 4. 第 4 级：κ 作为复杂度度量的边界

### 4.1 第二处边界：κ 不数宽度

`kappa_width_gap` 打包两方面：

1. 任意 `r ≥ 2`：一步分支机器 κ = 1、宽度 = `r`（`kappa_counts_steps_not_width`）；
2. 对分解分支机器：`N ≥ 2` 时 κ = 1、宽度 = `N`、`N < 2^|w|`、时间 ≤ `|w| + 2`。

即：**一步的转移表可以任意宽（甚至指数宽于输入），但 κ 只加 1、步数时间只加 1**。
搜索（枚举 `p < N`）与验证（查 `VerifySpec N p`）都藏进了转移表。若不以某种方式限制
表宽度/表大小或把它计入资源，κ 与步数时间都不能度量计算难度。这与
`RTrigger` 的"恰 `r` 个后继"（`oneR_kappa_eq_one`：元数只改 `log₂ r` 因子，不改
"是否分支"）以及 `CanonicalSelection` 的"多值选择不能函数化"（`multi_valued_needs_branch`）
是同一现象的不同侧面：**分支宽度/多值性被 κ 的"步数"计数抹掉了**。

### 4.2 第三处边界（本文件发现）：无界状态 + 任意转移表使 `P_local` 退化

`LocTM` 的定义（`QC/RestrictedNext.lean`）为：

* `stateCount : ℕ` 只是元数据，`LocStep` 不检查 `state < stateCount`；
* 状态空间是 `ℕ`；
* `δ : ℕ → Symbol → List (ℕ × Symbol × Bool)` 是**任意函数**（不要求可计算/可表示）。

于是机器可以在**控制状态**中编码整个输入前缀：`factorScanMachine` 用
`codeScan i v = 4 * pair i (wordToNat (w.take i))` 做到这一点。读到结束标记时，
机器知道 `N = wordToNat w`，转移表可以直接给出接受或拒绝
（`factorDetMachine`）。因此 `FactorLang` 有确定性线性时间局部判定器：
`locDetPolyDecides_factorLang`。这不仅否证了"分解 `∉ P_local`"这一公开问题的当前
形式，也说明**局部性（`LocTM`）本身没有排除非一致/查表式退化**——第一处边界
（`next` 任意）换了一个位置重新出现：从"任意 `next` 一步跳转"变成"任意 `δ` + 无界
状态把输入编码进状态"。`PTrivial` 与 `CanonicalSelection.any_function_computable_in_one_step`
已经指出：不限制机器描述的可计算性/大小，"P 类"就没有复杂度内容；本文件把同一诊断
落到 `LocTM` 上。

**修复方向（不在本文件实施，仅记录）**：

* 限制状态空间：`s < stateCount`（或随输入长度多项式有界的 `stateCount`），使状态
  不能无界编码输入；代价是标准 P 的模拟需要另行建模；
* 要求 `δ` 由可计算/有效程序给出，或对转移表大小（描述长度/分支宽度）计费；
* 把"宽分支"展开为时间膨胀（`RTrigger` 的 `⌈log₂ r⌉` 因子提示了这一点）；
* 对 `minLocKappa` 的判定器额外要求"run 一致性"之外的资源，如总步数 + 表大小界。

在这些修复下，任务预期的"上界 ≤ 1（宽分支）+ 下界 `∉ P_local`"才恢复为有内容的
命题；本文件的 `factorScanMachine`、`VerifyMachine`、`kappa_width_gap` 可直接复用。

## 5. 与 `RTrigger` / `RTriggerAtLeast` / `ShorKappa` 的关系

* `r_trigger_kappa_eq_one`：重述 `RTrigger.oneR_kappa_eq_one`，`r` 元一次选择机器
  `κ⃗ = 1`、与 `r` 无关（"恰 `r` 个后继"只决定宽度，不增加分支步数）。
* `atLeast_kappa_preserved_restated`：重述 `RAtLeast.kappa_preserved_atLeast`，`r = 2`
  时"至少 r"机器的 `κ⃗` 层数与二元 CBTM 严格一致。
* `shor_one_kappa_eq_one_restated`：重述 `ShorKappa.one_kappa_eq_one`。
* `oneStepWideMachine` 是同一现象在 `LocTM` 中的最小实例：宽度 `r`、κ = 1。

## 6. 与 `FactorArith` 的衔接

* `verifySpec_spf`：合数 `N ≥ 2` 的最小素因子满足 `VerifySpec`（`spf_prime`、`spf_dvd`、
  `spf_lt_self`）；故候选列表非空且含规范元素。
* `factorLang_iff_prime_selection`：`FactorLang w` ↔ 存在素数真因子
  （`FactorArith.factoring_iff_selection`）。
* `factorLang_iff_verifySpecPrime`：候选可限制为素数，与 `factorLang_iff_exists_verifySpec`
  一致；分支机器的候选列表（所有 `p < N`）包含全部素因子候选。

## 7. 诚实边界（逐条）

1. **`Nodup` 假设**：`WideBranch` 要求选项互异；仅 `L.length ≥ 2` 不够
   （`wide_length_two_not_branch`）。候选列表均无重复。
2. **`N = 0` 的 fallback**：`branchEndList 0` 有一条拒绝转移，故转移表长度为 1 而
   不是 0；`N ≥ 1` 时长度为 `N`（`branchEndList_length`）。这保证状态级停机。
3. **两种接受语义**：`LocAcceptsFrom`（存在接受 run）用于 `factorBranch_decides`；
   `LocDecidesInPolyTimeAt`（所有停机 run 一致）用于 `minLocKappa`。分支机器满足前者
   不满足后者（`factorBranch_not_all_runs_agree`）；`minLocKappa` 的上界由确定性机器
   实现。
4. **`VerifyMachine` 是查表式验证**：`verifyMachine_holds` 用转移表直接给出
   `VerifySpec`，不是逐位整除算法；在 `LocTM` 的任意 `δ` 语义下这是合法的。
5. **`minLocKappa = 0` 是模型内结论，不是标准 P 的结论**：它依赖 `LocTM` 的
   `stateCount` 元数据与任意 `δ`；不声称 `FactorLang ∈ P`，也不声称标准 P 的任何
   分离。`restricted_question_open` 的否定只否定 `RestrictedNext` 所定义的当前接口。
6. **同一退化机制可推广到任意语言**：扫描可把整个词编码进状态；本文件只对
   `FactorLang` 形式化，未单独证明所有语言版本。
7. **不修改工程配置**：本文件只新增 `QC/FactorKappaOne.lean`；未修改
   `lakefile.toml` / `QC.lean` / `Main.lean`，未 commit。全文无 `sorry` / `admit` /
   自造 `axiom` / `native_decide`；文件末 `#print axioms` 显示只依赖
   `propext`、`Classical.choice`、`Quot.sound`（`ShorKappa` 重述等少数只用
   `propext`、`Quot.sound`）。

## 8. 文件结构（定理索引）

* 第 1 级：`WideBranchAt`、`WideBranch`、`wideBranch_iff`、
  `exists_two_of_nodup_two_le`、`wide_branch_branch`、`wide_branch_step`、
  `wide_branch_counts_one`、`locRunsExact_zero_eq_of_branch`、`wide_branch_no_zero_run`、
  `wide_branch_is_one_step`、`not_locKappaLeFrom_zero_of_branch`、
  `wide_length_two_not_branch`、`locKappaLeFrom_of_no_step`、
  `locKappaLeFrom_succ_of_all_steps`、`locKappaLeFrom_of_det_step`、
  `oneStepWideMachine`、`wideStart`、`oneStepWideMachine_kappa_le_one`、
  `oneStepWideMachine_kappa_eq_one`、`oneStepWideMachine_width`、
  `oneStepWideMachine_options_nodup`、`kappa_counts_steps_not_width`；
  对照：`r_trigger_kappa_eq_one`、`atLeast_kappa_preserved_restated`、
  `shor_one_kappa_eq_one_restated`。
* 第 2 级：`VerifySpec`、`codeScan`、`codeCand`、`accState`、`rejState`、
  `verdictState`、`factorScanMachine`（及全部 `factorScanMachine_delta_*`）、
  `branchEndList`、`detEndList`、`factorBranchMachine`、`factorDetMachine`、
  `scanCfg`、`endCfg`、`rejEndCfg`、`candCfg`、`candSuccCfg`、`detEndCfg`、
  `wordToNat_append_singleton`、`wordToNat_take_succ`、
  `wordToNat_lt_two_pow_length`、`scanCfg_step_iff`、`endCfg_step_iff`、
  `branch_endCfg_step_iff`、`det_endCfg_step_iff`、`candCfg_step_iff`、
  `scanCfg_not_halted`、`candCfg_not_halted`、`rejEndCfg_halted`、`candSuccCfg_halted`、
  `detEndCfg_halted`、`candSuccCfg_state_eq_acc_iff`、`detEndCfg_state_eq_acc_iff`、
  `reach_scanCfg`、`reach_branch_endCfg`、`reach_rejEndCfg`、`reach_candCfg`、
  `reach_candSuccCfg`、`reach_det_endCfg`、`reach_detEndCfg`、
  `branch_reach_classification`、`det_reach_classification`、
  `locRunSteps_of_halted`、`candCfg_runSteps_le_one`、`branch_endCfg_runSteps_le_two`、
  `det_endCfg_runSteps_le_one`、`scan_runSteps_bound_aux`、`branch_timeBound`、
  `det_timeBound`、`locKappaLeFrom_mono`、`candCfg_kappa_le_zero`、
  `endCfg_kappa_le_one`、`scanCfg_kappa_le_one`、`factorBranch_kappa_le_one`、
  `factorBranch_kappa_eq_one`、`factorBranch_width`、`factorBranch_width_lt`、
  `LocAcceptsFrom`、`factorLang_iff_exists_verifySpec`、
  `factorBranch_accepts_iff_verifySpec`、`factorBranch_decides`、
  `natToWord`、`wordToNat_natToWord`、`factorStart`、
  `factorBranch_kappa_le_one_at`、`factorBranch_accepts_at_iff_verifySpec`、
  `factorBranch_decides_at`、`factorBranch_not_all_runs_agree`、
  `factorScanMachine_deterministic`、
  `factorDet_deterministic`、`isPolynomial_add_two`、`stateInvariant_state_eq_acc`、
  `det_agree`、`factorDet_decides`、`locDetPolyDecides_factorLang`、
  `not_factorNotInLocalP`、`factorDet_kappa_zero`、`minLocKappa_le_of_kappaLeFrom`、
  `minLocKappa_factor_le_zero`、`withTop_zero_le`、`minLocKappa_factor_eq_zero`、
  `minLocKappa_factor_le_one`、`min_kappa_one_is_cheap`、
  `minLocKappa_factor_ne_one`、`min_kappa_one_iff_notInLocalP`、
  `HasKappaLeOneDecider`、`hasKappaLeOneDecider_factorLang`、
  `min_kappa_one_iff_notInLocalP_and_exists_oneBranch`、
  `not_factorKappaGeOne`、`not_restricted_question_open`、
  `factorLang_iff_prime_selection`、`factorLang_iff_verifySpecPrime`、
  `verifySpec_spf`、`verifyOnlyMachine`、`VerifyMachine`、`verifyMachine_holds`。
* 第 3/4 级：`kappa_width_gap`、`factorBranch_kappa_one_width_gap`；
  文件末 `#print axioms` 审计。

## 9. 复现

在工程根目录（`E:\BaiduSyncdisk\Repo\QC`）下（`$dirs` 同工程说明）：

```
$env:LEAN_PATH=($dirs -join ';')
lean -o '.lake\build\lib\lean\QC\FactorKappaOne.olean' 'QC\FactorKappaOne.lean'
```

文件以 exit code 0 通过；公理审计见文件末 `#print axioms`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped Classical

namespace QC
namespace FactorKappa

open QC.Restricted QC.Decision QC.Local

/-! ## 第 1 级：宽分支是一步，κ = 1 -/

/-- 在给定 `(状态, 符号)` 处的**宽分支**：转移表恰好是列表 `L`，`L` 至少有两个
**互异**的选项（`L.Nodup`），且长度至少 2。

`Nodup` 是必要的：若转移表为 `[t, t]`，列表长度是 2，但后继只有一个，并**没有**
分支（见 `wide_length_two_not_branch`）。任务字面只写 `L.length ≥ 2`；本文件把
"选项"理解为互异转移规则，这与 `locBranch_iff_exists_two_transitions` 一致。 -/
def WideBranchAt (M : LocTM) (s : ℕ) (sym : Symbol)
    (L : List (ℕ × Symbol × Bool)) : Prop :=
  M.δ s sym = L ∧ L.Nodup ∧ 2 ≤ L.length

/-- 格局 `c` 处的**宽分支**：`δ c.state (Read c)` 是一个至少 2 项的互异选项列表。 -/
def WideBranch (M : LocTM) (c : Config) (L : List (ℕ × Symbol × Bool)) : Prop :=
  M.δ c.state (Read c) = L ∧ L.Nodup ∧ 2 ≤ L.length

/-- 展开引理。 -/
theorem wideBranch_iff (M : LocTM) (c : Config) (L : List (ℕ × Symbol × Bool)) :
    WideBranch M c L ↔ M.δ c.state (Read c) = L ∧ L.Nodup ∧ 2 ≤ L.length :=
  Iff.rfl

/-- 长度至少 2 且无重复的列表中存在两个相异元素。 -/
theorem exists_two_of_nodup_two_le {α : Type} {L : List α}
    (hnd : L.Nodup) (hlen : 2 ≤ L.length) :
    ∃ a b : α, a ∈ L ∧ b ∈ L ∧ a ≠ b := by
  match L with
  | [] => simp at hlen
  | [a] => simp at hlen
  | a :: b :: rest =>
      refine ⟨a, b, ?_, ?_, ?_⟩
      · simp
      · simp
      · have hnd' := hnd
        simp only [List.nodup_cons] at hnd'
        exact fun hab => hnd'.1 (by simp [hab])

/-- 宽分支蕴含分支点：转移表中存在两条相异转移，故存在两个相异一步后继。 -/
theorem wide_branch_branch {M : LocTM} {c : Config} {L : List (ℕ × Symbol × Bool)}
    (h : WideBranch M c L) : LocBranch M c := by
  obtain ⟨hδ, hnd, hlen⟩ := h
  obtain ⟨t₁, t₂, h₁, h₂, hne⟩ := exists_two_of_nodup_two_le hnd hlen
  rw [locBranch_iff_exists_two_transitions]
  refine ⟨t₁, t₂, ?_, ?_, hne⟩
  · rw [hδ]; exact h₁
  · rw [hδ]; exact h₂

/-- 宽分支的任一选项都构成一个**分支步** `LocBranchStep`。 -/
theorem wide_branch_step {M : LocTM} {c : Config} {L : List (ℕ × Symbol × Bool)}
    (h : WideBranch M c L) {t : ℕ × Symbol × Bool} (ht : t ∈ L) :
    LocBranchStep M c (applyTransition c t) := by
  refine ⟨wide_branch_branch h, ?_⟩
  rw [locStep_iff_exists_transition]
  exact ⟨t, by rw [h.1]; exact ht, rfl⟩

/-- 宽分支一步**恰计入 1 个分支点**：每个选项都对应一条分支点数为 1 的 run。 -/
theorem wide_branch_counts_one {M : LocTM} {c : Config} {L : List (ℕ × Symbol × Bool)}
    (h : WideBranch M c L) {t : ℕ × Symbol × Bool} (ht : t ∈ L) :
    LocRunsExact M c 1 (applyTransition c t) := by
  have hb := wide_branch_branch h
  have hs : LocStep M c (applyTransition c t) := (wide_branch_step h ht).2
  have hr := LocRunsExact.branch hs hb (LocRunsExact.refl (applyTransition c t))
  simpa using hr

/-- 从分支点出发，分支点数为 0 的 run 不能真正走一步：只能停在原地。 -/
theorem locRunsExact_zero_eq_of_branch {M : LocTM} {c c' : Config}
    (hb : LocBranch M c) (h : LocRunsExact M c 0 c') : c' = c := by
  generalize hn : (0 : ℕ) = n at h
  induction h with
  | refl => rfl
  | quiet hstep hnot hrest ih => exact absurd hb hnot
  | branch hstep hb' hrest ih => omega

/-- 宽分支处不存在分支点数为 0 的一步 run（"该步计入 1 个分支点"的负向形式）。 -/
theorem wide_branch_no_zero_run {M : LocTM} {c : Config} {L : List (ℕ × Symbol × Bool)}
    (h : WideBranch M c L) {c' : Config} (hr : LocRunsExact M c 0 c') : c' = c :=
  locRunsExact_zero_eq_of_branch (wide_branch_branch h) hr

/-- 宽分支在一步内给出 `LocBranchStep` 的存在性，且所有选项的这一步都恰计入 1 个分支点。 -/
theorem wide_branch_is_one_step {M : LocTM} {c : Config} {L : List (ℕ × Symbol × Bool)}
    (h : WideBranch M c L) :
    LocBranch M c ∧
      (∃ c' : Config, LocBranchStep M c c') ∧
      (∀ t ∈ L, LocBranchStep M c (applyTransition c t)) ∧
      (∀ t ∈ L, LocRunsExact M c 1 (applyTransition c t)) ∧
      (∀ c' : Config, LocRunsExact M c 0 c' → c' = c) := by
  obtain ⟨t₀, _, ht₀, _, _⟩ := exists_two_of_nodup_two_le h.2.1 h.2.2
  exact ⟨wide_branch_branch h,
    ⟨applyTransition c t₀, wide_branch_step h ht₀⟩,
    fun t ht => wide_branch_step h ht,
    fun t ht => wide_branch_counts_one h ht,
    fun c' hr => wide_branch_no_zero_run h hr⟩

/-- 宽分支处 `LocKappaLeFrom _ _ 0` 不成立。 -/
theorem not_locKappaLeFrom_zero_of_branch {M : LocTM} {c : Config}
    (hb : LocBranch M c) : ¬ LocKappaLeFrom M c 0 := by
  intro hk
  have hb' := hb
  obtain ⟨c₁, _c₂, h₁, _h₂, _hne⟩ := hb
  have hr : LocRunsExact M c 1 c₁ := by
    simpa using LocRunsExact.branch h₁ hb' (LocRunsExact.refl c₁)
  have hle : 1 ≤ 0 := hk c₁ 1 hr
  omega

/-- **`Nodup` 不可省**：存在转移表长度为 2 但没有分支的机器（两条规则相同）。 -/
theorem wide_length_two_not_branch :
    ∃ (M : LocTM) (c : Config) (L : List (ℕ × Symbol × Bool)),
      M.δ c.state (Read c) = L ∧ 2 ≤ L.length ∧ ¬ LocBranch M c := by
  let t : ℕ × Symbol × Bool := (0, Decision.blank, false)
  let M : LocTM :=
    { stateCount := 1
      δ := fun _ _ => [t, t] }
  let c : Config := ⟨fun _ => Decision.blank, 0, 0⟩
  refine ⟨M, c, [t, t], rfl, by simp, ?_⟩
  intro hb
  obtain ⟨t₁, t₂, ht₁, ht₂, hne⟩ := (locBranch_iff_exists_two_transitions M c).mp hb
  have h₁ : t₁ = t := by simpa [M] using ht₁
  have h₂ : t₂ = t := by simpa [M] using ht₂
  exact hne (by rw [h₁, h₂])

/-! ### 局部 κ 的若干搬运引理 -/

/-- 没有任何一步可走的格局，从它出发的每条 run 的分支点数都是 0。 -/
theorem locKappaLeFrom_of_no_step {M : LocTM} {c : Config}
    (h : ∀ c' : Config, ¬ LocStep M c c') : LocKappaLeFrom M c 0 := by
  intro c' n hrun
  cases hrun with
  | refl => exact Nat.zero_le 0
  | quiet hstep _ _ => exact absurd hstep (h _)
  | branch hstep _ _ => exact absurd hstep (h _)

/-- 后继递归上界：若每个一步后继的 κ 至多为 `k`，则当前格局的 κ 至多为 `k + 1`。 -/
theorem locKappaLeFrom_succ_of_all_steps {M : LocTM} {c : Config} {k : ℕ}
    (h : ∀ c' : Config, LocStep M c c' → LocKappaLeFrom M c' k) :
    LocKappaLeFrom M c (k + 1) := by
  intro d n hrun
  induction hrun with
  | refl _ => omega
  | quiet hstep _ hrest ih =>
      have hk : _ ≤ k := h _ hstep _ _ hrest
      omega
  | branch hstep _ hrest ih =>
      have hk : _ ≤ k := h _ hstep _ _ hrest
      omega

/-- 沿唯一后继搬运 κ 上界：若当前格局仅有一个一步后继 `c'`，且从 `c'` 出发 κ ≤ k，
则从当前格局出发 κ ≤ k（确定性步不加分支点）。 -/
theorem locKappaLeFrom_of_det_step {M : LocTM} {c c' : Config} {k : ℕ}
    (huniq : ∀ d : Config, LocStep M c d → d = c')
    (h : LocKappaLeFrom M c' k) : LocKappaLeFrom M c k := by
  intro d n hrun
  induction hrun with
  | refl _ => omega
  | quiet hs _ hrest ih =>
      have heq : _ = c' := huniq _ hs
      rw [heq] at hrest
      exact h _ _ hrest
  | branch hs hb _ ih =>
      exfalso
      obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := hb
      exact hne ((huniq c₁ h₁).trans (huniq c₂ h₂).symm)

/-! ### 一步宽分支机器：κ = 1 与宽度 `r` 无关 -/

/-- 一步宽分支机器：只在状态 `0` 读到符号 `sym` 时给出 `r` 个互异后继
（第 `i` 个后继进入状态 `i+1` 并右移）；其余转移表为空（停机）。 -/
def oneStepWideMachine (r : ℕ) (sym : Symbol) : LocTM where
  stateCount := r + 1
  δ := fun s sym' =>
    if s = 0 ∧ sym' = sym then
      (List.range r).map (fun i => (i + 1, sym, true))
    else []

/-- 一步宽分支机器的初始格局：控制状态 `0`、读写头在 `0`、整条带为 `sym`。 -/
def wideStart (sym : Symbol) : Config := ⟨fun _ => sym, 0, 0⟩

/-- 初始格局的控制状态是 `0`。 -/
@[simp] theorem wideStart_state (sym : Symbol) : (wideStart sym).state = 0 := rfl

/-- 初始格局读到的符号是 `sym`。 -/
@[simp] theorem wideStart_read (sym : Symbol) : Read (wideStart sym) = sym := rfl

/-- 起始处的转移表。 -/
theorem oneStepWideMachine_delta_start (r : ℕ) (sym : Symbol) :
    (oneStepWideMachine r sym).δ 0 sym =
      (List.range r).map (fun i => (i + 1, sym, true)) := by
  simp [oneStepWideMachine]

/-- `r` 个选项均对应真实的一步后继。 -/
theorem oneStepWideMachine_step {r : ℕ} {sym : Symbol} {i : ℕ} (hi : i < r) :
    LocStep (oneStepWideMachine r sym) (wideStart sym) ⟨fun _ => sym, 1, i + 1⟩ := by
  rw [locStep_iff_exists_transition]
  refine ⟨(i + 1, sym, true), ?_, ?_⟩
  · rw [wideStart_state, wideStart_read, oneStepWideMachine_delta_start]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · simp [applyTransition, wideStart, Function.update_eq_self]

/-- 一步之后到达的后继都是状态级停机格局（状态 `i+1 ≥ 1` 的转移表为空）。 -/
theorem oneStepWideMachine_succ_halted {r : ℕ} {sym : Symbol} {i : ℕ} (hi : i < r) :
    LocHalted (oneStepWideMachine r sym) ⟨fun _ => sym, 1, i + 1⟩ := by
  intro sym'
  show (oneStepWideMachine r sym).δ (i + 1) sym' = []
  simp [oneStepWideMachine]

/-- 宽分支（`r ≥ 2`）在起始格局发生。 -/
theorem oneStepWideMachine_branch {r : ℕ} {sym : Symbol} (hr : 2 ≤ r) :
    LocBranch (oneStepWideMachine r sym) (wideStart sym) := by
  rw [locBranch_iff_exists_two_transitions]
  refine ⟨(1, sym, true), (2, sym, true), ?_, ?_, ?_⟩
  · rw [wideStart_state, wideStart_read, oneStepWideMachine_delta_start]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
  · rw [wideStart_state, wideStart_read, oneStepWideMachine_delta_start]
    exact List.mem_map.mpr ⟨1, List.mem_range.mpr (by omega), rfl⟩
  · intro h
    have hstate : (1 : ℕ) = 2 := congrArg (fun t : ℕ × Symbol × Bool => t.1) h
    omega

/-- 选项列表的长度就是分支宽度 `r`。 -/
theorem oneStepWideMachine_width (r : ℕ) (sym : Symbol) :
    ((oneStepWideMachine r sym).δ (wideStart sym).state (Read (wideStart sym))).length = r := by
  rw [wideStart_state, wideStart_read, oneStepWideMachine_delta_start]
  simp

/-- 选项列表无重复（`r` 个互异后继）。 -/
theorem oneStepWideMachine_options_nodup (r : ℕ) (sym : Symbol) :
    ((oneStepWideMachine r sym).δ (wideStart sym).state (Read (wideStart sym))).Nodup := by
  rw [wideStart_state, wideStart_read, oneStepWideMachine_delta_start]
  have hinj : Function.Injective (fun i : ℕ => (i + 1, sym, true)) := by
    intro a b h
    exact Nat.succ.inj (congrArg (fun t : ℕ × Symbol × Bool => t.1) h)
  exact List.Nodup.map hinj (List.nodup_range (n := r))

/-- 一步宽分支机器的 κ 至多为 1（与 `r` 无关，甚至不要求 `r ≥ 2`）。 -/
theorem oneStepWideMachine_kappa_le_one (r : ℕ) (sym : Symbol) :
    LocKappaLeFrom (oneStepWideMachine r sym) (wideStart sym) 1 := by
  apply locKappaLeFrom_succ_of_all_steps
  intro c' hstep
  rw [locStep_iff_exists_transition] at hstep
  obtain ⟨t, ht, rfl⟩ := hstep
  rw [wideStart_state, wideStart_read, oneStepWideMachine_delta_start] at ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  have htar : applyTransition (wideStart sym) (i + 1, sym, true) =
      ⟨fun _ => sym, 1, i + 1⟩ := by
    simp [applyTransition, wideStart, Function.update_eq_self]
  rw [htar]
  exact locKappaLeFrom_of_no_step
    (fun c'' => locHalted_imp_no_step (oneStepWideMachine_succ_halted (List.mem_range.mp hi)) c'')

/-- 一步宽分支机器（`r ≥ 2`）的 κ 恰为 1：上界 1 且不是 0 层。 -/
theorem oneStepWideMachine_kappa_eq_one {r : ℕ} {sym : Symbol} (hr : 2 ≤ r) :
    LocKappaLeFrom (oneStepWideMachine r sym) (wideStart sym) 1 ∧
      ¬ LocKappaLeFrom (oneStepWideMachine r sym) (wideStart sym) 0 :=
  ⟨oneStepWideMachine_kappa_le_one r sym,
    not_locKappaLeFrom_zero_of_branch (oneStepWideMachine_branch hr)⟩

/-- **`kappa_counts_steps_not_width`**：对任意分支宽度 `r ≥ 2`，存在一台**一步**分支
机器：其 κ 恰为 1（与 `r` 无关）、分支宽度恰为 `r`、转移表无重复。

即：κ 数的是"发生分支的步数"，不是"这一步有多少个选项"。 -/
theorem kappa_counts_steps_not_width :
    ∀ r : ℕ, 2 ≤ r → ∃ (M : LocTM) (c₀ : Config) (L : List (ℕ × Symbol × Bool)),
      M.δ c₀.state (Read c₀) = L ∧ L.Nodup ∧ L.length = r ∧
        LocKappaLeFrom M c₀ 1 ∧ ¬ LocKappaLeFrom M c₀ 0 := by
  intro r hr
  refine ⟨oneStepWideMachine r Decision.blank, wideStart Decision.blank,
    (List.range r).map (fun i => (i + 1, Decision.blank, true)), ?_, ?_, ?_, ?_, ?_⟩
  · simpa [wideStart_state, wideStart_read] using oneStepWideMachine_delta_start r Decision.blank
  · exact oneStepWideMachine_options_nodup r Decision.blank
  · simp
  · exact oneStepWideMachine_kappa_le_one r Decision.blank
  · exact not_locKappaLeFrom_zero_of_branch (oneStepWideMachine_branch hr)

/-! ### 与 `RTrigger` / `RTriggerAtLeast` / `ShorKappa` 的对照 -/

/-- **重述 `RTrigger.oneR_kappa_eq_one`**：`r` 元一次选择机器的 `κ⃗` 恰为 1；
分支宽度（`r` 个后继）只体现在"恰 `r` 个后继"的计数上，不改变"恰 1 次分支"，
且与 `r` 无关。 -/
theorem r_trigger_kappa_eq_one (r : ℕ) (hr : 2 ≤ r) :
    RTrigger.RLeFrom (RTrigger.oneRMachine (r := r) hr)
        (RTrigger.oneRCfg : RTrigger.RConfig r) 1 ∧
      ¬ RTrigger.RLeFrom (RTrigger.oneRMachine (r := r) hr)
        (RTrigger.oneRCfg : RTrigger.RConfig r) 0 :=
  RTrigger.oneR_kappa_eq_one hr

/-- `RTriggerAtLeast.kappa_preserved_atLeast` 的重述：`r = 2` 时"至少 r"机器与
二元 CBTM 的 `κ⃗` 层数严格一致。 -/
theorem atLeast_kappa_preserved_restated (M : RAtLeast.RMachineAtLeast 2)
    (c₀ : RTrigger.RConfig 2) (k : ℕ) :
    RAtLeast.AtLeastLeFrom M c₀ k ↔
      KappaRelative.KappaLeFrom (RAtLeast.toMachineAtLeast M) (RTwo.encCfg c₀) k :=
  RAtLeast.kappa_preserved_atLeast M c₀ k

/-- `ShorKappa.one_kappa_eq_one` 的重述：Shor 的一次选择机器同样 `κ = 1`。 -/
theorem shor_one_kappa_eq_one_restated :
    Kappa.KappaLe ShorKappa.oneMachine 1 ∧ ¬ Kappa.KappaLe ShorKappa.oneMachine 0 :=
  ShorKappa.one_kappa_eq_one

/-! ## 第 2 级：状态编码与统一的分解机器 -/

/-- 候选验证谓词：`p` 是 `N` 的非平凡真因子。 -/
def VerifySpec (N p : ℕ) : Prop := 1 < p ∧ p < N ∧ p ∣ N

/-- 扫描阶段的状态编码：`codeScan i v = 4 * pair i v`（`i` 是已读位数，`v` 是已读前缀
的 `wordToNat` 值）。初态 `codeScan 0 0 = 0`。 -/
def codeScan (i v : ℕ) : ℕ := 4 * Nat.pair i v

/-- 候选验证状态编码：`codeCand N p = 4 * pair N p + 1`。 -/
def codeCand (N p : ℕ) : ℕ := 4 * Nat.pair N p + 1

/-- 接受停机状态。 -/
def accState : ℕ := 2

/-- 拒绝停机状态。 -/
def rejState : ℕ := 3

/-- 候选 `p` 的验证结论：`VerifySpec N p` 成立则接受，否则拒绝。 -/
noncomputable def verdictState (N p : ℕ) : ℕ :=
  if VerifySpec N p then accState else rejState

/-- 通用"扫描 + 末端转移表"分解机器。

* 扫描阶段（状态 `codeScan i v`）：逐位读取输入，状态中维护 `(i, v)` =（已读位数，
  已读前缀的 `wordToNat`）；
* 读到结束标记时，按 `endList v`（此时 `v = N`）给出一步转移表；
* 候选验证状态 `codeCand N p`：一步走向 `verdictState N p`；
* 其余状态停机。

改变 `endList` 只改变"搜索/验证"如何藏在转移表里，不改变扫描阶段。 -/
noncomputable def factorScanMachine (endList : ℕ → List (ℕ × Symbol × Bool)) : LocTM where
  stateCount := 0
  δ := fun s sym =>
    if s % 4 = 0 then
      let q := Nat.unpair (s / 4)
      let i := q.1
      let v := q.2
      if sym = Decision.bitSym true then
        [(codeScan (i + 1) (v + 2 ^ i), sym, true)]
      else if sym = Decision.bitSym false then
        [(codeScan (i + 1) v, sym, true)]
      else if sym = Local.endSym then
        endList v
      else []
    else if s % 4 = 1 then
      let q := Nat.unpair ((s - 1) / 4)
      let N := q.1
      let p := q.2
      [(if VerifySpec N p then accState else rejState, sym, true)]
    else []

/-- `bitSym true` 与 `bitSym false` 不同。 -/
theorem bitSym_true_ne_false : Decision.bitSym true ≠ Decision.bitSym false :=
  fun h => Bool.false_ne_true (Local.bitSym_injective h).symm

/-- `bitSym false` 与 `bitSym true` 不同。 -/
theorem bitSym_false_ne_true : Decision.bitSym false ≠ Decision.bitSym true :=
  (bitSym_true_ne_false).symm

/-- 结束标记不等于 `bitSym true`。 -/
theorem endSym_ne_bitSym_true : Local.endSym ≠ Decision.bitSym true :=
  (Local.bitSym_ne_endSym true).symm

/-- 结束标记不等于 `bitSym false`。 -/
theorem endSym_ne_bitSym_false : Local.endSym ≠ Decision.bitSym false :=
  (Local.bitSym_ne_endSym false).symm

/-- 扫描状态读到 `bitSym true`：写入该位并把 `(i, v)` 更新为 `(i+1, v + 2^i)`。 -/
@[simp] theorem factorScanMachine_delta_scan_true
    (endList : ℕ → List (ℕ × Symbol × Bool)) (i v : ℕ) :
    (factorScanMachine endList).δ (codeScan i v) (Decision.bitSym true) =
      [(codeScan (i + 1) (v + 2 ^ i), Decision.bitSym true, true)] := by
  simp [factorScanMachine, codeScan]

/-- 扫描状态读到 `bitSym false`：写入该位并把 `(i, v)` 更新为 `(i+1, v)`。 -/
@[simp] theorem factorScanMachine_delta_scan_false
    (endList : ℕ → List (ℕ × Symbol × Bool)) (i v : ℕ) :
    (factorScanMachine endList).δ (codeScan i v) (Decision.bitSym false) =
      [(codeScan (i + 1) v, Decision.bitSym false, true)] := by
  simp [factorScanMachine, codeScan, bitSym_false_ne_true]

/-- 扫描状态读到结束标记：转移表就是 `endList v`。 -/
@[simp] theorem factorScanMachine_delta_scan_end
    (endList : ℕ → List (ℕ × Symbol × Bool)) (i v : ℕ) :
    (factorScanMachine endList).δ (codeScan i v) Local.endSym = endList v := by
  simp [factorScanMachine, codeScan, endSym_ne_bitSym_true, endSym_ne_bitSym_false]

/-- 候选验证状态 `codeCand N p`：对任意读到符号一步走向 `verdictState N p`。 -/
@[simp] theorem factorScanMachine_delta_cand
    (endList : ℕ → List (ℕ × Symbol × Bool)) (N p : ℕ) (sym : Symbol) :
    (factorScanMachine endList).δ (codeCand N p) sym =
      [(if VerifySpec N p then accState else rejState, sym, true)] := by
  simp [factorScanMachine, codeCand]

/-- 接受状态停机。 -/
@[simp] theorem factorScanMachine_delta_acc
    (endList : ℕ → List (ℕ × Symbol × Bool)) (sym : Symbol) :
    (factorScanMachine endList).δ accState sym = [] := by
  simp [factorScanMachine, accState]

/-- 拒绝状态停机。 -/
@[simp] theorem factorScanMachine_delta_rej
    (endList : ℕ → List (ℕ × Symbol × Bool)) (sym : Symbol) :
    (factorScanMachine endList).δ rejState sym = [] := by
  simp [factorScanMachine, rejState]

/-! ### 输入扫描的算术引理 -/

/-- 在词尾追加一位：`wordToNat (u ++ [b]) = wordToNat u + b * 2^|u|`。 -/
theorem wordToNat_append_singleton (u : List Bool) (b : Bool) :
    wordToNat (u ++ [b]) = wordToNat u + (if b then 2 ^ u.length else 0) := by
  induction u with
  | nil => simp [wordToNat]
  | cons a u ih =>
      rw [List.cons_append, wordToNat, wordToNat, ih]
      by_cases hb : b
      · simp [hb, Nat.pow_succ]
        ring
      · simp [hb]

/-- 前 `i+1` 位的 `wordToNat` 等于前 `i` 位的值加上第 `i` 位的权值 `2^i`。 -/
theorem wordToNat_take_succ {w : Word} {i : ℕ} (hi : i < w.length) :
    wordToNat (w.take (i + 1)) =
      wordToNat (w.take i) + (if w.get ⟨i, hi⟩ then 2 ^ i else 0) := by
  rw [List.take_succ_eq_append_getElem hi, wordToNat_append_singleton]
  simp [Nat.min_eq_left (Nat.le_of_lt hi)]

/-- 任意输入词编码的整数小于 `2^|w|`。 -/
theorem wordToNat_lt_two_pow_length (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToNat]
  | cons b rest ih =>
      rw [wordToNat, List.length_cons, Nat.pow_succ]
      have hpos : 0 < 2 ^ rest.length := pow_pos (by norm_num) _
      cases b <;> simp <;> omega

/-- 格局外延性：三个字段相等则格局相等。 -/
theorem config_ext {c d : Config} (ht : c.tape = d.tape) (hh : c.head = d.head)
    (hs : c.state = d.state) : c = d := by
  cases c
  cases d
  simp_all

/-! ### 扫描/验证格局与一步关系 -/

/-- 扫描到第 `i` 位的格局：带为 `encode' w`，读写头在 `i`，状态记录
`(i, wordToNat (w.take i))`。 -/
noncomputable def scanCfg (w : Word) (i : ℕ) : Config :=
  ⟨Local.encode' w, i, codeScan i (wordToNat (w.take i))⟩

/-- 扫描结束时的格局（读写头在 `|w|`，读到结束标记）。 -/
noncomputable def endCfg (w : Word) : Config := scanCfg w w.length

/-- `N = 0` 时的直接拒绝格局。 -/
noncomputable def rejEndCfg (w : Word) : Config :=
  ⟨Local.encode' w, w.length + 1, rejState⟩

/-- 候选 `p` 的验证起始格局（读写头在 `|w| + 1`，读到空白）。 -/
noncomputable def candCfg (w : Word) (p : ℕ) : Config :=
  ⟨Local.encode' w, w.length + 1, codeCand (wordToNat w) p⟩

/-- 候选 `p` 的验证终点（接受或拒绝停机状态）。 -/
noncomputable def candSuccCfg (w : Word) (p : ℕ) : Config :=
  ⟨Local.encode' w, w.length + 2, verdictState (wordToNat w) p⟩

/-- 确定性机器扫描结束后的停机格局。 -/
noncomputable def detEndCfg (w : Word) : Config :=
  ⟨Local.encode' w, w.length + 1,
    if ShorEnd.HasNontrivialFactor (wordToNat w) then accState else rejState⟩

/-- 扫描到输入内部某位时读到的符号。 -/
theorem scanCfg_read {w : Word} {i : ℕ} (hi : i < w.length) :
    Read (scanCfg w i) = Decision.bitSym (w.get ⟨i, hi⟩) := by
  show Local.encode' w i = Decision.bitSym (w.get ⟨i, hi⟩)
  exact Local.encode'_get hi

/-- 扫描结束时读到结束标记。 -/
theorem endCfg_read (w : Word) : Read (endCfg w) = Local.endSym := by
  show Local.encode' w w.length = Local.endSym
  exact Local.encode'_end w

/-- 候选验证起始格局读到空白。 -/
theorem candCfg_read (w : Word) (p : ℕ) : Read (candCfg w p) = Decision.blank := by
  show Local.encode' w (w.length + 1) = Decision.blank
  exact Local.encode'_blank w (Nat.lt_succ_self w.length)

/-- 从扫描格局走一步：写回当前位并右移。 -/
theorem applyTransition_scanCfg {w : Word} {i ns : ℕ} {ws : Symbol} {mv : Bool}
    (hws : ws = Local.encode' w i) (hmv : mv = true) :
    applyTransition (scanCfg w i) (ns, ws, mv) = ⟨Local.encode' w, i + 1, ns⟩ := by
  subst hws
  subst hmv
  apply config_ext
  · simp [applyTransition, scanCfg, Function.update_eq_self]
  · simp [applyTransition, scanCfg]
  · rfl

/-- 从扫描结束格局走一步：写回结束标记并右移。 -/
theorem applyTransition_endCfg (w : Word) {ns : ℕ} {ws : Symbol} {mv : Bool}
    (hws : ws = Local.endSym) (hmv : mv = true) :
    applyTransition (endCfg w) (ns, ws, mv) = ⟨Local.encode' w, w.length + 1, ns⟩ := by
  subst hws
  subst hmv
  apply config_ext
  · simp only [applyTransition, endCfg, scanCfg]
    rw [← Local.encode'_end w]
    exact Function.update_eq_self w.length (Local.encode' w)
  · simp [applyTransition, endCfg, scanCfg]
  · rfl

/-- 从候选验证起始格局走一步：写回空白并右移。 -/
theorem applyTransition_candCfg (w : Word) (p : ℕ) {ns : ℕ} {ws : Symbol} {mv : Bool}
    (hws : ws = Decision.blank) (hmv : mv = true) :
    applyTransition (candCfg w p) (ns, ws, mv) = ⟨Local.encode' w, w.length + 2, ns⟩ := by
  subst hws
  subst hmv
  apply config_ext
  · simp only [applyTransition, candCfg]
    have hblank : Local.encode' w (w.length + 1) = Decision.blank :=
      Local.encode'_blank w (Nat.lt_succ_self w.length)
    rw [← hblank]
    exact Function.update_eq_self (w.length + 1) (Local.encode' w)
  · simp [applyTransition, candCfg]
  · rfl

/-- 扫描到第 `i < |w|` 位时，唯一的一步后继是 `scanCfg w (i+1)`。 -/
theorem scanCfg_step_iff (endList : ℕ → List (ℕ × Symbol × Bool))
    {w : Word} {i : ℕ} (hi : i < w.length) {c : Config} :
    LocStep (factorScanMachine endList) (scanCfg w i) c ↔ c = scanCfg w (i + 1) := by
  have hread : Read (scanCfg w i) = Decision.bitSym (w.get ⟨i, hi⟩) := scanCfg_read hi
  constructor
  · rw [locStep_iff_exists_transition]
    rintro ⟨t, ht, rfl⟩
    have hv : (scanCfg w i).state = codeScan i (wordToNat (w.take i)) := rfl
    rw [hread, hv] at ht
    cases hbit : w.get ⟨i, hi⟩
    · simp only [hbit, factorScanMachine_delta_scan_false, List.mem_singleton] at ht
      subst ht
      have hws : Decision.bitSym false = Local.encode' w i := by
        rw [← hbit]
        exact hread.symm
      rw [applyTransition_scanCfg hws rfl]
      congr 1
      rw [wordToNat_take_succ hi, hbit]
      simp
    · simp only [hbit, factorScanMachine_delta_scan_true, List.mem_singleton] at ht
      subst ht
      have hws : Decision.bitSym true = Local.encode' w i := by
        rw [← hbit]
        exact hread.symm
      rw [applyTransition_scanCfg hws rfl]
      congr 1
      rw [wordToNat_take_succ hi, hbit]
      simp
  · intro hc
    subst hc
    rw [locStep_iff_exists_transition]
    have hv : (scanCfg w i).state = codeScan i (wordToNat (w.take i)) := rfl
    cases hbit : w.get ⟨i, hi⟩
    · refine ⟨(codeScan (i + 1) (wordToNat (w.take i)), Decision.bitSym false, true),
        ?_, ?_⟩
      · rw [hread, hv, hbit]
        simp only [factorScanMachine_delta_scan_false]
        exact List.mem_singleton.mpr rfl
      · have hws : Decision.bitSym false = Local.encode' w i := by
          rw [← hbit]
          exact hread.symm
        rw [applyTransition_scanCfg hws rfl]
        apply config_ext
        · rfl
        · rfl
        · simp only [scanCfg]
          rw [wordToNat_take_succ hi, hbit]
          simp
    · refine ⟨(codeScan (i + 1) (wordToNat (w.take i) + 2 ^ i),
        Decision.bitSym true, true), ?_, ?_⟩
      · rw [hread, hv, hbit]
        simp only [factorScanMachine_delta_scan_true]
        exact List.mem_singleton.mpr rfl
      · have hws : Decision.bitSym true = Local.encode' w i := by
          rw [← hbit]
          exact hread.symm
        rw [applyTransition_scanCfg hws rfl]
        apply config_ext
        · rfl
        · rfl
        · simp only [scanCfg]
          rw [wordToNat_take_succ hi, hbit]
          simp

/-! ### 末端转移表：分支机与确定性机 -/

/-- 分支机器的末端转移表：`N = 0` 时给出一条拒绝 fallback；`N ≥ 1` 时给出 `N` 个候选
`p < N`，每个候选进入 `codeCand N p`（对应验证）。 -/
noncomputable def branchEndList (N : ℕ) : List (ℕ × Symbol × Bool) :=
  if N = 0 then [(rejState, Local.endSym, true)]
  else (List.range N).map (fun p => (codeCand N p, Local.endSym, true))

/-- 确定性机器的末端转移表：直接按 `HasNontrivialFactor N` 给出唯一接受/拒绝转移。 -/
noncomputable def detEndList (N : ℕ) : List (ℕ × Symbol × Bool) :=
  [(if ShorEnd.HasNontrivialFactor N then accState else rejState, Local.endSym, true)]

/-- 分支分解机器：扫描输入后在末端做一步宽分支，选项为 `p < N`，每个选项进入
候选验证状态。 -/
noncomputable def factorBranchMachine : LocTM := factorScanMachine branchEndList

/-- 确定性分解机器：扫描输入后按 `HasNontrivialFactor N` 直接接受/拒绝。
它与分支机器共享扫描阶段；差别只是末端转移表。 -/
noncomputable def factorDetMachine : LocTM := factorScanMachine detEndList

/-- 末端转移表在 `N = 0` 时的值。 -/
theorem branchEndList_zero : branchEndList 0 = [(rejState, Local.endSym, true)] := by
  simp [branchEndList]

/-- 末端转移表在 `N ≠ 0` 时的值：`N` 个候选。 -/
theorem branchEndList_pos {N : ℕ} (hN : N ≠ 0) :
    branchEndList N = (List.range N).map (fun p => (codeCand N p, Local.endSym, true)) := by
  simp [branchEndList, hN]

/-- `N ≥ 1` 时末端转移表的长度为 `N`：分支宽度就是候选个数 `N`。 -/
theorem branchEndList_length_pos {N : ℕ} (hN : 0 < N) : (branchEndList N).length = N := by
  rw [branchEndList_pos (Nat.pos_iff_ne_zero.mp hN)]
  simp

/-- `N = 0` 时末端转移表只有一条 fallback 拒绝转移。 -/
theorem branchEndList_length_zero : (branchEndList 0).length = 1 := by
  simp [branchEndList_zero]

/-- 末端转移表长度：`N ≥ 1` 时等于候选个数 `N`；`N = 0` 时是一条 fallback。
因此除 `N = 0` 的 fallback 外，转移表长度恰为候选个数（`≤ max N 1`）。 -/
theorem branchEndList_length (N : ℕ) :
    (branchEndList N).length = if N = 0 then 1 else N := by
  by_cases hN : N = 0
  · simp [hN, branchEndList_zero]
  · rw [branchEndList_pos hN]
    simp [hN]

/-- 末端转移表长度不超过 `max N 1`；`N ≥ 2` 时等于 `N`。 -/
theorem branchEndList_length_le (N : ℕ) : (branchEndList N).length ≤ max N 1 := by
  rw [branchEndList_length]
  by_cases hN : N = 0 <;> simp [hN]

/-- 候选编码单射：`codeCand N p = codeCand N' p'` 蕴含 `N = N'` 且 `p = p'`。 -/
theorem codeCand_injective {N p N' p' : ℕ} (h : codeCand N p = codeCand N' p') :
    N = N' ∧ p = p' := by
  have h' : Nat.pair N p = Nat.pair N' p' := by
    have := congrArg (fun x : ℕ => (x - 1) / 4) h
    simpa [codeCand] using this
  exact Nat.pair_eq_pair.mp h'

/-- `N ≥ 1` 时末端转移表的选项无重复。 -/
theorem branchEndList_nodup {N : ℕ} (hN : 0 < N) : (branchEndList N).Nodup := by
  rw [branchEndList_pos (Nat.pos_iff_ne_zero.mp hN)]
  have hinj : Function.Injective (fun p : ℕ => (codeCand N p, Local.endSym, true)) := by
    intro a b h
    exact (codeCand_injective (congrArg (fun t : ℕ × Symbol × Bool => t.1) h)).2
  exact List.Nodup.map hinj (List.nodup_range (n := N))

/-- 末端转移表总无重复（`N = 0` 时为单元素列表；`N ≥ 1` 时由 `branchEndList_nodup`）。 -/
theorem branchEndList_nodup_all (N : ℕ) : (branchEndList N).Nodup := by
  by_cases hN : N = 0
  · subst hN
    simp [branchEndList_zero]
  · exact branchEndList_nodup (Nat.pos_of_ne_zero hN)

/-- 不同候选给出不同格局。 -/
theorem candCfg_ne {w : Word} {p q : ℕ} (h : p ≠ q) : candCfg w p ≠ candCfg w q := by
  intro heq
  have hstate : codeCand (wordToNat w) p = codeCand (wordToNat w) q :=
    congrArg Config.state heq
  exact h (codeCand_injective hstate).2

/-- 确定性末端转移表长度为 1。 -/
theorem detEndList_length (N : ℕ) : (detEndList N).length = 1 := by
  simp [detEndList]

/-- 临界：`endCfg w` 的一步后继就是 `endList (wordToNat w)` 中每条规则的 `applyTransition`。 -/
theorem endCfg_step_iff (endList : ℕ → List (ℕ × Symbol × Bool)) {w : Word} {c : Config} :
    LocStep (factorScanMachine endList) (endCfg w) c ↔
      ∃ t ∈ endList (wordToNat w), c = applyTransition (endCfg w) t := by
  rw [locStep_iff_exists_transition]
  have hread : Read (endCfg w) = Local.endSym := endCfg_read w
  have hstate : (endCfg w).state = codeScan w.length (wordToNat w) := by
    simp [endCfg, scanCfg]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [hread, hstate, factorScanMachine_delta_scan_end] at ht
    exact ht
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [hread, hstate, factorScanMachine_delta_scan_end]
    exact ht

/-- 分支机器的末端一步：`N = 0` 走一条拒绝 fallback；`N ≥ 1` 走 `N` 个候选。 -/
theorem branch_endCfg_step_iff {w : Word} {c : Config} :
    LocStep factorBranchMachine (endCfg w) c ↔
      (wordToNat w = 0 ∧ c = rejEndCfg w) ∨
        (∃ p : ℕ, p < wordToNat w ∧ c = candCfg w p) := by
  change LocStep (factorScanMachine branchEndList) (endCfg w) c ↔ _
  rw [endCfg_step_iff]
  by_cases hN : wordToNat w = 0
  · rw [hN]
    have hR : ((0 = 0 ∧ c = rejEndCfg w) ∨
        (∃ p : ℕ, p < 0 ∧ c = candCfg w p)) ↔ c = rejEndCfg w := by
      constructor
      · rintro (⟨_, h⟩ | ⟨p, hp, _⟩)
        · exact h
        · omega
      · intro h
        exact Or.inl ⟨rfl, h⟩
    rw [hR]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [branchEndList_zero] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      rw [applyTransition_endCfg (w := w) rfl rfl]
      rfl
    · intro hc
      subst hc
      refine ⟨(rejState, Local.endSym, true), ?_, ?_⟩
      · rw [branchEndList_zero]
        simp
      · rw [applyTransition_endCfg (w := w) rfl rfl]
        rfl
  · have hR : ((wordToNat w = 0 ∧ c = rejEndCfg w) ∨
        (∃ p : ℕ, p < wordToNat w ∧ c = candCfg w p)) ↔
        (∃ p : ℕ, p < wordToNat w ∧ c = candCfg w p) := by
      constructor
      · rintro (⟨h0, _⟩ | h)
        · exact absurd h0 hN
        · exact h
      · intro h
        exact Or.inr h
    rw [hR]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [branchEndList_pos hN] at ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact ⟨p, List.mem_range.mp hp, by rw [applyTransition_endCfg (w := w) rfl rfl]; rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(codeCand (wordToNat w) p, Local.endSym, true), ?_, ?_⟩
      · rw [branchEndList_pos hN]
        exact List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩
      · rw [applyTransition_endCfg (w := w) rfl rfl]
        rfl

/-- `N = 0` 时末端一步唯一地走到 `rejEndCfg`。 -/
theorem branch_endCfg_step_zero {w : Word} (hN : wordToNat w = 0) {c : Config} :
    LocStep factorBranchMachine (endCfg w) c ↔ c = rejEndCfg w := by
  rw [branch_endCfg_step_iff, hN]
  constructor
  · rintro (⟨_, h⟩ | ⟨p, hp, _⟩)
    · exact h
    · omega
  · intro h
    exact Or.inl ⟨rfl, h⟩

/-- `N ≠ 0` 时末端一步恰好走向某个候选 `p < N`。 -/
theorem branch_endCfg_step_succ {w : Word} (hN : wordToNat w ≠ 0) {c : Config} :
    LocStep factorBranchMachine (endCfg w) c ↔
      ∃ p : ℕ, p < wordToNat w ∧ c = candCfg w p := by
  rw [branch_endCfg_step_iff]
  constructor
  · rintro (⟨h0, _⟩ | h)
    · exact absurd h0 hN
    · exact h
  · intro h
    exact Or.inr h

/-- 确定性机器的末端一步唯一地走到 `detEndCfg`。 -/
theorem det_endCfg_step_iff {w : Word} {c : Config} :
    LocStep factorDetMachine (endCfg w) c ↔ c = detEndCfg w := by
  change LocStep (factorScanMachine detEndList) (endCfg w) c ↔ _
  rw [endCfg_step_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [detEndList, List.mem_singleton] at ht
    subst ht
    rw [applyTransition_endCfg (w := w) rfl rfl]
    rfl
  · intro hc
    subst hc
    refine ⟨(if ShorEnd.HasNontrivialFactor (wordToNat w) then accState else rejState,
      Local.endSym, true), ?_, ?_⟩
    · simp [detEndList]
    · rw [applyTransition_endCfg (w := w) rfl rfl]
      rfl

/-- 候选状态的一步后继唯一：走向 `candSuccCfg w p`。 -/
theorem candCfg_step_iff (w : Word) (p : ℕ) {c : Config} :
    LocStep factorBranchMachine (candCfg w p) c ↔ c = candSuccCfg w p := by
  change LocStep (factorScanMachine branchEndList) (candCfg w p) c ↔ _
  rw [locStep_iff_exists_transition]
  have hread : Read (candCfg w p) = Decision.blank := candCfg_read w p
  have hstate : (candCfg w p).state = codeCand (wordToNat w) p := rfl
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hread, hstate, factorScanMachine_delta_cand] at ht
    simp only [List.mem_singleton] at ht
    subst ht
    rw [applyTransition_candCfg (w := w) (p := p) rfl rfl]
    rfl
  · intro hc
    subst hc
    refine ⟨(verdictState (wordToNat w) p, Read (candCfg w p), true), ?_, ?_⟩
    · rw [hread]
      show (verdictState (wordToNat w) p, Decision.blank, true) ∈
        (factorScanMachine branchEndList).δ (codeCand (wordToNat w) p) Decision.blank
      rw [factorScanMachine_delta_cand]
      simp [verdictState]
    · rw [applyTransition_candCfg (w := w) (p := p) (candCfg_read w p) rfl]
      rfl

/-! ### 停机、读符号与接受谓词 -/

/-- 扫描格局不是状态级停机格局（读到 `bitSym true` 时有转移）。 -/
theorem scanCfg_not_halted (endList : ℕ → List (ℕ × Symbol × Bool)) (w : Word) (i : ℕ) :
    ¬ LocHalted (factorScanMachine endList) (scanCfg w i) := by
  intro h
  have hδ := h (Decision.bitSym true)
  simp only [scanCfg, factorScanMachine_delta_scan_true] at hδ
  simp at hδ

/-- 候选格局不是状态级停机格局（读到任意符号都有一步转移）。 -/
theorem candCfg_not_halted (w : Word) (p : ℕ) :
    ¬ LocHalted factorBranchMachine (candCfg w p) := by
  intro h
  have hδ : (factorScanMachine branchEndList).δ (codeCand (wordToNat w) p) Decision.blank = [] :=
    h Decision.blank
  rw [factorScanMachine_delta_cand] at hδ
  simp at hδ

/-- 接受状态是状态级停机状态。 -/
theorem factorScanMachine_halted_acc (endList : ℕ → List (ℕ × Symbol × Bool)) :
    HaltState (factorScanMachine endList) accState := by
  intro sym
  exact factorScanMachine_delta_acc endList sym

/-- 拒绝状态是状态级停机状态。 -/
theorem factorScanMachine_halted_rej (endList : ℕ → List (ℕ × Symbol × Bool)) :
    HaltState (factorScanMachine endList) rejState := by
  intro sym
  exact factorScanMachine_delta_rej endList sym

/-- `rejEndCfg w` 停机。 -/
theorem rejEndCfg_halted (w : Word) : LocHalted factorBranchMachine (rejEndCfg w) :=
  factorScanMachine_halted_rej branchEndList

/-- 候选验证终点停机。 -/
theorem candSuccCfg_halted (w : Word) (p : ℕ) :
    LocHalted factorBranchMachine (candSuccCfg w p) := by
  intro sym
  show (factorBranchMachine).δ (verdictState (wordToNat w) p) sym = []
  by_cases h : VerifySpec (wordToNat w) p
  · have hv : verdictState (wordToNat w) p = accState := by simp [verdictState, h]
    rw [hv]
    exact factorScanMachine_delta_acc branchEndList sym
  · have hv : verdictState (wordToNat w) p = rejState := by simp [verdictState, h]
    rw [hv]
    exact factorScanMachine_delta_rej branchEndList sym

/-- 确定性机器的终态停机。 -/
theorem detEndCfg_halted (w : Word) : LocHalted factorDetMachine (detEndCfg w) := by
  intro sym
  show (factorDetMachine).δ (if ShorEnd.HasNontrivialFactor (wordToNat w) then accState else rejState) sym = []
  by_cases h : ShorEnd.HasNontrivialFactor (wordToNat w)
  · have hv : (if ShorEnd.HasNontrivialFactor (wordToNat w) then accState else rejState) = accState := by
      simp [h]
    rw [hv]
    exact factorScanMachine_delta_acc detEndList sym
  · have hv : (if ShorEnd.HasNontrivialFactor (wordToNat w) then accState else rejState) = rejState := by
      simp [h]
    rw [hv]
    exact factorScanMachine_delta_rej detEndList sym

/-- 候选终态的接受谓词与 `VerifySpec` 一致。 -/
theorem candSuccCfg_state_eq_acc_iff (w : Word) (p : ℕ) :
    (candSuccCfg w p).state = accState ↔ VerifySpec (wordToNat w) p := by
  show verdictState (wordToNat w) p = accState ↔ VerifySpec (wordToNat w) p
  unfold verdictState
  by_cases h : VerifySpec (wordToNat w) p
  · simp [h]
  · simp [h, accState, rejState]

/-- 确定性终态的接受谓词与 `HasNontrivialFactor` 一致。 -/
theorem detEndCfg_state_eq_acc_iff (w : Word) :
    (detEndCfg w).state = accState ↔ ShorEnd.HasNontrivialFactor (wordToNat w) := by
  show (if ShorEnd.HasNontrivialFactor (wordToNat w) then accState else rejState) = accState ↔ _
  by_cases h : ShorEnd.HasNontrivialFactor (wordToNat w)
  · simp [h]
  · simp [h, accState, rejState]

/-- 拒绝终态不接受。 -/
theorem rejEndCfg_state_ne_acc (w : Word) : (rejEndCfg w).state ≠ accState := by
  show rejState ≠ accState
  simp [accState, rejState]

/-! ### 可达性：扫描链与三个末端格局 -/

/-- 起始格局就是扫描第 0 位。 -/
theorem start_eq_scanCfg_zero (w : Word) : Local.start' w = scanCfg w 0 := by
  simp [Local.start', scanCfg, codeScan, wordToNat, Nat.pair]

/-- 从起始格局可达任意扫描位置 `i ≤ |w|`。 -/
theorem reach_scanCfg (endList : ℕ → List (ℕ × Symbol × Bool)) (w : Word) :
    ∀ i, i ≤ w.length →
      Reach (LocStep (factorScanMachine endList)) (Local.start' w) (scanCfg w i) := by
  intro i hi
  induction i with
  | zero =>
      rw [start_eq_scanCfg_zero]
      exact Reach.refl _
  | succ i ih =>
      have hi' : i < w.length := by omega
      exact Reach.tail (ih (by omega)) ((scanCfg_step_iff endList hi').mpr rfl)

/-- 分支机器：起始格局可达扫描结束格局。 -/
theorem reach_branch_endCfg (w : Word) :
    Reach (LocStep factorBranchMachine) (Local.start' w) (endCfg w) := by
  simpa [endCfg, factorBranchMachine] using
    reach_scanCfg branchEndList w w.length (le_refl _)

/-- 分支机器：`N = 0` 时可达直接拒绝格局。 -/
theorem reach_rejEndCfg (w : Word) (hN : wordToNat w = 0) :
    Reach (LocStep factorBranchMachine) (Local.start' w) (rejEndCfg w) :=
  Reach.tail (reach_branch_endCfg w) ((branch_endCfg_step_zero hN).mpr rfl)

/-- 分支机器：`N ≠ 0` 时可达任意候选验证格局 `p < N`。 -/
theorem reach_candCfg {w : Word} {p : ℕ} (hN : wordToNat w ≠ 0)
    (hp : p < wordToNat w) :
    Reach (LocStep factorBranchMachine) (Local.start' w) (candCfg w p) :=
  Reach.tail (reach_branch_endCfg w)
    ((branch_endCfg_step_succ hN).mpr ⟨p, hp, rfl⟩)

/-- 分支机器：候选验证终点可达。 -/
theorem reach_candSuccCfg {w : Word} {p : ℕ} (hN : wordToNat w ≠ 0)
    (hp : p < wordToNat w) :
    Reach (LocStep factorBranchMachine) (Local.start' w) (candSuccCfg w p) :=
  Reach.tail (reach_candCfg hN hp) ((candCfg_step_iff w p).mpr rfl)

/-- 确定性机器：起始格局可达扫描结束格局。 -/
theorem reach_det_endCfg (w : Word) :
    Reach (LocStep factorDetMachine) (Local.start' w) (endCfg w) := by
  simpa [endCfg, factorDetMachine] using
    reach_scanCfg detEndList w w.length (le_refl _)

/-- 确定性机器：起始格局可达停机终态。 -/
theorem reach_detEndCfg (w : Word) :
    Reach (LocStep factorDetMachine) (Local.start' w) (detEndCfg w) :=
  Reach.tail (reach_det_endCfg w) ((det_endCfg_step_iff).mpr rfl)

/-! ### 可达格局分类 -/

/-- 分支机器的可达格局只有四类：扫描中、`N = 0` 的拒绝终态、候选验证中、验证终态。 -/
theorem branch_reach_classification {w : Word} {c : Config}
    (h : Reach (LocStep factorBranchMachine) (Local.start' w) c) :
    (∃ i, i ≤ w.length ∧ c = scanCfg w i) ∨
      (wordToNat w = 0 ∧ c = rejEndCfg w) ∨
      (∃ p : ℕ, p < wordToNat w ∧ c = candCfg w p) ∨
      (∃ p : ℕ, p < wordToNat w ∧ c = candSuccCfg w p) := by
  induction h with
  | refl =>
      exact Or.inl ⟨0, Nat.zero_le _, start_eq_scanCfg_zero w⟩
  | tail _ hstep ih =>
      rcases ih with ⟨i, hi, hc⟩ | ⟨hN, hc⟩ | ⟨p, hp, hc⟩ | ⟨p, hp, hc⟩
      · rw [hc] at hstep
        by_cases hlt : i < w.length
        · exact Or.inl ⟨i + 1, by omega, (scanCfg_step_iff branchEndList hlt).mp hstep⟩
        · have hie : i = w.length := by omega
          subst hie
          rcases branch_endCfg_step_iff.mp hstep with ⟨h0, hd⟩ | ⟨p, hp, hd⟩
          · exact Or.inr (Or.inl ⟨h0, hd⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨p, hp, hd⟩))
      · rw [hc] at hstep
        exact absurd hstep (locHalted_imp_no_step (rejEndCfg_halted w) _)
      · rw [hc] at hstep
        exact Or.inr (Or.inr (Or.inr ⟨p, hp, (candCfg_step_iff w p).mp hstep⟩))
      · rw [hc] at hstep
        exact absurd hstep (locHalted_imp_no_step (candSuccCfg_halted w p) _)

/-- 确定性机器的可达格局只有两类：扫描中、停机终态。 -/
theorem det_reach_classification {w : Word} {c : Config}
    (h : Reach (LocStep factorDetMachine) (Local.start' w) c) :
    (∃ i, i ≤ w.length ∧ c = scanCfg w i) ∨ c = detEndCfg w := by
  induction h with
  | refl =>
      exact Or.inl ⟨0, Nat.zero_le _, start_eq_scanCfg_zero w⟩
  | tail _ hstep ih =>
      rcases ih with ⟨i, hi, hc⟩ | hc
      · rw [hc] at hstep
        by_cases hlt : i < w.length
        · exact Or.inl ⟨i + 1, by omega, (scanCfg_step_iff detEndList hlt).mp hstep⟩
        · have hie : i = w.length := by omega
          subst hie
          exact Or.inr (det_endCfg_step_iff.mp hstep)
      · rw [hc] at hstep
        exact absurd hstep (locHalted_imp_no_step (detEndCfg_halted w) _)

/-! ### 精确步数界的辅助引理 -/

/-- 从停机格局出发，任何精确步数 run 的长度只能是 0。 -/
theorem locRunSteps_of_halted {M : LocTM} {c : Config} (hc : LocHalted M c)
    {k : ℕ} {c' : Config} (h : LocRunSteps M c k c') : k = 0 := by
  cases h with
  | refl => rfl
  | step hstep _ => exact absurd hstep (locHalted_imp_no_step hc _)

/-- 从候选验证格局出发，任何 run 至多走 1 步（一步到停机终态）。 -/
theorem candCfg_runSteps_le_one {w : Word} {p : ℕ} {k : ℕ} {c : Config}
    (h : LocRunSteps factorBranchMachine (candCfg w p) k c) : k ≤ 1 := by
  cases h with
  | refl => omega
  | step hstep hrest =>
      have hc : _ = candSuccCfg w p := (candCfg_step_iff w p).mp hstep
      rw [hc] at hrest
      have h0 : _ = 0 := locRunSteps_of_halted (candSuccCfg_halted w p) hrest
      omega

/-- 分支机器从末端格局出发的 run 至多 2 步（末端一步 + 验证一步）。 -/
theorem branch_endCfg_runSteps_le_two {w : Word} {k : ℕ} {c : Config}
    (h : LocRunSteps factorBranchMachine (endCfg w) k c) : k ≤ 2 := by
  cases h with
  | refl => omega
  | step hstep hrest =>
      rcases branch_endCfg_step_iff.mp hstep with ⟨hN, hc⟩ | ⟨p, hp, hc⟩
      · rw [hc] at hrest
        have h0 : _ = 0 := locRunSteps_of_halted (rejEndCfg_halted w) hrest
        omega
      · rw [hc] at hrest
        have h1 := candCfg_runSteps_le_one hrest
        omega

/-- 确定性机器从末端格局出发的 run 至多 1 步。 -/
theorem det_endCfg_runSteps_le_one {w : Word} {k : ℕ} {c : Config}
    (h : LocRunSteps factorDetMachine (endCfg w) k c) : k ≤ 1 := by
  cases h with
  | refl => omega
  | step hstep hrest =>
      have hc : _ = detEndCfg w := det_endCfg_step_iff.mp hstep
      rw [hc] at hrest
      have h0 : _ = 0 := locRunSteps_of_halted (detEndCfg_halted w) hrest
      omega

/-- 扫描阶段的统一时间界：若末端之后至多 2 步，则从扫描第 `i` 位出发至多
`(|w| - i) + 2` 步。 -/
theorem scan_runSteps_bound_aux (endList : ℕ → List (ℕ × Symbol × Bool)) {w : Word}
    (hend : ∀ (k : ℕ) (c : Config),
      LocRunSteps (factorScanMachine endList) (endCfg w) k c → k ≤ 2) :
    ∀ (d i : ℕ), i + d = w.length → ∀ (k : ℕ) (c : Config),
      LocRunSteps (factorScanMachine endList) (scanCfg w i) k c → k ≤ d + 2 := by
  intro d
  induction d with
  | zero =>
      intro i hid k c h
      have hie : i = w.length := by omega
      subst hie
      exact hend k c h
  | succ d ih =>
      intro i hid k c h
      cases h with
      | refl => omega
      | step hstep hrest =>
          have hlt : i < w.length := by omega
          have hc : _ = scanCfg w (i + 1) := (scanCfg_step_iff endList hlt).mp hstep
          rw [hc] at hrest
          have := ih (i + 1) (by omega) _ _ hrest
          omega

/-- 分支机器的时间界：`|w| + 2` 步，与分支宽度 `N` 无关。 -/
theorem branch_timeBound (w : Word) :
    LocTimeBoundedFrom factorBranchMachine (Local.start' w) (w.length + 2) := by
  intro c k hrun
  have hrun' : LocRunSteps (factorScanMachine branchEndList) (scanCfg w 0) k c := by
    simpa [factorBranchMachine, start_eq_scanCfg_zero w] using hrun
  have := scan_runSteps_bound_aux branchEndList (w := w)
    (fun k c h => branch_endCfg_runSteps_le_two h) w.length 0 (by omega) k c hrun'
  omega

/-- 确定性机器的时间界：`|w| + 2` 步。 -/
theorem det_timeBound (w : Word) :
    LocTimeBoundedFrom factorDetMachine (Local.start' w) (w.length + 2) := by
  intro c k hrun
  have hrun' : LocRunSteps (factorScanMachine detEndList) (scanCfg w 0) k c := by
    simpa [factorDetMachine, start_eq_scanCfg_zero w] using hrun
  have hbound : ∀ (k : ℕ) (c : Config),
      LocRunSteps (factorScanMachine detEndList) (endCfg w) k c → k ≤ 2 := by
    intro k c h
    have := det_endCfg_runSteps_le_one h
    omega
  have := scan_runSteps_bound_aux detEndList (w := w) hbound w.length 0 (by omega) k c hrun'
  omega

/-! ### 第 2 级主定理：κ 上界与接受判定 -/

/-- κ 单调性。 -/
theorem locKappaLeFrom_mono {M : LocTM} {c₀ : Config} {k k' : ℕ} (hk : k ≤ k')
    (h : LocKappaLeFrom M c₀ k) : LocKappaLeFrom M c₀ k' :=
  fun c n hr => le_trans (h c n hr) hk

/-- 候选验证格局的 κ 为 0（一步到停机终态）。 -/
theorem candCfg_kappa_le_zero (w : Word) (p : ℕ) :
    LocKappaLeFrom factorBranchMachine (candCfg w p) 0 := by
  apply locKappaLeFrom_of_det_step (c' := candSuccCfg w p)
  · intro d hd
    exact (candCfg_step_iff w p).mp hd
  · exact locKappaLeFrom_of_no_step
      (fun c' => locHalted_imp_no_step (candSuccCfg_halted w p) c')

/-- 分支机器末端格局的 κ 至多为 1：`N = 0` 时实际为 0；`N = 1` 时实际为 0；
`N ≥ 2` 时一步宽分支后全确定，故至多 1。 -/
theorem endCfg_kappa_le_one (w : Word) :
    LocKappaLeFrom factorBranchMachine (endCfg w) 1 := by
  by_cases hN : wordToNat w = 0
  · have h0 : LocKappaLeFrom factorBranchMachine (rejEndCfg w) 0 :=
      locKappaLeFrom_of_no_step (fun c' => locHalted_imp_no_step (rejEndCfg_halted w) c')
    have he : LocKappaLeFrom factorBranchMachine (endCfg w) 0 :=
      locKappaLeFrom_of_det_step (c' := rejEndCfg w)
        (fun d hd => (branch_endCfg_step_zero hN).mp hd) h0
    exact locKappaLeFrom_mono (Nat.zero_le 1) he
  · by_cases hOne : wordToNat w = 1
    · have h0 : LocKappaLeFrom factorBranchMachine (candCfg w 0) 0 := candCfg_kappa_le_zero w 0
      have huniq : ∀ d : Config, LocStep factorBranchMachine (endCfg w) d → d = candCfg w 0 := by
        intro d hd
        rw [branch_endCfg_step_succ hN] at hd
        obtain ⟨p, hp, rfl⟩ := hd
        have hp0 : p = 0 := by omega
        rw [hp0]
      have he : LocKappaLeFrom factorBranchMachine (endCfg w) 0 :=
        locKappaLeFrom_of_det_step huniq h0
      exact locKappaLeFrom_mono (Nat.zero_le 1) he
    · apply locKappaLeFrom_succ_of_all_steps
      intro c hc
      rw [branch_endCfg_step_succ hN] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      exact candCfg_kappa_le_zero w p

/-- 扫描格局的 κ 至多为 1：沿唯一后继回推到末端。 -/
theorem scanCfg_kappa_le_one (w : Word) :
    ∀ i, i ≤ w.length → LocKappaLeFrom factorBranchMachine (scanCfg w i) 1 := by
  have aux : ∀ (d i : ℕ), i + d = w.length →
      LocKappaLeFrom factorBranchMachine (scanCfg w i) 1 := by
    intro d
    induction d with
    | zero =>
        intro i hid
        have hie : i = w.length := by omega
        subst hie
        exact endCfg_kappa_le_one w
    | succ d ih =>
        intro i hid
        have hlt : i < w.length := by omega
        have hnext : LocKappaLeFrom factorBranchMachine (scanCfg w (i + 1)) 1 :=
          ih (i + 1) (by omega)
        exact locKappaLeFrom_of_det_step (c' := scanCfg w (i + 1))
          (fun d hd => (scanCfg_step_iff branchEndList hlt).mp hd) hnext
  intro i hi
  exact aux (w.length - i) i (by omega)

/-- **`factorBranch_kappa_le_one`**：分支分解机器从任意输入起点出发的 κ 至多为 1
（对任意输入词 `w`，令 `N = wordToNat w`；对应任务记法 `start' N`）。 -/
theorem factorBranch_kappa_le_one (w : Word) :
    LocKappaLeFrom factorBranchMachine (Local.start' w) 1 := by
  simpa [start_eq_scanCfg_zero w] using scanCfg_kappa_le_one w 0 (Nat.zero_le _)

/-- 分支分解机器的 κ 恰为 1（当 `N ≥ 2`，即发生真正的宽分支时）。 -/
theorem factorBranch_kappa_eq_one {w : Word} (hN : 2 ≤ wordToNat w) :
    LocKappaLeFrom factorBranchMachine (Local.start' w) 1 ∧
      ¬ LocKappaLeFrom factorBranchMachine (Local.start' w) 0 := by
  refine ⟨factorBranch_kappa_le_one w, ?_⟩
  intro hk
  have hdet := (loc_kappa_zero_iff_det factorBranchMachine (Local.start' w)).mp hk
  have hreach : Reach (LocStep factorBranchMachine) (Local.start' w) (endCfg w) :=
    reach_branch_endCfg w
  have hN0 : wordToNat w ≠ 0 := by omega
  have hs0 : LocStep factorBranchMachine (endCfg w) (candCfg w 0) :=
    (branch_endCfg_step_succ hN0).mpr ⟨0, by omega, rfl⟩
  have hs1 : LocStep factorBranchMachine (endCfg w) (candCfg w 1) :=
    (branch_endCfg_step_succ hN0).mpr ⟨1, by omega, rfl⟩
  have hne : candCfg w 0 ≠ candCfg w 1 := candCfg_ne (by decide : (0 : ℕ) ≠ 1)
  exact hne (hdet (endCfg w) hreach (candCfg w 0) (candCfg w 1) hs0 hs1)

/-- 分支宽度的定量界：`N ≥ 2` 时末端转移表的长度恰为 `N`（远大于 1，且可指数大）。 -/
theorem factorBranch_width {w : Word} (hN : 2 ≤ wordToNat w) :
    (factorBranchMachine.δ (endCfg w).state (Read (endCfg w))).length = wordToNat w := by
  change ((factorScanMachine branchEndList).δ (endCfg w).state (Read (endCfg w))).length = _
  have hstate : (endCfg w).state = codeScan w.length (wordToNat w) := by
    simp [endCfg, scanCfg]
  have hread : Read (endCfg w) = Local.endSym := endCfg_read w
  rw [hstate, hread, factorScanMachine_delta_scan_end, branchEndList_pos (by omega)]
  simp

/-- 分支宽度可指数大于输入长度：宽度 `N < 2^|w|`，而时间只有 `|w| + 2`。 -/
theorem factorBranch_width_lt (w : Word) (hN : 2 ≤ wordToNat w) :
    (factorBranchMachine.δ (endCfg w).state (Read (endCfg w))).length < 2 ^ w.length := by
  rw [factorBranch_width hN]
  exact wordToNat_lt_two_pow_length w

/-! ### 接受的语义：存在接受 run -/

/-- 非确定性局部机器的接受：存在一条到达某个状态级停机接受格局的 run。 -/
def LocAcceptsFrom (M : LocTM) (F : Config → Prop) (c₀ : Config) : Prop :=
  ∃ c : Config, Reach (LocStep M) c₀ c ∧ LocHalted M c ∧ F c

/-- 分解语言与"存在候选真因子"等价。 -/
theorem factorLang_iff_exists_verifySpec (w : Word) :
    FactorLang w ↔ ∃ p : ℕ, p < wordToNat w ∧ VerifySpec (wordToNat w) p := by
  unfold FactorLang ShorEnd.HasNontrivialFactor VerifySpec
  constructor
  · rintro ⟨d, h1, hlt, hdvd⟩
    exact ⟨d, hlt, h1, hlt, hdvd⟩
  · rintro ⟨p, hp, h1, hlt, hdvd⟩
    exact ⟨p, h1, hlt, hdvd⟩

/-- 分支机器"存在接受 run"等价于"存在候选 `p < N` 使 `VerifySpec N p`"。 -/
theorem factorBranch_accepts_iff_verifySpec (w : Word) :
    LocAcceptsFrom factorBranchMachine (fun c : Config => c.state = accState)
        (Local.start' w) ↔
      ∃ p : ℕ, p < wordToNat w ∧ VerifySpec (wordToNat w) p := by
  constructor
  · rintro ⟨c, hreach, hhalt, hacc⟩
    rcases branch_reach_classification hreach with ⟨i, hi, hc⟩ | ⟨hN, hc⟩ | ⟨p, hp, hc⟩ | ⟨p, hp, hc⟩
    · rw [hc] at hhalt
      exact absurd hhalt (scanCfg_not_halted branchEndList w i)
    · rw [hc] at hacc
      exact absurd hacc (rejEndCfg_state_ne_acc w)
    · rw [hc] at hhalt
      exact absurd hhalt (candCfg_not_halted w p)
    · rw [hc] at hacc
      exact ⟨p, hp, (candSuccCfg_state_eq_acc_iff w p).mp hacc⟩
  · rintro ⟨p, hp, hspec⟩
    have hN0 : wordToNat w ≠ 0 := by omega
    refine ⟨candSuccCfg w p, reach_candSuccCfg hN0 hp, candSuccCfg_halted w p, ?_⟩
    exact (candSuccCfg_state_eq_acc_iff w p).mpr hspec

/-- **`factorBranch_decides`**：分支分解机器"存在接受 run"当且仅当 `FactorLang w`
（即 `∃ p < N, VerifySpec N p`）。 -/
theorem factorBranch_decides (w : Word) :
    LocAcceptsFrom factorBranchMachine (fun c : Config => c.state = accState)
        (Local.start' w) ↔ FactorLang w := by
  rw [factorBranch_accepts_iff_verifySpec, factorLang_iff_exists_verifySpec]

/-! ### 任务记法 `start' N` 的具体化：把 `N` 编成输入词 -/

/-- 自然数的低位在前二进制词编码（`wordToNat` 的右逆）。 -/
def natToWord : ℕ → Word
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

/-- 任务记法 `start' N` 的具体化：以 `natToWord N` 为输入的起始格局。 -/
noncomputable def factorStart (N : ℕ) : Config := Local.start' (natToWord N)

/-- `N` 的编码起始格局上，分支机器 κ ≤ 1（对应任务记法 `start' N`）。 -/
theorem factorBranch_kappa_le_one_at (N : ℕ) :
    LocKappaLeFrom factorBranchMachine (factorStart N) 1 :=
  factorBranch_kappa_le_one (natToWord N)

/-- `N` 的编码起始格局上，接受 run 存在 ↔ `∃ p < N, VerifySpec N p`。 -/
theorem factorBranch_accepts_at_iff_verifySpec (N : ℕ) :
    LocAcceptsFrom factorBranchMachine (fun c : Config => c.state = accState)
        (factorStart N) ↔
      ∃ p : ℕ, p < N ∧ VerifySpec N p := by
  simpa [factorStart, wordToNat_natToWord] using
    factorBranch_accepts_iff_verifySpec (natToWord N)

/-- `N` 的编码起始格局上，接受 run 存在 ↔ `HasNontrivialFactor N`。 -/
theorem factorBranch_decides_at (N : ℕ) :
    LocAcceptsFrom factorBranchMachine (fun c : Config => c.state = accState)
        (factorStart N) ↔
      ShorEnd.HasNontrivialFactor N := by
  simpa [factorStart, FactorLang, wordToNat_natToWord] using
    factorBranch_decides (natToWord N)

/-- 分支机器**不是**"所有 run 一致"的判定器：在 `N = 12` 上存在拒绝 run，
而 `FactorLang` 为真。这正是"存在接受 run"与 `LocDecidesInPolyTimeAt` 的差别。 -/
theorem factorBranch_not_all_runs_agree :
    ¬ (∀ (w : Word) (c : Config), Reach (LocStep factorBranchMachine) (Local.start' w) c →
        LocHalted factorBranchMachine c → (FactorLang w ↔ c.state = accState)) := by
  intro h
  let w : Word := [false, false, true, true]
  have hN : wordToNat w = 12 := by decide
  have hreach : Reach (LocStep factorBranchMachine) (Local.start' w) (candSuccCfg w 0) :=
    reach_candSuccCfg (w := w) (p := 0) (by rw [hN]; decide) (by rw [hN]; decide)
  have hhalt := candSuccCfg_halted w 0
  have hnotacc : (candSuccCfg w 0).state ≠ accState := by
    show verdictState 12 0 ≠ accState
    simp [verdictState, VerifySpec, accState, rejState]
  have h12 : FactorLang w := factorLang_12
  have := h w (candSuccCfg w 0) hreach hhalt
  exact hnotacc (this.mp h12)

/-! ### 确定性机器：`min κ = 0` 的见证 -/

/-- 通用扫描机器的确定性证明：若每个末端转移表长度都是 1，则整台机器确定性。 -/
theorem factorScanMachine_deterministic (endList : ℕ → List (ℕ × Symbol × Bool))
    (hend : ∀ v, (endList v).length = 1) :
    LocDeterministic (factorScanMachine endList) := by
  intro s sym
  show ((factorScanMachine endList).δ s sym).length ≤ 1
  unfold factorScanMachine
  dsimp only
  by_cases h0 : s % 4 = 0
  · rw [if_pos h0]
    split_ifs <;> simp_all
  · rw [if_neg h0]
    by_cases h1 : s % 4 = 1
    · rw [if_pos h1]
      split_ifs <;> simp_all
    · rw [if_neg h1]
      simp

/-- 确定性分解机器是确定性的。 -/
theorem factorDet_deterministic : LocDeterministic factorDetMachine :=
  factorScanMachine_deterministic detEndList detEndList_length

/-- `n + 2` 是多项式。 -/
theorem isPolynomial_add_two : CBTMPoly.IsPolynomial (fun n : ℕ => n + 2) :=
  ⟨1, 2, fun n => by simp; omega⟩

/-- 停止状态谓词 `state = accState` 只依赖控制状态。 -/
theorem stateInvariant_state_eq_acc :
    StateInvariant (fun c : Config => c.state = accState) := by
  intro c c' h
  dsimp only
  rw [h]

/-- 确定性机器在停机格局上的接受性与 `FactorLang` 一致。 -/
theorem det_agree {w : Word} {c : Config}
    (hreach : Reach (LocStep factorDetMachine) (Local.start' w) c)
    (hhalt : LocHalted factorDetMachine c) : FactorLang w ↔ c.state = accState := by
  rcases det_reach_classification hreach with ⟨i, hi, hc⟩ | hc
  · rw [hc] at hhalt
    exact absurd hhalt (scanCfg_not_halted detEndList w i)
  · rw [hc]
    rw [detEndCfg_state_eq_acc_iff w]
    rfl

/-- **`factorDet_decides`**：确定性分解机器在 `|w| + 2` 步内判定 `FactorLang`。 -/
theorem factorDet_decides :
    LocDecidesInPolyTimeAt Local.start' factorDetMachine
      (fun c : Config => c.state = accState) (fun n : ℕ => n + 2) FactorLang := by
  refine ⟨stateInvariant_state_eq_acc, isPolynomial_add_two,
    (fun w => det_timeBound w), (fun w => ⟨?_, ?_⟩)⟩
  · exact ⟨detEndCfg w, reach_detEndCfg w, detEndCfg_halted w⟩
  · intro c hreach hhalt
    exact det_agree hreach hhalt

/-- **决定性结论**：`FactorLang ∈ P_local`（`LocDetPolyDecides FactorLang`）。 -/
theorem locDetPolyDecides_factorLang : LocDetPolyDecides FactorLang :=
  ⟨factorDetMachine, (fun c : Config => c.state = accState), (fun n : ℕ => n + 2),
    factorDet_deterministic, factorDet_decides⟩

/-- 因此 `FactorLang` 不在局部 P 中是假的（`FactorNotInLocalP` 被否证）。 -/
theorem not_factorNotInLocalP : ¬ FactorNotInLocalP :=
  fun h => h locDetPolyDecides_factorLang

/-- 确定性分解机器的 κ 恒为 0。 -/
theorem factorDet_kappa_zero (w : Word) :
    LocKappaLeFrom factorDetMachine (Local.start' w) 0 :=
  loc_det_has_zero_kappa factorDet_deterministic (Local.start' w)

/-- 若存在 κ ≤ k 的局部判定器，则 `minLocKappa L ≤ k`。 -/
theorem minLocKappa_le_of_kappaLeFrom {L : Word → Prop}
    {M : LocTM} {F : Config → Prop} {T : ℕ → ℕ} {k : ℕ}
    (hdec : LocDecidesInPolyTimeAt Local.start' M F T L)
    (hκ : ∀ w : Word, LocKappaLeFrom M (Local.start' w) k) :
    minLocKappa L ≤ ((k : ℕ) : WithTop ℕ) := by
  have hmem : ((k : ℕ) : WithTop ℕ) ∈ LocKappaValuesAt Local.start' L := by
    refine ⟨M, F, T, hdec, ?_⟩
    intro w c n hrun
    exact WithTop.coe_le_coe.mpr (hκ w c n hrun)
  change sInf (LocKappaValuesAt Local.start' L) ≤ ((k : ℕ) : WithTop ℕ)
  exact sInf_le hmem

/-- `minLocKappa FactorLang ≤ 0`（确定性机器给出）。 -/
theorem minLocKappa_factor_le_zero :
    minLocKappa FactorLang ≤ ((0 : ℕ) : WithTop ℕ) :=
  minLocKappa_le_of_kappaLeFrom factorDet_decides factorDet_kappa_zero

/-- `WithTop ℕ` 中 `0` 是最小元。 -/
theorem withTop_zero_le (x : WithTop ℕ) : ((0 : ℕ) : WithTop ℕ) ≤ x := by
  cases x with
  | top => exact le_top
  | coe n => exact WithTop.coe_le_coe.mpr (Nat.zero_le n)

/-- **`minLocKappa FactorLang = 0`**：分解在局部模型中的 `min κ` 不是 1，而是 0。 -/
theorem minLocKappa_factor_eq_zero :
    minLocKappa FactorLang = ((0 : ℕ) : WithTop ℕ) :=
  le_antisymm minLocKappa_factor_le_zero (withTop_zero_le _)

/-- **`min_kappa_one_is_cheap`**：`minLocKappa` 的 `≤ 1` 上界无条件成立。 -/
theorem minLocKappa_factor_le_one :
    minLocKappa FactorLang ≤ ((1 : ℕ) : WithTop ℕ) := by
  rw [minLocKappa_factor_eq_zero]
  exact WithTop.coe_le_coe.mpr (Nat.zero_le 1)

/-- 任务要求的别名：`min κ ≤ 1` 是廉价的（无条件上界）。 -/
theorem min_kappa_one_is_cheap :
    minLocKappa FactorLang ≤ ((1 : ℕ) : WithTop ℕ) :=
  minLocKappa_factor_le_one

/-- `minLocKappa FactorLang` 不等于 1。 -/
theorem minLocKappa_factor_ne_one :
    minLocKappa FactorLang ≠ ((1 : ℕ) : WithTop ℕ) := by
  intro h
  have hle := minLocKappa_factor_le_zero
  rw [h] at hle
  have h10 := WithTop.coe_le_coe.mp hle
  omega

/-! ### 与 `restricted_min_kappa_is_P_question` 的结合 -/

/-- 在"上界 ≤ 1"的前提下，`min κ = 1` 等价于"分解不在局部 P 中"。
这是 `restricted_min_kappa_is_P_question` 的实例 + 上界。 -/
theorem min_kappa_one_iff_notInLocalP :
    minLocKappa FactorLang = ((1 : ℕ) : WithTop ℕ) ↔ ¬ LocDetPolyDecides FactorLang := by
  constructor
  · intro h
    exact (restricted_min_kappa_is_P_question' FactorLang).mp (le_of_eq h.symm)
  · intro h
    have hge : minLocKappa FactorLang ≥ ((1 : ℕ) : WithTop ℕ) :=
      (restricted_min_kappa_is_P_question' FactorLang).mpr h
    exact le_antisymm minLocKappa_factor_le_one hge

/-- "存在一个 κ ≤ 1 的局部判定器"（"1-分支判定器"）的形式化。 -/
def HasKappaLeOneDecider (L : Word → Prop) : Prop :=
  ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
    LocDecidesInPolyTimeAt Local.start' M F T L ∧
      ∀ w : Word, LocKappaLeFrom M (Local.start' w) 1

/-- 分解存在 κ ≤ 1 的局部判定器（确定性机器给出 κ = 0 ≤ 1）。 -/
theorem hasKappaLeOneDecider_factorLang : HasKappaLeOneDecider FactorLang :=
  ⟨factorDetMachine, (fun c : Config => c.state = accState), (fun n : ℕ => n + 2),
    factorDet_decides, fun w => locKappaLeFrom_mono (Nat.zero_le 1) (factorDet_kappa_zero w)⟩

/-- 任务表述"min κ = 1 ↔ 分解 ∉ P_local（且存在 1-分支判定器）"的形式化：
其中"存在 1-分支判定器"由 `hasKappaLeOneDecider_factorLang` 无条件满足。 -/
theorem min_kappa_one_iff_notInLocalP_and_exists_oneBranch :
    minLocKappa FactorLang = ((1 : ℕ) : WithTop ℕ) ↔
      (¬ LocDetPolyDecides FactorLang ∧ HasKappaLeOneDecider FactorLang) := by
  rw [min_kappa_one_iff_notInLocalP]
  constructor
  · intro h
    exact ⟨h, hasKappaLeOneDecider_factorLang⟩
  · rintro ⟨h, _⟩
    exact h

/-- `FactorKappaGeOne`（"分解的局部 κ ≥ 1"）是假的。 -/
theorem not_factorKappaGeOne : ¬ FactorKappaGeOne := by
  intro h
  rw [factorKappaGeOne_iff_notInLocalP] at h
  exact h locDetPolyDecides_factorLang

/-- **`restricted_question_open` 的否定**：`RestrictedNext` 留作"公开问题"的接口在本模型中
可证为假。原因是 `LocTM` 的状态空间为 `ℕ`、`stateCount` 只是元数据、转移表 `δ` 任意：
机器可以在状态中编码整个输入，并在末端一步查表判定。 -/
theorem not_restricted_question_open : ¬ restricted_question_open := by
  intro h
  exact not_factorKappaGeOne h.kappa_ge_one

/-! ### 与 `FactorArith` 的衔接：候选素数 -/

/-- 分解等价于"存在素数真因子"（`FactorArith.factoring_iff_selection`）。 -/
theorem factorLang_iff_prime_selection (w : Word) :
    FactorLang w ↔ ∃ p : ℕ, Nat.Prime p ∧ p ∣ wordToNat w ∧ p < wordToNat w := by
  unfold FactorLang ShorEnd.HasNontrivialFactor
  constructor
  · intro h
    by_cases h2 : 2 ≤ wordToNat w
    · exact (FactorArith.factoring_iff_selection h2).mp h
    · exfalso
      obtain ⟨d, h1, hlt, _⟩ := h
      omega
  · rintro ⟨p, hp, hdvd, hlt⟩
    have h2 : 2 ≤ wordToNat w := by
      have := hp.two_le
      omega
    exact (FactorArith.factoring_iff_selection h2).mpr ⟨p, hp, hdvd, hlt⟩

/-- 候选列表可以限制为素因子：等价于 `factorLang_iff_exists_verifySpec` 的素数版本。 -/
theorem factorLang_iff_verifySpecPrime (w : Word) :
    FactorLang w ↔ ∃ p : ℕ, p < wordToNat w ∧ Nat.Prime p ∧ p ∣ wordToNat w := by
  rw [factorLang_iff_prime_selection]
  constructor
  · rintro ⟨p, hp, hdvd, hlt⟩
    exact ⟨p, hlt, hp, hdvd⟩
  · rintro ⟨p, hlt, hp, hdvd⟩
    exact ⟨p, hp, hdvd, hlt⟩

/-- 合数的最小素因子是候选列表中的规范元素（`spf_prime` + `spf_dvd` + `spf_lt_self`）。 -/
theorem verifySpec_spf {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    VerifySpec N (FactorArith.smallestPrimeFactor N) :=
  ⟨(FactorArith.spf_prime hN).one_lt, FactorArith.spf_lt_self hN hcomp, FactorArith.spf_dvd hN⟩

/-! ### `VerifyMachine`：局部验证机器假设（可证） -/

/-- 只做验证的局部机器：候选状态一步走向 `verdictState N p`。 -/
noncomputable def verifyOnlyMachine : LocTM := factorScanMachine (fun _ => [])

/-- **局部验证机器假设**（`VerifyMachine`）：存在一台局部机器 `V` 与只依赖控制状态的
接受谓词 `F`，对每个候选 `(N,p)` 与任何控制状态为 `codeCand N p` 的格局，一步到达停机
接受/拒绝格局，且接受当且仅当 `VerifySpec N p`。 -/
def VerifyMachine : Prop :=
  ∃ (V : LocTM) (F : Config → Prop),
    StateInvariant F ∧
      ∀ (N p : ℕ) (c : Config), c.state = codeCand N p →
        (∃ c' : Config, LocStep V c c' ∧ LocHalted V c' ∧ (VerifySpec N p ↔ F c')) ∧
          (∀ c' : Config, LocStep V c c' → LocHalted V c' → (VerifySpec N p ↔ F c'))

/-- **`VerifyMachine` 成立**：验证谓词 `VerifySpec N p` 直接存放在转移表中，
候选状态一步给出接受/拒绝。因此第 2 级的所有定理都是无条件的。 -/
theorem verifyMachine_holds : VerifyMachine := by
  refine ⟨verifyOnlyMachine, (fun c : Config => c.state = accState),
    stateInvariant_state_eq_acc, ?_⟩
  intro N p c hc
  let c' : Config := applyTransition c (verdictState N p, Read c, true)
  have hstate : c.state = codeCand N p := hc
  have hstep : LocStep verifyOnlyMachine c c' := by
    rw [locStep_iff_exists_transition]
    refine ⟨(verdictState N p, Read c, true), ?_, rfl⟩
    rw [hstate]
    show (verdictState N p, Read c, true) ∈
      (factorScanMachine (fun _ : ℕ => [])).δ (codeCand N p) (Read c)
    rw [factorScanMachine_delta_cand]
    simp [verdictState]
  have hc'state : c'.state = verdictState N p := rfl
  have hc'halt : LocHalted verifyOnlyMachine c' := by
    intro sym
    show (factorScanMachine (fun _ : ℕ => [])).δ (verdictState N p) sym = []
    by_cases h : VerifySpec N p
    · have hv : verdictState N p = accState := by simp [verdictState, h]
      rw [hv]
      exact factorScanMachine_delta_acc (fun _ : ℕ => []) sym
    · have hv : verdictState N p = rejState := by simp [verdictState, h]
      rw [hv]
      exact factorScanMachine_delta_rej (fun _ : ℕ => []) sym
  have hiff : VerifySpec N p ↔ c'.state = accState := by
    rw [hc'state]
    unfold verdictState
    by_cases h : VerifySpec N p
    · simp [h]
    · simp [h, accState, rejState]
  have huniq : ∀ c'' : Config, LocStep verifyOnlyMachine c c'' → c'' = c' := by
    intro c'' hstep''
    rw [locStep_iff_exists_transition] at hstep''
    obtain ⟨t, ht, rfl⟩ := hstep''
    rw [hstate] at ht
    unfold verifyOnlyMachine at ht
    rw [factorScanMachine_delta_cand] at ht
    simp only [List.mem_singleton] at ht
    subst ht
    rfl
  refine ⟨⟨c', hstep, hc'halt, hiff⟩, ?_⟩
  intro c'' hstep'' _hhalt
  rw [huniq c'' hstep'']
  exact hiff

/-! ### 第 3 级：`min κ = 1` 不是分离；κ 的宽度边界 -/

/-- **`kappa_width_gap`**：κ 只数分支步数，不数分支宽度。

* 对任意 `r ≥ 2`，存在一步分支机器：κ = 1 而宽度为 `r`（`kappa_counts_steps_not_width`）；
* 对分解的分支机器，`N ≥ 2` 时 κ = 1、宽度 = `N`、宽度可指数大于输入长度
  （`N < 2^|w|`）而时间只有 `|w| + 2`：搜索被藏进转移表。

因此若不限制转移表宽度（或把表大小计入资源），κ 与步数时间都不能度量计算难度。 -/
theorem kappa_width_gap :
    (∀ r : ℕ, 2 ≤ r → ∃ (M : LocTM) (c₀ : Config) (L : List (ℕ × Symbol × Bool)),
      M.δ c₀.state (Read c₀) = L ∧ L.Nodup ∧ L.length = r ∧
        LocKappaLeFrom M c₀ 1 ∧ ¬ LocKappaLeFrom M c₀ 0) ∧
    (∀ w : Word, 2 ≤ wordToNat w →
      LocKappaLeFrom factorBranchMachine (Local.start' w) 1 ∧
        ¬ LocKappaLeFrom factorBranchMachine (Local.start' w) 0 ∧
        (factorBranchMachine.δ (endCfg w).state (Read (endCfg w))).length = wordToNat w ∧
        wordToNat w < 2 ^ w.length ∧
        LocTimeBoundedFrom factorBranchMachine (Local.start' w) (w.length + 2)) := by
  constructor
  · exact kappa_counts_steps_not_width
  · intro w hN
    refine ⟨factorBranch_kappa_le_one w, (factorBranch_kappa_eq_one hN).2,
      factorBranch_width hN, wordToNat_lt_two_pow_length w, branch_timeBound w⟩

/-- 因子分支机器 `κ = 1`、`宽度 = N` 的打包（`kappa_width_gap` 的因子实例）。 -/
theorem factorBranch_kappa_one_width_gap {w : Word} (hN : 2 ≤ wordToNat w) :
    LocKappaLeFrom factorBranchMachine (Local.start' w) 1 ∧
      ¬ LocKappaLeFrom factorBranchMachine (Local.start' w) 0 ∧
      (factorBranchMachine.δ (endCfg w).state (Read (endCfg w))).length = wordToNat w ∧
      wordToNat w < 2 ^ w.length ∧
      LocTimeBoundedFrom factorBranchMachine (Local.start' w) (w.length + 2) :=
  (kappa_width_gap.2 w hN)

/-! ## 公理审计 -/

#print axioms wide_branch_is_one_step
#print axioms kappa_counts_steps_not_width
#print axioms r_trigger_kappa_eq_one
#print axioms atLeast_kappa_preserved_restated
#print axioms shor_one_kappa_eq_one_restated
#print axioms branchEndList_length
#print axioms wordToNat_natToWord
#print axioms factorBranch_kappa_le_one
#print axioms factorBranch_kappa_le_one_at
#print axioms factorBranch_kappa_eq_one
#print axioms factorBranch_decides
#print axioms factorBranch_accepts_at_iff_verifySpec
#print axioms factorBranch_decides_at
#print axioms factorBranch_width
#print axioms factorBranch_not_all_runs_agree
#print axioms factorScanMachine_deterministic
#print axioms factorDet_decides
#print axioms locDetPolyDecides_factorLang
#print axioms not_factorNotInLocalP
#print axioms minLocKappa_factor_le_zero
#print axioms minLocKappa_factor_eq_zero
#print axioms minLocKappa_factor_le_one
#print axioms min_kappa_one_is_cheap
#print axioms min_kappa_one_iff_notInLocalP
#print axioms min_kappa_one_iff_notInLocalP_and_exists_oneBranch
#print axioms hasKappaLeOneDecider_factorLang
#print axioms not_factorKappaGeOne
#print axioms not_restricted_question_open
#print axioms kappa_width_gap
#print axioms verifyMachine_holds
#print axioms factorLang_iff_prime_selection
#print axioms verifySpec_spf

end FactorKappa
end QC
