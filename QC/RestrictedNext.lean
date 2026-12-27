/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.CBTM
import QC.Decision
import QC.LocalMachine
import QC.PTrivial
import QC.CanonicalSelection
import QC.ShorEnd
import QC.SingleParam
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# QC.RestrictedNext：局部受限转移、一步跳转不可能与局部 κ 下界

## 0. 结论摘要

把 `QC.CBTM.Machine.next` 限制为**局部转移**（只依赖 `(控制状态, 读写头当前符号)` 的
有限转移表）之后：

* `PTrivial` 的"一步跳转"不再可能：从 `start w` 至多一步停机并按控制状态接受的判定器
  只能依赖输入的首位与空性（`one_step_depends_on_head`）；语言 `{w : |w| = 2}` 不能被
  任何局部机器一步判定（`not_all_one_step`）；不存在单台局部机器一步算出所有函数
  （`no_one_step_jump`；甚至恒等函数也不能被任何局部机器一步算出：
  `no_local_id_one_step`）。
* 因此 κ 下界在局部模型中是**非平凡**的：κ = 0 精确对应"可达格局的每步后继至多一个
  （无分支）"（`loc_kappa_zero_iff_det`），严格确定（每个 `(state, symbol)` 的
  δ 长度 ≤ 1）蕴含 κ = 0（`loc_det_has_zero_kappa`）。
* 局部模型下 `minLocKappa L ≥ 1` 当且仅当 `L` 不被任何确定性（δ 长度 ≤ 1）局部机器在
  多项式时间内判定（`restricted_min_kappa_is_P_question`）。这就是 `L ∉ P` 在局部模型下
  （`P_local`）的重新表述。
* 因而"分解的局部 `min κ ≥ 1`"等价于"分解 `∉ P_local`"；本文件只给出公开问题接口
  `restricted_question_open`，**不证明也不否定**它。

## 1. 为什么局部性排除了 `PTrivial` 的一步跳转

`QC/CanonicalSelection.lean` 的 `QC.CanonSel.any_function_computable_in_one_step` 机检了：当 `next` 是任意
关系时，对每个 `f : ℕ → ℕ` 都存在一台 CBTM 与一族起始格局，在**一步**内把 `f N` 写到
0 号格位并停机。`QC.PTrivial.PTrivialOfInjectiveStart` 进一步把这一退化提升到语言类：
换用单射编码 `Local.start'` 后，任意语言都落入 `InPUniformOn Local.start'`；其
`decideMachine'` 的 `next` 直接读取整条输入带（`decideWord` 在编码的纤维中取原像词并
查询 `L`）来决定接受/拒绝。

这种 `next` **不是局部转移**：`LocTM.δ` 只能看到 `c.state` 与 `Read c`，一次只能写回
当前读写头格位、读写头至多右移一格。本文件把这一对比机检为：

* `free_jump_vs_local_no_jump`：任意 `next` 下恒等函数一步可算；局部转移模型下任何
  单台机器都不能一步算出恒等函数。
* `PTrivial_vs_local_one_step`：在同一个单射编码 `Local.start'` 下，任意 `next` 让所有
  语言落入框架 P 类；而局部转移模型的一步判定器仍受头部局部性限制。
* `one_step_depends_on_head`（`Decision.start` 版）与 `one_step_depends_on_head_start'`
  （单射 `Local.start'` 版）：若 `M` 一步判定 `L`，则 `L` 在首位相同且空性相同的输入上
  取相同真值。
* `not_all_one_step` 与 `not_all_one_step_start'`：`{w : |w| = 2}` 是显式反例
  （`[true, false]` 与 `[true]` 首位相同且都非空，但长度不同）。单射编码版本说明这
  不是 `Decision.start` 有损造成的假象。
* `no_one_step_jump` / `no_local_id_one_step`：不存在单台局部机器一步计算所有函数；
  更强地，恒等函数也不能被任何局部机器一步算出。
* `one_step_depends_on_head_fails_without_state_invariance`：若去掉"接受只依赖控制状态"
  的约定（允许接受谓词读整条带），局部机器一步右移后谓词可直接读带，于是可一步判定
  非头部局部的语言 `{w : w[1] = true}`；因此 `StateInvariant F` 是必要约定。

## 2. κ 下界在局部模型中非平凡

* `LocBranch M c`：`c` 有两个相异的一步后继；`LocRunsExact M c n c'` 精确计数一条 run
  中分支点的个数（模仿 `KappaRelative.RunsExact` 的 `quiet`/`branch` 归纳，但分支判据
  换成局部的 `LocBranch`，而非 `Read c` 的虚部）。任务记法 `LocBranch (M) (c c')`
  的二元版本对应本文件的 `LocBranchStep M c c'`；`LocBranch M c` 是括号内公式
  `∃ c₁ c₂, LocStep c c₁ ∧ LocStep c c₂ ∧ c₁ ≠ c₂` 的命题形式。
* `LocKappaLeFrom M c₀ k`：从 `c₀` 出发的所有 run 的分支点数都不超过 `k`（模仿
  `KappaRelative.KappaLeFrom` 的全称、相对初始格局版本）。
* `loc_kappa_zero_iff_det`：`LocKappaLeFrom M c₀ 0` 当且仅当从 `c₀` 可达的每个格局都
  有至多一个一步后继（无分支；若该格局能走，则后继唯一）。
* `loc_det_has_zero_kappa`：若每个 `(state, symbol)` 的 δ 列表长度 ≤ 1，则从任意 `c₀`
  出发 `LocKappaLeFrom M c₀ 0`。

与 `PTrivial` 的退化对照：在任意 `next` 下，一切语言一步落入框架 P（κ = 0 是自动的）；
在局部转移模型中，一步跳转被禁止（`not_all_one_step`、`no_one_step_jump`），因此
"κ = 0"不再是定义上的自动事实，而必须对应真正的确定性计算。需要如实说明的是：
本文件证明的是**局部模型排除了一步跳转这种定义层面的退化**；具体语言（如分解）的
下界是否成立，仍与相应的 P 分离问题同难度（见第 3 节），并不是无条件的时间下界定理。

## 3. 局部 P 与公开问题

* `LocDecidesInPolyTimeAt s M F T L`：机器 `M` 从编码 `s : Word → Config` 出发，
  以状态谓词 `F`、状态级停机、多项式界 `T` 判定 `L`。
* `LocDetPolyDecidesAt s L`：存在确定性（`LocDeterministic`，即每个 `(state, symbol)`
  的 δ 长度 ≤ 1）的局部多项式时间判定器。
* `LocKappaZeroDecidesAt s L`：存在 κ = 0 的局部多项式时间判定器。
* **`locKappaZeroDecidesAt_iff_detPolyDecidesAt`**：上述两者等价。正向的实质是
  "截断转移表"：κ = 0 保证从每个 `start w` 可达的格局都有唯一后继；把每条 δ 列表截断到
  首项（`LocTM.truncate`）不会改变这些格局上的后继集合（重复规则给出同一后继），
  停机性由 `take 1 l = [] ↔ l = []` 保持，时间界对更小的 run 集合自动保持。反向由
  `loc_det_has_zero_kappa` 直接得到。
* `minLocKappaAt s L` / `minLocKappa L`：局部 κ 值的 `WithTop ℕ` 下确界（无判定器时为
  `⊤`）。`minLocKappaAt_ge_one_iff_not_kappaZero` 机检 `minLocKappaAt s L ≥ 1` 当且仅当
  不存在 κ = 0 的局部多项式时间判定器；合成得到 **`restricted_min_kappa_is_P_question`**
  （默认编码 `Local.start'`）以及一般编码版本
  `minLocKappaAt_ge_one_iff_not_detPolyDecides_expanded`。
* `FactorLang`：分解判定版（输入词按低位在前的二进制编码为 `N`，判定
  `ShorEnd.HasNontrivialFactor N`）。
* `factorLang_12`、`factorLang_nil_false` 与 **`factorLang_not_one_step`**：分解语言
  不能被任何局部机器在单射编码 `Local.start'` 下一步判定（`[false]` 编码 0，无因子；
  `[false, false, true, true]` 编码 12，有因子 2；两词首位相同且都非空）。因此分解问题
  的**一步**下界是已证的；多步多项式时间下界仍是公开问题。
* `FactorKappaGeOne` / `FactorNotInLocalP` 与等价
  `factorKappaGeOne_iff_notInLocalP`。
* **`restricted_question_open`**：公开问题的显式接口。`RestrictedQuestionOpen` 是
  `Prop`（字段：`kappa_ge_one`、`not_det_poly_decidable`、`equivalence`）；
  `restricted_question_open` 定义为该 `Prop`。本文件证明它与两种表述等价
  （`restricted_question_open_iff` / `restricted_question_open_iff_notInLocalP`），
  但既不构造该结构的实例，也不证明其否定。

**公开问题**：在局部模型下，"分解的 `min κ ≥ 1`"等价于"分解没有确定性的多项式时间
局部判定器"（即 `FactorLang ∉ P_local`）。本文件不证明也不否定该命题；它只是把
"分解 `min κ = 1`"的下界部分重新表述为局部模型下的 P 问题。

## 4. 与 `SingleParam` 的关系（单参数编码 + 局部模型 = 有意义的 bit TM 投影）

* `QC/SingleParam.lean` 提供单参数无损编码：`termSym := ⟨-1, false⟩`、`encTerm`
  （位符号 + 位置 `w.length` 处的经典终止符）、`startTerm : Word → Config`，并机检
  `startTerm_injective`。其 `headLocal` 结构是：控制状态 `0`、头在 `0`、空串读终止符
  `termSym`、非空串首位读 `bitSym`。
* **单参数编码 + 局部模型**才有"有意义的 bit TM 投影"：无损编码让不同输入词对应不同
  起始格局，局部机器必须真正读取输入带才能计算；而 `SingleParam.single_param_needs_restricted_next`
  已机检"单参数编码 + 任意 `next`"仍然一步退化，因此必须同时限制 `next` 为局部
  （本文件）才能避免 `PTrivial` 的退化。
* 本文件的第 4 级以 `Local.start'`（仓内已有的单射终止符编码，`Local.encode'_injective`）
  作为 `minLocKappa` 的默认编码。`Local.start'` 与 `SingleParam.startTerm` 具有相同的
  头部局部结构；本文件所有 `...At s` 定理对**任意** `s : Word → Config` 成立。
* 文件末尾"与 `QC.SingleParam` 的显式桥接"一节 `import QC.SingleParam` 并机检：
  `headLocal_startTerm`、`one_step_depends_on_head_startTerm`、
  `not_all_one_step_startTerm`、`factorLang_not_one_step_startTerm`；
  `LocDetPolyDecidesTerm` / `minLocKappaTerm`；
  `restricted_min_kappa_is_P_question_startTerm` 与
  `factorKappaGeOne_startTerm_iff_notInLocalP`（分解语言在 `startTerm` 下的公开问题
  等价表述）。因此"单参数编码 + 局部模型 = 有意义的 bit TM 投影"在本文件中是
  **机器检查**的，而不只是文字说明。
* 依赖分层：第 1–3 级与第 4 级的通用 `...At s` 定理不依赖 `SingleParam`；只有末尾
  桥接节依赖 `QC/SingleParam.lean`（该文件由 `single-param` 任务机检并已编译）。

## 5. 建模约定与诚实边界

1. **停机是状态级的**（`HaltState M s := ∀ sym, M.δ s sym = []`；`LocHalted M c`）。
   `Decision.Halted`（当前格局无一步后继）在一步后继处可能依赖新头位置的符号
   （即带上的下一个格位），从而破坏"一步只用头部局部信息"的结论。状态级停机是比
   "无一步后继"更强的局部约定：`locHalted_imp_no_step` 机检其蕴含关系。
2. **接受按控制状态**（`StateInvariant F`）。若允许接受谓词读取整条带，则一步之后输入
   仍留在带上，谓词可以直接读带；`one_step_depends_on_head` 这类头部局部性结论不再
   成立。本文件与 `PTrivial.acceptPred`（按状态接受）保持一致，并在
   `one_step_depends_on_head_fails_without_state_invariance` 中机检了反例：
   `tapeReadingMachine` 一步右移并保留输入带，接受谓词读 1 号格位，就能一步判定
   非头部局部的 `{w : w[1] = true}`。
3. **`no_one_step_jump` 的输出通道是控制状态**（`LocComputesInOneStep`），与
   "一步跳转把答案直接写进控制状态"的机制一致。起始状态固定为 `0`（由 `start` 编码
   保证）；若允许任意起始格局在控制状态中预先编码 `f N`，结论会变得空洞。恒等函数
   的不可一步计算性即使允许输入词族依赖 `f` 仍成立（`not_computes_id_in_one_step`）。
4. **局部 P 是模型相对的**：本文件的 `LocTM` 按任务规范读写头只"不动或右移"，
   状态空间为 `ℕ`，字母表为 `Q × Bool`，且"确定性"按语法定义为 δ 长度 ≤ 1。
   `restricted_min_kappa_is_P_question` 是 `L ∉ P_local` 的精确重述，其中
   `P_local := LocDetPolyDecides`；本文件**没有**证明 `P_local` 等于标准图灵机的 P 类。
   因此"分解 ∉ P_local"是局部模型下的公开问题，不应直接等同于标准 `P ≠ NP` 的某个
   已知结论。
5. **`minLocKappa` 是 `WithTop ℕ` 下确界**：取遍所有局部多项式时间判定器的**统一**
   有限 κ 上界；没有判定器（或没有统一有限 κ 界）时取 `⊤`。由良序性，
   `minLocKappa L ≥ 1` 当且仅当 0 不在 κ 值集合中，即不存在 κ = 0 判定器。
6. **只处理下界阈值，不处理上界**：本文件没有证明"分解的 `min κ = 1`"中的上界
   （即不存在更小值已有下界，或构造 κ = 1 的局部判定器）；上界需要另行构造。
   `restricted_question_open` 只封装公开问题的等价表述，不含未证假设。
7. **不修改工程配置**：本文件只新增 `QC/RestrictedNext.lean`；不修改 `lakefile.toml` /
   `QC.lean` / `Main.lean`，不 commit。全文无 `sorry` / `admit` / 自造 `axiom` /
   `native_decide`；文件末 `#print axioms` 给出审计。为显式机检与 `SingleParam` 的
   桥接，本文件 `import QC.SingleParam`（该模块已存在并机检；见第 4 节与文件末桥接节）。
8. **`LocTM.stateCount` 是元数据**：状态空间直接用 `ℕ`，`δ : ℕ → Symbol → List ...`
   是任意函数但每个 `(state, symbol)` 的候选转移是有限列表。`stateCount` 不参与
   `LocStep` 的定义。
9. **与任务字面简化定义的关系**：任务给出的简化式
   `OneStepDecider M L := ∀ w, ∀ c', (∀ c'', ¬ LocStep M (start w) c'') → (L w ↔ F c')`
   中，`c'` 不受停机/可达约束，且 `F` 可读整条带；按字面理解既无法表达"`c'` 是停机
   后继"，也会使 `one_step_depends_on_head` 为假（见上条反例）。更直接地，
   `literal_simplified_oneStepDecider_vacuous` 机检：若"停机"按 `start w` 无一步后继
   且不要求实际停机，则永不停机的 `nonHaltingMachine` 使该式前件恒假，于是对**任意**
   语言 `L` 都成立——字面式是空泛的，不能作为"一步判定"的定义。本文件取最强可证的
   版本：`OneStepDeciderAt s M L` 要求
   (i) 每个输入至少有一个 ≤1 步可达的状态级停机格局；
   (ii) 每个 ≤1 步可达的停机格局都与 `L` 一致；
   (iii) 接受谓词只依赖控制状态。
   `decideInOneStep` 是该定义的别名；`..._start'` 与 `..._At s` 版本给出单射编码与
   任意编码下的同一结论。
10. **与 `QC.Local.LocalMachine` / `FiniteTM` 的关系**：`LocalMachine` 的 `trig`/`quiet`
    迫使每行转移表非空，结构上不能停机（`FiniteTM.localMachine_never_halted`）；
    本文件 `LocTM` 不施加 `trigger`/`quiet` 公理，允许空的转移列表，并显式加入状态级
    停机 `HaltState`，从而局部模型可以停机（对应 `FiniteTM.ClassicalTM` 用部分转移
    函数 `Option` 补停机机制的角色）。`LocalMachine` 的 `moveHead` 含左移；本文件按
    任务第 1 级规范只允许"不动/右移"。因此 `LocTM` 是一类更一般的、可停机的局部
    转移机器，而不是 `LocalMachine` 的子类型。

## 6. 文件结构

* 第 1 级：`LocTM`、`applyTransition`、`LocStepWith`、`LocStep`；
  `loc_step_depends_only_on_head`、`loc_step_same_head_agrees`。
* 第 2 级：`HaltState`、`LocHalted`、`StateInvariant`、`LocReachOne`、
  `OneStepDeciderAt`、`OneStepDecider`、`decideInOneStep`、`HeadLocal`；
  `one_step_depends_on_head`、`one_step_depends_on_head_start'`、
  `not_all_one_step`、`not_all_one_step_start'`；`LocComputesInOneStep`、
  `oneStepStateBound`、`not_computes_id_in_one_step`、`no_one_step_jump`、
  `no_local_id_one_step`、`free_jump_vs_local_no_jump`、`PTrivial_vs_local_one_step`；
  建模反例 `OneStepDeciderTapeAt`、`tapeReadingMachine`、
  `one_step_depends_on_head_fails_without_state_invariance`；字面简化式的空泛性
  `nonHaltingMachine`、`literal_simplified_oneStepDecider_vacuous`。
* 第 3 级：`LocBranch`、`LocDetAt`、`LocBranchStep`、`LocDeterministic`、
  `LocRunsExact`、`LocKappaLeFrom`；`loc_kappa_zero_iff_det`、`loc_det_has_zero_kappa`。
* 第 4 级：`LocRunSteps`、`LocTimeBoundedFrom`、`LocDecidesInPolyTimeAt`、
  `LocDetPolyDecidesAt`、`LocKappaZeroDecidesAt`、`LocUniformKappaLeAt`、
  `LocTM.truncate` 及截断引理、`LocKappaValuesAt`、`minLocKappaAt`、
  `minLocKappa`、`locKappaZeroDecides_iff_detPolyDecides`、
  `minLocKappa_ge_one_iff_not_kappaZero`、`restricted_min_kappa_is_P_question`、
  `wordToNat`、`FactorLang`、
  `factorLang_12`、`factorLang_nil_false`、`factorLang_not_one_step`、
  `restricted_question_open`。
* 与 `SingleParam` 的桥接：`read_startTerm_nil`、`read_startTerm_cons`、
  `headLocal_startTerm`、`one_step_depends_on_head_startTerm`、
  `not_all_one_step_startTerm`、`factorLang_not_one_step_startTerm`、
  `LocDetPolyDecidesTerm`、`minLocKappaTerm`、
  `restricted_min_kappa_is_P_question_startTerm`、
  `factorKappaGeOne_startTerm_iff_notInLocalP`。
* 第 5 级：本文件头与第 5 节说明；末尾 `#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace Restricted

open QC.Decision

/-! ## 第 1 级：局部转移机器 -/

/-- 局部受限转移机器：状态为 `ℕ`，转移表只依赖 `(当前状态, 读写头当前符号)`，
返回有限个候选结果 `(新状态, 写回符号, 是否右移)`。 -/
structure LocTM where
  /-- 状态数（元数据；本文件直接以 `ℕ` 为状态空间，不使用该字段做约束） -/
  stateCount : ℕ
  /-- 局部转移表：给定状态与读到的符号，给出有限条候选转移 -/
  δ : ℕ → Symbol → List (ℕ × Symbol × Bool)

/-- 作用一条转移 `t = (ns, ws, mv)` 于格局 `c` 得到的后继。 -/
def applyTransition (c : Config) (t : ℕ × Symbol × Bool) : Config :=
  { tape := Function.update c.tape c.head t.2.1,
    head := if t.2.2 then c.head + 1 else c.head,
    state := t.1 }

/-- 带指定转移的一步：选用 `(ns, ws, mv)`，得到 `applyTransition c (ns, ws, mv)`。 -/
def LocStepWith (M : LocTM) (c : Config) (ns : ℕ) (ws : Symbol) (mv : Bool) (c' : Config) : Prop :=
  (ns, ws, mv) ∈ M.δ c.state (Read c) ∧ c' = applyTransition c (ns, ws, mv)

/-- **局部一步关系**：只依赖 `(c.state, Read c)` 与转移表中选中的一条转移。

与任务规范一致：写回只作用于当前读写头格位，读写头不动或右移一格。 -/
def LocStep (M : LocTM) (c c' : Config) : Prop :=
  ∃ (ns : ℕ) (ws : Symbol) (mv : Bool),
    (ns, ws, mv) ∈ M.δ c.state (Read c) ∧
    c' = { tape := Function.update c.tape c.head ws,
           head := if mv then c.head + 1 else c.head,
           state := ns }

/-- `LocStepWith` 与 `LocStep` 的展开关系。 -/
theorem locStepWith_iff (M : LocTM) (c c' : Config) (ns : ℕ) (ws : Symbol) (mv : Bool) :
    LocStepWith M c ns ws mv c' ↔
      (ns, ws, mv) ∈ M.δ c.state (Read c) ∧
        c' = { tape := Function.update c.tape c.head ws,
               head := if mv then c.head + 1 else c.head,
               state := ns } := by
  rfl

/-- `LocStep` 的存在式等价形式：存在转移 `t ∈ δ c.state (Read c)`，`c' = applyTransition c t`。 -/
theorem locStep_iff_exists_transition (M : LocTM) (c c' : Config) :
    LocStep M c c' ↔ ∃ t ∈ M.δ c.state (Read c), c' = applyTransition c t := by
  constructor
  · rintro ⟨ns, ws, mv, ht, rfl⟩
    exact ⟨(ns, ws, mv), ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨ns, ws, mv⟩ := t
    exact ⟨ns, ws, mv, ht, rfl⟩

/-- 选用转移后，一步后的控制状态就是该转移的目标状态。 -/
theorem locStepWith_state {M : LocTM} {c : Config} {ns : ℕ} {ws : Symbol} {mv : Bool}
    {c' : Config} (h : LocStepWith M c ns ws mv c') : c'.state = ns := by
  rw [h.2]
  rfl

/-- 选用转移后，一步后的读写头位置由旧头位置与移动方向决定。 -/
theorem locStepWith_head {M : LocTM} {c : Config} {ns : ℕ} {ws : Symbol} {mv : Bool}
    {c' : Config} (h : LocStepWith M c ns ws mv c') :
    c'.head = if mv then c.head + 1 else c.head := by
  rw [h.2]
  rfl

/-- 选用转移后，一步后的带就是把旧带在旧头位置改写为 `ws`。 -/
theorem locStepWith_tape {M : LocTM} {c : Config} {ns : ℕ} {ws : Symbol} {mv : Bool}
    {c' : Config} (h : LocStepWith M c ns ws mv c') :
    c'.tape = Function.update c.tape c.head ws := by
  rw [h.2]
  rfl

/-- 选用转移后，旧读写头格位上的符号就是写回符号 `ws`。 -/
theorem locStepWith_tape_head {M : LocTM} {c : Config} {ns : ℕ} {ws : Symbol} {mv : Bool}
    {c' : Config} (h : LocStepWith M c ns ws mv c') : c'.tape c.head = ws := by
  rw [h.2]
  simp [applyTransition, Function.update_self]

/-- 一步后的状态来自当前 `(state, Read c)` 的转移表。 -/
theorem locStep_state_eq {M : LocTM} {c c' : Config} (h : LocStep M c c') :
    ∃ ns : ℕ, c'.state = ns ∧ ∃ ws mv, (ns, ws, mv) ∈ M.δ c.state (Read c) := by
  obtain ⟨ns, ws, mv, ht, rfl⟩ := h
  exact ⟨ns, rfl, ws, mv, ht⟩

/-- **第 1 级主引理（局部性）**：一步后的状态只依赖 `(c.state, Read c)` 与所选转移，
与带的其余部分无关；而且同一 `(state, Read c)` 的转移列表完全相同。

这里把"依赖"写成两条可机检的事实：
1. `M.δ c.state (Read c) = M.δ d.state (Read d)`（只要状态与读出符号相同）；
2. 在 `c` 上选用转移 `(ns, ws, mv)` 所得状态就是 `ns`，且同一转移在 `d` 上可用，
   给出相同的目标状态、相同移动方向下的头位置与相同的写回符号。 -/
theorem loc_step_depends_only_on_head {M : LocTM} {c d : Config}
    (hstate : c.state = d.state) (hread : Read c = Read d) :
    M.δ c.state (Read c) = M.δ d.state (Read d) ∧
      ∀ {ns : ℕ} {ws : Symbol} {mv : Bool} {c' : Config},
        LocStepWith M c ns ws mv c' →
          c'.state = ns ∧
            ∃ d' : Config, LocStepWith M d ns ws mv d' ∧
              d'.state = ns ∧ d'.head = (if mv then d.head + 1 else d.head) ∧
              d'.tape d.head = ws := by
  constructor
  · rw [hstate, hread]
  · intro ns ws mv c' hc
    refine ⟨locStepWith_state hc, ?_⟩
    refine ⟨applyTransition d (ns, ws, mv), ?_⟩
    refine ⟨⟨?_, rfl⟩, rfl, rfl, ?_⟩
    · rw [← hstate, ← hread]
      exact hc.1
    · simp [applyTransition, Function.update_self]

/-- 若还要求旧读写头位置相同，则同一局部数据（状态、头位置、读出符号）与同一转移
给出相同的目标状态、头位置与写回符号（一步后的整个局部状态一致）。 -/
theorem loc_step_same_head_agrees {M : LocTM} {c d c' : Config}
    {ns : ℕ} {ws : Symbol} {mv : Bool}
    (hstate : c.state = d.state) (hhead : c.head = d.head) (hread : Read c = Read d)
    (hc : LocStepWith M c ns ws mv c') :
    ∃ d' : Config, LocStepWith M d ns ws mv d' ∧
      d'.state = c'.state ∧ d'.head = c'.head ∧ d'.tape d.head = c'.tape c.head := by
  have hmem : (ns, ws, mv) ∈ M.δ d.state (Read d) := by
    rw [← hstate, ← hread]
    exact hc.1
  refine ⟨applyTransition d (ns, ws, mv), ⟨hmem, rfl⟩, ?_, ?_, ?_⟩
  · rw [locStepWith_state hc]
    rfl
  · rw [locStepWith_head hc, hhead]
    cases mv <;> simp [applyTransition]
  · rw [locStepWith_tape_head hc]
    simp [applyTransition, Function.update_self]

/-! ## 第 2 级：一步跳转不可能 -/

/-- `HaltState M s`：控制状态 `s` 对所有读出符号都没有转移（**状态级停机**）。

注意这是比"当前格局无一步后继"更强的局部停机约定：停机只由控制状态决定，
不依赖新读写头格位上的符号。这样"至多一步停机"的判定器才真正只使用一步内的
局部信息（见文件头说明）。 -/
def HaltState (M : LocTM) (s : ℕ) : Prop := ∀ sym : Symbol, M.δ s sym = []

/-- `LocHalted M c`：格局 `c` 处于状态级停机状态。 -/
def LocHalted (M : LocTM) (c : Config) : Prop := HaltState M c.state

/-- 状态级停机蕴含"该格局无一步后继"（比 `Decision.Halted` 更强）。 -/
theorem locHalted_imp_no_step {M : LocTM} {c : Config} (h : LocHalted M c) :
    ∀ c' : Config, ¬ LocStep M c c' := by
  intro c' hstep
  obtain ⟨ns, ws, mv, ht, _⟩ := hstep
  have hnil : M.δ c.state (Read c) = [] := h (Read c)
  rw [hnil] at ht
  simp at ht

/-- 接受谓词只依赖控制状态（标准图灵机"按停机状态接受/拒绝"的约定）。

若允许接受谓词读取整条带，则一步之后输入仍留在带上，接受谓词可以直接读带，
局部性结论自然不成立；这一点在文件头与第 5 级中如实说明。 -/
def StateInvariant (P : Config → Prop) : Prop :=
  ∀ c c' : Config, c.state = c'.state → (P c ↔ P c')

/-- `LocReachOne M a b`：`b` 从 `a` 出发在零步或一步内可达。 -/
def LocReachOne (M : LocTM) (a b : Config) : Prop := b = a ∨ LocStep M a b

/-- `OneStepDeciderAt s M L`：机器 `M` 从输入起始格局族 `s : Word → Config` 出发，
至多一步到达状态级停机格局，并按状态谓词 `F` 判定 `L`。

含义：
* 对每个输入 `w`，至少存在一个 ≤1 步到达的停机格局（确实停机）；
* 对每个 ≤1 步到达的停机格局，`F` 与 `L w` 一致（接受/拒绝一致）。

`F` 只依赖控制状态（`StateInvariant F`）。 -/
def OneStepDeciderAt (s : Word → Config) (M : LocTM) (L : Word → Prop) : Prop :=
  ∃ (F : Config → Prop),
    StateInvariant F ∧
      ∀ w : Word,
        (∃ c' : Config, LocReachOne M (s w) c' ∧ LocHalted M c') ∧
        (∀ c' : Config, LocReachOne M (s w) c' → LocHalted M c' → (L w ↔ F c'))

/-- 使用 `Decision.start`（任务规范的输入编码）的一步判定器。 -/
def OneStepDecider (M : LocTM) (L : Word → Prop) : Prop :=
  OneStepDeciderAt Decision.start M L

/-- 任务代码块中的别名 `decideInOneStep`。 -/
def decideInOneStep (M : LocTM) (L : Word → Prop) : Prop := OneStepDecider M L

theorem oneStepDecider_iff_decideInOneStep (M : LocTM) (L : Word → Prop) :
    OneStepDecider M L ↔ decideInOneStep M L :=
  Iff.rfl

/-! ### 起始格局的头部局部性 -/

/-- `HeadLocal s`：起始格局的控制状态与读出符号只依赖输入词的首位与空性。 -/
def HeadLocal (s : Word → Config) : Prop :=
  ∀ w w' : Word, w.getD 0 false = w'.getD 0 false → (w = [] ↔ w' = []) →
    (s w).state = (s w').state ∧ Read (s w) = Read (s w')

/-- `Decision.encode w` 在 0 号格位就是 `bitSym (w.getD 0 false)`（空串时为 `blank = bitSym false`）。 -/
theorem encode_zero_eq_bitSym (w : Word) :
    Decision.encode w 0 = Decision.bitSym (w.getD 0 false) := by
  by_cases h : 0 < w.length
  · rw [Decision.encode_repr h]
    have hget : w.getD 0 false = w.get ⟨0, h⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    rw [hget]
  · have hlen : w.length = 0 := by omega
    have hw : w = [] := List.length_eq_zero_iff.mp hlen
    subst hw
    rw [Decision.encode_blank_after [] 0 (Nat.le_refl 0)]
    rfl

theorem headLocal_start : HeadLocal Decision.start := by
  intro w w' hbit _
  constructor
  · rfl
  · show Decision.encode w 0 = Decision.encode w' 0
    rw [encode_zero_eq_bitSym w, encode_zero_eq_bitSym w', hbit]

/-- 修复后的单射编码 `Local.start'` 在空串上读到终止符 `Local.endSym`。 -/
theorem read_start'_nil : Read (Local.start' ([] : Word)) = Local.endSym := by
  show Local.encode' [] 0 = Local.endSym
  simp [Local.encode']

/-- 修复后的单射编码 `Local.start'` 在非空串上读到首位 `bitSym`。 -/
theorem read_start'_cons (b : Bool) (rest : Word) :
    Read (Local.start' (b :: rest)) = Decision.bitSym b := by
  show Local.encode' (b :: rest) 0 = Decision.bitSym b
  have h0 : 0 < (b :: rest).length := Nat.succ_pos _
  rw [Local.encode'_get h0]
  simp

theorem headLocal_start' : HeadLocal Local.start' := by
  intro w w' hbit hemp
  constructor
  · rfl
  · cases w with
    | nil =>
        cases w' with
        | nil => exact read_start'_nil
        | cons b' rest' =>
            exact absurd (hemp.mp rfl) (by simp)
    | cons b rest =>
        cases w' with
        | nil =>
            exact absurd (hemp.mpr rfl) (by simp)
        | cons b' rest' =>
            have hb : b = b' := by
              simpa using hbit
            rw [read_start'_cons b rest, read_start'_cons b' rest', hb]

/-- `Local.start'` 是单射（由 `Local.encode'_injective` 直接得到）。 -/
theorem start'_injective : Function.Injective Local.start' := by
  intro w w' h
  exact Local.encode'_injective (congrArg Config.tape h)

/-! ### 一步判定的头部不变性 -/

/-- **第 2 级主引理（对任意头部局部起始编码）**：若 `s` 的起始格局只由首符号与
空性决定，且 `M` 从 `s` 出发至多一步判定 `L`（状态级停机、状态级接受），则
`L` 在首位与空性相同的输入上取相同真值。 -/
theorem one_step_depends_on_head_of_headLocal {s : Word → Config} (hs : HeadLocal s)
    {M : LocTM} {L : Word → Prop} (h : OneStepDeciderAt s M L) :
    ∀ w w' : Word, w.getD 0 false = w'.getD 0 false → (w = [] ↔ w' = []) →
      (L w ↔ L w') := by
  obtain ⟨F, hF, hdec⟩ := h
  intro w w' hbit hemp
  obtain ⟨hstate, hread⟩ := hs w w' hbit hemp
  have hδ : M.δ (s w).state (Read (s w)) = M.δ (s w').state (Read (s w')) := by
    rw [hstate, hread]
  by_cases hhalt : HaltState M (s w).state
  · -- 起始状态本身停机：零步判定
    have hw : L w ↔ F (s w) := (hdec w).2 (s w) (Or.inl rfl) hhalt
    have hhalt' : HaltState M (s w').state := by
      rwa [← hstate]
    have hw' : L w' ↔ F (s w') := (hdec w').2 (s w') (Or.inl rfl) hhalt'
    have hFs : F (s w) ↔ F (s w') := hF (s w) (s w') hstate
    exact hw.trans (hFs.trans hw'.symm)
  · -- 起始状态不停机：由 w 的停机见证取一条转移，再用同一转移实例化 w'
    obtain ⟨c', hr, hc'h⟩ := (hdec w).1
    rcases hr with heq | hstep
    · rw [heq] at hc'h
      exact absurd hc'h hhalt
    · have hstep0 : LocStep M (s w) c' := hstep
      obtain ⟨ns, ws, mv, ht, rfl⟩ := hstep
      have hnsHalt : HaltState M ns := hc'h
      have ht' : (ns, ws, mv) ∈ M.δ (s w').state (Read (s w')) := by
        rw [← hδ]
        exact ht
      let d' : Config := applyTransition (s w') (ns, ws, mv)
      have hd'step : LocStep M (s w') d' :=
        (locStep_iff_exists_transition M (s w') d').mpr ⟨(ns, ws, mv), ht', rfl⟩
      have hd'halt : LocHalted M d' := by
        show HaltState M d'.state
        change HaltState M ns
        exact hnsHalt
      have hw : L w ↔ F (applyTransition (s w) (ns, ws, mv)) :=
        (hdec w).2 _ (Or.inr hstep0) hc'h
      have hw' : L w' ↔ F d' :=
        (hdec w').2 d' (Or.inr hd'step) hd'halt
      have hFd : F (applyTransition (s w) (ns, ws, mv)) ↔ F d' := by
        apply hF
        rfl
      exact hw.trans (hFd.trans hw'.symm)

/-- **`one_step_depends_on_head`（任务规范 `Decision.start` 版本）**：若 `M` 一步判定 `L`，
则对任意首位相同（`w.getD 0 false` 相同且空性相同）的 `w, w'`，`L w ↔ L w'`。 -/
theorem one_step_depends_on_head {M : LocTM} {L : Word → Prop} (h : OneStepDecider M L) :
    ∀ w w' : Word, w.getD 0 false = w'.getD 0 false → (w = [] ↔ w' = []) →
      (L w ↔ L w') :=
  one_step_depends_on_head_of_headLocal headLocal_start h

/-- **单射编码 `Local.start'` 版本的 `one_step_depends_on_head`**：结论不依赖
`Decision.start` 的有损性；即使输入编码单射，局部一步判定器仍只看首位与空性。 -/
theorem one_step_depends_on_head_start' {M : LocTM} {L : Word → Prop}
    (h : OneStepDeciderAt Local.start' M L) :
    ∀ w w' : Word, w.getD 0 false = w'.getD 0 false → (w = [] ↔ w' = []) →
      (L w ↔ L w') :=
  one_step_depends_on_head_of_headLocal headLocal_start' h

/-- **`not_all_one_step`**：语言 `{w : |w| = 2}` 不能被任何局部机器一步判定。
见证对：`[true, false]` 与 `[true]` 首位相同、空性相同，但真值不同。 -/
theorem not_all_one_step : ∃ L : Word → Prop, ∀ M : LocTM, ¬ OneStepDecider M L := by
  refine ⟨fun w => w.length = 2, ?_⟩
  intro M hM
  have hiff := one_step_depends_on_head hM [true, false] [true] (by decide) (by simp)
  have h1 : ([true, false] : Word).length = 2 := rfl
  have h2 : ¬ ([true] : Word).length = 2 := by decide
  exact h2 (hiff.mp h1)

/-- 单射编码版本：即使使用 `Local.start'`，`{w : |w| = 2}` 也不能被任何局部机器一步判定。
这排除了"反例只是编码有损造成"的疑虑。 -/
theorem not_all_one_step_start' :
    ∃ L : Word → Prop, ∀ M : LocTM, ¬ OneStepDeciderAt Local.start' M L := by
  refine ⟨fun w => w.length = 2, ?_⟩
  intro M hM
  have hiff := one_step_depends_on_head_start' hM [true, false] [true] (by decide) (by simp)
  have h1 : ([true, false] : Word).length = 2 := rfl
  have h2 : ¬ ([true] : Word).length = 2 := by decide
  exact h2 (hiff.mp h1)

/-! ### 不存在"任意函数一步可算" -/

/-- 局部机器在至多一步内计算 `f : ℕ → ℕ`：存在一族输入词 `w : ℕ → Word`，使得对每个
`N`，从 `Decision.start (w N)` 出发可在 ≤1 步内到达停机格局，且其控制状态为 `f N`。

输出通道取控制状态（与 `PTrivial.acceptPred` 按状态接受、以及"一步跳转"把答案
直接写进控制状态的机制一致）。输入编码可以依赖 `f` 选择，但仍受 `start` 编码限制：
起始状态恒为 `0`，首位符号只有 `bitSym true` 与 `blank` 两种可能。 -/
def LocComputesInOneStep (M : LocTM) (f : ℕ → ℕ) : Prop :=
  ∃ w : ℕ → Word, ∀ N : ℕ, ∃ c' : Config,
    LocReachOne M (Decision.start (w N)) c' ∧ LocHalted M c' ∧ c'.state = f N

/-- 一步内控制状态的输出上界：只依赖状态 `0` 在两种可能首位符号
（`bitSym true` 与 `blank`）下的转移表。 -/
def oneStepStateBound (M : LocTM) : ℕ :=
  max ((M.δ 0 (Decision.bitSym true)).foldl (fun m t => max m t.1) 0)
      ((M.δ 0 Decision.blank).foldl (fun m t => max m t.1) 0)

private theorem foldl_max_ge_init (l : List (ℕ × Symbol × Bool)) (m : ℕ) :
    m ≤ l.foldl (fun m t => max m t.1) m := by
  induction l generalizing m with
  | nil => exact Nat.le_refl m
  | cons a as ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left m a.1) (ih (max m a.1))

private theorem foldl_max_mono (l : List (ℕ × Symbol × Bool)) {m m' : ℕ} (h : m ≤ m') :
    l.foldl (fun m t => max m t.1) m ≤ l.foldl (fun m t => max m t.1) m' := by
  induction l generalizing m m' with
  | nil => exact h
  | cons a as ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (max_le_max h (le_refl a.1))

private theorem le_foldl_max_state (l : List (ℕ × Symbol × Bool))
    (t : ℕ × Symbol × Bool) (ht : t ∈ l) :
    t.1 ≤ l.foldl (fun m x => max m x.1) 0 := by
  induction l with
  | nil => simp at ht
  | cons a as ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp ht with hEq | hmem
      · rw [hEq]
        exact Nat.le_trans (Nat.le_max_right 0 a.1) (foldl_max_ge_init as (max 0 a.1))
      · exact Nat.le_trans (ih hmem) (foldl_max_mono as (Nat.le_max_left 0 a.1))

/-- 从 `start w` 一步可达的格局的控制状态不超过 `oneStepStateBound M`。 -/
theorem state_le_oneStepStateBound {M : LocTM} {w : Word} {c' : Config}
    (hr : LocReachOne M (Decision.start w) c') : c'.state ≤ oneStepStateBound M := by
  rcases hr with rfl | hstep
  · exact Nat.zero_le _
  · obtain ⟨ns, ws, mv, ht, rfl⟩ := hstep
    have hmem : (ns, ws, mv) ∈ M.δ 0 (Read (Decision.start w)) := by
      have hstate0 : (Decision.start w).state = 0 := rfl
      rw [← hstate0]
      exact ht
    have hcases : Read (Decision.start w) = Decision.bitSym true ∨
        Read (Decision.start w) = Decision.blank := by
      show Decision.encode w 0 = Decision.bitSym true ∨
        Decision.encode w 0 = Decision.blank
      rw [encode_zero_eq_bitSym w]
      cases h : w.getD 0 false
      · right
        rfl
      · left
        rfl
    rcases hcases with hr' | hr'
    · have ht' : (ns, ws, mv) ∈ M.δ 0 (Decision.bitSym true) := by
        rwa [hr'] at hmem
      have hle : ns ≤ (M.δ 0 (Decision.bitSym true)).foldl (fun m x => max m x.1) 0 :=
        le_foldl_max_state (M.δ 0 (Decision.bitSym true)) (ns, ws, mv) ht'
      exact Nat.le_trans hle (Nat.le_max_left _ _)
    · have ht' : (ns, ws, mv) ∈ M.δ 0 Decision.blank := by
        rwa [hr'] at hmem
      have hle : ns ≤ (M.δ 0 Decision.blank).foldl (fun m x => max m x.1) 0 :=
        le_foldl_max_state (M.δ 0 Decision.blank) (ns, ws, mv) ht'
      exact Nat.le_trans hle (Nat.le_max_right _ _)

/-- 恒等函数不能被任何局部机器一步算出：输出状态上界有限，取 `N = B + 2` 即矛盾。 -/
theorem not_computes_id_in_one_step (M : LocTM) :
    ¬ LocComputesInOneStep M (fun N => N) := by
  intro hM
  obtain ⟨w, hw⟩ := hM
  let B := oneStepStateBound M
  obtain ⟨c', hr, _hh, hstate⟩ := hw (B + 2)
  have hle : c'.state ≤ B := state_le_oneStepStateBound hr
  have hstate' : c'.state = B + 2 := hstate
  rw [hstate'] at hle
  omega

/-- **`no_one_step_jump`**：不存在一台局部机器能在一步内计算所有函数
（对照 `QC.CanonSel.any_function_computable_in_one_step` 的任意 `next` 版本）。 -/
theorem no_one_step_jump :
    ¬ ∃ M : LocTM, ∀ f : ℕ → ℕ, LocComputesInOneStep M f := by
  rintro ⟨M, hM⟩
  exact not_computes_id_in_one_step M (hM (fun N => N))

/-- 更强的单函数版本：不存在任何局部机器一步算出恒等函数。 -/
theorem no_local_id_one_step :
    ¬ ∃ M : LocTM, LocComputesInOneStep M (fun N => N) := by
  rintro ⟨M, hM⟩
  exact not_computes_id_in_one_step M hM

/-- **对照（自由 `next` vs 局部 `next`）**：在 `next` 任意的 CBTM 中，恒等函数可以
一步算出（`QC.CanonSel.any_function_computable_in_one_step`）；在局部转移模型中，
恒等函数不能由任何单台机器一步算出（`no_local_id_one_step`）。 -/
theorem free_jump_vs_local_no_jump :
    (∃ (M : Machine) (c₀ : ℕ → Config),
        (∀ N : ℕ, CBTMPoly.TimeBoundedFrom M (c₀ N) 1) ∧
        (∀ N : ℕ, ∀ c : Config, Reach M.next (c₀ N) c → (∀ c', ¬ M.next c c') →
          (c.tape 0).re = ((fun N : ℕ => N) N : ℚ))) ∧
      ¬ ∃ M : LocTM, LocComputesInOneStep M (fun N => N) :=
  ⟨QC.CanonSel.any_function_computable_in_one_step (fun N : ℕ => N),
    no_local_id_one_step⟩

/-- **对照（PTrivial 的退化 vs 局部性）**：在同一个单射起始编码 `Local.start'` 下，
任意 `next` 让全部语言落入框架 P 类（`PTrivial.PTrivialOfInjectiveStart`）；
而局部转移模型的一步判定器仍受头部局部性限制（`not_all_one_step_start'`）。 -/
theorem PTrivial_vs_local_one_step :
    (∀ L : Word → Prop, PTrivial.InPUniformOn Local.start' L) ∧
      (∃ L : Word → Prop, ∀ M : LocTM, ¬ OneStepDeciderAt Local.start' M L) :=
  ⟨PTrivial.PTrivialOfInjectiveStart, not_all_one_step_start'⟩

/-! ### 建模说明：为什么接受必须按控制状态（机检反例）

如果允许接受谓词读取整条带（去掉 `StateInvariant`），则一步之后输入仍留在带上，
局部机器只需右移一格，接受谓词就能直接读带。下面给出机检反例：`tapeReadingMachine`
在状态 0 原样写回并右移、状态 1 停机；接受谓词读取 1 号格位，于是它一步判定语言
`{w : w.getD 1 false = true}`——该语言并不满足"首位相同且空性相同则真值相同"。
因此 `OneStepDeciderAt` 中的 `StateInvariant F` 不可省，`one_step_depends_on_head`
正是在这一约定下成立的。 -/

/-- 允许接受谓词读取整条带（不要求 `StateInvariant`）的一步判定器；
其余约定（状态级停机、≤1 步可达、所有可达停机格局一致）与 `OneStepDeciderAt` 相同。 -/
def OneStepDeciderTapeAt (s : Word → Config) (M : LocTM) (L : Word → Prop) : Prop :=
  ∃ (F : Config → Prop),
    ∀ w : Word,
      (∃ c' : Config, LocReachOne M (s w) c' ∧ LocHalted M c') ∧
      (∀ c' : Config, LocReachOne M (s w) c' → LocHalted M c' → (L w ↔ F c'))

/-- 反例机器：状态 0 把当前符号原样写回并右移，状态 1 停机。 -/
def tapeReadingMachine : LocTM where
  stateCount := 2
  δ := fun s sym => if s = 0 then [(1, sym, true)] else []

theorem tapeReading_haltState_one : HaltState tapeReadingMachine 1 := by
  intro sym
  show (if (1 : ℕ) = 0 then [(1, sym, true)] else []) = []
  simp

theorem tapeReading_start_not_halted (w : Word) :
    ¬ LocHalted tapeReadingMachine (Decision.start w) := by
  intro h
  have h0 : tapeReadingMachine.δ 0 (Decision.bitSym true) = [] := h (Decision.bitSym true)
  have hne : tapeReadingMachine.δ 0 (Decision.bitSym true) =
      [(1, Decision.bitSym true, true)] := by
    show (if (0 : ℕ) = 0 then [(1, Decision.bitSym true, true)] else []) = _
    simp
  rw [hne] at h0
  simp at h0

theorem tapeReading_halted_canonical (w : Word) :
    LocHalted tapeReadingMachine { tape := Decision.encode w, head := 1, state := 1 } :=
  tapeReading_haltState_one

/-- 从 `start w` 一步到达"输入带原样、头在 1、状态 1（停机）"的格局。 -/
theorem tapeReading_step (w : Word) :
    LocStep tapeReadingMachine (Decision.start w)
      { tape := Decision.encode w, head := 1, state := 1 } := by
  refine ⟨1, Read (Decision.start w), true, ?_, ?_⟩
  · show (1, Read (Decision.start w), true) ∈
      (if (0 : ℕ) = 0 then [(1, Read (Decision.start w), true)] else [])
    simp
  · apply CBTMPoly.config_ext
    · funext n
      show Decision.encode w n = Function.update (Decision.start w).tape
        (Decision.start w).head (Read (Decision.start w)) n
      by_cases hn : n = 0
      · subst hn
        simp [Read, Decision.start, Function.update_self]
      · simp [Decision.start, Function.update_of_ne hn]
    · rfl
    · rfl

/-- 该机器从 `start w` 出发的唯一步骤就是上述"原样右移"格局。 -/
theorem tapeReading_step_eq {w : Word} {c' : Config}
    (h : LocStep tapeReadingMachine (Decision.start w) c') :
    c' = { tape := Decision.encode w, head := 1, state := 1 } := by
  obtain ⟨ns, ws, mv, ht, rfl⟩ := h
  have ht0 : (ns, ws, mv) ∈ tapeReadingMachine.δ 0 (Read (Decision.start w)) := by
    have hstate : (Decision.start w).state = 0 := rfl
    rwa [hstate] at ht
  have hmem : (ns, ws, mv) ∈ [(1, Read (Decision.start w), true)] := by
    simpa [tapeReadingMachine] using ht0
  have htuple : (ns, ws, mv) = (1, Read (Decision.start w), true) := by
    simpa using hmem
  simp only [Prod.mk.injEq] at htuple
  obtain ⟨rfl, rfl, rfl⟩ := htuple
  apply CBTMPoly.config_ext
  · funext n
    show Function.update (Decision.start w).tape (Decision.start w).head
        (Read (Decision.start w)) n = Decision.encode w n
    by_cases hn : n = 0
    · subst hn
      simp [Read, Decision.start, Function.update_self]
    · simp [Decision.start, Function.update_of_ne hn]
  · rfl
  · rfl

/-- 读带接受谓词 `F c := c.tape 1 = bitSym true` 在唯一可达停机格局上与
`w.getD 1 false = true` 一致。 -/
theorem tapeReading_F_iff {w : Word} {c' : Config}
    (hr : LocReachOne tapeReadingMachine (Decision.start w) c')
    (hh : LocHalted tapeReadingMachine c') :
    (w.getD 1 false = true) ↔ c'.tape 1 = Decision.bitSym true := by
  rcases hr with heq | hstep
  · subst heq
    exact absurd hh (tapeReading_start_not_halted w)
  · have hc : c' = { tape := Decision.encode w, head := 1, state := 1 } :=
      tapeReading_step_eq hstep
    rw [hc]
    change (w.getD 1 false = true) ↔ Decision.encode w 1 = Decision.bitSym true
    rw [PTrivial.encode_eq_bitSym_getD w 1]
    constructor
    · intro h
      rw [h]
    · intro h
      exact Local.bitSym_injective h

/-- 反例：允许读带的一步判定器可以一步判定 `{w : w[1] = true}`。 -/
theorem tapeReading_one_step_decides :
    OneStepDeciderTapeAt Decision.start tapeReadingMachine
      (fun w : Word => w.getD 1 false = true) := by
  refine ⟨fun c => c.tape 1 = Decision.bitSym true, ?_⟩
  intro w
  constructor
  · refine ⟨{ tape := Decision.encode w, head := 1, state := 1 }, ?_, ?_⟩
    · exact Or.inr (tapeReading_step w)
    · exact tapeReading_halted_canonical w
  · intro c' hr hh
    exact tapeReading_F_iff hr hh

/-- 语言 `{w : w[1] = true}` 不是头部局部的：`[true, true]` 与 `[true, false]`
首位相同、空性相同，但真值不同。 -/
theorem tapeReading_language_not_head_local :
    ¬ (∀ w w' : Word, w.getD 0 false = w'.getD 0 false → (w = [] ↔ w' = []) →
        ((fun w : Word => w.getD 1 false = true) w ↔
          (fun w : Word => w.getD 1 false = true) w')) := by
  intro h
  have hiff := h [true, true] [true, false] (by decide) (by simp)
  have h1 : ([true, true] : Word).getD 1 false = true := rfl
  have h2 : ¬ ([true, false] : Word).getD 1 false = true := by decide
  exact h2 (hiff.mp h1)

/-- **建模边界（机检）**：去掉"接受只依赖控制状态"（`StateInvariant`）后，
一步判定器可以判定非头部局部的语言；所以 `one_step_depends_on_head` 的
`StateInvariant F` 约定是必要的，不是技术冗余。 -/
theorem one_step_depends_on_head_fails_without_state_invariance :
    ∃ (M : LocTM) (L : Word → Prop),
      OneStepDeciderTapeAt Decision.start M L ∧
        ¬ (∀ w w' : Word, w.getD 0 false = w'.getD 0 false → (w = [] ↔ w' = []) →
            (L w ↔ L w')) :=
  ⟨tapeReadingMachine, fun w => w.getD 1 false = true,
    tapeReading_one_step_decides, tapeReading_language_not_head_local⟩

/-- 任务字面简化式中的"停机"若按 `start w` 无一步后继理解，且不要求实际停机，
则该式是空泛的：下面这台机器从每个 `start w` 都至少有一步，故前件恒假，任意 `F`
都满足。这进一步说明必须采用 `OneStepDeciderAt` 中"存在 ≤1 步停机格局 + 所有可达
停机格局一致"的定义。 -/
def nonHaltingMachine : LocTM where
  stateCount := 1
  δ := fun _ sym => [(0, sym, false)]

theorem nonHaltingMachine_has_step (w : Word) :
    ∃ c' : Config, LocStep nonHaltingMachine (Decision.start w) c' := by
  refine ⟨applyTransition (Decision.start w) (0, Read (Decision.start w), false), ?_⟩
  exact (locStep_iff_exists_transition _ _ _).mpr
    ⟨(0, Read (Decision.start w), false), List.mem_cons_self, rfl⟩

/-- 任务字面简化式 `∀ w, ∀ c', (∀ c'', ¬ LocStep M (start w) c'') → (L w ↔ F c')`
（在存在 `M, F` 的意义下）对**任意**语言 `L` 都成立：取永不停机的 `nonHaltingMachine`，
前件恒假。故该字面式不能作为"一步判定"的定义。 -/
theorem literal_simplified_oneStepDecider_vacuous :
    ∃ M : LocTM, ∀ L : Word → Prop, ∃ F : Config → Prop,
      ∀ (w : Word) (c' : Config), (∀ c'' : Config, ¬ LocStep M (Decision.start w) c'') →
        (L w ↔ F c') := by
  refine ⟨nonHaltingMachine, fun L => ⟨fun _ => False, ?_⟩⟩
  intro w c' h
  obtain ⟨c'', hstep⟩ := nonHaltingMachine_has_step w
  exact False.elim (absurd hstep (h c''))

/-! ## 第 3 级：κ 的局部版本 -/

/-- `LocBranch M c`：从 `c` 出发存在两个相异的一步后继（局部选择点）。 -/
def LocBranch (M : LocTM) (c : Config) : Prop :=
  ∃ c₁ c₂ : Config, LocStep M c c₁ ∧ LocStep M c c₂ ∧ c₁ ≠ c₂

/-- `LocDetAt M c`：`c` 的一步后继至多一个（若能走则唯一；无分支）。 -/
def LocDetAt (M : LocTM) (c : Config) : Prop :=
  ∀ c₁ c₂ : Config, LocStep M c c₁ → LocStep M c c₂ → c₁ = c₂

/-- 一条分支步（在当前格局有多个后继的前提下走一步）。 -/
def LocBranchStep (M : LocTM) (c c' : Config) : Prop := LocBranch M c ∧ LocStep M c c'

/-- `LocDeterministic M`：每个 `(状态, 符号)` 的转移列表至多一条规则（任务所说
"确定性的，即 `δ` 长度 ≤ 1"）。 -/
def LocDeterministic (M : LocTM) : Prop :=
  ∀ (s : ℕ) (sym : Symbol), (M.δ s sym).length ≤ 1

/-- 转移到后继格局的映射对转移是单射：不同转移给出不同后继。 -/
theorem applyTransition_injective (c : Config) : Function.Injective (applyTransition c) := by
  intro t₁ t₂ h
  obtain ⟨n₁, w₁, m₁⟩ := t₁
  obtain ⟨n₂, w₂, m₂⟩ := t₂
  have hs : n₁ = n₂ := by
    simpa [applyTransition] using congrArg Config.state h
  have hh : (if m₁ then c.head + 1 else c.head) = (if m₂ then c.head + 1 else c.head) := by
    simpa [applyTransition] using congrArg Config.head h
  have hw : w₁ = w₂ := by
    have h' := congrArg (fun d : Config => d.tape c.head) h
    simpa [applyTransition, Function.update_self] using h'
  have hm : m₁ = m₂ := by
    cases m₁ <;> cases m₂
    · rfl
    · exfalso
      exact absurd hh (Nat.ne_of_lt (Nat.lt_succ_self c.head))
    · exfalso
      exact absurd hh (Nat.ne_of_lt (Nat.lt_succ_self c.head)).symm
    · rfl
  simp only [Prod.mk.injEq]
  exact ⟨hs, hw, hm⟩

/-- 分支 ⇔ 转移表中存在两条相异转移。 -/
theorem locBranch_iff_exists_two_transitions (M : LocTM) (c : Config) :
    LocBranch M c ↔
      ∃ t₁ t₂ : ℕ × Symbol × Bool,
        t₁ ∈ M.δ c.state (Read c) ∧ t₂ ∈ M.δ c.state (Read c) ∧ t₁ ≠ t₂ := by
  constructor
  · rintro ⟨c₁, c₂, h₁, h₂, hne⟩
    obtain ⟨t₁, ht₁, rfl⟩ := (locStep_iff_exists_transition M c c₁).mp h₁
    obtain ⟨t₂, ht₂, rfl⟩ := (locStep_iff_exists_transition M c c₂).mp h₂
    refine ⟨t₁, t₂, ht₁, ht₂, ?_⟩
    intro heq
    exact hne (by rw [heq])
  · rintro ⟨t₁, t₂, ht₁, ht₂, hne⟩
    refine ⟨applyTransition c t₁, applyTransition c t₂, ?_, ?_, ?_⟩
    · exact (locStep_iff_exists_transition M c _).mpr ⟨t₁, ht₁, rfl⟩
    · exact (locStep_iff_exists_transition M c _).mpr ⟨t₂, ht₂, rfl⟩
    · intro heq
      exact hne (applyTransition_injective c heq)

/-- 后继唯一时，同一 `(state, Read c)` 下所有可用转移都相等（允许列表有重复项）。 -/
theorem locDetAt_transition_unique {M : LocTM} {c : Config} (hdet : LocDetAt M c)
    {t₁ t₂ : ℕ × Symbol × Bool}
    (h₁ : t₁ ∈ M.δ c.state (Read c)) (h₂ : t₂ ∈ M.δ c.state (Read c)) : t₁ = t₂ := by
  have hs₁ : LocStep M c (applyTransition c t₁) :=
    (locStep_iff_exists_transition M c _).mpr ⟨t₁, h₁, rfl⟩
  have hs₂ : LocStep M c (applyTransition c t₂) :=
    (locStep_iff_exists_transition M c _).mpr ⟨t₂, h₂, rfl⟩
  exact applyTransition_injective c (hdet _ _ hs₁ hs₂)

/-- 分支与后继唯一互为否定（经典逻辑）。 -/
theorem locBranch_iff_not_locDetAt (M : LocTM) (c : Config) :
    LocBranch M c ↔ ¬ LocDetAt M c := by
  constructor
  · rintro ⟨c₁, c₂, h₁, h₂, hne⟩ hdet
    exact hne (hdet c₁ c₂ h₁ h₂)
  · intro h
    by_contra hb
    apply h
    intro c₁ c₂ h₁ h₂
    by_contra hne
    exact hb ⟨c₁, c₂, h₁, h₂, hne⟩

/-! ### 局部精确分支计数 run -/

/-- `LocRunsExact M c n c'`：从 `c` 到 `c'` 的一条 run，恰有 `n` 个分支点
（每一步按当前格局是否有多个相异后继分类；与 `KappaRelative.RunsExact` 的
`quiet`/`branch` 结构一致，只是分支判据换成局部的 `LocBranch`）。 -/
inductive LocRunsExact (M : LocTM) : Config → ℕ → Config → Prop
  | refl (c : Config) : LocRunsExact M c 0 c
  | quiet {c c' c'' : Config} {k : ℕ} :
      LocStep M c c' → ¬ LocBranch M c → LocRunsExact M c' k c'' →
        LocRunsExact M c k c''
  | branch {c c' c'' : Config} {k : ℕ} :
      LocStep M c c' → LocBranch M c → LocRunsExact M c' k c'' →
        LocRunsExact M c (k + 1) c''

/-- 在 run 尾部接一条确定步：分支点数不变。 -/
theorem locRunsExact_quiet_suffix {M : LocTM} {c c' c'' : Config} {n : ℕ}
    (h : LocRunsExact M c n c') (hs : LocStep M c' c'') (hnot : ¬ LocBranch M c') :
    LocRunsExact M c n c'' := by
  revert hs hnot
  induction h with
  | refl c => intro hs hnot; exact LocRunsExact.quiet hs hnot (LocRunsExact.refl c'')
  | quiet hstep hnot' _ ih =>
      intro hs hnot
      exact LocRunsExact.quiet hstep hnot' (ih hs hnot)
  | branch hstep hb _ ih =>
      intro hs hnot
      exact LocRunsExact.branch hstep hb (ih hs hnot)

/-- 在 run 尾部接一条分支步：分支点数加一。 -/
theorem locRunsExact_branch_suffix {M : LocTM} {c c' c'' : Config} {n : ℕ}
    (h : LocRunsExact M c n c') (hs : LocStep M c' c'') (hb : LocBranch M c') :
    LocRunsExact M c (n + 1) c'' := by
  revert hs hb
  induction h with
  | refl c => intro hs hb; exact LocRunsExact.branch hs hb (LocRunsExact.refl c'')
  | quiet hstep hnot' _ ih =>
      intro hs hb
      exact LocRunsExact.quiet hstep hnot' (ih hs hb)
  | branch hstep hb' _ ih =>
      intro hs hb
      exact LocRunsExact.branch hstep hb' (ih hs hb)

/-- 每条可达链都对应一条精确计数的局部 run。 -/
theorem locRunsExact_of_reach {M : LocTM} {c c' : Config}
    (h : Reach (LocStep M) c c') : ∃ n : ℕ, LocRunsExact M c n c' := by
  classical
  exact Reach.rec (motive := fun b _ => ∃ n : ℕ, LocRunsExact M c n b)
    ⟨0, LocRunsExact.refl c⟩
    (fun {b b'} _pre step ih =>
      match ih with
      | ⟨n, hn⟩ =>
          if hb : LocBranch M b then
            ⟨n + 1, locRunsExact_branch_suffix hn step hb⟩
          else
            ⟨n, locRunsExact_quiet_suffix hn step hb⟩)
    h

/-- `LocKappaLeFrom M c₀ k`：从 `c₀` 出发的每条局部 run 的分支点数都不超过 `k`。 -/
def LocKappaLeFrom (M : LocTM) (c₀ : Config) (k : ℕ) : Prop :=
  ∀ c n, LocRunsExact M c₀ n c → n ≤ k

/-- **`loc_kappa_zero_iff_det`**：局部 κ 从 `c₀` 出发为 0，当且仅当从 `c₀` 可达的
每个格局都有至多一个一步后继（无分支；若该格局能走，则后继唯一）。 -/
theorem loc_kappa_zero_iff_det (M : LocTM) (c₀ : Config) :
    LocKappaLeFrom M c₀ 0 ↔
      ∀ c, Reach (LocStep M) c₀ c → ∀ c₁ c₂ : Config,
        LocStep M c c₁ → LocStep M c c₂ → c₁ = c₂ := by
  constructor
  · intro hk c hreach c₁ c₂ h₁ h₂
    by_contra hne
    have hb : LocBranch M c := ⟨c₁, c₂, h₁, h₂, hne⟩
    obtain ⟨n, hn⟩ := locRunsExact_of_reach hreach
    have hrun : LocRunsExact M c₀ (n + 1) c₁ := locRunsExact_branch_suffix hn h₁ hb
    exact absurd (hk c₁ (n + 1) hrun) (Nat.not_succ_le_zero n)
  · intro hdet c n hrun
    have hzero : ∀ {a : Config} {m : ℕ} {b : Config},
        LocRunsExact M a m b → Reach (LocStep M) c₀ a → m = 0 := by
      intro a m b hrun
      induction hrun with
      | refl a => intro _; rfl
      | quiet hstep hnot hrun ih =>
          intro hreach
          exact ih (Reach.tail hreach hstep)
      | branch hstep hb hrun ih =>
          intro hreach
          exfalso
          obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := hb
          exact hne (hdet _ hreach c₁ c₂ h₁ h₂)
    have hz : n = 0 := hzero hrun (Reach.refl c₀)
    omega

/-- 长度 ≤ 1 的列表里任意两个元素相等。 -/
private theorem mem_unique_of_length_le_one {α : Type} {l : List α} (hlen : l.length ≤ 1)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  cases l with
  | nil => simp at hx
  | cons a as =>
      cases as with
      | nil =>
          simp at hx hy
          rw [hx, hy]
      | cons b bs =>
          have h2 : 2 ≤ (a :: b :: bs).length := by simp
          omega

/-- 严格确定（每个 `(state, symbol)` 的 δ 长度 ≤ 1）蕴含每个格局后继唯一。 -/
theorem locDetAt_of_deterministic {M : LocTM} (hdet : LocDeterministic M) (c : Config) :
    LocDetAt M c := by
  intro c₁ c₂ h₁ h₂
  obtain ⟨ns, ws, mv, ht, rfl⟩ := h₁
  obtain ⟨ns', ws', mv', ht', rfl⟩ := h₂
  have hlen : (M.δ c.state (Read c)).length ≤ 1 := hdet _ _
  have heq : (ns, ws, mv) = (ns', ws', mv') :=
    mem_unique_of_length_le_one hlen ht ht'
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  rfl

/-- **`loc_det_has_zero_kappa`**：若每个 `(state, symbol)` 的 `δ` 列表长度 ≤ 1，
则从任意 `c₀` 出发局部 κ = 0。 -/
theorem loc_det_has_zero_kappa {M : LocTM} (hdet : LocDeterministic M) (c₀ : Config) :
    LocKappaLeFrom M c₀ 0 := by
  rw [loc_kappa_zero_iff_det]
  intro c _ c₁ c₂ h₁ h₂
  exact locDetAt_of_deterministic hdet c c₁ c₂ h₁ h₂

/-! ## 第 4 级：把问题重新表述为有意义的公开问题 -/

/-- `LocRunSteps M c k c'`：恰好 `k` 步的局部 run。 -/
inductive LocRunSteps (M : LocTM) : Config → ℕ → Config → Prop
  | refl (c : Config) : LocRunSteps M c 0 c
  | step {c c' c'' : Config} {k : ℕ} :
      LocStep M c c' → LocRunSteps M c' k c'' → LocRunSteps M c (k + 1) c''

/-- `LocTimeBoundedFrom M c₀ T`：从 `c₀` 出发的每条局部 run 长度都不超过 `T`。 -/
def LocTimeBoundedFrom (M : LocTM) (c₀ : Config) (T : ℕ) : Prop :=
  ∀ c k, LocRunSteps M c₀ k c → k ≤ T

/-- `LocDecidesInPolyTimeAt s M F T L`：机器 `M` 从输入起始格局族 `s : Word → Config`
出发，以状态谓词 `F`、状态级停机、多项式时间界 `T` 判定 `L`。

这是本文件的"局部 P"类定义（相对任意输入编码 `s`）：
* `F` 只依赖控制状态；
* `T` 是多项式（`CBTMPoly.IsPolynomial`）；
* 从 `s w` 出发的每条 run 都不超过 `T (|w|)` 步；
* 从 `s w` 出发至少到达一个停机状态，且所有到达的停机状态都与 `L w` 一致。 -/
def LocDecidesInPolyTimeAt (s : Word → Config) (M : LocTM) (F : Config → Prop)
    (T : ℕ → ℕ) (L : Word → Prop) : Prop :=
  StateInvariant F ∧ CBTMPoly.IsPolynomial T ∧
    (∀ w : Word, LocTimeBoundedFrom M (s w) (T w.length)) ∧
    (∀ w : Word,
      (∃ c : Config, Reach (LocStep M) (s w) c ∧ LocHalted M c) ∧
      (∀ c : Config, Reach (LocStep M) (s w) c → LocHalted M c → (L w ↔ F c)))

/-- `s` 编码下的局部 P：存在确定性局部机器在多项式时间内判定 `L`。 -/
def LocDetPolyDecidesAt (s : Word → Config) (L : Word → Prop) : Prop :=
  ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
    LocDeterministic M ∧ LocDecidesInPolyTimeAt s M F T L

/-- `s` 编码下存在 κ = 0 的局部多项式时间判定器。 -/
def LocKappaZeroDecidesAt (s : Word → Config) (L : Word → Prop) : Prop :=
  ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
    LocDecidesInPolyTimeAt s M F T L ∧ ∀ w : Word, LocKappaLeFrom M (s w) 0

/-- 从输入编码 `s` 出发对所有输入一致的局部 κ 上界。 -/
def LocUniformKappaLeAt (s : Word → Config) (M : LocTM) (k : ℕ) : Prop :=
  ∀ w : Word, LocKappaLeFrom M (s w) k

/-! ### 转移表截断：从 κ = 0 的判定器得到严格确定的判定器 -/

namespace LocTM

/-- 把每条转移表截断到至多一条规则（保留列表首项）。 -/
def truncate (M : LocTM) : LocTM :=
  { stateCount := M.stateCount,
    δ := fun s sym => (M.δ s sym).take 1 }

@[simp] theorem truncate_delta (M : LocTM) (s : ℕ) (sym : Symbol) :
    (truncate M).δ s sym = (M.δ s sym).take 1 := rfl

/-- 截断后的机器是严格确定的（每个 `(state, symbol)` 的 δ 长度 ≤ 1）。 -/
theorem truncate_deterministic (M : LocTM) : LocDeterministic (truncate M) := by
  intro s sym
  rw [truncate_delta]
  have hlen : ((M.δ s sym).take 1).length = min 1 (M.δ s sym).length :=
    List.length_take
  rw [hlen]
  exact Nat.min_le_left 1 _

/-- 截断不改变状态级停机性：`take 1 l = [] ↔ l = []`。 -/
theorem truncate_haltState_iff (M : LocTM) (s : ℕ) :
    HaltState (truncate M) s ↔ HaltState M s := by
  constructor
  · intro h sym
    have htake : (M.δ s sym).take 1 = [] := by
      have := h sym
      rwa [truncate_delta] at this
    cases hlist : M.δ s sym with
    | nil => rfl
    | cons a as =>
        rw [hlist] at htake
        exfalso
        exact absurd htake (by simp)
  · intro h sym
    rw [truncate_delta, h sym]
    rfl

end LocTM

/-- 截断后的每一步仍是原机器的一步。 -/
theorem truncate_step_imp {M : LocTM} {c c' : Config}
    (h : LocStep M.truncate c c') : LocStep M c c' := by
  obtain ⟨ns, ws, mv, ht, rfl⟩ := h
  refine ⟨ns, ws, mv, ?_, rfl⟩
  rw [LocTM.truncate_delta] at ht
  exact List.mem_of_mem_take ht

/-- 在唯一后继的格局上，截断不改变一步关系（重复规则被合并到同一后继）。 -/
theorem truncate_step_iff_of_locDetAt {M : LocTM} {c : Config} (hdet : LocDetAt M c)
    (c' : Config) : LocStep M.truncate c c' ↔ LocStep M c c' := by
  constructor
  · exact truncate_step_imp
  · rintro ⟨ns, ws, mv, ht, rfl⟩
    refine ⟨ns, ws, mv, ?_, rfl⟩
    have hmem : (ns, ws, mv) ∈ (M.δ c.state (Read c)).take 1 := by
      cases hlist : M.δ c.state (Read c) with
      | nil => rw [hlist] at ht; simp at ht
      | cons t rest =>
          have ht' : (ns, ws, mv) ∈ t :: rest := by
            rwa [hlist] at ht
          have hteq : (ns, ws, mv) = t := by
            rcases List.mem_cons.mp ht' with h | h
            · exact h
            · exact (locDetAt_transition_unique hdet (t₁ := t) (t₂ := (ns, ws, mv))
                (by rw [hlist]; exact List.mem_cons_self)
                (by rw [hlist]; exact List.mem_cons_of_mem t h)).symm
          rw [show (t :: rest).take 1 = [t] from rfl, hteq]
          exact List.mem_cons_self
    rw [LocTM.truncate_delta]
    exact hmem

/-- 截断后的可达性仍是原机器的可达性。 -/
theorem reach_of_truncate {M : LocTM} {a b : Config}
    (h : Reach (LocStep M.truncate) a b) : Reach (LocStep M) a b :=
  Reach.rec (motive := fun b _ => Reach (LocStep M) a b)
    (Reach.refl a)
    (fun {b b'} _pre step ih => Reach.tail ih (truncate_step_imp step))
    h

/-- 在从 `c₀` 可达的格局都有唯一后继时，原机器的可达性可由截断机器实现。 -/
theorem reach_truncate_of_reach {M : LocTM} {c₀ : Config}
    (huniq : ∀ c, Reach (LocStep M) c₀ c → LocDetAt M c)
    {c : Config} (h : Reach (LocStep M) c₀ c) :
    Reach (LocStep M.truncate) c₀ c :=
  Reach.rec (motive := fun b _ => Reach (LocStep M.truncate) c₀ b)
    (Reach.refl c₀)
    (fun {b b'} hpre step ih =>
      Reach.tail ih ((truncate_step_iff_of_locDetAt (huniq b hpre) b').mpr step))
    h

/-- 截断机器的每条 run 都是原机器的 run。 -/
theorem runSteps_of_truncate {M : LocTM} {c₀ c : Config} {k : ℕ}
    (hr : LocRunSteps M.truncate c₀ k c) : LocRunSteps M c₀ k c := by
  induction hr with
  | refl c => exact LocRunSteps.refl c
  | step hstep hrest ih =>
      exact LocRunSteps.step (truncate_step_imp hstep) ih

/-- **κ = 0 的局部多项式时间判定器 ⇔ 严格确定的局部多项式时间判定器**。

正向：把转移表截断到首项。κ = 0 保证从每个 `s w` 可达的格局都有唯一后继，
所以截断不会改变这些格局上的后继集合（重复规则也给出同一后继）；停机性由
`take 1 l = [] ↔ l = []` 保持，时间界对更小的 run 集合自动保持。
反向：严格确定（δ 长度 ≤ 1）由 `loc_det_has_zero_kappa` 直接给出 κ = 0。 -/
theorem locKappaZeroDecidesAt_iff_detPolyDecidesAt (s : Word → Config) (L : Word → Prop) :
    LocKappaZeroDecidesAt s L ↔ LocDetPolyDecidesAt s L := by
  constructor
  · rintro ⟨M, F, T, hdec, hκ⟩
    refine ⟨M.truncate, F, T, M.truncate_deterministic, ?_⟩
    obtain ⟨hF, hpoly, htime, hhalt⟩ := hdec
    refine ⟨hF, hpoly, ?_, ?_⟩
    · intro w c k hr
      exact htime w c k (runSteps_of_truncate hr)
    · intro w
      have huniq : ∀ c, Reach (LocStep M) (s w) c → LocDetAt M c :=
        fun c hc => (loc_kappa_zero_iff_det M (s w)).mp (hκ w) c hc
      constructor
      · obtain ⟨c, hreach, hhaltc⟩ := (hhalt w).1
        refine ⟨c, ?_, ?_⟩
        · exact reach_truncate_of_reach huniq hreach
        · exact (M.truncate_haltState_iff c.state).mpr hhaltc
      · intro c hreach' hhaltc'
        have hreach : Reach (LocStep M) (s w) c := reach_of_truncate hreach'
        have hhaltc : LocHalted M c := (M.truncate_haltState_iff c.state).mp hhaltc'
        exact (hhalt w).2 c hreach hhaltc
  · rintro ⟨M, F, T, hdet, hdec⟩
    exact ⟨M, F, T, hdec, fun w => loc_det_has_zero_kappa hdet (s w)⟩

/-! ### `minLocKappa` 的定义与 0 层刻画 -/

/-- 在编码 `s` 下，局部多项式时间判定器能给出的所有局部 κ 值（含 `⊤` 表示
没有统一的有限界）。取 `WithTop ℕ` 的下确界：没有判定器时为 `⊤`。 -/
noncomputable def LocKappaValuesAt (s : Word → Config) (L : Word → Prop) : Set (WithTop ℕ) :=
  { k | ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
      LocDecidesInPolyTimeAt s M F T L ∧
      ∀ w : Word, ∀ c n, LocRunsExact M (s w) n c → ((n : ℕ) : WithTop ℕ) ≤ k }

/-- 编码 `s` 下语言 `L` 的局部 κ 下确界（`WithTop ℕ` 值；无判定器时为 `⊤`）。 -/
noncomputable def minLocKappaAt (s : Word → Config) (L : Word → Prop) : WithTop ℕ :=
  sInf (LocKappaValuesAt s L)

/-- `0 ∈ LocKappaValuesAt s L` 当且仅当存在 κ = 0 的局部多项式时间判定器。 -/
theorem mem_LocKappaValuesAt_zero_iff (s : Word → Config) (L : Word → Prop) :
    ((0 : ℕ) : WithTop ℕ) ∈ LocKappaValuesAt s L ↔ LocKappaZeroDecidesAt s L := by
  constructor
  · rintro ⟨M, F, T, hdec, hbound⟩
    refine ⟨M, F, T, hdec, ?_⟩
    intro w c n hrun
    exact WithTop.coe_le_coe.mp (hbound w c n hrun)
  · rintro ⟨M, F, T, hdec, hκ⟩
    refine ⟨M, F, T, hdec, ?_⟩
    intro w c n hrun
    exact WithTop.coe_le_coe.mpr (hκ w c n hrun)

/-- **`minLocKappaAt s L ≥ 1 ↔ 不存在 κ = 0 的局部多项式时间判定器`**。 -/
theorem minLocKappaAt_ge_one_iff_not_kappaZero (s : Word → Config) (L : Word → Prop) :
    minLocKappaAt s L ≥ ((1 : ℕ) : WithTop ℕ) ↔ ¬ LocKappaZeroDecidesAt s L := by
  constructor
  · intro hge hz
    have hmem : ((0 : ℕ) : WithTop ℕ) ∈ LocKappaValuesAt s L :=
      (mem_LocKappaValuesAt_zero_iff s L).mpr hz
    have h0 : minLocKappaAt s L ≤ ((0 : ℕ) : WithTop ℕ) := sInf_le hmem
    have h10 : ((1 : ℕ) : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ) := le_trans hge h0
    have hnot : ¬ ((1 : ℕ) : WithTop ℕ) ≤ ((0 : ℕ) : WithTop ℕ) := by
      intro h18
      have h' : (1 : ℕ) ≤ (0 : ℕ) := WithTop.coe_le_coe.mp h18
      omega
    exact absurd h10 hnot
  · intro hno
    apply le_sInf
    intro x hx
    rcases hx with ⟨M, F, T, hdec, hbound⟩
    cases x with
    | top => exact le_top
    | coe k =>
        have hk : 1 ≤ k := by
          by_contra hk1
          have hk0 : k = 0 := by omega
          apply hno
          refine ⟨M, F, T, hdec, ?_⟩
          intro w c n hrun
          have h := hbound w c n hrun
          rw [hk0] at h
          exact WithTop.coe_le_coe.mp h
        exact WithTop.coe_le_coe.mpr hk

/-- 编码 `s` 下的等价重述：`minLocKappaAt s L ≥ 1 ↔ L ∉ P_local(s)`。 -/
theorem minLocKappaAt_ge_one_iff_not_detPolyDecides (s : Word → Config) (L : Word → Prop) :
    minLocKappaAt s L ≥ ((1 : ℕ) : WithTop ℕ) ↔ ¬ LocDetPolyDecidesAt s L := by
  rw [minLocKappaAt_ge_one_iff_not_kappaZero]
  constructor
  · intro hno hdet
    exact hno ((locKappaZeroDecidesAt_iff_detPolyDecidesAt s L).mpr hdet)
  · intro hno hzero
    exact hno ((locKappaZeroDecidesAt_iff_detPolyDecidesAt s L).mp hzero)

/-- 展开版：`minLocKappaAt s L ≥ 1 ↔ ¬ ∃ 确定性局部多项式时间判定器`。 -/
theorem minLocKappaAt_ge_one_iff_not_detPolyDecides_expanded (s : Word → Config)
    (L : Word → Prop) :
    minLocKappaAt s L ≥ ((1 : ℕ) : WithTop ℕ) ↔
      ¬ ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
          LocDeterministic M ∧ LocDecidesInPolyTimeAt s M F T L := by
  rw [minLocKappaAt_ge_one_iff_not_detPolyDecides]
  simp [LocDetPolyDecidesAt]

/-! ### 选定输入编码：单射终止符编码 `Local.start'` -/

/-- 本文件把局部 P 类定在单射终止符编码 `Local.start'` 上（`Local.encode'_injective`）。
这与 `SingleParam.startTerm` 属同一类无损编码：起始状态 `0`、头在 `0`、空串读终止符、
非空串首位读 `bitSym`。一般编码 `s` 的定理已在上面给出（`...At s`），换成
`SingleParam.startTerm` 也逐字成立。 -/
def LocDecidesInPolyTime (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ)
    (L : Word → Prop) : Prop :=
  LocDecidesInPolyTimeAt Local.start' M F T L

/-- 局部 P（选定单射编码 `Local.start'`）：存在确定性局部机器多项式时间判定 `L`。 -/
def LocDetPolyDecides (L : Word → Prop) : Prop := LocDetPolyDecidesAt Local.start' L

/-- 存在 κ = 0 的局部多项式时间判定器（选定编码 `Local.start'`）。 -/
def LocKappaZeroDecides (L : Word → Prop) : Prop := LocKappaZeroDecidesAt Local.start' L

/-- 语言 `L` 的局部 κ 下确界（选定编码 `Local.start'`，`WithTop ℕ` 值）。 -/
noncomputable def minLocKappa (L : Word → Prop) : WithTop ℕ :=
  minLocKappaAt Local.start' L

/-- 选定编码下的 0 层等价：κ = 0 判定器 ⇔ 严格确定的判定器。 -/
theorem locKappaZeroDecides_iff_detPolyDecides (L : Word → Prop) :
    LocKappaZeroDecides L ↔ LocDetPolyDecides L :=
  locKappaZeroDecidesAt_iff_detPolyDecidesAt Local.start' L

/-- 选定编码下的 0 层刻画：`minLocKappa L ≥ 1` ⇔ 不存在 κ = 0 的局部多项式时间判定器。 -/
theorem minLocKappa_ge_one_iff_not_kappaZero (L : Word → Prop) :
    minLocKappa L ≥ ((1 : ℕ) : WithTop ℕ) ↔ ¬ LocKappaZeroDecides L :=
  minLocKappaAt_ge_one_iff_not_kappaZero Local.start' L

/-- **`restricted_min_kappa_is_P_question`**：在局部模型下，`minLocKappa L ≥ 1`
当且仅当不存在确定性（`δ` 长度 ≤ 1）局部机器在多项式时间内判定 `L`。

即：`minLocKappa L ≥ 1` 就是 `L ∉ P_local` 的重新表述。证明由
`locKappaZeroDecidesAt_iff_detPolyDecidesAt`（κ = 0 ⇔ 严格确定）与
`minLocKappaAt_ge_one_iff_not_kappaZero` 合成；不含任何关于分解或标准 P 的未证假设。 -/
theorem restricted_min_kappa_is_P_question (L : Word → Prop) :
    minLocKappa L ≥ ((1 : ℕ) : WithTop ℕ) ↔
      ¬ ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
          LocDeterministic M ∧ LocDecidesInPolyTime M F T L := by
  have h := minLocKappaAt_ge_one_iff_not_detPolyDecides_expanded Local.start' L
  simpa [minLocKappa, LocDecidesInPolyTime, LocDetPolyDecides, LocDetPolyDecidesAt] using h

/-- `restricted_min_kappa_is_P_question` 的 `¬ LocDetPolyDecides` 简写形式。 -/
theorem restricted_min_kappa_is_P_question' (L : Word → Prop) :
    minLocKappa L ≥ ((1 : ℕ) : WithTop ℕ) ↔ ¬ LocDetPolyDecides L :=
  minLocKappaAt_ge_one_iff_not_detPolyDecides Local.start' L

/-! ### 分解语言与公开问题接口 -/

/-- 输入词的二进制数值（首位为最低位；与 `Decision.encode` 的纤维一致：
末尾补 `false` 不改变数值）。 -/
def wordToNat : Word → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * wordToNat w

/-- `FactorLang`：分解判定版。输入词编码整数 `N`，判定 `N` 是否有非平凡真因子
（直接复用 `ShorEnd.HasNontrivialFactor`）。 -/
def FactorLang (w : Word) : Prop := ShorEnd.HasNontrivialFactor (wordToNat w)

/-- 具体真值：`[false, false, true, true]`（低位在前）编码 `12 = 2^2 + 2^3`，
有非平凡因子 `2`。 -/
theorem factorLang_12 : FactorLang [false, false, true, true] := by
  unfold FactorLang
  have hw : wordToNat [false, false, true, true] = 12 := by decide
  rw [hw]
  refine ⟨2, by decide, by decide, by decide⟩

/-- 具体真值：`[false]` 编码 `0`，没有非平凡真因子。 -/
theorem factorLang_nil_false : ¬ FactorLang [false] := by
  intro h
  unfold FactorLang at h
  have hw : wordToNat [false] = 0 := rfl
  rw [hw] at h
  obtain ⟨d, _h1, h2, _h3⟩ := h
  omega

/-- **分解语言不能一步判定**（单射编码 `Local.start'`）：`[false]` 与
`[false, false, true, true]` 首位相同且都非空，但 `FactorLang` 真值不同。
因此"分解 `min κ ≥ 1`"即使只对一步判定器也不是自动的；多步多项式时间下界仍是
公开问题。 -/
theorem factorLang_not_one_step :
    ∀ M : LocTM, ¬ OneStepDeciderAt Local.start' M FactorLang := by
  intro M hM
  have hiff := one_step_depends_on_head_start' hM
    [false] [false, false, true, true] (by decide) (by simp)
  have hleft : ¬ FactorLang [false] := factorLang_nil_false
  have hright : FactorLang [false, false, true, true] := factorLang_12
  exact hleft (hiff.mpr hright)

/-- 同一反例对 `Decision.start`（任务第 2 级编码）也成立。 -/
theorem factorLang_not_one_step_decision_start :
    ∀ M : LocTM, ¬ OneStepDecider M FactorLang := by
  intro M hM
  have hiff := one_step_depends_on_head hM [false] [false, false, true, true]
    (by decide) (by simp)
  exact factorLang_nil_false (hiff.mpr factorLang_12)

/-- "分解的局部 κ 下界 ≥ 1"（在选定单射编码 `Local.start'` 下）。 -/
def FactorKappaGeOne : Prop := minLocKappa FactorLang ≥ ((1 : ℕ) : WithTop ℕ)

/-- "分解不在局部 P 中"。 -/
def FactorNotInLocalP : Prop := ¬ LocDetPolyDecides FactorLang

/-- 两个表述的等价（`restricted_min_kappa_is_P_question` 在 `FactorLang` 上的实例）。 -/
theorem factorKappaGeOne_iff_notInLocalP :
    FactorKappaGeOne ↔ FactorNotInLocalP :=
  restricted_min_kappa_is_P_question' FactorLang

/-- **公开问题接口**：分解的局部 κ 下界 `≥ 1`（等价地，分解不在局部 P 中）。
本文件证明两个表述等价，但既不证明也不否定该命题本身。 -/
structure RestrictedQuestionOpen : Prop where
  /-- 表述一：分解的局部 κ 下界 ≥ 1 -/
  kappa_ge_one : FactorKappaGeOne
  /-- 表述二：分解不在局部 P 中 -/
  not_det_poly_decidable : FactorNotInLocalP
  /-- 两个表述的等价（已由 `factorKappaGeOne_iff_notInLocalP` 机检） -/
  equivalence : FactorKappaGeOne ↔ FactorNotInLocalP

/-- **`restricted_question_open`**：公开问题的显式接口（不证明不否定）。

`restricted_question_open` 本身是一个 `Prop`；本文件只证明它与两种表述等价，
不提供该 `Prop` 的证明，也不提供其否定。 -/
def restricted_question_open : Prop := RestrictedQuestionOpen

/-- 公开问题接口与其"κ 下界"表述等价。 -/
theorem restricted_question_open_iff :
    restricted_question_open ↔ FactorKappaGeOne := by
  constructor
  · intro h
    exact h.kappa_ge_one
  · intro h
    exact { kappa_ge_one := h,
            not_det_poly_decidable := factorKappaGeOne_iff_notInLocalP.mp h,
            equivalence := factorKappaGeOne_iff_notInLocalP }

/-- 公开问题接口与其"不在局部 P"表述等价。 -/
theorem restricted_question_open_iff_notInLocalP :
    restricted_question_open ↔ FactorNotInLocalP :=
  restricted_question_open_iff.trans factorKappaGeOne_iff_notInLocalP

/-- 同一等价对任务第 2 级使用的 `Decision.start` 编码也成立（`At Decision.start`
实例）。注意：局部 P 类的"有意义投影"选取单射编码 `Local.start'`；这里只是说明
`minLocKappaAt` 的阈值等价对任意输入编码都成立，不依赖编码选择。 -/
theorem restricted_min_kappa_is_P_question_decision_start (L : Word → Prop) :
    minLocKappaAt Decision.start L ≥ ((1 : ℕ) : WithTop ℕ) ↔
      ¬ ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
          LocDeterministic M ∧ LocDecidesInPolyTimeAt Decision.start M F T L :=
  minLocKappaAt_ge_one_iff_not_detPolyDecides_expanded Decision.start L

/-! ### 与 `QC.SingleParam` 的显式桥接（单参数编码 + 局部模型）

`QC/SingleParam.lean` 的单参数无损编码 `startTerm` 具有与 `Local.start'` 相同的头部
局部结构：控制状态 `0`、头在 `0`、空串读终止符 `termSym`、非空串首位读 `bitSym`。
因此本文件的一步局部性定理与 `minLocKappaAt` 等价逐字适用于 `startTerm`。 -/

/-- `SingleParam.startTerm` 在空串上读到终止符 `SingleParam.termSym`。 -/
theorem read_startTerm_nil :
    Read (SingleParam.startTerm ([] : Word)) = SingleParam.termSym := by
  show SingleParam.encTerm [] 0 = SingleParam.termSym
  exact SingleParam.encTerm_term []

/-- `SingleParam.startTerm` 在非空串上读到首位 `bitSym`。 -/
theorem read_startTerm_cons (b : Bool) (rest : Word) :
    Read (SingleParam.startTerm (b :: rest)) = Decision.bitSym b := by
  show SingleParam.encTerm (b :: rest) 0 = Decision.bitSym b
  have h0 : 0 < (b :: rest).length := Nat.succ_pos _
  rw [SingleParam.encTerm_prefix h0]
  simp

/-- `SingleParam.startTerm` 满足 `HeadLocal`。 -/
theorem headLocal_startTerm : HeadLocal SingleParam.startTerm := by
  intro w w' hbit hemp
  constructor
  · rfl
  · cases w with
    | nil =>
        cases w' with
        | nil => exact read_startTerm_nil
        | cons b' rest' =>
            exact absurd (hemp.mp rfl) (by simp)
    | cons b rest =>
        cases w' with
        | nil =>
            exact absurd (hemp.mpr rfl) (by simp)
        | cons b' rest' =>
            have hb : b = b' := by
              simpa using hbit
            rw [read_startTerm_cons b rest, read_startTerm_cons b' rest', hb]

/-- `SingleParam.startTerm` 版本的头部局部性定理。 -/
theorem one_step_depends_on_head_startTerm {M : LocTM} {L : Word → Prop}
    (h : OneStepDeciderAt SingleParam.startTerm M L) :
    ∀ w w' : Word, w.getD 0 false = w'.getD 0 false → (w = [] ↔ w' = []) →
      (L w ↔ L w') :=
  one_step_depends_on_head_of_headLocal headLocal_startTerm h

/-- `SingleParam.startTerm` 版本的反例：`{w : |w| = 2}` 仍不能被一步判定。 -/
theorem not_all_one_step_startTerm :
    ∃ L : Word → Prop, ∀ M : LocTM, ¬ OneStepDeciderAt SingleParam.startTerm M L := by
  refine ⟨fun w => w.length = 2, ?_⟩
  intro M hM
  have hiff := one_step_depends_on_head_startTerm hM [true, false] [true] (by decide) (by simp)
  have h1 : ([true, false] : Word).length = 2 := rfl
  have h2 : ¬ ([true] : Word).length = 2 := by decide
  exact h2 (hiff.mp h1)

/-- 单参数编码 `startTerm` 下，分解语言也不能被任何局部机器一步判定。 -/
theorem factorLang_not_one_step_startTerm :
    ∀ M : LocTM, ¬ OneStepDeciderAt SingleParam.startTerm M FactorLang := by
  intro M hM
  have hiff := one_step_depends_on_head_startTerm hM
    [false] [false, false, true, true] (by decide) (by simp)
  exact factorLang_nil_false (hiff.mpr factorLang_12)

/-- `startTerm` 编码下的局部 P 类。 -/
def LocDetPolyDecidesTerm (L : Word → Prop) : Prop :=
  LocDetPolyDecidesAt SingleParam.startTerm L

/-- `startTerm` 编码下的局部 κ 下确界。 -/
noncomputable def minLocKappaTerm (L : Word → Prop) : WithTop ℕ :=
  minLocKappaAt SingleParam.startTerm L

/-- **`restricted_min_kappa_is_P_question` 的单参数编码版本**：`startTerm` + 局部转移
模型下，`minLocKappaTerm L ≥ 1` 当且仅当不存在确定性局部多项式时间判定器。 -/
theorem restricted_min_kappa_is_P_question_startTerm (L : Word → Prop) :
    minLocKappaTerm L ≥ ((1 : ℕ) : WithTop ℕ) ↔
      ¬ ∃ (M : LocTM) (F : Config → Prop) (T : ℕ → ℕ),
          LocDeterministic M ∧ LocDecidesInPolyTimeAt SingleParam.startTerm M F T L :=
  minLocKappaAt_ge_one_iff_not_detPolyDecides_expanded SingleParam.startTerm L

/-- 分解语言在 `startTerm` 编码下的两个表述等价。 -/
theorem factorKappaGeOne_startTerm_iff_notInLocalP :
    (minLocKappaAt SingleParam.startTerm FactorLang ≥ ((1 : ℕ) : WithTop ℕ)) ↔
      ¬ LocDetPolyDecidesTerm FactorLang :=
  restricted_min_kappa_is_P_question_startTerm FactorLang

/-! ## 公理审计 -/

#print axioms loc_step_depends_only_on_head
#print axioms loc_step_same_head_agrees
#print axioms one_step_depends_on_head
#print axioms one_step_depends_on_head_start'
#print axioms not_all_one_step
#print axioms not_all_one_step_start'
#print axioms not_computes_id_in_one_step
#print axioms no_one_step_jump
#print axioms no_local_id_one_step
#print axioms free_jump_vs_local_no_jump
#print axioms PTrivial_vs_local_one_step
#print axioms one_step_depends_on_head_fails_without_state_invariance
#print axioms literal_simplified_oneStepDecider_vacuous
#print axioms loc_kappa_zero_iff_det
#print axioms loc_det_has_zero_kappa
#print axioms locKappaZeroDecidesAt_iff_detPolyDecidesAt
#print axioms locKappaZeroDecides_iff_detPolyDecides
#print axioms minLocKappa_ge_one_iff_not_kappaZero
#print axioms minLocKappaAt_ge_one_iff_not_kappaZero
#print axioms minLocKappaAt_ge_one_iff_not_detPolyDecides
#print axioms minLocKappaAt_ge_one_iff_not_detPolyDecides_expanded
#print axioms restricted_min_kappa_is_P_question
#print axioms restricted_min_kappa_is_P_question'
#print axioms restricted_min_kappa_is_P_question_decision_start
#print axioms factorLang_12
#print axioms factorLang_nil_false
#print axioms factorLang_not_one_step
#print axioms factorLang_not_one_step_decision_start
#print axioms factorKappaGeOne_iff_notInLocalP
#print axioms restricted_question_open_iff
#print axioms restricted_question_open_iff_notInLocalP
#print axioms headLocal_startTerm
#print axioms one_step_depends_on_head_startTerm
#print axioms not_all_one_step_startTerm
#print axioms factorLang_not_one_step_startTerm
#print axioms restricted_min_kappa_is_P_question_startTerm
#print axioms factorKappaGeOne_startTerm_iff_notInLocalP

end Restricted
end QC
