/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.AlphaBridge
import QC.KappaRelative
import QC.PTime

/-!
# QC.InputMarked：不确定性是输入标记的

本文件把 ACC₀-CBTM 框架（`QC.CBTM` 的四条公理）中「**不确定性是输入标记的**」
这一结构事实形式化为定理。核心链条是：

> 分支只可能发生在读到 token（`im = true`）的格局；
> token 只可能来自初始输入带（`im_step_mono`：token 只减不增）；
> 因此**无 token 的输入上任何运行都是确定的**（无分支、后继唯一、相对 κ = 0）；
> 任何分支点、任何“猜测改变结果”的见证都要求输入里曾有 token。

这里“输入标记”指输入带某格位的虚部 `im = true`（token）。经典输入编码
`Decision.encode w` 整条带虚部全零（`Decision.encode_im_false`），所以本模型的
**经典输入**从不携带标记；非确定性只能来自“原语式”含 token 的初始格局
（如 `ShorKappa.oneCfg`），不能由经典输入触发。

**理论定位**：本文件证明的是四公理 `Machine` 模型内的结构事实：**分支只能由输入上的
token 触发**（`trigger`/`quiet`），**token 只能来自输入**（`im_step_mono`），因此经典编码输入
（`Decision.encode w`，全零虚部）上非确定性没有语义力量（无分支、无选择、相对 κ = 0；
NP 型存在接受与确定性判定重合）。

它**不是**经典 `P ≠ NP`（那是 `{0,1}*` 上的命题），也**不否定** MP 的 `P_atm ≠ NP_atm`：
后者是显式 `CBTM`/`NTM2`（`Mp.CBTM`/`Mp.NTM2`，与这里的四公理 `Machine` 是不同结构）在
F4 对齐域上的 **DTM/NTM 多项式时间类分离**；其见证（子集和）的输入 `encodeSubsetSumF4Real`
含 n 个 α 标记（`imTrueCount = elements.length`），分支正发生在这些输入标记处；
`Mp.NTM2.h_branch_rule` 同样是 `im=true → card 2`、`im=false → card 1`。
在四公理模型内要让经典 NP 的“无标记猜测”可表达，必须扩展模型（允许数据符号上的无标记分支，
或允许创建 token）——这不是现有四公理定理的推论。

## 分级机检清单

**第 1 级（分支 ⇔ 读 token）**
* `branch_implies_read_token`：存在两个相异后继 ⇒ `(Read c).im = true`（由 `quiet` 反证）；
* `read_data_unique`：读到 `im = false` ⇒ 两个后继相等（引 `quiet`）；
* `read_token_branch`：读到 `im = true` ⇒ 存在两个相异后继（引 `trigger`）；
* `branch_iff_read_token`：上述两条的 `↔` 形式。

**第 2 级（token 只来自输入）**
* `token_reachable_from_input`：可达格局某格位有 token ⇒ 初始格局同一格位已有 token
  （对 `Reach` 归纳，逐步应用 `AlphaBridge.im_step_mono`：一步后 → 一步前）；
* `branch_implies_input_token`：从 `Decision.start w` 可达的格局若发生分支，则输入带
  某格位曾有 token（对经典编码输入该结论与 `encode_im_false` 冲突，故分支不存在）；
* `branch_requires_initial_token`：一般初始格局版本（分支 ⇒ 初始格局含 token）；
* `no_token_reachable_of_start`：从 `Decision.start w` 可达的任何格局整条带无 token。

**第 3 级（无 token 输入 ⇒ 确定性运行）**
* `noImag_start_reach`：`NoImag (Decision.start w).tape` 沿 `Reach` 保持；
* `noImag_read_false`：无 token 初始下任意可达格局读到 `im = false`；
* `noImag_reach_unique`：无 token 初始下任意可达格局后继唯一；
* `noImag_no_trigger`：无 token 初始下可达格局不满足 `(Read c).im = true`；
* `noImag_no_branchStep`：无 token 初始下可达路径上不存在分支步（选择步）；
* `noImag_kappaLeFrom_zero_iff_rhs`：无 token 初始格局满足 `KappaRelative.kappaLeFrom_zero_iff`
  的右侧条件（可达格局的每一步都读到 `im = false`）；
* `noImag_kappaLeFrom_zero`、`noImag_run_kappa_zero`：相对全称 κ 界为 `0`，
  且任意精确计数 run 的分支步数为 `0`；
* 一般初始格局版本：`noImag_reach_unique_general`、`noImag_no_trigger_general`、
  `noImag_no_branchStep_general`、`noImag_kappaLeFrom_zero_general`、
  `noImag_run_kappa_zero_general`。

**第 4 级（打包与推论）**
* `InputMarkedNondeterminism`／`input_marked_nondeterminism`：打包 (i) 分支 ⇒ 读 token；
  (ii) token ⇒ 输入曾有 token；(iii) 无 token 输入 ⇒ 确定性运行（无分支、无选择步、
  后继唯一、无 token、κ = 0）；
* `TwoOutcomes`、`AcceptRejectAmbiguity`：两种“猜测改变结果”的语义见证；
* `separation_requires_marked_input`：上述任一种见证（以及“可达路径上使用了分支步”）
  都强制初始输入含 token；
* `accepting_branch_requires_marked_input`：存在接受路径且可达路径使用分支步 ⇒ 输入含 token；
* `no_unmarked_guessing_from_start`：对经典编码输入 `Decision.start w`，这些见证都不存在；
* `InNP`、`P_eq_NP_unmarked`：本模型（只从无 token 的经典编码输入出发）的 NP 型存在接受类
  与统一 P 类 `PTime.InPUniform` 相等——无 token 输入上不存在 P/NP 分离；
* `no_PNP_separation_from_unmarked_inputs`：上述类相等的直接推论。

**第 5 级（可选：模型扩展提案）**
* `MachineFree`：去掉 `quiet` 公理的扩展模型（允许在数据符号上分支）；
* `freeMachine`：满足 `trigger`/`frame`/`project` 但违反 `quiet` 的具体机器；
* `freeMachine_start_branch`：它在无 token 的 `Decision.start w` 上已经有两个相异后继；
* `noImag_reach_unique_fails_without_quiet`：`noImag_reach_unique` 在扩展模型中不再成立；
* `FreeBranchStep`：不要求读到 token 的分支步，用于把“无标记猜测”计入 κ 式计数
  （现定义下 `Kappa.BranchStep` 要求读到 token，故须同时扩展选择步的定义）。

## 与 `P_atm`/`NP_atm` 的关系（诚实边界）

* 本文件**不定义、不导入** MP 工程的 `Mp.P_atm`/`Mp.NP_atm`；它们位于伴生工程
  `Mp/ClassicalProjection.lean`（`Mp.IsP_atm := Mp.IsP_sym0`，`Mp.IsNP_atm := Mp.IsNP_sym0`），
  分离定理为 `Mp.P_atm_neq_NP_atm`。按工程 spec v6 的口径，`P_atm ≠ NP_atm` 就是
  **DTM 与 NTM 的多项式时间可判定问题集合不等**（见证 = 子集和 ∈ `NP_atm` \ `P_atm`）：
  P 侧是受限 CBTM（DTM 参数，κ = 0），NP 侧是 NTM2（分支参数；对齐域上的多项式时间
  存在接受）。证明机制是能力/分支维差距：DTM 参数无分支能力（读 token 即分支，故
  DTM 读不到 token / 元素标记 α，κ = 0），NTM2 在标记处分支选择；正确性 ⇒ κ ≥ n。
  **这一“能力差距”是证明机制，不是对类分离的降格**：该非成员性本身就直接是
  DTM/NTM 多项式时间类分离，不需要再另证一个时间下界。
* 本文件讨论的是 `QC.CBTM` 的关系式 `Machine` 公理；MP 的 `CBTM`/`NTM2` 是显式字母表
  与转移的结构（`Mp.NTM2.h_branch_rule`：`im=true → card 2`、`im=false → card 1`），
  **同样**遵循“读 token 才分支、读数据后继唯一”。其子集和 NP 见证的输入
  `encodeSubsetSumF4Real` 含 n 个 α 标记（`imTrueCount = elements.length`），分支正发生在
  这些输入标记处。两套结构的差别在**机器与域的表示**（`Machine` + `Decision.Word`
  vs `CBTM`/`NTM2` + `List F4` 对齐域），而不是“标记 vs 无标记”。
* 因此本文件不重新证明也不否定 `Mp.P_atm_neq_NP_atm`；它证明的是：在这个四公理模型里，
  **分支只能由输入上的 token 触发**；经典编码输入没有 token，因此从经典输入出发
  **没有分支、没有选择、κ = 0**，NP 型存在接受也坍缩为确定性判定（`P_eq_NP_unmarked`）。
  这与 MP 分离不冲突：MP 的见证恰好使用含 token 的输入。
* 由于本文件不导入 MP 的 `P_atm`/`NP_atm`，第 4 级把“分离需要输入标记”在 QC 模型内
  形式化为两层最强可机检陈述：配置层 `separation_requires_marked_input`（任何猜测
  改变结果的见证或分支步 ⇒ 初始输入含 token）与语言类层
  `no_PNP_separation_from_unmarked_inputs`（无 token 输入上 `InP = InNP`，不存在
  P/NP 分离见证）。这不是经典复杂度分离定理，而是“现有四公理下无标记输入没有
  非确定性语义力量”的精确表述。
* 因此本文件**没有**证明经典 `P ≠ NP`（那是 `{0,1}*` 上的命题），也**没有**否定 MP 的
  `P_atm ≠ NP_atm`：后者是显式 `CBTM`/`NTM2` 在 F4 对齐域上的 DTM/NTM 类分离（见证输入
  含 α 标记）；本文件讨论 `List Bool` 上的四公理 `QC.Machine`，并给出“无 token 输入上
  非确定性没有语义力量”的精确表述。若要**在本模型**内表达经典 NP 的“无标记猜测”，
  必须扩展模型：(a) 允许在数据符号上分支（去掉 `quiet`，见第 5 级 `MachineFree`），或
  (b) 允许机器创建 token（去掉 `project` / 打破 `im_step_mono`）；二者都是**模型扩展**，
  不是现有四公理定理的推论。第 5 级的 `MachineFree` 正是按 (a) 给出的最小扩展提案。
* `P_eq_NP_unmarked` 只针对本文件定义的、**只从无 token 的经典编码输入出发**的类
  （`PTime.InPUniform` 与 `InNP`）；它不是经典 `P = NP` 的证明，也不是
  `Mp.P_atm = Mp.NP_atm` 的证明或反证——MP 的 NP 侧是显式 NTM2 分支（其见证输入含 α
  标记），而本文件 `InNP` 只允许四公理 `QC.Machine` 从经典输入出发。它是“无标记输入上
  非确定性没有语义力量”的机检表述。带 token 的初始格局（如 `ShorKappa.oneCfg`）
  不在这些类中。

## 实现说明

* 只依赖工程已有的 `QC.AlphaBridge`、`QC.KappaRelative`、`QC.PTime`（从而
  `QC.CBTM`、`QC.Decision`、`QC.Kappa`、`QC.CBTMPoly`），不引入新公理；
* **为什么用相对 κ**：全局 `Kappa.KappaLe M 0` 在四公理下对任何机器恒空
  （`KappaEncoding.not_kappaLe_zero`），故第 3 级使用相对全称定义
  `KappaRelative.KappaLeFrom`；`KappaRelative.kappaLeFrom_zero_iff` 给出 0 层的精确刻画；
* 与 `AlphaAlgebra.deterministic_stays_rational`、`AlphaAlgebra.kappaZero_read_classical`、
  `AlphaAlgebra.token_requires_input` 相容：它们分别给出无 token 初始下的 `ℚ` 封闭、
  头部读数的经典性与 token 单调；本文件进一步把“分支/猜测”的源头追溯到输入 token，
  并给出配置层与语言类层的推论；
* 不使用 `sorry`/`admit`/自造 `axiom`/`native_decide`；
* 只创建 `QC/InputMarked.lean`，不修改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit；
* 文件末尾 `#print axioms` 给出审计（部分涉及 `∃ n, token` 的定理使用标准公理
  `Classical.choice`，未引入任何非标准公理）。
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace QC
namespace InputMarked

open Decision

/-! ## 第 1 级：分支 ⇔ 读 token -/

/-- **第 1 级（`branch_implies_read_token`）**：若格局 `c` 存在两个相异后继，
则当前读到的符号虚部为 `true`。

证明用 `Machine.quiet` 反证：若读到的是数据符号（`im = false`），`quiet` 强制后继唯一，
与两个相异后继矛盾。 -/
theorem branch_implies_read_token (M : Machine) (c : Config)
    (h : ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) :
    (Read c).im = true := by
  cases him : (Read c).im with
  | true => rfl
  | false =>
      obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := h
      exact absurd (M.quiet c him c₁ c₂ h₁ h₂) hne

/-- **第 1 级（`read_data_unique`）**：读到数据符号（`im = false`）时后继唯一。
这是 `Machine.quiet` 公理的直接引用。 -/
theorem read_data_unique {M : Machine} {c c₁ c₂ : Config}
    (him : (Read c).im = false) (h₁ : M.next c c₁) (h₂ : M.next c c₂) :
    c₁ = c₂ :=
  M.quiet c him c₁ c₂ h₁ h₂

/-- **第 1 级（`read_token_branch`）**：读到 token（`im = true`）时必分裂为两个相异后继。
这是 `Machine.trigger` 公理的直接引用。 -/
theorem read_token_branch {M : Machine} {c : Config} (h : (Read c).im = true) :
    ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂ :=
  M.trigger c h

/-- **第 1 级（`branch_iff_read_token`）**：分支与读到 token 等价。 -/
theorem branch_iff_read_token (M : Machine) (c : Config) :
    (∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) ↔ (Read c).im = true :=
  ⟨branch_implies_read_token M c, fun h => read_token_branch (M := M) (c := c) h⟩

/-! ## 第 2 级：token 只来自输入 -/

/-- **第 2 级（`token_reachable_from_input`）**：可达格局某格位带 token，
则初始格局同一格位早已带 token。

对 `Reach` 归纳，每一步用 `AlphaBridge.im_step_mono`（方向是“一步后 → 一步前”）：
token 只能被毁灭，不能被创造。 -/
theorem token_reachable_from_input {M : Machine} {c₀ c : Config}
    (hr : Reach M.next c₀ c) (n : Nat) :
    (c.tape n).im = true → (c₀.tape n).im = true := by
  induction hr with
  | refl => exact id
  | tail _ hstep ih => exact fun h => ih (AlphaBridge.im_step_mono hstep n h)

/-- **第 2 级（`branch_requires_initial_token`，一般初始格局）**：若从 `c₀` 可达的
格局 `c` 发生分支，则 `c₀` 必含 token。 -/
theorem branch_requires_initial_token {M : Machine} {c₀ c : Config}
    (hr : Reach M.next c₀ c)
    (hb : ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) :
    ∃ n : Nat, (c₀.tape n).im = true := by
  have hread : (Read c).im = true := branch_implies_read_token M c hb
  exact ⟨c.head, token_reachable_from_input hr c.head hread⟩

/-- **第 2 级（`branch_implies_input_token`）**：从经典编码输入 `Decision.start w` 可达的
格局若发生分支，则输入带某格位曾有 token。

注意：由 `Decision.encode_im_false`，结论 `∃ n, ((Decision.start w).tape n).im = true`
实际上恒假，故此定理的精确内容是：**经典编码输入上不存在分支**（见
`no_branchStep_from_start` 与第 3 级）。 -/
theorem branch_implies_input_token (M : Machine) (w : Word) (c : Config)
    (hr : Reach M.next (Decision.start w) c)
    (hb : ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) :
    ∃ n : Nat, ((Decision.start w).tape n).im = true := by
  have hread : (Read c).im = true := branch_implies_read_token M c hb
  exact ⟨c.head, token_reachable_from_input hr c.head hread⟩

/-- **第 2 级（`no_token_reachable_of_start`）**：从经典编码输入 `Decision.start w`
可达的任何格局整条带无 token（token 只减不增）。 -/
theorem no_token_reachable_of_start (M : Machine) (w : Word) {c : Config}
    (hr : Reach M.next (Decision.start w) c) : NoImag c.tape :=
  Decision.reach_noImag_start M w hr

/-! ## 第 3 级：无 token 输入 ⇒ 确定性运行 -/

/-- **第 3 级（`noImag_start_reach`）**：无 token 的初始带沿 `Reach` 保持无 token。 -/
theorem noImag_start_reach (M : Machine) (w : Word) {c : Config}
    (hno : NoImag (Decision.start w).tape)
    (hr : Reach M.next (Decision.start w) c) : NoImag c.tape :=
  AlphaBridge.noImag_reach_of_noImag hr hno

/-- 无 token 初始下，任意可达格局读到的符号虚部为 `false`。 -/
theorem noImag_read_false (M : Machine) (w : Word) {c : Config}
    (hno : NoImag (Decision.start w).tape)
    (hr : Reach M.next (Decision.start w) c) : (Read c).im = false :=
  noImag_start_reach M w hno hr c.head

/-- **第 3 级（`noImag_no_trigger`）**：无 token 初始下，任意可达格局都不满足
`(Read c).im = true`（不是分支触发点）。 -/
theorem noImag_no_trigger (M : Machine) (w : Word) {c : Config}
    (hno : NoImag (Decision.start w).tape)
    (hr : Reach M.next (Decision.start w) c) : ¬ (Read c).im = true := by
  rw [noImag_read_false M w hno hr]
  decide

/-- 一般初始格局版本：无 token 初始格局上，任意可达格局都不满足 `(Read c).im = true`。 -/
theorem noImag_no_trigger_general {M : Machine} {c₀ c : Config}
    (hno : NoImag c₀.tape) (hr : Reach M.next c₀ c) : ¬ (Read c).im = true := by
  have hf : (Read c).im = false := (AlphaBridge.noImag_reach_of_noImag hr hno) c.head
  rw [hf]
  decide

/-- **第 3 级（`noImag_reach_unique`）**：在 `NoImag (Decision.start w).tape` 下，
任意可达格局 `c` 的后继唯一。 -/
theorem noImag_reach_unique (M : Machine) (w : Word) {c : Config}
    (hno : NoImag (Decision.start w).tape)
    (hr : Reach M.next (Decision.start w) c)
    {c₁ c₂ : Config} (h₁ : M.next c c₁) (h₂ : M.next c c₂) : c₁ = c₂ :=
  M.quiet c (noImag_read_false M w hno hr) c₁ c₂ h₁ h₂

/-- 一般初始格局版本：初始带无 token ⇒ 任意可达格局后继唯一。 -/
theorem noImag_reach_unique_general {M : Machine} {c₀ c : Config}
    (hno : NoImag c₀.tape) (hr : Reach M.next c₀ c)
    {c₁ c₂ : Config} (h₁ : M.next c c₁) (h₂ : M.next c c₂) : c₁ = c₂ :=
  M.quiet c (AlphaBridge.noImag_reach_of_noImag hr hno c.head) c₁ c₂ h₁ h₂

/-- **第 3 级（`noImag_no_branchStep`）**：无 token 初始下，可达路径上不存在分支步
（即不存在选择步 `Kappa.BranchStep`）。 -/
theorem noImag_no_branchStep (M : Machine) (w : Word) {c c' : Config}
    (hno : NoImag (Decision.start w).tape)
    (hr : Reach M.next (Decision.start w) c) : ¬ Kappa.BranchStep M c c' := by
  rintro ⟨_, him⟩
  exact noImag_no_trigger M w hno hr him

/-- 一般初始格局版本：无 token 初始格局上，可达路径上不存在分支步。 -/
theorem noImag_no_branchStep_general {M : Machine} {c₀ c c' : Config}
    (hno : NoImag c₀.tape) (hr : Reach M.next c₀ c) : ¬ Kappa.BranchStep M c c' := by
  rintro ⟨_, him⟩
  exact noImag_no_trigger_general hno hr him

/-- **与 `KappaRelative.kappaLeFrom_zero_iff` 的衔接**：无 token 初始格局满足该等价
的右侧条件——每个可达格局的每一步都读到 `im = false`。 -/
theorem noImag_kappaLeFrom_zero_iff_rhs (M : Machine) (w : Word)
    (hno : NoImag (Decision.start w).tape) :
    ∀ c, Reach M.next (Decision.start w) c → ∀ c', M.next c c' → (Read c).im = false := by
  intro c hr _c' _hnext
  exact noImag_read_false M w hno hr

/-- **第 3 级（`noImag_kappaLeFrom_zero`）**：无 token 初始下相对全称 κ 界为 `0`
（由 `KappaRelative.kappaLeFrom_zero_iff` 的右侧条件直接得到）。 -/
theorem noImag_kappaLeFrom_zero (M : Machine) (w : Word)
    (hno : NoImag (Decision.start w).tape) :
    KappaRelative.KappaLeFrom M (Decision.start w) 0 :=
  (KappaRelative.kappaLeFrom_zero_iff M (Decision.start w)).mpr
    (noImag_kappaLeFrom_zero_iff_rhs M w hno)

/-- 一般初始格局版本：无 token 初始格局上相对全称 κ 界为 `0`。 -/
theorem noImag_kappaLeFrom_zero_general {M : Machine} {c₀ : Config}
    (hno : NoImag c₀.tape) : KappaRelative.KappaLeFrom M c₀ 0 := by
  refine (KappaRelative.kappaLeFrom_zero_iff M c₀).mpr ?_
  intro c hr _c' _hnext
  exact (AlphaBridge.noImag_reach_of_noImag hr hno) c.head

/-- **第 3 级（`noImag_run_kappa_zero`）**：无 token 初始下，任意精确计数 run 的
κ-选择步数为 `0`；等价地，`KappaRelative.KappaLeFrom M (Decision.start w) 0` 成立。 -/
theorem noImag_run_kappa_zero (M : Machine) (w : Word)
    (hno : NoImag (Decision.start w).tape) :
    KappaRelative.KappaLeFrom M (Decision.start w) 0 ∧
      (∀ (c : Config) (n : Nat),
        KappaRelative.RunsExact M (Decision.start w) n c → n = 0) := by
  have hk := noImag_kappaLeFrom_zero M w hno
  refine ⟨hk, ?_⟩
  intro c n hrun
  exact Nat.le_zero.mp (hk c n hrun)

/-- 一般初始格局版本：无 token 初始格局上任意精确计数 run 的分支步数为 `0`。 -/
theorem noImag_run_kappa_zero_general {M : Machine} {c₀ : Config}
    (hno : NoImag c₀.tape) :
    KappaRelative.KappaLeFrom M c₀ 0 ∧
      (∀ (c : Config) (n : Nat),
        KappaRelative.RunsExact M c₀ n c → n = 0) := by
  have hk := noImag_kappaLeFrom_zero_general (M := M) hno
  refine ⟨hk, ?_⟩
  intro c n hrun
  exact Nat.le_zero.mp (hk c n hrun)

/-! ## 第 4 级：打包与推论 -/

/-- **两个不同停机终点** `TwoOutcomes M c₀`：从同一初始格局 `c₀` 出发，既可到达停机
格局 `c₁`，又可到达相异停机格局 `c₂`。这是“非确定性猜测改变结果”的最小语义见证：
若所有路径都停在同一格局，猜测就不产生任何可观察差异。 -/
def TwoOutcomes (M : Machine) (c₀ : Config) : Prop :=
  ∃ c₁ c₂ : Config,
    Reach M.next c₀ c₁ ∧ Reach M.next c₀ c₂ ∧
      Decision.Halted M c₁ ∧ Decision.Halted M c₂ ∧ c₁ ≠ c₂

/-- **接受/拒绝歧义**：同一初始格局既可到达接受停机格局，又可到达拒绝停机格局
（即 `Decision.AcceptsFrom` 与 `Decision.RejectsFrom` 同时成立）。 -/
def AcceptRejectAmbiguity (M : Machine) (F : Config → Prop) (c₀ : Config) : Prop :=
  Decision.AcceptsFrom M F c₀ ∧ Decision.RejectsFrom M F c₀

/-- `NoImag` 的等价“无 token”表述：整条带没有 `im = true` 的格位。 -/
theorem noImag_iff_no_token (t : Tape) : NoImag t ↔ ¬ ∃ n : Nat, (t n).im = true := by
  constructor
  · intro h ⟨n, hn⟩
    have hf : (t n).im = false := h n
    rw [hf] at hn
    exact absurd hn (by decide)
  · intro h n
    cases hb : (t n).im with
    | false => rfl
    | true => exact absurd ⟨n, hb⟩ h

/-- 无 token 初始格局上不可能出现两个不同停机终点：无 token ⇒ 可达格局仍无 token、
后继唯一；两条 run 的停机终点只能是同一个（`Decision.halted_endpoint_unique`）。 -/
theorem no_twoOutcomes_of_noImag {M : Machine} {c₀ : Config} (hno : NoImag c₀.tape) :
    ¬ TwoOutcomes M c₀ := by
  rintro ⟨c₁, c₂, hr₁, hr₂, hh₁, hh₂, hne⟩
  have hcanon : KappaCanon.Canon M c₀ 0 := by
    refine (KappaRelative.kappaLeFrom_zero_iff M c₀).mpr ?_
    intro c hr _c' _hnext
    exact (AlphaBridge.noImag_reach_of_noImag hr hno) c.head
  exact hne (Decision.halted_endpoint_unique hcanon hr₁ hh₁ hr₂ hh₂)

/-- 无 token 初始格局上不可能出现接受/拒绝歧义：接受与拒绝的停机终点只能相同，
而同一终点不能既满足 `F` 又满足 `¬F`。 -/
theorem no_acceptRejectAmbiguity_of_noImag {M : Machine} {F : Config → Prop}
    {c₀ : Config} (hno : NoImag c₀.tape) : ¬ AcceptRejectAmbiguity M F c₀ := by
  intro h
  unfold AcceptRejectAmbiguity at h
  obtain ⟨⟨c₁, hr₁, hh₁, hF⟩, ⟨c₂, hr₂, hh₂, hnF⟩⟩ := h
  have hcanon : KappaCanon.Canon M c₀ 0 := by
    refine (KappaRelative.kappaLeFrom_zero_iff M c₀).mpr ?_
    intro c hr _c' _hnext
    exact (AlphaBridge.noImag_reach_of_noImag hr hno) c.head
  have heq : c₁ = c₂ := Decision.halted_endpoint_unique hcanon hr₁ hh₁ hr₂ hh₂
  rw [heq] at hF
  exact hnF hF

/-- **第 4 级（`twoOutcomes_requires_marked_input`）**：若从 `c₀` 出发存在两个不同停机
终点（猜测改变结果），则 `c₀` 必含 token。 -/
theorem twoOutcomes_requires_marked_input {M : Machine} {c₀ : Config}
    (h : TwoOutcomes M c₀) : ∃ n : Nat, (c₀.tape n).im = true := by
  by_contra hnot
  exact no_twoOutcomes_of_noImag ((noImag_iff_no_token c₀.tape).mpr hnot) h

/-- **第 4 级（`acceptRejectAmbiguity_requires_marked_input`）**：若从 `c₀` 出发既可接受
又可拒绝（接受/拒绝歧义），则 `c₀` 必含 token。 -/
theorem acceptRejectAmbiguity_requires_marked_input {M : Machine} {F : Config → Prop}
    {c₀ : Config} (h : AcceptRejectAmbiguity M F c₀) :
    ∃ n : Nat, (c₀.tape n).im = true := by
  by_contra hnot
  exact no_acceptRejectAmbiguity_of_noImag ((noImag_iff_no_token c₀.tape).mpr hnot) h

/-- **第 4 级（`branch_step_requires_initial_token`）**：若从 `c₀` 可达的某步是分支步
（读到 token 的一步），则 `c₀` 必含 token。 -/
theorem branch_step_requires_initial_token {M : Machine} {c₀ c c' : Config}
    (hr : Reach M.next c₀ c) (hb : Kappa.BranchStep M c c') :
    ∃ n : Nat, (c₀.tape n).im = true :=
  ⟨c.head, token_reachable_from_input hr c.head hb.2⟩

/-- **第 4 级（`accepting_branch_requires_marked_input`）**：若从 `c₀` 出发存在接受路径，
且可达路径上使用了分支步，则 `c₀` 必含 token。

这是“从无 token 输入出发的接受路径需要分支 ⇒ 输入含 token”的直接形式
（分支步不要求与接受终点在同一条 run 上；条件比任务书更弱，故结论更强）。 -/
theorem accepting_branch_requires_marked_input {M : Machine} {F : Config → Prop}
    {c₀ : Config} (_hacc : Decision.AcceptsFrom M F c₀)
    (hbranch : ∃ c c' : Config, Reach M.next c₀ c ∧ Kappa.BranchStep M c c') :
    ∃ n : Nat, (c₀.tape n).im = true := by
  obtain ⟨c, c', hr, hb⟩ := hbranch
  exact branch_step_requires_initial_token hr hb

/-- 经典编码输入上不存在可达的分支步。 -/
theorem no_branchStep_from_start (M : Machine) (w : Word) {c c' : Config}
    (hr : Reach M.next (Decision.start w) c) : ¬ Kappa.BranchStep M c c' := by
  intro hb
  have htok : ((Decision.start w).tape c.head).im = true :=
    token_reachable_from_input hr c.head hb.2
  have hfalse : ((Decision.start w).tape c.head).im = false :=
    Decision.encode_im_false w c.head
  rw [hfalse] at htok
  exact absurd htok (by decide)

/-- 经典编码输入上不存在两个不同停机终点。 -/
theorem no_twoOutcomes_from_start (M : Machine) (w : Word) :
    ¬ TwoOutcomes M (Decision.start w) :=
  no_twoOutcomes_of_noImag (Decision.start_noImag w)

/-- 经典编码输入上不存在接受/拒绝歧义。 -/
theorem no_acceptRejectAmbiguity_from_start (M : Machine) (F : Config → Prop) (w : Word) :
    ¬ AcceptRejectAmbiguity M F (Decision.start w) :=
  no_acceptRejectAmbiguity_of_noImag (Decision.start_noImag w)

/-- **第 4 级（主定理 `separation_requires_marked_input`）**：下列任一种“无标记猜测”
见证都强制初始输入含 token：

1. 两个不同停机终点（`TwoOutcomes`）；
2. 接受/拒绝歧义（`AcceptRejectAmbiguity`）；
3. 可达路径上使用了一次分支步（`Kappa.BranchStep`）。

等价地：无 token 的初始格局上不存在任何一种见证。对经典编码输入
`Decision.start w`，由 `Decision.encode_im_false`，这些见证均不存在
（`no_unmarked_guessing_from_start`）。

注意：本定理不声称“有 token 就能分离 P/NP”，只给出必要条件：
**没有输入标记，非确定性没有任何语义力量**。 -/
theorem separation_requires_marked_input :
    (∀ (M : Machine) (c₀ : Config),
      TwoOutcomes M c₀ → ∃ n : Nat, (c₀.tape n).im = true) ∧
      (∀ (M : Machine) (F : Config → Prop) (c₀ : Config),
        AcceptRejectAmbiguity M F c₀ → ∃ n : Nat, (c₀.tape n).im = true) ∧
      (∀ (M : Machine) (c₀ c c' : Config),
        Reach M.next c₀ c → Kappa.BranchStep M c c' →
          ∃ n : Nat, (c₀.tape n).im = true) :=
  ⟨fun _ _ h => twoOutcomes_requires_marked_input h,
    fun _ _ _ h => acceptRejectAmbiguity_requires_marked_input h,
    fun _ _ _ _ hr hb => branch_step_requires_initial_token hr hb⟩

/-- 第 4 级（经典输入上的推论）：从 `Decision.start w` 出发，不存在任何“无标记猜测”
见证。 -/
theorem no_unmarked_guessing_from_start (M : Machine) (w : Word) :
    ¬ TwoOutcomes M (Decision.start w) ∧
      (∀ F : Config → Prop, ¬ AcceptRejectAmbiguity M F (Decision.start w)) ∧
      (∀ c c' : Config,
        Reach M.next (Decision.start w) c → ¬ Kappa.BranchStep M c c') :=
  ⟨no_twoOutcomes_from_start M w,
    fun F => no_acceptRejectAmbiguity_from_start M F w,
    fun _ _ hr => no_branchStep_from_start M w hr⟩

/-- **第 4 级（打包结构 `InputMarkedNondeterminism`）**：一台机器的非确定性完全由
输入带上的 token 标记。字段依次是：

* (i) 分支 ⇒ 读 token；token ⇒ 输入曾有 token；
* (ii) 无 token 输入 ⇒ 无分支、无选择步、后继唯一、无 token；
* (iii) 无 token 输入 ⇒ 相对 κ = 0（无选择步）。 -/
structure InputMarkedNondeterminism (M : Machine) : Prop where
  branch_implies_read_token : ∀ (c : Config),
    (∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) → (Read c).im = true
  token_reachable_from_input : ∀ (c₀ c : Config) (n : Nat),
    Reach M.next c₀ c → (c.tape n).im = true → (c₀.tape n).im = true
  branch_requires_initial_token : ∀ (c₀ c : Config),
    Reach M.next c₀ c →
      (∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) →
        ∃ n : Nat, (c₀.tape n).im = true
  token_free_unique : ∀ (w : Word) (c : Config),
    Reach M.next (Decision.start w) c →
      ∀ c₁ c₂ : Config, M.next c c₁ → M.next c c₂ → c₁ = c₂
  token_free_no_branch : ∀ (w : Word) (c : Config),
    Reach M.next (Decision.start w) c →
      ¬ ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂
  token_free_no_branchStep : ∀ (w : Word) (c c' : Config),
    Reach M.next (Decision.start w) c → ¬ Kappa.BranchStep M c c'
  token_free_no_token : ∀ (w : Word) (c : Config),
    Reach M.next (Decision.start w) c → NoImag c.tape
  token_free_kappa_zero : ∀ (w : Word),
    KappaRelative.KappaLeFrom M (Decision.start w) 0

/-- **第 4 级（`input_marked_nondeterminism`）**：对任意机器，上述打包成立。 -/
theorem input_marked_nondeterminism (M : Machine) : InputMarkedNondeterminism M where
  branch_implies_read_token := fun c h => branch_implies_read_token M c h
  token_reachable_from_input := fun c₀ c n hr h => token_reachable_from_input hr n h
  branch_requires_initial_token := fun c₀ c hr h => branch_requires_initial_token hr h
  token_free_unique := fun w c hr c₁ c₂ h₁ h₂ =>
    noImag_reach_unique M w (Decision.start_noImag w) hr h₁ h₂
  token_free_no_branch := fun w c hr => by
    rintro ⟨c₁, c₂, h₁, h₂, hne⟩
    exact hne (noImag_reach_unique M w (Decision.start_noImag w) hr h₁ h₂)
  token_free_no_branchStep := fun w c c' hr =>
    noImag_no_branchStep M w (Decision.start_noImag w) hr
  token_free_no_token := fun w c hr =>
    noImag_start_reach M w (Decision.start_noImag w) hr
  token_free_kappa_zero := fun w =>
    noImag_kappaLeFrom_zero M w (Decision.start_noImag w)

/-! ### 类级推论：无 token 输入上 NP 型存在接受 = 确定性判定 -/

/-- 本模型（只从无 token 的经典编码输入 `start w` 出发）的 P 型语言类：
工程已有的统一 P 类 `PTime.InPUniform`。 -/
abbrev InP (L : Word → Prop) : Prop := PTime.InPUniform L

/-- 本模型（只从无 token 的经典编码输入 `start w` 出发）的 NP 型语言类：
存在机器 `M`、接受谓词 `F` 与统一多项式时间界 `p`，使 `w ∈ L` 当且仅当存在一条
从 `start w` 到达接受停机格局的 run。 -/
def InNP (L : Word → Prop) : Prop :=
  ∃ (M : Machine) (F : Config → Prop) (p : Nat → Nat),
    CBTMPoly.IsPolynomial p ∧
      (∀ w : Word, CBTMPoly.TimeBoundedFrom M (Decision.start w) (p w.length)) ∧
        (∀ w : Word, L w ↔ ∃ c : Config,
          Reach M.next (Decision.start w) c ∧ Decision.Halted M c ∧ F c)

/-- **第 4 级（类级主定理 `P_eq_NP_unmarked`）**：在本模型的无 token 经典输入上，
P 型 `InP`（=`PTime.InPUniform`）与 NP 型存在接受 `InNP` 相等。

证明要点：

* `InP → InNP`：P 的 `DecidesLang` 给出接受路径，而拒绝路径与接受路径不能并存
  （`Decision.accepts_rejects_not_both_start`），故“存在接受路径”恰等于 `L w`；
* `InNP → InP`：统一时间界给出全输入停机（`PTime.haltsFrom_of_timeBounded`）；
  对 `¬L w`，任一停机终点都不接受（否则 `InNP` 的 `↔` 会给出 `L w`），故 `DecidesLang`；
  确定性在输入格局上自动成立（`Decision.deterministicFrom_start`）。 -/
theorem P_eq_NP_unmarked (L : Word → Prop) : InP L ↔ InNP L := by
  constructor
  · rintro ⟨M, F, p, hp, hU, _hPOn, hdec⟩
    refine ⟨M, F, p, hp, hU, ?_⟩
    intro w
    constructor
    · intro hw
      obtain ⟨c, hr, hh, hF⟩ := hdec.1 w hw
      exact ⟨c, hr, hh, hF⟩
    · rintro ⟨c, hr, hh, hF⟩
      by_contra hnot
      obtain ⟨c', hr', hh', hnF⟩ := hdec.2 w hnot
      exact Decision.accepts_rejects_not_both_start M F w
        ⟨⟨c, hr, hh, hF⟩, ⟨c', hr', hh', hnF⟩⟩
  · rintro ⟨M, F, p, hp, hU, hNP⟩
    have hHalt : ∀ w : Word, Decision.HaltsFrom M (Decision.start w) :=
      fun w => PTime.haltsFrom_of_timeBounded M (p w.length) (Decision.start w) (hU w)
    have hdec : Decision.DecidesLang M F L := by
      constructor
      · intro w hw
        obtain ⟨c, hr, hh, hF⟩ := (hNP w).mp hw
        exact ⟨c, hr, hh, hF⟩
      · intro w hw
        obtain ⟨c, hr, hh⟩ := hHalt w
        refine ⟨c, hr, hh, ?_⟩
        intro hF
        exact hw ((hNP w).mpr ⟨c, hr, hh, hF⟩)
    exact ⟨M, F, p, hp, hU, fun w => PTime.isPOn_of_uniformTime hp hU w, hdec⟩

/-- `InNP` 蕴含 `InP`（`P_eq_NP_unmarked` 的 `mpr` 方向）。 -/
theorem InNP_to_InP {L : Word → Prop} (h : InNP L) : InP L :=
  (P_eq_NP_unmarked L).mpr h

/-- `InP` 蕴含 `InNP`（`P_eq_NP_unmarked` 的 `mp` 方向）。 -/
theorem InP_to_InNP {L : Word → Prop} (h : InP L) : InNP L :=
  (P_eq_NP_unmarked L).mp h

/-- **第 4 级（分离不可能，类级）**：在本模型的无 token 经典输入上，不存在
`InNP` 但不在 `InP` 的语言——即不存在由无 token 输入出发的 P/NP 分离见证。 -/
theorem no_PNP_separation_from_unmarked_inputs :
    ¬ ∃ L : Word → Prop, InNP L ∧ ¬ InP L := by
  rintro ⟨L, hNP, hP⟩
  exact hP ((P_eq_NP_unmarked L).mpr hNP)

/-! ## 第 5 级（可选）：加“无标记分支”的模型扩展提案

现有四公理模型中，经典 NP 的“无标记猜测”不可表达：`quiet` 禁止数据符号上的分支，
`project`/`im_step_mono` 禁止创建 token。本节的扩展提案**只去掉 `quiet`**，保留另外三条
公理，并给出一个具体的扩展机器说明：此时 `noImag_reach_unique`（从而
`noImag_run_kappa_zero` 的“后继唯一”部分）不再可证。

注意：旧 `Kappa.BranchStep` 要求读到 token（`im = true`），而数据符号上的分支读到
`im = false`。所以只去掉 `quiet` 还不足以让旧 κ 计数“无标记猜测”；需要同时把选择步
换成下面的 `FreeBranchStep`（或引入额外的分支维）。这正是“模型扩展而非现有定理推论”
的具体含义。 -/

/-- 去掉 `quiet` 公理的扩展模型 `MachineFree`：保留 `trigger`/`frame`/`project`，
允许在数据符号（`im = false`）上出现多个后继。

与 `Machine` 的唯一区别是 `quiet` 被移除：读到数据符号不再强制后继唯一。 -/
structure MachineFree where
  next : Config → Config → Prop
  trigger : ∀ c, (Read c).im = true → ∃ c₁ c₂, next c c₁ ∧ next c c₂ ∧ c₁ ≠ c₂
  frame : ∀ c c', next c c' → ∀ n, n ≠ c.head → c'.tape n = c.tape n
  project : ∀ c c', next c c' → (Read c).im = false → (c'.tape c.head).im = false

/-- 每台四公理机器都是去掉 `quiet` 后的 `MachineFree`（扩展是保守的）。 -/
def Machine.toMachineFree (M : Machine) : MachineFree where
  next := M.next
  trigger := M.trigger
  frame := M.frame
  project := M.project

/-- 数据分支的第一个后继：在读写头格位写回 `⟨0, false⟩`。 -/
def freeSucc0 (c : Config) : Config :=
  { tape := Function.update c.tape c.head ⟨0, false⟩, head := c.head, state := c.state }

/-- 数据分支的第二个后继：在读写头格位写回 `⟨1, false⟩`。 -/
def freeSucc1 (c : Config) : Config :=
  { tape := Function.update c.tape c.head ⟨1, false⟩, head := c.head, state := c.state }

/-- 两个数据分支后继相异（写回的实部 `0` 与 `1` 不同）。 -/
theorem freeSucc0_ne_freeSucc1 (c : Config) : freeSucc0 c ≠ freeSucc1 c := by
  intro heq
  have hre := congrArg (fun x : Config => (x.tape c.head).re) heq
  simp [freeSucc0, freeSucc1, Function.update_self] at hre

/-- “在数据符号上分支”的后继关系：任何格局都有两个数据分支后继
（写回符号虚部为 `false`，故满足 `project`；只改读写头格位，故满足 `frame`）。 -/
def freeNext (c c' : Config) : Prop :=
  c' = freeSucc0 c ∨ c' = freeSucc1 c

/-- 示例扩展机器：满足 `trigger`/`frame`/`project`，但违反 `quiet`。 -/
def freeMachine : MachineFree where
  next := freeNext
  trigger := by
    intro c _
    exact ⟨freeSucc0 c, freeSucc1 c, Or.inl rfl, Or.inr rfl, freeSucc0_ne_freeSucc1 c⟩
  frame := by
    intro c c' hc n hn
    rcases hc with rfl | rfl
    · change (Function.update c.tape c.head ⟨0, false⟩) n = c.tape n
      exact Function.update_of_ne hn _ _
    · change (Function.update c.tape c.head ⟨1, false⟩) n = c.tape n
      exact Function.update_of_ne hn _ _
  project := by
    intro c c' hc _him
    rcases hc with rfl | rfl
    · change (Function.update c.tape c.head ⟨0, false⟩ c.head).im = false
      simp [Function.update_self]
    · change (Function.update c.tape c.head ⟨1, false⟩ c.head).im = false
      simp [Function.update_self]

/-- **第 5 级（关键反例）**：在无 token 的经典输入 `Decision.start w` 上，扩展机器
`freeMachine` 已经有两个相异后继（数据符号上的无标记分支）。 -/
theorem freeMachine_start_branch (w : Word) :
    ∃ c₁ c₂ : Config,
      freeMachine.next (Decision.start w) c₁ ∧
        freeMachine.next (Decision.start w) c₂ ∧ c₁ ≠ c₂ :=
  ⟨freeSucc0 (Decision.start w), freeSucc1 (Decision.start w),
    Or.inl rfl, Or.inr rfl, freeSucc0_ne_freeSucc1 (Decision.start w)⟩

/-- 扩展机器违反 `quiet`：无 token 数据符号上也有两个相异后继。 -/
theorem freeMachine_not_quiet :
    ¬ (∀ c : Config, (Read c).im = false → ∀ c₁ c₂ : Config,
        freeMachine.next c c₁ → freeMachine.next c c₂ → c₁ = c₂) := by
  intro hquiet
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := freeMachine_start_branch []
  exact hne (hquiet (Decision.start ([] : Word)) (Decision.start_read_im_false ([] : Word))
    c₁ c₂ h₁ h₂)

/-- **第 5 级（`noImag_run_kappa_zero` 不再可证）**：在扩展模型中，“无 token 输入上
任意可达格局后继唯一”这一陈述为假。因此第 3 级的 `noImag_reach_unique` 及其
κ = 0 证明不能搬到 `MachineFree`。 -/
theorem noImag_reach_unique_fails_without_quiet :
    ¬ (∀ (M : MachineFree) (w : Word) (c : Config),
        Reach M.next (Decision.start w) c →
          ∀ c₁ c₂ : Config, M.next c c₁ → M.next c c₂ → c₁ = c₂) := by
  intro h
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := freeMachine_start_branch []
  exact hne (h freeMachine ([] : Word) (Decision.start ([] : Word)) (Reach.refl _) c₁ c₂ h₁ h₂)

/-- 扩展模型中的分支步（不要求读到 token）：一步存在相异兄弟后继。

旧 `Kappa.BranchStep` 要求 `(Read c).im = true`，而数据符号上的分支读到 `im = false`；
要让 κ 计数“无标记猜测”，应把这个谓词作为选择步（或引入显式的分支维）。 -/
def FreeBranchStep (M : MachineFree) (c c' : Config) : Prop :=
  M.next c c' ∧ ∃ c'' : Config, M.next c c'' ∧ c'' ≠ c'

/-- 扩展机器在无 token 输入上已发生“无标记分支”：两个相异后继都是 `FreeBranchStep`。 -/
theorem freeMachine_start_freeBranchStep (w : Word) :
    ∃ c₁ c₂ : Config,
      FreeBranchStep freeMachine (Decision.start w) c₁ ∧
        FreeBranchStep freeMachine (Decision.start w) c₂ ∧ c₁ ≠ c₂ := by
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := freeMachine_start_branch w
  exact ⟨c₁, c₂, ⟨h₁, c₂, h₂, hne.symm⟩, ⟨h₂, c₁, h₁, hne⟩, hne⟩

/-! ## 公理审计 -/

#print axioms branch_implies_read_token
#print axioms read_data_unique
#print axioms read_token_branch
#print axioms branch_iff_read_token
#print axioms token_reachable_from_input
#print axioms branch_implies_input_token
#print axioms branch_requires_initial_token
#print axioms no_token_reachable_of_start
#print axioms noImag_start_reach
#print axioms noImag_no_trigger
#print axioms noImag_no_trigger_general
#print axioms noImag_reach_unique
#print axioms noImag_reach_unique_general
#print axioms noImag_no_branchStep
#print axioms noImag_no_branchStep_general
#print axioms noImag_kappaLeFrom_zero_iff_rhs
#print axioms noImag_kappaLeFrom_zero
#print axioms noImag_kappaLeFrom_zero_general
#print axioms noImag_run_kappa_zero
#print axioms noImag_run_kappa_zero_general
#print axioms noImag_iff_no_token
#print axioms no_twoOutcomes_of_noImag
#print axioms no_acceptRejectAmbiguity_of_noImag
#print axioms twoOutcomes_requires_marked_input
#print axioms acceptRejectAmbiguity_requires_marked_input
#print axioms branch_step_requires_initial_token
#print axioms accepting_branch_requires_marked_input
#print axioms no_branchStep_from_start
#print axioms no_twoOutcomes_from_start
#print axioms no_acceptRejectAmbiguity_from_start
#print axioms separation_requires_marked_input
#print axioms no_unmarked_guessing_from_start
#print axioms input_marked_nondeterminism
#print axioms P_eq_NP_unmarked
#print axioms InNP_to_InP
#print axioms InP_to_InNP
#print axioms no_PNP_separation_from_unmarked_inputs
#print axioms Machine.toMachineFree
#print axioms freeMachine
#print axioms freeMachine_start_branch
#print axioms freeMachine_not_quiet
#print axioms noImag_reach_unique_fails_without_quiet
#print axioms freeMachine_start_freeBranchStep

end InputMarked
end QC
