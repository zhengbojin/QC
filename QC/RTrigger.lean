/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.CBTM
import QC.KappaRelative
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log

/-!
# QC：`r` 元 trigger 公理的重建与元数不变性（`r` 元 κ 与 `log₂ r` 因子）

本文件把 `QC.CBTM` 的**二元**分支触发公理重建为 **`r` 元**版本（标签取 `ZMod r`，
`r ≥ 2` 时才有真正的 `r` 元分支），并机检：

> **"是否有选择"（`κ = 0` vs `κ ≥ 1`）与元数 `r` 无关，只差一个 `log₂ r` 因子。**

即：元数把分支计数乘上 `⌈log₂ r⌉`，但乘一个正因子不改变"是否为零"；"0 层 vs ≥1 层"
的鸿沟在任意元数下是同一个鸿沟。

## 与二元公理的关系（第 1 级）

`QC.CBTM` 的 `Machine` 用 `im : Bool` 标记符号，`trigger` 说"读到 `im = 1` 必须分裂为
**两个**相异后继"。本文件把 `Bool` 换成 `lab : ZMod r`：

* 标签 `0` = 经典（安静，不触发分支）；标签 `≠ 0` = 标记（触发 `r` 元分支）；
* 公理 1（`trigger`）：读到标记标签时**恰有 `r` 个互异后继**（存在枚举 `f : Fin r →
  RConfig`，单射且覆盖全部后继）——这是二元公理"恰有 2 个"的 `r` 元推广；
* 公理 2（`quiet`）：读到经典标签时后继唯一（与二元版相同）；
* 公理 3（`frame`）：只有读写头格位可能改变（与二元版相同）；
* 公理 4（`project`）：读到经典标签时写回经典标签（与二元版相同）。

**`r = 2` 退化回 `QC.Machine`**：`ZMod 2` 恰有两个元素，标签的"零/非零"就是二元虚部
`Bool`；`trigger` 的"恰 2 个"蕴含 `QC.Machine.trigger` 的"至少 2 个"。本文件机检了退化
的定量事实 `arityFactor_two : arityFactor 2 = 1`（一个二元分支步 = 一个 `r = 2` 元分支步）
与二元语义兼容性 `coarsen_trigger` / `coarsen_quiet`。`RMachine 2` 与 `QC.Machine` 之间
的**完整格局编码桥**未形式化（需要 `RConfig 2 ≃ QC.Config` 的显式双射与公理搬运），
如实标注为边界。

## 分级机检内容

**第 1 级（`r` 元机器）**：`RSymbol`（`re : ℚ`、`lab : ZMod r`）、`RTape`、`RConfig`、
`RRead`、`RMachine`（`hr : 0 < r` + 四公理）；以及 `RMachine.noMark_step` /
`noMark_reach` / `deterministic_of_classical`（"经典子机不产生标记"的 `r` 元版本）。

**第 2 级（`r` 元 κ）**：仿 `QC.KappaRelative`：
`RBranchStep`、`RQuietStep`、`RRunsExact`（精确分支计数 run）、`RLeFrom`（相对初始格局 +
全称 run 的 `r` 元 κ）。机检：

* `rLeFrom_zero_iff`：`RLeFrom M c₀ 0` ⟺ 从 `c₀` 可达的每个格局的每一步都读到标签 `0`；
* `rLeFrom_zero_det`：0 层机器从 `c₀` 可达的格局后继唯一；
* `rLeFrom_zero_no_branch`：0 层机器没有分支步；
* `rLeFrom_mono`、`rLeFrom_trans`、`rLeFrom_succ`（后继递归合成律）、
  `rLeFrom_of_lab_zero`、`rLeFrom_of_quietStep`、`rLeFrom_of_branchStep`；
* 基础投影 `reach_of_rrunsExact` / `rrunsExact_of_reach` / 尾部接续引理。

**第 3 级（`r` 次方根一次选择的实例）**：`oneRMachine (hr : 2 ≤ r)`：读到标记标签时恰
给出 `r` 个后继（第 `i` 个写回标签 `i.val`），读写头右移一格把选择点留在身后；机上验证
四公理。机检：

* `oneR_kappa_ge_one`：`¬ RLeFrom oneRMachine c₀ 0`（不是确定性机器）；
* `oneR_kappa_le_one`：`RLeFrom oneRMachine c₀ 1`（一次选择之后全确定性）；
* `oneR_kappa_eq_one`：`κ⃗_r(oneRMachine; c₀) = 1`。

**第 4 级（元数不变性，主定理）**：

* `arityFactor r := ⌈log₂ r⌉`（`Nat.clog 2 r`）及算术 `arityFactor_le_iff`、
  `le_two_pow_arityFactor`、`arityFactor_pos`、`arityFactor_two`、
  `arityFactor_mul_eq_zero`；
* `arity_factor`（计数关系）：一条有 `k` 个 `r` 元分支步的 run，在**二元分辨率**下恰需要
  `k * ⌈log₂ r⌉` 个二元分支步（`RRunsBin` 归纳关系；反向 `rruns_of_rrunsBin`）；
* `r_zero_iff_two_zero`（主定理）：`RLeFrom M c₀ 0 ↔ RBinLeFrom M c₀ 0`——0 层判定与
  元数无关（`⌈log₂ r⌉ > 0` 使 `k * ⌈log₂ r⌉ = 0 ↔ k = 0`）；
* `rLeFrom_iff_rBinLeFrom`：层数界 `k` 与二元分辨率界 `k * ⌈log₂ r⌉` 精确对应；
  `kappa_arity_invariance` 打包；
* `coarsen_trigger` / `coarsen_quiet`：标签经 `Bool` 粗化后恰是二元 trigger/quiet 语义；
* `r_zero_iff_two_zero_enc`（条件形式的**完整模拟**）：若存在逐转移无损的二元编码
  `BinaryEncoding`（编码保持读写头位置与"零/非零标签 ↔ 二元虚部"，且单步关系逐转移
  对应），则 `RLeFrom M c₀ 0 ↔ KappaRelative.KappaLeFrom E.machine (E.enc c₀) 0`，
  即与 `QC.KappaRelative` 框架中的"相对 0 层"判定完全一致。

## 与 `QC.RootGenerators` 的关系

`QC.RootGenerators` 机检了代数一侧：素数 `p` 的 `r` 次根 `α` 的全部共轭
`α, ζα, …, ζ^{r-1}α` 都是同一个极小多项式 `X^r - p` 的根，任何有有理系数的多项式都
**无法区分**它们（代数盲性）；并且该文件明确声明：**"读到标记符号 → 恰 r 个后继"这条
分支规则不在代数盲性的结论内，必须作为新的显式公理重建**（其"边界"第 3 条）。

本文件正是对这条公理的重建：`RMachine.trigger` 就是"读到标记标签 → 恰 `r` 个互异后继"的
`r` 元分支语义，而 `ZMod r` 标签把"经典/标记"与"哪一个共轭分支"分开（标签非零 ⇒ 分支
发生；具体标签值可承载分支身份）。于是"`r` 次根生成元的共轭不可区分"这一代数事实，在
计算模型一侧有了对应的 **`r` 元分支语义**：代数上不可区分 ⇔ 机器必须显式分裂为 `r` 路。
两者方向相反（代数说无法区分，公理说必须分裂），这正是 `RootGenerators` 所强调的
"代数盲性不蕴含经典分离"的机器侧对偶。

## 诚实边界（重要）

1. **元数只改 `log` 因子，不改"0 vs ≥1"的鸿沟。** 本文件机检的正是这一点：0 层判定在
   `r` 元与二元分辨率下相同（`r_zero_iff_two_zero`），一般层数界只差因子 `⌈log₂ r⌉`
   （`rLeFrom_iff_rBinLeFrom`）。元数**不**改变是否存在"必须选择"的计算。
2. **完整二元模拟未构造。** `QC.Machine` 的 `frame` 公理要求一个二元步只写一个格位，而
   一个 `r` 元步要写回一个 `r` 元符号；把 `r` 元符号无损编码进 `Bool` 标签需要
   `⌈log₂ r⌉ > 1` 个格位（`r ≥ 3`），因此完整模拟必须"时间膨胀"（一个 `r` 元步拆成多个
   二元步）。本文件给出条件形式 `r_zero_iff_two_zero_enc` 并说明所缺的唯一假设。
   也不排除逐转移无损编码在 `r ≥ 3` 时根本不存在（`frame` + `project` 迫使编码在非读写头
   格位上逐格作用，而 `Q × ZMod r → Q × Bool` 的逐格映射不可能单射）——这正是"必须
   时间膨胀"的实质原因。
3. **`RMachine 2 ≅ QC.Machine` 的格局编码桥未形式化**，仅机检 `arityFactor_two` 与二元
   语义兼容（`coarsen_trigger` / `coarsen_quiet`）。
4. **Boolean 层下界仍是公开问题。** `QC.RootGenerators`（边界第 2 条）与 `QC.BitKappa`
   已说明：代数盲性、计数/证书层的塌缩与经典分离是不同层面的事，不能互相借用结论。
   本文件只做 CBTM 分支语义层面的元数不变性，**不**声称任何 Boolean 层（P vs NP 型）
   下界，也不声称 `κ⃗ = 1` 与 `κ⃗ = 0` 的鸿沟在 Boolean 层可判定。

## 实现说明

* 依赖：`QC.CBTM`（`Reach`）、`QC.KappaRelative`（条件形式主定理的对照框架）、
  `Mathlib.Data.ZMod.Basic`（`ZMod`）、`Mathlib.Data.Nat.Log`（`Nat.clog`）。
* 无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；所有证明均已完成。
* 文件末尾 `#print axioms` 给出审计：主定理只依赖 Lean 核心公理（`propext`、
  `Quot.sound`，少数用到 `Classical.choice`），没有自造公理，见审计输出）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC
namespace RTrigger

variable {r : ℕ}

/-! ## 第 1 级：`r` 元符号、格局与机器 -/

/-- `r` 元符号：实部 `re : ℚ` 与标签 `lab : ZMod r`。

标签 `0` 是**经典**标签（不触发分支），非零标签是**标记**标签（触发 `r` 元分支）。
`r = 2` 时 `ZMod 2` 恰有两个元素，标签退化为 `QC.Symbol.im : Bool`（见文件头说明）。 -/
structure RSymbol (r : ℕ) where
  /-- 实部：经典信息 -/
  re : Q
  /-- 标签：`0` = 经典，非零 = 标记（`r` 元） -/
  lab : ZMod r

/-- `r` 元工作带：`ℕ → RSymbol r`。 -/
abbrev RTape (r : ℕ) := ℕ → RSymbol r

/-- `r` 元 CBTM 的一个格局：带、读写头位置、控制状态。 -/
structure RConfig (r : ℕ) where
  tape : RTape r
  head : ℕ
  state : ℕ

/-- 当前格位读到的 `r` 元符号。 -/
def RRead {r : ℕ} (c : RConfig r) : RSymbol r := c.tape c.head

/-- 一条带上所有格位的标签全为零（`NoImag` 的 `r` 元版本）。 -/
def RNoMark (t : RTape r) : Prop := ∀ n, (t n).lab = 0

/-- `r` 元公理化的 CBTM：后继关系 + 四条语义公理。

与 `QC.Machine` 的二元公理逐条对应：

* `trigger`：读到标记标签时**恰有** `r` 个互异后继（公理 2.1 的 `r` 元推广）；
* `quiet`：读到经典标签时后继唯一（公理 2.1 的对偶）；
* `frame`：只有读写头格位可能改变（写入语义）；
* `project`：读到经典标签时写回经典标签（公理 2.2）。

`hr : 0 < r` 是元数的非平凡性条件：`Fin r` 非空、`ZMod r` 有限，`r` 元分支才有意义。 -/
structure RMachine (r : ℕ) where
  /-- 元数非零 -/
  hr : 0 < r
  /-- 一步后继关系 -/
  next : RConfig r → RConfig r → Prop
  /-- 公理 1（`r` 元 trigger）：读标签 `≠ 0` ⟹ 恰有 `r` 个互异后继 -/
  trigger : ∀ c : RConfig r, (RRead c).lab ≠ 0 →
    ∃ f : Fin r → RConfig r, (∀ i, next c (f i)) ∧ Function.Injective f ∧
      (∀ c', next c c' → ∃ i, f i = c')
  /-- 公理 2（安静）：读标签 `= 0` ⟹ 后继唯一 -/
  quiet : ∀ c : RConfig r, (RRead c).lab = 0 →
    ∀ c₁ c₂ : RConfig r, next c c₁ → next c c₂ → c₁ = c₂
  /-- 公理 3（框架）：只有读写头格位可能改变 -/
  frame : ∀ c c' : RConfig r, next c c' → ∀ n, n ≠ c.head → c'.tape n = c.tape n
  /-- 公理 4（投影）：读标签 `0` ⟹ 写回标签 `0` -/
  project : ∀ c c' : RConfig r, next c c' → (RRead c).lab = 0 → (c'.tape c.head).lab = 0

namespace RMachine

variable (M : RMachine r)

/-- `r` 元版本的"经典子机不产生标记"（逐格版本）。 -/
theorem noMark_step {c c' : RConfig r} (h : RNoMark c.tape) (hs : M.next c c') :
    RNoMark c'.tape := by
  intro n
  by_cases hn : n = c.head
  · subst hn
    exact M.project c c' hs (h c.head)
  · rw [M.frame c c' hs n hn]
    exact h n

/-- `r` 元版本的推论 2.2：全零标签格局的任意可达格局仍全零标签。 -/
theorem noMark_reach {c c' : RConfig r} (hr : Reach M.next c c') (h : RNoMark c.tape) :
    RNoMark c'.tape := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact M.noMark_step ih hs

/-- 全零标签格局的每一步都是确定性的：后继唯一。 -/
theorem deterministic_of_classical (c : RConfig r) (h : RNoMark c.tape) :
    ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ :=
  M.quiet c (h c.head)

end RMachine

/-! ## 第 2 级：`r` 元 κ 的相对全称定义 -/

/-- 分支步（`r` 元版）：读标签非零的一步。 -/
def RBranchStep (M : RMachine r) (c c' : RConfig r) : Prop :=
  M.next c c' ∧ (RRead c).lab ≠ 0

/-- 安静步（`r` 元版）：读标签为零的一步。 -/
def RQuietStep (M : RMachine r) (c c' : RConfig r) : Prop :=
  M.next c c' ∧ (RRead c).lab = 0

/-- `RRunsExact M c n c'`：从 `c` 到 `c'` 的一条**精确计数**的 `r` 元 run，
`n` 恰是其中 `r` 元分支步的个数（`KappaRelative.RunsExact` 的 `r` 元版本）。 -/
inductive RRunsExact (M : RMachine r) : RConfig r → ℕ → RConfig r → Prop
  | refl (c) : RRunsExact M c 0 c
  | quiet {c c' c'' k} : RQuietStep M c c' → RRunsExact M c' k c'' → RRunsExact M c k c''
  | branch {c c' c'' k} : RBranchStep M c c' → RRunsExact M c' k c'' →
      RRunsExact M c (k + 1) c''

/-- `RLeFrom M c₀ k`：从初始格局 `c₀` 出发的**每一条** `r` 元 run 的分支步数都不超过
`k`（`KappaRelative.KappaLeFrom` 的 `r` 元版本，即 `r` 元 κ⃗ 的相对全称定义）。 -/
def RLeFrom (M : RMachine r) (c₀ : RConfig r) (k : ℕ) : Prop :=
  ∀ c n, RRunsExact M c₀ n c → n ≤ k

/-! ### 基础投影：run 与可达性、run 的尾部接续 -/

/-- 一步 + 一条链 = 链（头部接续版本）。 -/
theorem reach_cons {C : Type} {rel : C → C → Prop} {a b c : C}
    (hstep : rel a b) (h : Reach rel b c) : Reach rel a c := by
  induction h with
  | refl => exact Reach.tail (Reach.refl a) hstep
  | tail _ hstep₂ ih => exact Reach.tail ih hstep₂

/-- `r` 元精确计数 run 给出可达链。 -/
theorem reach_of_rrunsExact {M : RMachine r} {c c' : RConfig r} {n : ℕ}
    (h : RRunsExact M c n c') : Reach M.next c c' := by
  induction h with
  | refl c => exact Reach.refl c
  | quiet hstep _ ih => exact reach_cons hstep.1 ih
  | branch hstep _ ih => exact reach_cons hstep.1 ih

/-- 在 run 尾部接一条安静步：层数不变。 -/
theorem rrunsExact_quiet_suffix {M : RMachine r} {c c' c'' : RConfig r} {n : ℕ}
    (h : RRunsExact M c n c') (hs : RQuietStep M c' c'') : RRunsExact M c n c'' := by
  revert hs
  induction h with
  | refl c => intro hs; exact RRunsExact.quiet hs (RRunsExact.refl c'')
  | quiet hstep _ ih => intro hs; exact RRunsExact.quiet hstep (ih hs)
  | branch hstep _ ih => intro hs; exact RRunsExact.branch hstep (ih hs)

/-- 在 run 尾部接一条分支步：层数加一。 -/
theorem rrunsExact_branch_suffix {M : RMachine r} {c c' c'' : RConfig r} {n : ℕ}
    (h : RRunsExact M c n c') (hb : RBranchStep M c' c'') : RRunsExact M c (n + 1) c'' := by
  revert hb
  induction h with
  | refl c => intro hb; exact RRunsExact.branch hb (RRunsExact.refl c'')
  | quiet hstep _ ih => intro hb; exact RRunsExact.quiet hstep (ih hb)
  | branch hstep _ ih => intro hb; exact RRunsExact.branch hstep (ih hb)

/-- 每条可达链都对应一条精确计数的 `r` 元 run。 -/
theorem rrunsExact_of_reach {M : RMachine r} {c c' : RConfig r}
    (h : Reach M.next c c') : ∃ n, RRunsExact M c n c' :=
  Reach.rec (motive := fun b _ => ∃ n, RRunsExact M c n b)
    ⟨0, RRunsExact.refl c⟩
    (fun {b b'} _pre step ih =>
      match ih with
      | ⟨n, hn⟩ =>
        if hlab : (RRead b).lab = 0 then
          ⟨n, rrunsExact_quiet_suffix hn ⟨step, hlab⟩⟩
        else
          ⟨n + 1, rrunsExact_branch_suffix hn ⟨step, hlab⟩⟩)
    h

/-! ### 第 2 级：0 层刻画 -/

/-- **第 2 级（`r` 元 0 层刻画）**：从 `c₀` 出发的相对 `r` 元 κ 为 0，当且仅当从 `c₀`
可达的每个格局的每一步都读到标签 `0`（即每一步都是安静步）。 -/
theorem rLeFrom_zero_iff (M : RMachine r) (c₀ : RConfig r) :
    RLeFrom M c₀ 0 ↔
      ∀ c, Reach M.next c₀ c → ∀ c', M.next c c' → (RRead c).lab = 0 := by
  constructor
  · intro hk c hreach c' hnext
    by_cases hlab : (RRead c).lab = 0
    · exact hlab
    · obtain ⟨n, hn⟩ := rrunsExact_of_reach hreach
      have hb : RBranchStep M c c' := ⟨hnext, hlab⟩
      have hrun : RRunsExact M c₀ (n + 1) c' := rrunsExact_branch_suffix hn hb
      exact absurd (hk c' (n + 1) hrun) (Nat.not_succ_le_zero n)
  · intro hquiet c n hrun
    have key : ∀ c, Reach M.next c₀ c → ∀ c' n, RRunsExact M c n c' → n = 0 := by
      intro c hreach c' n hrun
      revert hreach
      induction hrun with
      | refl c => intro _; rfl
      | quiet hstep _ ih =>
          intro hreach
          exact ih (Reach.tail hreach hstep.1)
      | branch hstep _ ih =>
          intro hreach
          exact absurd (hquiet _ hreach _ hstep.1) hstep.2
    have hz : n = 0 := key c₀ (Reach.refl c₀) c n hrun
    exact Nat.le_of_eq hz

/-- **第 2 级（确定性推论）**：相对 0 层的 `r` 元机器从 `c₀` 可达的每个格局后继唯一。 -/
theorem rLeFrom_zero_det {M : RMachine r} {c₀ : RConfig r} (hk : RLeFrom M c₀ 0) :
    ∀ c, Reach M.next c₀ c → ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ := by
  intro c hreach c₁ c₂ h₁ h₂
  have hq : (RRead c).lab = 0 := (rLeFrom_zero_iff M c₀).mp hk c hreach c₁ h₁
  exact M.quiet c hq c₁ c₂ h₁ h₂

/-- **第 2 级（0 层无分支步）**：相对 κ ≤ 0 的机器不可能发生分支步。 -/
theorem rLeFrom_zero_no_branch {M : RMachine r} {c₀ : RConfig r} (hk : RLeFrom M c₀ 0)
    {c c' : RConfig r} (hreach : Reach M.next c₀ c) : ¬ RBranchStep M c c' := by
  intro hb
  exact absurd ((rLeFrom_zero_iff M c₀).mp hk c hreach c' hb.1) hb.2

/-- **第 2 级（单调性）**：`k ≤ k'` 时，`k` 层的界也是 `k'` 层的界。 -/
theorem rLeFrom_mono {M : RMachine r} {c₀ : RConfig r} {k k' : ℕ}
    (h : RLeFrom M c₀ k) (hk : k ≤ k') : RLeFrom M c₀ k' := by
  intro c n hrun
  exact Nat.le_trans (h c n hrun) hk

/-- **第 2 级（合成律）**：从同一初始格局的两个界 `k`、`l` 合成 `k + l` 的界。

与 `KappaRelative.kappaLeFrom_trans` 相同：全称度量下单独的界已是全程界，故用 `k`
的界（`l` 只起放大作用）。 -/
theorem rLeFrom_trans {M : RMachine r} {c₀ : RConfig r} {k l : ℕ}
    (hk : RLeFrom M c₀ k) (_hl : RLeFrom M c₀ l) :
    RLeFrom M c₀ (k + l) := by
  intro c n hrun
  exact Nat.le_trans (hk c n hrun) (Nat.le_add_right k l)

/-- **第 2 级（后继递归合成律）**：若 `c₀` 的每个直接后继都满足 `l` 层的相对界，
则 `c₀` 满足 `l + 1` 层的相对界。 -/
theorem rLeFrom_succ {M : RMachine r} {c₀ : RConfig r} {l : ℕ}
    (h : ∀ c', M.next c₀ c' → RLeFrom M c' l) : RLeFrom M c₀ (l + 1) := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le (l + 1)
  | quiet hstep hsub =>
      exact Nat.le_trans (h _ hstep.1 _ _ hsub) (Nat.le_succ l)
  | branch hstep hsub =>
      exact Nat.succ_le_succ (h _ hstep.1 _ _ hsub)

/-- **第 2 级（安静首步的强化合成律）**：若 `c₀` 读到标签 `0`，则它的每一步都是安静步，
不加层数；于是所有直接后继的 `l` 界直接给出 `c₀` 的 `l` 界。 -/
theorem rLeFrom_of_lab_zero {M : RMachine r} {c₀ : RConfig r} {l : ℕ}
    (him : (RRead c₀).lab = 0)
    (h : ∀ c', M.next c₀ c' → RLeFrom M c' l) : RLeFrom M c₀ l := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le l
  | quiet hstep hsub => exact h _ hstep.1 _ _ hsub
  | branch hstep _ => exact absurd him hstep.2

/-- **第 2 级（前缀传递律，安静版）**：安静前驱与后继同界。 -/
theorem rLeFrom_of_quietStep {M : RMachine r} {c₀ c₁ : RConfig r} {k : ℕ}
    (hs : RQuietStep M c₀ c₁) (h : RLeFrom M c₀ k) : RLeFrom M c₁ k := by
  intro c n hrun
  exact h c n (RRunsExact.quiet hs hrun)

/-- **第 2 级（前缀传递律，分支版）**：`c₀` 有 `k + 1` 的界且以分支步到达 `c₁`，
则 `c₁` 有 `k` 的界（前缀分支步消耗一层）。 -/
theorem rLeFrom_of_branchStep {M : RMachine r} {c₀ c₁ : RConfig r} {k : ℕ}
    (hb : RBranchStep M c₀ c₁) (h : RLeFrom M c₀ (k + 1)) : RLeFrom M c₁ k := by
  intro c n hrun
  exact Nat.succ_le_succ_iff.mp (h c (n + 1) (RRunsExact.branch hb hrun))

/-! ## 第 3 级：`r` 次方根一次选择机器的实例 -/

/-- 在 `ZMod r`（`r ≥ 2`）中 `1 ≠ 0`：核心的标签非平凡性。 -/
theorem one_ne_zero_zmod {r : ℕ} (hr : 2 ≤ r) : (1 : ZMod r) ≠ 0 := by
  intro h
  have hcast : ((1 : ℕ) : ZMod r) = ((0 : ℕ) : ZMod r) := by rw [Nat.cast_one, Nat.cast_zero]; exact h
  have h' : (1 : ℕ) % r = (0 : ℕ) % r := (ZMod.natCast_eq_natCast_iff' 1 0 r).mp hcast
  rw [Nat.mod_eq_of_lt (by omega : 1 < r), Nat.zero_mod] at h'
  exact absurd h' (by decide)

/-- `Fin r` 中两个元素若标签（`ZMod r` 的 `ℕ` 强转）相等则相等。 -/
theorem fin_eq_of_zmod_natCast_eq {r : ℕ} {i j : Fin r}
    (h : ((i.val : ℕ) : ZMod r) = ((j.val : ℕ) : ZMod r)) : i = j := by
  have h' : i.val % r = j.val % r := (ZMod.natCast_eq_natCast_iff' i.val j.val r).mp h
  rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h'
  exact Fin.ext h'

/-- 构造符号 `(q, lab)`。 -/
def rsym (q : Q) (lab : ZMod r) : RSymbol r := ⟨q, lab⟩

/-- 一次选择机器的初始带：只有 `0` 号格位带标记标签 `1`，其余格位标签为 `0`。 -/
def oneRTape : RTape r := fun n => if n = 0 then rsym 0 1 else rsym 0 0

/-- 一次选择机器的初始格局：读写头在 `0` 号格位，控制状态为 `0`。 -/
def oneRCfg : RConfig r := ⟨oneRTape, 0, 0⟩

/-- 一次选择机器的后继关系（`r` 元版）。

* 读到标签 `≠ 0`（**唯一一次选择点**）：给出**恰** `r` 个互异后继，第 `i` 个把读写头
  格位写成 `(i.val, i.val)`（标签 `i.val`，实部也取 `i.val`），读写头右移一格、状态加一；
* 读到标签 `= 0`（确定性步）：唯一后继，把读写头格位写成 `(原实部, 0)`，读写头右移
  一格、状态加一。

两种情形都只写回读写头格位，且把读写头移出选择点，故分支只可能发生在第一步。 -/
def oneRNext (c c' : RConfig r) : Prop :=
  c'.head = c.head + 1 ∧ c'.state = c.state + 1 ∧
    (((RRead c).lab ≠ 0 ∧ ∃ i : Fin r,
        c'.tape = Function.update c.tape c.head ⟨(i.val : Q), ((i.val : ℕ) : ZMod r)⟩) ∨
      ((RRead c).lab = 0 ∧ c'.tape = Function.update c.tape c.head ⟨(RRead c).re, 0⟩))

/-- 后继只可能写回读写头格位（`frame` 公理的实质内容）。 -/
theorem oneRNext_frame {c c' : RConfig r} (h : oneRNext c c') {n : ℕ} (hn : n ≠ c.head) :
    c'.tape n = c.tape n := by
  rcases h with ⟨_, _, hbranch | hquiet⟩
  · rcases hbranch.2 with ⟨i, ht⟩
    rw [ht, Function.update_of_ne hn]
  · rw [hquiet.2, Function.update_of_ne hn]

/-- 后继使控制状态加一。 -/
theorem oneRNext_state {c c' : RConfig r} (h : oneRNext c c') : c'.state = c.state + 1 :=
  h.2.1

/-- 后继使读写头右移一格。 -/
theorem oneRNext_head {c c' : RConfig r} (h : oneRNext c c') : c'.head = c.head + 1 := h.1

/-- 读到标记标签时，后继在读写头写回的符号为 `(i.val, i.val)`。 -/
theorem oneRNext_branch_written {c c' : RConfig r} (h : oneRNext c c')
    (hc : (RRead c).lab ≠ 0) : ∃ i : Fin r, c'.tape = Function.update c.tape c.head
      ⟨(i.val : Q), ((i.val : ℕ) : ZMod r)⟩ := by
  rcases h with ⟨_, _, hbranch | hquiet⟩
  · exact hbranch.2
  · exact absurd hquiet.1 hc

/-- **`r` 元 trigger 公理**：读到标记标签时恰有 `r` 个互异后继。 -/
theorem oneRNext_trigger (c : RConfig r) (hc : (RRead c).lab ≠ 0) :
    ∃ f : Fin r → RConfig r, (∀ i, oneRNext c (f i)) ∧ Function.Injective f ∧
      (∀ c', oneRNext c c' → ∃ i, f i = c') := by
  refine ⟨fun i => ⟨Function.update c.tape c.head ⟨(i.val : Q), ((i.val : ℕ) : ZMod r)⟩,
      c.head + 1, c.state + 1⟩, ?_, ?_, ?_⟩
  · intro i
    exact ⟨rfl, rfl, Or.inl ⟨hc, i, rfl⟩⟩
  · intro i j hij
    have hsym : (⟨(i.val : Q), ((i.val : ℕ) : ZMod r)⟩ : RSymbol r) =
        ⟨(j.val : Q), ((j.val : ℕ) : ZMod r)⟩ := by
      have h1 : Function.update c.tape c.head ⟨(i.val : Q), ((i.val : ℕ) : ZMod r)⟩ c.head =
          Function.update c.tape c.head ⟨(j.val : Q), ((j.val : ℕ) : ZMod r)⟩ c.head :=
        congrFun (congrArg RConfig.tape hij) c.head
      simpa only [Function.update_self] using h1
    exact fin_eq_of_zmod_natCast_eq (congrArg RSymbol.lab hsym)
  · intro c' hnext
    obtain ⟨i, ht⟩ := oneRNext_branch_written hnext hc
    refine ⟨i, ?_⟩
    show (⟨Function.update c.tape c.head ⟨(i.val : Q), ((i.val : ℕ) : ZMod r)⟩,
      c.head + 1, c.state + 1⟩ : RConfig r) = c'
    rw [← ht, ← hnext.1, ← hnext.2.1]

/-- **`r` 元 quiet 公理**：读到经典标签时后继唯一。 -/
theorem oneRNext_quiet (c : RConfig r) (hq : (RRead c).lab = 0) :
    ∀ c₁ c₂ : RConfig r, oneRNext c c₁ → oneRNext c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  obtain ⟨hh₁, hs₁, hb₁ | hq₁⟩ := h₁
  · exact absurd hq hb₁.1
  obtain ⟨hh₂, hs₂, hb₂ | hq₂⟩ := h₂
  · exact absurd hq hb₂.1
  rcases c₁ with ⟨t₁, h₁', s₁⟩
  rcases c₂ with ⟨t₂, h₂', s₂⟩
  obtain ⟨_, h₁t⟩ := hq₁
  obtain ⟨_, h₂t⟩ := hq₂
  simp only at hh₁ hh₂ hs₁ hs₂ h₁t h₂t
  subst hh₁
  subst hh₂
  subst hs₁
  subst hs₂
  rw [h₁t, h₂t]

/-- **`r` 元 project 公理**：读到经典标签时写回经典标签。 -/
theorem oneRNext_project {c c' : RConfig r} (h : oneRNext c c')
    (hq : (RRead c).lab = 0) : (c'.tape c.head).lab = 0 := by
  rcases h with ⟨_, _, hbranch | hquiet⟩
  · exact absurd hq hbranch.1
  · rw [hquiet.2, Function.update_self]

/-- **一次选择机器（`r` 元）**：满足 `r` 元 CBTM 的四条公理。读到标记标签时恰好分裂为
`r` 个分支；每一步都把读写头移出选择点，故第一次选择之后整机退化为确定性机器。 -/
def oneRMachine (hr : 2 ≤ r) : RMachine r where
  hr := by omega
  next := oneRNext
  trigger := fun c hc => oneRNext_trigger c hc
  quiet := fun c hq => oneRNext_quiet c hq
  frame := fun c c' hs n hn => oneRNext_frame hs hn
  project := fun c c' hs hq => oneRNext_project hs hq

/-- 初始格局读到标记标签 `1`。 -/
theorem oneRCfg_read_lab : (RRead (oneRCfg : RConfig r)).lab = 1 := rfl

/-- 初始格局读到标记标签，即 `≠ 0`。 -/
theorem oneRCfg_read_ne_zero (hr : 2 ≤ r) : (RRead (oneRCfg : RConfig r)).lab ≠ 0 := by
  rw [oneRCfg_read_lab]
  exact one_ne_zero_zmod hr

/-- 初始格局的一个分支后继（第 `0` 个分支）。 -/
def oneRSucc₀ : RConfig r :=
  ⟨Function.update oneRTape 0 ⟨(0 : Q), ((0 : ℕ) : ZMod r)⟩, 0 + 1, 0 + 1⟩

/-- 初始格局确实走出一步（第一个分支）。 -/
theorem oneRNext_init_succ (hr : 2 ≤ r) :
    oneRNext (oneRCfg : RConfig r) (oneRSucc₀ (r := r)) :=
  ⟨rfl, rfl, Or.inl ⟨oneRCfg_read_ne_zero hr, ⟨⟨0, by omega⟩, rfl⟩⟩⟩

/-- **第 3 级（κ⃗_r ≥ 1）**：一次选择机器不是 0 层（确定性）机器。 -/
theorem oneR_kappa_ge_one (hr : 2 ≤ r) :
    ¬ RLeFrom (oneRMachine hr) (oneRCfg : RConfig r) 0 := by
  intro hk
  have hq : (RRead (oneRCfg : RConfig r)).lab = 0 :=
    (rLeFrom_zero_iff (oneRMachine hr) oneRCfg).mp hk oneRCfg (Reach.refl _)
      (oneRSucc₀ (r := r))
      (show (oneRMachine hr).next oneRCfg (oneRSucc₀ (r := r)) from
        oneRNext_init_succ (r := r) hr)
  exact oneRCfg_read_ne_zero hr hq

/-! ### 第 3 级：一次选择之后全确定性（κ⃗_r ≤ 1） -/

/-- 全带不变式：除 `0` 号格位外的所有格位标签为零。

一次选择机器只在 `0` 号格位读标签 `1`，之后读写头移到 `≥ 1` 的格位、标签全为零，
故从第二步起每一步都读到经典标签。 -/
def AllButZeroQuiet (t : RTape r) : Prop := ∀ n, n ≠ 0 → (t n).lab = 0

/-- 初始带满足 `AllButZeroQuiet`。 -/
theorem oneRTape_allButZeroQuiet : AllButZeroQuiet (oneRTape : RTape r) := by
  intro n hn
  show (if n = 0 then rsym 0 1 else rsym 0 0 : RSymbol r).lab = 0
  rw [if_neg hn]
  rfl

/-- 从初始格局走出的任一步：新格局读到标签 `0`，且全带除 `0` 号格位外标签为零。 -/
theorem oneRNext_init_inv (hr : 2 ≤ r) {c' : RConfig r}
    (hs : oneRNext (oneRCfg : RConfig r) c') :
    (RRead c').lab = 0 ∧ AllButZeroQuiet c'.tape := by
  obtain ⟨i, ht⟩ := oneRNext_branch_written hs (oneRCfg_read_ne_zero hr)
  obtain ⟨hh, _, _⟩ := hs
  have hhead : (oneRCfg : RConfig r).head = 0 := rfl
  refine ⟨?_, ?_⟩
  · show (c'.tape c'.head).lab = 0
    rw [hh, ht,
      Function.update_of_ne (by omega : (oneRCfg (r := r)).head + 1 ≠ (oneRCfg (r := r)).head)]
    rw [hhead]
    show ((if (1 : ℕ) = 0 then rsym 0 1 else rsym 0 0) : RSymbol r).lab = 0
    rw [if_neg (by decide)]
    rfl
  · intro n hn
    have hn' : n ≠ (oneRCfg (r := r)).head := by rw [hhead]; exact hn
    rw [ht, Function.update_of_ne hn']
    show ((if n = 0 then rsym 0 1 else rsym 0 0) : RSymbol r).lab = 0
    rw [if_neg hn]
    rfl

/-- 安静步保持"读到标签 `0` 且全带除 `0` 号格位外标签为零"。 -/
theorem oneRNext_quiet_inv {c c' : RConfig r} (hs : oneRNext c c')
    (hinv : (RRead c).lab = 0 ∧ AllButZeroQuiet c.tape) :
    (RRead c').lab = 0 ∧ AllButZeroQuiet c'.tape := by
  obtain ⟨hh, _, hb | hq⟩ := hs
  · exact absurd hinv.1 hb.1
  obtain ⟨_, ht⟩ := hq
  refine ⟨?_, ?_⟩
  · show (c'.tape c'.head).lab = 0
    rw [hh, ht, Function.update_of_ne (by omega : c.head + 1 ≠ c.head)]
    exact hinv.2 (c.head + 1) (by omega)
  · intro n hn
    show (c'.tape n).lab = 0
    rw [ht]
    by_cases hnc : n = c.head
    · subst hnc
      rw [Function.update_self]
    · rw [Function.update_of_ne hnc]
      exact hinv.2 n hn

/-- 从一个"读到零标签 + 全带近零"的格局出发，一切可达格局仍满足该不变式。 -/
theorem quiet_reach_inv {c : RConfig r} (hinv : (RRead c).lab = 0 ∧ AllButZeroQuiet c.tape) :
    ∀ d, Reach oneRNext c d → (RRead d).lab = 0 ∧ AllButZeroQuiet d.tape := by
  intro d hd
  induction hd with
  | refl => exact hinv
  | tail _ hs ih => exact oneRNext_quiet_inv hs ih

/-- **第 3 级（κ⃗_r ≤ 1）**：一次选择机器的选择层数至多为 1。

用第 2 级的后继递归合成律 `rLeFrom_succ`：初始格局的每个后继都满足 0 层相对界
（第一步之后读到经典标签，此后全确定性，由 `rLeFrom_zero_iff` 的反向给出）。 -/
theorem oneR_kappa_le_one (hr : 2 ≤ r) :
    RLeFrom (oneRMachine hr) (oneRCfg : RConfig r) 1 := by
  have hstep : ∀ c' : RConfig r, (oneRMachine hr).next oneRCfg c' →
      RLeFrom (oneRMachine hr) c' 0 := by
    intro c' hs
    have hinv : (RRead c').lab = 0 ∧ AllButZeroQuiet c'.tape := oneRNext_init_inv hr hs
    refine (rLeFrom_zero_iff (oneRMachine hr) c').mpr ?_
    intro d hd e he
    have hdinv : (RRead d).lab = 0 ∧ AllButZeroQuiet d.tape := quiet_reach_inv hinv d hd
    exact hdinv.1
  have h := rLeFrom_succ (M := oneRMachine hr) (c₀ := oneRCfg) (l := 0) hstep
  simpa using h

/-- **第 3 级（κ⃗_r = 1）**：一次选择机器的选择层数**恰好为 1**。 -/
theorem oneR_kappa_eq_one (hr : 2 ≤ r) :
    RLeFrom (oneRMachine hr) (oneRCfg : RConfig r) 1 ∧
      ¬ RLeFrom (oneRMachine hr) (oneRCfg : RConfig r) 0 :=
  ⟨oneR_kappa_le_one hr, oneR_kappa_ge_one hr⟩

/-! ## 第 4 级：元数不变性——`log₂ r` 因子与 0 层等价

核心思想：一个 `r` 元分支步在二元机器上需要 `⌈log₂ r⌉` 个二元分支步才能"判别"出
`r` 个互异后继（二分决策树深度）；反过来，`⌈log₂ r⌉ ≥ 1`（`r ≥ 2`）保证只要发生一个
`r` 元分支步就必须发生至少一个二元分支步。于是：

* **计数**：`r` 元 run 的 `k` 个分支步 = 二元分辨率下的 `k * ⌈log₂ r⌉` 个分支步
  （`arity_factor`，精确等式；因此"每步至多 `⌈log₂ r⌉`"）；
* **0 层**：`k = 0 ↔ k * ⌈log₂ r⌉ = 0`（因 `⌈log₂ r⌉ > 0`）——**"是否有选择"与元数
  无关**，这就是 `r_zero_iff_two_zero`；
* **二元语义**：把 `r` 元机器的标签经 `Bool` 粗化（`≠ 0 ↦ true`）后，公理退化为二元
  trigger/quiet 语义（`coarsen_trigger` / `coarsen_quiet`）；
* **条件形式的完整模拟**：若存在一个**逐转移无损**的二元编码（`BinaryEncoding`），则
  `r` 元 0 层与对应 `QC.Machine` 的 `KappaRelative.KappaLeFrom … 0` 等价
  （`r_zero_iff_two_zero_enc`）。完整构造这样的编码需要"时间膨胀"（每个 `r` 元步对应
  多个二元步），本文件未做——诚实边界见文末说明。
-/

/-- `⌈log₂ r⌉`：把 `r` 元分支展开为二元分支所需的二分深度。 -/
def arityFactor (r : ℕ) : ℕ := Nat.clog 2 r

/-- `⌈log₂ r⌉ ≤ k ↔ r ≤ 2^k`：`arityFactor` 的刻画。 -/
theorem arityFactor_le_iff {r k : ℕ} : arityFactor r ≤ k ↔ r ≤ 2 ^ k :=
  Nat.clog_le_iff_le_pow Nat.one_lt_two

/-- `r ≤ 2^⌈log₂ r⌉`：二分深度够长（覆盖 `r` 个后继）。 -/
theorem le_two_pow_arityFactor (r : ℕ) : r ≤ 2 ^ arityFactor r :=
  Nat.le_pow_clog Nat.one_lt_two r

/-- `r ≥ 2` 时 `⌈log₂ r⌉ > 0`：这是"0 层与元数无关"的关键。 -/
theorem arityFactor_pos {r : ℕ} (hr : 1 < r) : 0 < arityFactor r :=
  Nat.clog_pos Nat.one_lt_two hr

/-- `r ≥ 2` 时二分深度至少为 1。 -/
theorem arityFactor_pos_of_two_le {r : ℕ} (hr : 2 ≤ r) : 0 < arityFactor r :=
  arityFactor_pos (by omega)

/-- 与二元公理一致：`⌈log₂ 2⌉ = 1`（一个二元分支步就是一个 `r = 2` 元分支步）。 -/
theorem arityFactor_two : arityFactor 2 = 1 := by
  have h₁ : arityFactor 2 ≤ 1 := arityFactor_le_iff.mpr (by decide)
  have h₂ : 0 < arityFactor 2 := arityFactor_pos (by decide)
  omega

/-- `k * ⌈log₂ r⌉ = 0 ↔ k = 0`（`⌈log₂ r⌉ ≠ 0` 时）：0 层的元数不变性核心算术。 -/
theorem arityFactor_mul_eq_zero {r k : ℕ} (hD : 0 < arityFactor r) :
    k * arityFactor r = 0 ↔ k = 0 := by
  constructor
  · intro h
    rcases Nat.mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' (Nat.pos_iff_ne_zero.mp hD)
  · intro h
    rw [h, Nat.zero_mul]

/-- `RRunsBin M c n c'`：从 `c` 到 `c'` 的一条 run 的**二元分辨率计数**——把其中每个
`r` 元分支步替换成 `arityFactor r`（`= ⌈log₂ r⌉`）个二元分支步，`n` 是替换后的二元
分支步总数。安静步贡献 0。 -/
inductive RRunsBin (M : RMachine r) : RConfig r → ℕ → RConfig r → Prop
  | refl (c) : RRunsBin M c 0 c
  | quiet {c c' c'' k} : RQuietStep M c c' → RRunsBin M c' k c'' → RRunsBin M c k c''
  | branch {c c' c'' k} : RBranchStep M c c' → RRunsBin M c' k c'' →
      RRunsBin M c (k + arityFactor r) c''

/-- **第 4 级（`arity_factor`，计数关系）**：一台 `r` 元机器的一条有 `k` 个分支步的
run，在同一条计算的**二元分辨率**下恰需要 `k * ⌈log₂ r⌉` 个分支步。

即"每步至多 `⌈log₂ r⌉`"的精确版本：元数只改变分支计数的常数因子。 -/
theorem arity_factor {M : RMachine r} {c c' : RConfig r} {k : ℕ}
    (h : RRunsExact M c k c') : RRunsBin M c (k * arityFactor r) c' := by
  induction h with
  | refl c => rw [Nat.zero_mul]; exact RRunsBin.refl c
  | quiet hstep _ ih => exact RRunsBin.quiet hstep ih
  | branch hstep _ ih => simpa [Nat.succ_mul] using RRunsBin.branch hstep ih

/-- 二元分辨率的 run 就是一条 `r` 元 run，其二元计数恰为 `k * ⌈log₂ r⌉`。 -/
theorem rruns_of_rrunsBin {M : RMachine r} {c c' : RConfig r} {n : ℕ}
    (h : RRunsBin M c n c') :
    ∃ k, RRunsExact M c k c' ∧ n = k * arityFactor r := by
  induction h with
  | refl c => exact ⟨0, RRunsExact.refl c, by rw [Nat.zero_mul]⟩
  | quiet hstep _ ih =>
      obtain ⟨k, hrun, hn⟩ := ih
      exact ⟨k, RRunsExact.quiet hstep hrun, hn⟩
  | branch hstep _ ih =>
      obtain ⟨k, hrun, hn⟩ := ih
      refine ⟨k + 1, RRunsExact.branch hstep hrun, ?_⟩
      rw [hn, Nat.succ_mul]

/-- **第 4 级（0 层在二元计数下不变）**：二元分辨率的 0 层刻画与 `r` 元 0 层刻画相同。 -/
theorem rrunsBin_zero_iff {M : RMachine r} {c c' : RConfig r}
    (hD : 0 < arityFactor r) : RRunsBin M c 0 c' ↔ RRunsExact M c 0 c' := by
  constructor
  · intro h
    obtain ⟨k, hrun, hn⟩ := rruns_of_rrunsBin h
    have hk : k = 0 := (arityFactor_mul_eq_zero hD).mp hn.symm
    rw [hk] at hrun
    exact hrun
  · intro h
    simpa using arity_factor h

/-- `RBinLeFrom M c₀ K`：从 `c₀` 出发的每条 `r` 元 run，其**二元分辨率计数**都不超过
`K`（二元分支步层数的相对全称度量）。 -/
def RBinLeFrom (M : RMachine r) (c₀ : RConfig r) (K : ℕ) : Prop :=
  ∀ c n, RRunsBin M c₀ n c → n ≤ K

/-- `r` 元 `k` 层的界给出二元分辨率 `k * ⌈log₂ r⌉` 层的界。 -/
theorem rBinLeFrom_of_rLeFrom {M : RMachine r} {c₀ : RConfig r} {k : ℕ}
    (h : RLeFrom M c₀ k) : RBinLeFrom M c₀ (k * arityFactor r) := by
  intro c n hrun
  obtain ⟨j, hrun', hn⟩ := rruns_of_rrunsBin hrun
  rw [hn]
  exact Nat.mul_le_mul_right _ (h c j hrun')

/-- 二元分辨率 `K` 层的界给出 `r` 元 `K` 层的界（元数只放大计数，不改变层数界）。 -/
theorem rLeFrom_of_rBinLeFrom {M : RMachine r} {c₀ : RConfig r} {K : ℕ}
    (hD : 0 < arityFactor r) (h : RBinLeFrom M c₀ K) : RLeFrom M c₀ K := by
  intro c n hrun
  have hbin : RRunsBin M c₀ (n * arityFactor r) c := arity_factor hrun
  have hnD : n ≤ n * arityFactor r := by
    have := Nat.mul_le_mul_left n hD
    simpa using this
  exact Nat.le_trans hnD (h c (n * arityFactor r) hbin)

/-- **第 4 级（层数度量的因子关系）**：`r` 元层数界 `k` 与二元分辨率层数界
`k * ⌈log₂ r⌉` 完全对应——这是"只差 `log₂ r` 因子"的精确机检形式。 -/
theorem rLeFrom_iff_rBinLeFrom {M : RMachine r} {c₀ : RConfig r} {k : ℕ}
    (hD : 0 < arityFactor r) :
    RLeFrom M c₀ k ↔ RBinLeFrom M c₀ (k * arityFactor r) := by
  constructor
  · exact rBinLeFrom_of_rLeFrom
  · intro h c n hrun
    have hbin : RRunsBin M c₀ (n * arityFactor r) c := arity_factor hrun
    have hle : n * arityFactor r ≤ k * arityFactor r := h c (n * arityFactor r) hbin
    exact Nat.le_of_mul_le_mul_right hle hD

/-- **第 4 级（主定理：`r_zero_iff_two_zero`）**：**"是否有选择"（`κ = 0` vs `κ ≥ 1`）
与元数 `r` 无关**——`r` 元机器从 `c₀` 出发的相对 κ 为 0，当且仅当其二元分辨率计数意义下
的分支层数为 0。

原因是 `⌈log₂ r⌉ > 0`（`r ≥ 2`）：`k * ⌈log₂ r⌉ = 0 ↔ k = 0`，二元计数把 `r` 元分支
计数乘上一个正因子，乘正因子不改变"是否为零"。 -/
theorem r_zero_iff_two_zero {M : RMachine r} {c₀ : RConfig r}
    (hD : 0 < arityFactor r) : RLeFrom M c₀ 0 ↔ RBinLeFrom M c₀ 0 := by
  constructor
  · intro h
    simpa using rBinLeFrom_of_rLeFrom h
  · intro h
    exact rLeFrom_of_rBinLeFrom hD h

/-- **第 4 级（主定理的自然形式，`r ≥ 2`）**：`r` 元（`r ≥ 2`）机器的 0 层判定与其
二元分辨率的 0 层判定相同——"是否有选择"与元数无关。 -/
theorem r_zero_iff_two_zero_of_two_le {M : RMachine r} {c₀ : RConfig r} (hr : 2 ≤ r) :
    RLeFrom M c₀ 0 ↔ RBinLeFrom M c₀ 0 :=
  r_zero_iff_two_zero (arityFactor_pos_of_two_le hr)

/-- **第 4 级（打包）**：元数只以 `⌈log₂ r⌉` 因子进入层数度量，且 0 层完全不变。 -/
theorem kappa_arity_invariance {M : RMachine r} {c₀ : RConfig r} {k : ℕ}
    (hD : 0 < arityFactor r) :
    (RLeFrom M c₀ 0 ↔ RBinLeFrom M c₀ 0) ∧
      (RLeFrom M c₀ k ↔ RBinLeFrom M c₀ (k * arityFactor r)) :=
  ⟨r_zero_iff_two_zero hD, rLeFrom_iff_rBinLeFrom hD⟩

/-- **第 4 级（打包的自然形式，`r ≥ 2`）**：元数只以 `log₂ r` 因子进入层数度量。 -/
theorem kappa_arity_invariance_of_two_le {M : RMachine r} {c₀ : RConfig r} {k : ℕ}
    (hr : 2 ≤ r) :
    (RLeFrom M c₀ 0 ↔ RBinLeFrom M c₀ 0) ∧
      (RLeFrom M c₀ k ↔ RBinLeFrom M c₀ (k * arityFactor r)) :=
  kappa_arity_invariance (arityFactor_pos_of_two_le hr)

/-- 二元语义（触发标记 + 后继关系）：`r` 元机器经 `Bool` 粗化后应当满足的二元语义。 -/
structure BinarySemantics (α : Type) where
  /-- 一步后继关系 -/
  next : α → α → Prop
  /-- 当前格局是否处于标记（触发）位置 -/
  mark : α → Prop

/-- 把 `r` 元机器的标签经 `Bool` 粗化（`≠ 0 ↦ 标记`），得到二元语义。 -/
def coarsen (M : RMachine r) : BinarySemantics (RConfig r) where
  next := M.next
  mark := fun c => (RRead c).lab ≠ 0

/-- **第 4 级（二元 trigger 语义）**：`r ≥ 2` 时，`r` 元 trigger 公理粗化后满足二元
trigger 语义（标记位置至少有 2 个互异后继）。 -/
theorem coarsen_trigger (M : RMachine r) (hr : 2 ≤ r) (c : RConfig r)
    (hc : (coarsen M).mark c) :
    ∃ c₁ c₂, (coarsen M).next c c₁ ∧ (coarsen M).next c c₂ ∧ c₁ ≠ c₂ := by
  obtain ⟨f, hf, hinj, -⟩ := M.trigger c hc
  have hne : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  exact ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, hf _, hf _,
    fun h => hne (hinj h)⟩

/-- **第 4 级（二元 quiet 语义）**：`r` 元 quiet 公理粗化后满足二元 quiet 语义
（非标记位置后继唯一）。 -/
theorem coarsen_quiet (M : RMachine r) (c : RConfig r) (hc : ¬ (coarsen M).mark c) :
    ∀ c₁ c₂, (coarsen M).next c c₁ → (coarsen M).next c c₂ → c₁ = c₂ :=
  M.quiet c (by
    by_contra h
    exact hc h)

/-! ### 第 4 级（条件形式）：逐转移无损的二元编码

完整构造一台与 `r` 元机器**逐步**对应的 `QC.Machine` 需要"时间膨胀"：`QC.Machine` 的
`frame` 公理要求每个二元步只写一个格位，而一个 `r` 元步要写回一个 `r` 元符号；把一个
`r` 元符号无损编码进 `Bool` 标签需要 `⌈log₂ r⌉ > 1` 个格位，因此必须把一个 `r` 元步拆成
多个二元步。本文件不构造这台模拟机器，而是给出**条件形式**：只要存在一个逐转移无损的
二元编码（`BinaryEncoding`），0 层判定就与 `QC.Machine` 框架完全一致。 -/

/-- 二元编码：把一个 `r` 元机器**逐转移**翻译成一台 `QC.Machine`（二元 CBTM），
`enc` 是格局编码，`enc_read` 要求标签的"零/非零"与二元虚部标记一致，
`next_iff` 要求单步关系逐转移对应。 -/
structure BinaryEncoding (M : RMachine r) where
  /-- 对应的二元 CBTM -/
  machine : Machine
  /-- `r` 元格局到二元格局的编码 -/
  enc : RConfig r → Config
  /-- 编码单射（无损） -/
  enc_injective : Function.Injective enc
  /-- 编码保持读写头位置（`frame` 公理一致性的必要条件） -/
  enc_head : ∀ c, (enc c).head = c.head
  /-- 编码保持"零/非零标签"与二元虚部标记的对应 -/
  enc_read : ∀ c, (Read (enc c)).im = true ↔ (RRead c).lab ≠ 0
  /-- 单步关系逐转移对应 -/
  next_iff : ∀ a b, machine.next a b ↔ ∃ c c', enc c = a ∧ enc c' = b ∧ M.next c c'

/-- 在二元编码下，`r` 元可达链可翻译为二元可达链。 -/
theorem reach_binary_of_reach {M : RMachine r} (E : BinaryEncoding M) {c₀ c : RConfig r}
    (h : Reach M.next c₀ c) : Reach E.machine.next (E.enc c₀) (E.enc c) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih =>
      exact Reach.tail ih ((E.next_iff _ _).mpr ⟨_, _, rfl, rfl, hs⟩)

/-- 在二元编码下，从 `E.enc c₀` 出发的每个二元可达格局都是某个 `r` 元可达格局的编码。 -/
theorem exists_reach_of_reach_binary {M : RMachine r} (E : BinaryEncoding M) {c₀ : RConfig r}
    {a : Config} (h : Reach E.machine.next (E.enc c₀) a) :
    ∃ c, E.enc c = a ∧ Reach M.next c₀ c := by
  induction h with
  | refl => exact ⟨c₀, rfl, Reach.refl c₀⟩
  | tail _ hs ih =>
      obtain ⟨c, hc, hreach⟩ := ih
      obtain ⟨c₁, c₂, hc₁, hc₂, hstep⟩ := (E.next_iff _ _).mp hs
      have hcc : c₁ = c := E.enc_injective (hc₁.trans hc.symm)
      rw [hcc] at hstep
      exact ⟨c₂, hc₂, Reach.tail hreach hstep⟩

/-- **第 4 级（条件形式主定理）**：若存在逐转移无损的二元编码 `E`，则 `r` 元机器的 0 层
判定与对应二元 CBTM 的相对 κ 判定**完全相同**：

`RLeFrom M c₀ 0 ↔ KappaRelative.KappaLeFrom E.machine (E.enc c₀) 0`。

即"是否 0 层"与元数无关。证明用两边的 0 层刻画：0 层等价于"每个可达格局的每一步都读到
零标签"，而编码把零标签与二元虚部 `false`、把单步关系与二元单步关系一一对应。 -/
theorem r_zero_iff_two_zero_enc {M : RMachine r} {c₀ : RConfig r} (E : BinaryEncoding M) :
    RLeFrom M c₀ 0 ↔ KappaRelative.KappaLeFrom E.machine (E.enc c₀) 0 := by
  constructor
  · intro h
    refine (KappaRelative.kappaLeFrom_zero_iff E.machine (E.enc c₀)).mpr ?_
    intro a ha b hb
    obtain ⟨c, hc, hreach⟩ := exists_reach_of_reach_binary E ha
    obtain ⟨c₁, c₂, hc₁, hc₂, hstep⟩ := (E.next_iff _ _).mp hb
    have hcc : c₁ = c := E.enc_injective (hc₁.trans hc.symm)
    rw [hcc] at hstep
    have hlab : (RRead c).lab = 0 := (rLeFrom_zero_iff M c₀).mp h c hreach c₂ hstep
    rw [← hc]
    have hnot : ¬ (Read (E.enc c)).im = true := by
      intro htrue
      exact absurd hlab ((E.enc_read c).mp htrue)
    cases him : (Read (E.enc c)).im
    · rfl
    · exact absurd him hnot
  · intro hk
    refine (rLeFrom_zero_iff M c₀).mpr ?_
    intro c hreach c' hstep
    have hreachBin : Reach E.machine.next (E.enc c₀) (E.enc c) := reach_binary_of_reach E hreach
    have hstepBin : E.machine.next (E.enc c) (E.enc c') :=
      (E.next_iff _ _).mpr ⟨c, c', rfl, rfl, hstep⟩
    have him : (Read (E.enc c)).im = false :=
      (KappaRelative.kappaLeFrom_zero_iff E.machine (E.enc c₀)).mp hk _ hreachBin _ hstepBin
    by_contra hlab
    have htrue : (Read (E.enc c)).im = true := (E.enc_read c).mpr hlab
    rw [him] at htrue
    cases htrue

end RTrigger
end QC

/-! ## 公理审计：主定理只用 Lean 核心公理 -/

#print axioms QC.RTrigger.rLeFrom_zero_iff
#print axioms QC.RTrigger.rLeFrom_zero_det
#print axioms QC.RTrigger.rLeFrom_succ
#print axioms QC.RTrigger.rLeFrom_mono
#print axioms QC.RTrigger.rLeFrom_trans
#print axioms QC.RTrigger.oneR_kappa_ge_one
#print axioms QC.RTrigger.oneR_kappa_le_one
#print axioms QC.RTrigger.oneR_kappa_eq_one
#print axioms QC.RTrigger.arityFactor_le_iff
#print axioms QC.RTrigger.arityFactor_two
#print axioms QC.RTrigger.arity_factor
#print axioms QC.RTrigger.rruns_of_rrunsBin
#print axioms QC.RTrigger.rLeFrom_iff_rBinLeFrom
#print axioms QC.RTrigger.r_zero_iff_two_zero
#print axioms QC.RTrigger.r_zero_iff_two_zero_of_two_le
#print axioms QC.RTrigger.kappa_arity_invariance
#print axioms QC.RTrigger.kappa_arity_invariance_of_two_le
#print axioms QC.RTrigger.coarsen_trigger
#print axioms QC.RTrigger.coarsen_quiet
#print axioms QC.RTrigger.r_zero_iff_two_zero_enc
#print axioms QC.RTrigger.oneRMachine
