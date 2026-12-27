/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.RTwoIso

/-!
# QC：`RTrigger` 的"至少 r"变体，与 `r = 2` 时 CBTM 的无条件同构

## 动机：`QC.RTwoIso` 揭示的公理不对称

`QC.RTwoIso` 机检了 `r = 2` 时 `RTrigger.RMachine 2` 与二元 CBTM（`QC.Machine`）之间
几乎完整的同构，但留下一个结构性的不对称：

* 正向 `RTwo.toMachine : RMachine 2 → Machine` 是**无条件**的：`RMachine.trigger` 的
  "恰有两个互异后继"直接给出 `Machine.trigger` 的"至少两个互异后继"；
* 反向 `RTwo.toRMachine : Machine → RMachine 2` **不能**忠实搬运整关系：
  `Machine.trigger` 只保证**至少**两个后继，而 `RMachine.trigger` 要求**恰有**两个
  （存在覆盖全部后继的单射枚举）。`RTwoIso` 因此必须用 `Classical.choice` 在标记处经典地
  挑一对后继（`RTwo.pick`），并机检了这种选择是**必需的**：
  `RTwo.no_faithful_rmachine_of_threeSucc` 证明三路分支的二元 CBTM
  `RTwo.threeSuccMachine` 不对应任何 `RMachine 2` 的整关系。

也就是说："恰 r" 不是 CBTM 原始公理的内容，而是它的一个**更强的细化**。本文件把这个
不对称讲清楚并机检：

> **CBTM 原始公理 = "至少二元"；`RTrigger` 的"恰 r" 是更严的细化。**
> **"至少 r" 变体与 `r = 2` 的 CBTM 无条件同构——两个方向都不需要 `RTwo.pick` 那样的
> 后继挑选。**

## 第 5 级：两个变体的关系（文档结论）

* **原 CBTM = "至少二元"。** `QC.Machine.trigger`（`QC/CBTM.lean` 第 62–70 行）只说
  读到虚部 `1` 时必须存在**两个相异**后继；它**不**要求机器不能再有第三个后继。
  `Machine.quiet` / `frame` / `project` 也完全不提后继的个数上界。
* **`RTrigger` 的"恰 r"是更严的细化。** `RTrigger.RMachine.trigger` 要求存在
  `Fin r` 索引的**单射且覆盖全部后继**的枚举——后继个数**恰好**是 `r`。因此
  `RTrigger.RMachine r` 排除了那些在标记处有 `> r` 个后继的机器
  （第 4 级机检：`atLeast_not_implies_exact`）。
* **为什么会有"恰 r"这个更强的公理？** 它来自 `r` 次根生成元的对偶性：素数 `p` 的
  `r` 次根 `α` 的全部共轭 `α, ζα, …, ζ^{r-1}α` **恰好**有 `r` 个
  （见 `QC.RootGenerators` 的代数一侧）。若要把"代数上不可区分 ⇔ 机器必须显式分裂为
  r 路"作为公理，则分裂出的路数必须**恰**为 `r`：多一路就多出一个没有代数对应物的
  分支，少一路就丢失一个共轭。这是把"共轭数恰为 r"提升为分支公理的自然细化。
* **分支语义的最小公理只需要"至少 r"。** 分支之所以是分支，本质上只要求"从确定性中
  逃逸"，即存在 `r` 个互异后继；是否**不能有更多**后继，与"是否发生选择"这个问题
  无关。第 2、3 级机检的正是：**"至少 r"的公理体系足以支撑整套 `κ⃗` 理论**，且
  `r = 2` 时它与 CBTM 无条件同构（`kappa_preserved_atLeast`、
  `atLeast_two_zero_iff_binary_zero`、`r2_unconditional_iso`）。
* **两种变体的 `κ⃗` 零层刻画一致。**
  * 第 4 级机检 `exact_zero_iff_atLeast_zero`：把"恰 r"机器看作"至少 r"机器（后继关系
    逐点不变）后，`κ⃗` 的 0 层判定**完全相同**（更强地，所有层数 `k` 的界都相同：
    `exact_kappa_iff_atLeast_kappa`）；
  * 第 3 级机检 `atLeast_two_zero_iff_binary_zero`：`r = 2` 时"至少 2"机器的 `κ⃗` 0 层
    判定与 CBTM 的相对 `κ⃗` 0 层判定**完全相同**。
  于是 `κ⃗` 理论（"κ = 0 vs κ ≥ 1"的二分）**不依赖**在"至少 r"与"恰 r"之间的选择；
  两种选择的差别只在于**分支基数的精确性**（分支集合恰为 `r` 元还是至少 `r` 元），
  这正是第 4 级严格包含关系（`exact_implies_atLeast` + `atLeast_not_implies_exact`）
  所刻画的内容。

## 与 `RTrigger` 的类型关系（复用，不复制）

本文件**复用** `RTrigger` 的参数化定义：符号 `RTrigger.RSymbol r`、带
`RTrigger.RTape r`、格局 `RTrigger.RConfig r`、读数 `RTrigger.RRead` 都直接沿用（通过
`open RTrigger`），因此"至少 r"机器与"恰 r"机器谈论的是**同一批格局**——第 4 级的
`exact_implies_atLeast` 可以把后继关系**原样**（`next := M.next`，恒等）搬过去，两者在
关系层面可以直接比较。`RMachineAtLeast` 只省略了 `RTrigger.RMachine` 的 `hr : 0 < r`
（"至少 r"的公理对 `r = 0` 是空洞的真，对 `r = 1` 也只是"至少一个后继"，真实的元数
语义从 `r = 2` 开始；`r = 2` 的同构是无条件的）。

## 分级机检清单

**第 1 级（"至少 r"机器）**：
* `RMachineAtLeast`：四公理 `triggerAtLeast`（读到标记标签 ⟹ **存在** `Fin r` 索引的
  单射后继族）、`quiet`、`frame`、`project`；
* `RMachineAtLeast.noMark_step`、`noMark_reach`、`deterministic_of_classical`、
  `no_branch_of_classical`（与 `RTrigger.RMachine` 的对应结论同构的论证）。

**第 2 级（`κ⃗` 理论）**：
* 定义 `AtLeastBranchStep`、`AtLeastQuietStep`、`AtLeastRunsExact`、`AtLeastLeFrom`；
* 基础投影 `reach_of_atLeastRunsExact`、`atLeastRunsExact_quiet_suffix`、
  `atLeastRunsExact_branch_suffix`、`atLeastRunsExact_of_reach`；
* **`atLeastLeFrom_zero_iff`**（0 层 ⟺ 可达格局每一步都读到标签 `0`）、
  `atLeastLeFrom_zero_det`、`atLeastLeFrom_zero_no_branch`、
  `atLeastLeFrom_mono`、`atLeastLeFrom_trans`、`atLeastLeFrom_succ`、
  `atLeastLeFrom_of_lab_zero`、`atLeastLeFrom_of_quietStep`、
  `atLeastLeFrom_of_branchStep`。

**第 3 级（`r = 2` 与 CBTM 的无条件同构）**：
* `toMachineAtLeast : RMachineAtLeast 2 → QC.Machine`（四公理全证；
  关键：`Machine.trigger` 只要求**至少**两个后继，而 `triggerAtLeast` 恰给出 `Fin 2`
  索引的两个互异后继——正好匹配，无需任何覆盖性假设）；
* `toMachineAtLeast_next_iff`；
* 反向 `toAtLeastOfMachine : QC.Machine → RMachineAtLeast 2`（**无条件、不需要
  `RTwo.pick` 式的后继挑选**：`Machine.trigger` 的"至少两个"恰好就是
  `triggerAtLeast` 的要求）；两向往复都在关系层面是恒等
  （`toMachineAtLeast_toAtLeastOfMachine_next_iff`、
  `toAtLeastOfMachine_toMachineAtLeast_next_iff`、打包 `r2_unconditional_iso`）；
* `kappa_preserved_atLeast`：`AtLeastLeFrom M c₀ k ↔
  KappaRelative.KappaLeFrom (toMachineAtLeast M) (RTwo.encCfg c₀) k`（层数**严格**
  保持，`r = 2` 恰好消去 `⌈log₂ r⌉ = 1` 因子）；
* `atLeast_two_zero_iff_binary_zero`。

**第 4 级（严格包含关系）**：
* `exact_implies_atLeast : RTrigger.RMachine r → RMachineAtLeast r`（恰 r ⇒ 至少 r，
  后继关系原样保留）及其 run/`κ⃗` 搬运；
* `exact_kappa_iff_atLeast_kappa`、**`exact_zero_iff_atLeast_zero`**（两变体的 `κ⃗`
  层数刻画在恒等嵌入下**完全一致**）；
* `atLeast_not_implies_exact`：**反向不成立**——存在一台 `RMachineAtLeast 2`
  （由 `RTwo.threeSuccMachine` 经 `toAtLeastOfMachine` 拉回得到，在标记处有 3 个互异
  后继），它不对应任何 `RTrigger.RMachine 2`；`not_every_atLeast_is_exact` 是同义的
  包装形式。

## 诚实边界

1. **"至少 r" 是严格更弱的公理体系。** 第 4 级既证了"恰 r ⇒ 至少 r"
   （`exact_implies_atLeast`），也证了反向不成立（`atLeast_not_implies_exact`）：
   `atLeast_not_implies_exact` 的见证机在标记处有 3 个后继，而 `Fin 2` 索引的单射枚举
   无法覆盖 3 个互异元素。因此"至少 r"**不是**"恰 r" 的等价重述，而是它的最小核心。
2. **`r = 0, 1` 是退化情形。** `RMachineAtLeast` 不带 `hr : 0 < r`：`r = 0` 时
   "至少 0 个后继"空洞成立，`r = 1` 时只是"至少一个后继"，都不承载元数语义。
   本文件的实质结论全部在 `r = 2`（同构）或 `r ≥ 2`（`RTrigger` 的精确变体）上。
3. **不声称 `r ≥ 3` 时"至少 r"与"恰 r"的二元编码关系。** 本文件只处理
   `r = 2` 的完整同构（第 3 级）与一般 `r` 的 `κ⃗` 零层一致性（第 4 级）；
   `r ≥ 3` 的时间膨胀模拟问题仍如 `RTrigger` / `RTwoIso` 所述为边界。
4. **不声称 Boolean 层下界。** 本文件只做 CBTM 分支语义层面的公理比较，不涉及
   Boolean 层（P vs NP 型）的任何下界，也不声称 `κ⃗ = 1` 与 `κ⃗ = 0` 的鸿沟在
   Boolean 层可判定。
5. 无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；公理审计见文件末尾
   `#print axioms`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC
namespace RAtLeast

open RTrigger

variable {r : ℕ}

/-! ## 第 1 级："至少 r" 元机器 -/

/-- **第 1 级（"至少 r" 机器）**：`RTrigger.RMachine` 的弱化版——把 `trigger` 的
"恰有 `r` 个互异后继"（覆盖全部后继的单射枚举）弱化为"**至少** `r` 个互异后继"
（只需 `Fin r` 索引的单射后继族，不要求覆盖）。

这正是原 CBTM `QC.Machine`（`trigger`：至少两个）在 `r` 元标签下的精确推广：
`r = 2` 时 `triggerAtLeast` 与 `Machine.trigger` 逐字对应（`Fin 2` 的两个索引给出
两个互异后继），而它不要求后继个数上界。

与 `RTrigger.RMachine` 的差异仅在 `trigger` 一条：`quiet` / `frame` / `project`
完全相同。`RMachineAtLeast r` 不带 `hr : 0 < r`（见文件头诚实边界第 2 条）。 -/
structure RMachineAtLeast (r : ℕ) where
  /-- 一步后继关系（与 `RTrigger.RMachine` 使用同一格局类型 `RConfig r`） -/
  next : RConfig r → RConfig r → Prop
  /-- 公理 1'（**至少** `r` 个后继）：读标签 `≠ 0` ⟹ 存在 `Fin r` 索引的互异后继族 -/
  triggerAtLeast : ∀ c : RConfig r, (RRead c).lab ≠ 0 →
    ∃ f : Fin r → RConfig r, (∀ i, next c (f i)) ∧ Function.Injective f
  /-- 公理 2（安静）：读标签 `= 0` ⟹ 后继唯一 -/
  quiet : ∀ c : RConfig r, (RRead c).lab = 0 →
    ∀ c₁ c₂ : RConfig r, next c c₁ → next c c₂ → c₁ = c₂
  /-- 公理 3（框架）：只有读写头格位可能改变 -/
  frame : ∀ c c' : RConfig r, next c c' → ∀ n, n ≠ c.head → c'.tape n = c.tape n
  /-- 公理 4（投影）：读标签 `0` ⟹ 写回标签 `0` -/
  project : ∀ c c' : RConfig r, next c c' → (RRead c).lab = 0 → (c'.tape c.head).lab = 0

namespace RMachineAtLeast

variable (M : RMachineAtLeast r)

/-- 第 1 级："经典子机不产生标记"（逐格版本）——与 `RTrigger.RMachine.noMark_step` 同构。 -/
theorem noMark_step {c c' : RConfig r} (h : RNoMark c.tape) (hs : M.next c c') :
    RNoMark c'.tape := by
  intro n
  by_cases hn : n = c.head
  · subst hn
    exact M.project c c' hs (h c.head)
  · rw [M.frame c c' hs n hn]
    exact h n

/-- 第 1 级：全零标签格局的任意可达格局仍全零标签。 -/
theorem noMark_reach {c c' : RConfig r} (hr : Reach M.next c c') (h : RNoMark c.tape) :
    RNoMark c'.tape := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact M.noMark_step ih hs

/-- 第 1 级：全零标签格局的每一步都是确定性的（后继唯一）。

与 `RTrigger.RMachine.deterministic_of_classical` 是同一论证：`triggerAtLeast` 的
"至少 r" 与 "恰 r" 在安静处给出同一个 `quiet` 公理，故弱化 `trigger` 不影响此处。 -/
theorem deterministic_of_classical (c : RConfig r) (h : RNoMark c.tape) :
    ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ :=
  M.quiet c (h c.head)

/-- 第 1 级：全零标签的格局不可能发生分支触发（不存在两个相异后继）。 -/
theorem no_branch_of_classical (c : RConfig r) (h : RNoMark c.tape) :
    ¬ ∃ c₁ c₂, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂ := by
  rintro ⟨c₁, c₂, h₁, h₂, hne⟩
  exact hne (M.deterministic_of_classical c h c₁ c₂ h₁ h₂)

end RMachineAtLeast

/-! ## 第 2 级："至少 r" 的 `κ⃗` 理论 -/

/-- 第 2 级：分支步——读标签非零的一步。 -/
def AtLeastBranchStep (M : RMachineAtLeast r) (c c' : RConfig r) : Prop :=
  M.next c c' ∧ (RRead c).lab ≠ 0

/-- 第 2 级：安静步——读标签为零的一步。 -/
def AtLeastQuietStep (M : RMachineAtLeast r) (c c' : RConfig r) : Prop :=
  M.next c c' ∧ (RRead c).lab = 0

/-- 第 2 级：`AtLeastRunsExact M c n c'`：从 `c` 到 `c'` 的一条**精确计数**的 run，
`n` 恰是其中的分支步个数（`RTrigger.RRunsExact` 的"至少 r"版本；定义与公理强弱无关，
只依赖后继关系与读数）。 -/
inductive AtLeastRunsExact (M : RMachineAtLeast r) : RConfig r → ℕ → RConfig r → Prop
  | refl (c) : AtLeastRunsExact M c 0 c
  | quiet {c c' c'' k} : AtLeastQuietStep M c c' → AtLeastRunsExact M c' k c'' →
      AtLeastRunsExact M c k c''
  | branch {c c' c'' k} : AtLeastBranchStep M c c' → AtLeastRunsExact M c' k c'' →
      AtLeastRunsExact M c (k + 1) c''

/-- 第 2 级：`AtLeastLeFrom M c₀ k`：从 `c₀` 出发的**每一条** run 的分支步数都不超过
`k`（`RTrigger.RLeFrom` 的"至少 r"版本，即相对全称的 `r` 元 κ 度量）。 -/
def AtLeastLeFrom (M : RMachineAtLeast r) (c₀ : RConfig r) (k : ℕ) : Prop :=
  ∀ c n, AtLeastRunsExact M c₀ n c → n ≤ k

/-! ### 基础投影：run 与可达性、run 的尾部接续 -/

/-- 第 2 级：精确计数 run 给出可达链。 -/
theorem reach_of_atLeastRunsExact {M : RMachineAtLeast r} {c c' : RConfig r} {n : ℕ}
    (h : AtLeastRunsExact M c n c') : Reach M.next c c' := by
  induction h with
  | refl c => exact Reach.refl c
  | quiet hstep _ ih => exact RTrigger.reach_cons hstep.1 ih
  | branch hstep _ ih => exact RTrigger.reach_cons hstep.1 ih

/-- 第 2 级：在 run 尾部接一条安静步：层数不变。 -/
theorem atLeastRunsExact_quiet_suffix {M : RMachineAtLeast r} {c c' c'' : RConfig r}
    {n : ℕ} (h : AtLeastRunsExact M c n c') (hs : AtLeastQuietStep M c' c'') :
    AtLeastRunsExact M c n c'' := by
  revert hs
  induction h with
  | refl c => intro hs; exact AtLeastRunsExact.quiet hs (AtLeastRunsExact.refl c'')
  | quiet hstep _ ih => intro hs; exact AtLeastRunsExact.quiet hstep (ih hs)
  | branch hstep _ ih => intro hs; exact AtLeastRunsExact.branch hstep (ih hs)

/-- 第 2 级：在 run 尾部接一条分支步：层数加一。 -/
theorem atLeastRunsExact_branch_suffix {M : RMachineAtLeast r} {c c' c'' : RConfig r}
    {n : ℕ} (h : AtLeastRunsExact M c n c') (hb : AtLeastBranchStep M c' c'') :
    AtLeastRunsExact M c (n + 1) c'' := by
  revert hb
  induction h with
  | refl c => intro hb; exact AtLeastRunsExact.branch hb (AtLeastRunsExact.refl c'')
  | quiet hstep _ ih => intro hb; exact AtLeastRunsExact.quiet hstep (ih hb)
  | branch hstep _ ih => intro hb; exact AtLeastRunsExact.branch hstep (ih hb)

/-- 第 2 级：每条可达链都对应一条精确计数的 run。 -/
theorem atLeastRunsExact_of_reach {M : RMachineAtLeast r} {c c' : RConfig r}
    (h : Reach M.next c c') : ∃ n, AtLeastRunsExact M c n c' :=
  Reach.rec (motive := fun b _ => ∃ n, AtLeastRunsExact M c n b)
    ⟨0, AtLeastRunsExact.refl c⟩
    (fun {b b'} _pre step ih =>
      match ih with
      | ⟨n, hn⟩ =>
        if hlab : (RRead b).lab = 0 then
          ⟨n, atLeastRunsExact_quiet_suffix hn ⟨step, hlab⟩⟩
        else
          ⟨n + 1, atLeastRunsExact_branch_suffix hn ⟨step, hlab⟩⟩)
    h

/-! ### 第 2 级：0 层刻画与层数演算 -/

/-- **第 2 级（"至少 r" 的 0 层刻画）**：从 `c₀` 出发的相对 `κ⃗` 为 0，当且仅当从 `c₀`
可达的每个格局的每一步都读到标签 `0`（即每一步都是安静步）。

与 `RTrigger.rLeFrom_zero_iff` 相同的论证：0 层完全由"每步读数是否为零"刻画，
与 `trigger` 的强弱无关。 -/
theorem atLeastLeFrom_zero_iff (M : RMachineAtLeast r) (c₀ : RConfig r) :
    AtLeastLeFrom M c₀ 0 ↔
      ∀ c, Reach M.next c₀ c → ∀ c', M.next c c' → (RRead c).lab = 0 := by
  constructor
  · intro hk c hreach c' hnext
    by_cases hlab : (RRead c).lab = 0
    · exact hlab
    · obtain ⟨n, hn⟩ := atLeastRunsExact_of_reach hreach
      have hb : AtLeastBranchStep M c c' := ⟨hnext, hlab⟩
      have hrun : AtLeastRunsExact M c₀ (n + 1) c' :=
        atLeastRunsExact_branch_suffix hn hb
      exact absurd (hk c' (n + 1) hrun) (Nat.not_succ_le_zero n)
  · intro hquiet c n hrun
    have key : ∀ c, Reach M.next c₀ c → ∀ c' n, AtLeastRunsExact M c n c' → n = 0 := by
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

/-- 第 2 级：相对 0 层的"至少 r"机器从 `c₀` 可达的每个格局后继唯一。 -/
theorem atLeastLeFrom_zero_det {M : RMachineAtLeast r} {c₀ : RConfig r}
    (hk : AtLeastLeFrom M c₀ 0) :
    ∀ c, Reach M.next c₀ c → ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ := by
  intro c hreach c₁ c₂ h₁ h₂
  have hq : (RRead c).lab = 0 := (atLeastLeFrom_zero_iff M c₀).mp hk c hreach c₁ h₁
  exact M.quiet c hq c₁ c₂ h₁ h₂

/-- 第 2 级：相对 `κ⃗ ≤ 0` 的"至少 r"机器不可能发生分支步。 -/
theorem atLeastLeFrom_zero_no_branch {M : RMachineAtLeast r} {c₀ : RConfig r}
    (hk : AtLeastLeFrom M c₀ 0) {c c' : RConfig r} (hreach : Reach M.next c₀ c) :
    ¬ AtLeastBranchStep M c c' := by
  intro hb
  exact absurd ((atLeastLeFrom_zero_iff M c₀).mp hk c hreach c' hb.1) hb.2

/-- 第 2 级（单调性）：`k ≤ k'` 时，`k` 层的界也是 `k'` 层的界。 -/
theorem atLeastLeFrom_mono {M : RMachineAtLeast r} {c₀ : RConfig r} {k k' : ℕ}
    (h : AtLeastLeFrom M c₀ k) (hk : k ≤ k') : AtLeastLeFrom M c₀ k' := by
  intro c n hrun
  exact Nat.le_trans (h c n hrun) hk

/-- 第 2 级（合成律）：从同一初始格局的两个界 `k`、`l` 合成 `k + l` 的界。 -/
theorem atLeastLeFrom_trans {M : RMachineAtLeast r} {c₀ : RConfig r} {k l : ℕ}
    (hk : AtLeastLeFrom M c₀ k) (_hl : AtLeastLeFrom M c₀ l) :
    AtLeastLeFrom M c₀ (k + l) := by
  intro c n hrun
  exact Nat.le_trans (hk c n hrun) (Nat.le_add_right k l)

/-- 第 2 级（后继递归合成律）：若 `c₀` 的每个直接后继都满足 `l` 层的相对界，则 `c₀`
满足 `l + 1` 层的相对界。 -/
theorem atLeastLeFrom_succ {M : RMachineAtLeast r} {c₀ : RConfig r} {l : ℕ}
    (h : ∀ c', M.next c₀ c' → AtLeastLeFrom M c' l) : AtLeastLeFrom M c₀ (l + 1) := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le (l + 1)
  | quiet hstep hsub =>
      exact Nat.le_trans (h _ hstep.1 _ _ hsub) (Nat.le_succ l)
  | branch hstep hsub =>
      exact Nat.succ_le_succ (h _ hstep.1 _ _ hsub)

/-- 第 2 级（安静首步的强化合成律）：若 `c₀` 读到标签 `0`，则它的每一步都是安静步，
不加层数；所有直接后继的 `l` 界直接给出 `c₀` 的 `l` 界。 -/
theorem atLeastLeFrom_of_lab_zero {M : RMachineAtLeast r} {c₀ : RConfig r} {l : ℕ}
    (him : (RRead c₀).lab = 0)
    (h : ∀ c', M.next c₀ c' → AtLeastLeFrom M c' l) : AtLeastLeFrom M c₀ l := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le l
  | quiet hstep hsub => exact h _ hstep.1 _ _ hsub
  | branch hstep _ => exact absurd him hstep.2

/-- 第 2 级（前缀传递律，安静版）：安静前驱与后继同界。 -/
theorem atLeastLeFrom_of_quietStep {M : RMachineAtLeast r} {c₀ c₁ : RConfig r} {k : ℕ}
    (hs : AtLeastQuietStep M c₀ c₁) (h : AtLeastLeFrom M c₀ k) :
    AtLeastLeFrom M c₁ k := by
  intro c n hrun
  exact h c n (AtLeastRunsExact.quiet hs hrun)

/-- 第 2 级（前缀传递律，分支版）：`c₀` 有 `k + 1` 的界且以分支步到达 `c₁`，则 `c₁`
有 `k` 的界（前缀分支步消耗一层）。 -/
theorem atLeastLeFrom_of_branchStep {M : RMachineAtLeast r} {c₀ c₁ : RConfig r} {k : ℕ}
    (hb : AtLeastBranchStep M c₀ c₁) (h : AtLeastLeFrom M c₀ (k + 1)) :
    AtLeastLeFrom M c₁ k := by
  intro c n hrun
  exact Nat.succ_le_succ_iff.mp (h c (n + 1) (AtLeastRunsExact.branch hb hrun))

/-! ## 第 3 级：`r = 2` 时与 CBTM 的无条件同构 -/

/-- 第 3 级：`toMachineAtLeast` 的后继关系（在二元格局上经 `RTwo.decCfg` 解码后取
"至少 r"机器的后继）。 -/
def toMachineAtLeastNext (M : RMachineAtLeast 2) (c c' : Config) : Prop :=
  M.next (RTwo.decCfg c) (RTwo.decCfg c')

/-- 第 3 级：`toMachineAtLeastNext` 的按定义展开。 -/
theorem toMachineAtLeastNext_iff (M : RMachineAtLeast 2) (c c' : Config) :
    toMachineAtLeastNext M c c' ↔ M.next (RTwo.decCfg c) (RTwo.decCfg c') :=
  Iff.rfl

/-- **第 3 级（`r = 2`：`RMachineAtLeast 2 → QC.Machine`）**：把"至少 2"机器搬运成二元
CBTM。后继关系经过解码定义，四条公理逐条搬运：

* `trigger`：`triggerAtLeast` 给出 `Fin 2` 索引的两个互异后继，正好满足 `Machine.trigger`
  的"**至少**两个相异后继"——这是"至少"变体不需要挑选后继的关键；
* `quiet` / `frame` / `project`：与 `RTwo.toMachine` 相同的搬运。 -/
def toMachineAtLeast (M : RMachineAtLeast 2) : Machine where
  next := toMachineAtLeastNext M
  trigger := by
    intro c him
    have hread : (RRead (RTwo.decCfg c)).lab ≠ 0 :=
      (RTwo.rRead_decCfg_lab_ne_zero_iff c).mpr him
    obtain ⟨f, hf, hinj⟩ := M.triggerAtLeast (RTwo.decCfg c) hread
    refine ⟨RTwo.encCfg (f 0), RTwo.encCfg (f 1), ?_, ?_, ?_⟩
    · rw [toMachineAtLeastNext_iff]
      simpa only [RTwo.encCfg_decCfg] using hf 0
    · rw [toMachineAtLeastNext_iff]
      simpa only [RTwo.encCfg_decCfg] using hf 1
    · intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (hinj (RTwo.encCfg_injective h))
  quiet := by
    intro c him c₁ c₂ h₁ h₂
    rw [toMachineAtLeastNext_iff] at h₁ h₂
    have hread : (RRead (RTwo.decCfg c)).lab = 0 :=
      (RTwo.rRead_decCfg_lab_zero_iff c).mpr him
    exact RTwo.decCfg_injective
      (M.quiet (RTwo.decCfg c) hread (RTwo.decCfg c₁) (RTwo.decCfg c₂) h₁ h₂)
  frame := by
    intro c c' hs n hn
    rw [toMachineAtLeastNext_iff] at hs
    exact RTwo.decSym_injective (M.frame (RTwo.decCfg c) (RTwo.decCfg c') hs n hn)
  project := by
    intro c c' hs him
    rw [toMachineAtLeastNext_iff] at hs
    have hread : (RRead (RTwo.decCfg c)).lab = 0 :=
      (RTwo.rRead_decCfg_lab_zero_iff c).mpr him
    exact (RTwo.decSym_lab_eq_zero_iff (c'.tape c.head)).mp
      (M.project (RTwo.decCfg c) (RTwo.decCfg c') hs hread)

/-- 第 3 级：`toMachineAtLeast` 的后继关系逐点刻画（按构造）。 -/
theorem toMachineAtLeast_next_iff (M : RMachineAtLeast 2) (c c' : Config) :
    (toMachineAtLeast M).next c c' ↔ M.next (RTwo.decCfg c) (RTwo.decCfg c') :=
  Iff.rfl

/-- 第 3 级：反向搬运的后继关系——二元机器的后继直接经 `RTwo.encCfg` 编码读取。 -/
def toAtLeastNext (M : Machine) (c c' : RConfig 2) : Prop :=
  M.next (RTwo.encCfg c) (RTwo.encCfg c')

/-- 第 3 级：`toAtLeastNext` 的按定义展开。 -/
theorem toAtLeastNext_iff (M : Machine) (c c' : RConfig 2) :
    toAtLeastNext M c c' ↔ M.next (RTwo.encCfg c) (RTwo.encCfg c') :=
  Iff.rfl

/-- **第 3 级（`QC.Machine → RMachineAtLeast 2`，无条件且不需要后继挑选）**：把二元
CBTM 搬运成"至少 2"机器。与 `RTwo.toRMachine` 需要 `Classical.choose` 在标记处
**挑选**一对后继形成鲜明对比：`Machine.trigger` 的"至少两个后继"**恰好**就是
`triggerAtLeast` 的要求，所以整关系搬运就能满足全部公理，不需要任何后继个数上界。 -/
def toAtLeastOfMachine (M : Machine) : RMachineAtLeast 2 where
  next := toAtLeastNext M
  triggerAtLeast := by
    intro c hc
    have him : (Read (RTwo.encCfg c)).im = true :=
      (RTwo.read_encCfg_im_true_iff c).mpr hc
    obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := M.trigger (RTwo.encCfg c) him
    refine ⟨fun i : Fin 2 => if i = 0 then RTwo.decCfg c₁ else RTwo.decCfg c₂, ?_, ?_⟩
    · intro i
      rw [toAtLeastNext_iff]
      show M.next (RTwo.encCfg c) (RTwo.encCfg (if i = 0 then RTwo.decCfg c₁ else RTwo.decCfg c₂))
      by_cases hi : i = 0
      · rw [if_pos hi]
        simpa only [RTwo.decCfg_encCfg] using h₁
      · rw [if_neg hi]
        simpa only [RTwo.decCfg_encCfg] using h₂
    · exact RTwo.fin2_ite_injective _ _ (fun h => hne (RTwo.decCfg_injective h))
  quiet := by
    intro c hc c₁ c₂ h₁ h₂
    rw [toAtLeastNext_iff] at h₁ h₂
    exact RTwo.encCfg_injective
      (M.quiet (RTwo.encCfg c) ((RTwo.read_encCfg_im_false_iff c).mpr hc)
        (RTwo.encCfg c₁) (RTwo.encCfg c₂) h₁ h₂)
  frame := by
    intro c c' hs n hn
    rw [toAtLeastNext_iff] at hs
    exact RTwo.encSym_injective (M.frame (RTwo.encCfg c) (RTwo.encCfg c') hs n hn)
  project := by
    intro c c' hs hc
    rw [toAtLeastNext_iff] at hs
    have him : (Read (RTwo.encCfg c)).im = false :=
      (RTwo.read_encCfg_im_false_iff c).mpr hc
    exact (RTwo.encSym_lab_zero_iff (c'.tape c.head)).mp
      (M.project (RTwo.encCfg c) (RTwo.encCfg c') hs him)

/-- 第 3 级：`toAtLeastOfMachine` 的后继关系逐点刻画（按构造）。 -/
theorem toAtLeastOfMachine_next_iff (M : Machine) (c c' : RConfig 2) :
    (toAtLeastOfMachine M).next c c' ↔ M.next (RTwo.encCfg c) (RTwo.encCfg c') :=
  Iff.rfl

/-- **第 3 级（单向同构：CBTM → 至少 2 → CBTM 在关系层面是恒等）**。 -/
theorem toMachineAtLeast_toAtLeastOfMachine_next_iff (M : Machine) (c c' : Config) :
    (toMachineAtLeast (toAtLeastOfMachine M)).next c c' ↔ M.next c c' := by
  rw [toMachineAtLeast_next_iff, toAtLeastOfMachine_next_iff]
  simp only [RTwo.decCfg_encCfg]

/-- **第 3 级（单向同构：至少 2 → CBTM → 至少 2 在关系层面是恒等）**。

这正是 `RTwoIso` 反向不对称的消除：`RTwo.toRMachine ∘ RTwo.toMachine` 只在"恰 2"输入
上忠实（`RTwo.toRMachine_toMachine_next_iff`，且需 `RTwo.pick` 式的后继挑选），而
`toAtLeastOfMachine ∘ toMachineAtLeast` 对**任意**"至少 2"机器都逐点忠实。 -/
theorem toAtLeastOfMachine_toMachineAtLeast_next_iff (M : RMachineAtLeast 2)
    (c c' : RConfig 2) :
    (toAtLeastOfMachine (toMachineAtLeast M)).next c c' ↔ M.next c c' := by
  rw [toAtLeastOfMachine_next_iff, toMachineAtLeast_next_iff]
  simp only [RTwo.encCfg_decCfg]

/-- **第 3 级（`r = 2` 的无条件同构，打包）**：两个方向的复合都是关系层面的恒等。 -/
theorem r2_unconditional_iso :
    (∀ (M : Machine) (c c' : Config),
      (toMachineAtLeast (toAtLeastOfMachine M)).next c c' ↔ M.next c c') ∧
    (∀ (M : RMachineAtLeast 2) (c c' : RConfig 2),
      (toAtLeastOfMachine (toMachineAtLeast M)).next c c' ↔ M.next c c') :=
  ⟨toMachineAtLeast_toAtLeastOfMachine_next_iff, toAtLeastOfMachine_toMachineAtLeast_next_iff⟩

/-! ### 第 3 级：精确计数 run 的逐转移搬运 -/

/-- 第 3 级：`r = 2` 的"至少 r"精确计数 run 搬运为二元精确计数 run（分支步数不变）。 -/
theorem atLeastRunsExact_to_binary {M : RMachineAtLeast 2} :
    ∀ {c : RConfig 2} {n : ℕ} {c' : RConfig 2},
      AtLeastRunsExact M c n c' →
      KappaRelative.RunsExact (toMachineAtLeast M) (RTwo.encCfg c) n (RTwo.encCfg c') := by
  intro c n c' h
  induction h with
  | refl c => exact KappaRelative.RunsExact.refl (RTwo.encCfg c)
  | quiet hstep _ ih =>
      refine KappaRelative.RunsExact.quiet ⟨?_, ?_⟩ ih
      · rw [toMachineAtLeast_next_iff]
        simpa only [RTwo.encCfg_decCfg] using hstep.1
      · exact (RTwo.read_encCfg_im_false_iff _).mpr hstep.2
  | branch hstep _ ih =>
      refine KappaRelative.RunsExact.branch ⟨?_, ?_⟩ ih
      · rw [toMachineAtLeast_next_iff]
        simpa only [RTwo.encCfg_decCfg] using hstep.1
      · exact (RTwo.read_encCfg_im_true_iff _).mpr hstep.2

/-- 第 3 级：二元精确计数 run 搬运为"至少 r"精确计数 run（分支步数不变）。

对**任意**二元格局 `a` 成立：终点解码为 `RTwo.decCfg a'`。 -/
theorem atLeastRunsExact_of_binaryRunsExact {M : RMachineAtLeast 2} :
    ∀ {a : Config} {n : ℕ} {a' : Config},
      KappaRelative.RunsExact (toMachineAtLeast M) a n a' →
      AtLeastRunsExact M (RTwo.decCfg a) n (RTwo.decCfg a') := by
  intro a n a' h
  induction h with
  | refl a => exact AtLeastRunsExact.refl (RTwo.decCfg a)
  | quiet hstep _ ih =>
      refine AtLeastRunsExact.quiet ⟨?_, ?_⟩ ih
      · exact hstep.1
      · exact (RTwo.rRead_decCfg_lab_zero_iff _).mpr hstep.2
  | branch hstep _ ih =>
      refine AtLeastRunsExact.branch ⟨?_, ?_⟩ ih
      · exact hstep.1
      · exact (RTwo.rRead_decCfg_lab_ne_zero_iff _).mpr hstep.2

/-- 第 3 级：从编码起点出发的二元精确计数 run 搬运回"至少 r"run。 -/
theorem atLeastRunsExact_of_runsExact_enc {M : RMachineAtLeast 2} {c₀ : RConfig 2}
    {c : Config} {n : ℕ}
    (h : KappaRelative.RunsExact (toMachineAtLeast M) (RTwo.encCfg c₀) n c) :
    AtLeastRunsExact M c₀ n (RTwo.decCfg c) := by
  have h' := atLeastRunsExact_of_binaryRunsExact (M := M) h
  rwa [RTwo.encCfg_decCfg] at h'

/-- **第 3 级（`κ⃗` 严格保持）**：`r = 2` 时"至少 r"机器与二元 CBTM 的相对 `κ⃗` 完全
一致：`AtLeastLeFrom M c₀ k ↔ KappaRelative.KappaLeFrom (toMachineAtLeast M)
(RTwo.encCfg c₀) k`。

证明是双向的逐转移搬运：精确计数 run 与二元精确计数 run 一一对应，分支步数（层数）
**完全不变**（`r = 2` 恰好消去 `⌈log₂ r⌉ = 1` 因子）。 -/
theorem kappa_preserved_atLeast (M : RMachineAtLeast 2) (c₀ : RConfig 2) (k : ℕ) :
    AtLeastLeFrom M c₀ k ↔
      KappaRelative.KappaLeFrom (toMachineAtLeast M) (RTwo.encCfg c₀) k := by
  constructor
  · intro h c n hr
    exact h (RTwo.decCfg c) n (atLeastRunsExact_of_runsExact_enc (M := M) hr)
  · intro h c n hr
    exact h (RTwo.encCfg c) n (atLeastRunsExact_to_binary (M := M) hr)

/-- **第 3 级（0 层判定的无条件化）**：`r = 2` 时"是否有选择"在"至少 r"模型与二元
CBTM 中完全相同——`κ⃗` 理论不依赖 `trigger` 的强弱。 -/
theorem atLeast_two_zero_iff_binary_zero (M : RMachineAtLeast 2) (c₀ : RConfig 2) :
    AtLeastLeFrom M c₀ 0 ↔
      KappaRelative.KappaLeFrom (toMachineAtLeast M) (RTwo.encCfg c₀) 0 :=
  kappa_preserved_atLeast M c₀ 0

/-! ## 第 4 级："恰 r" 与 "至少 r" 的严格包含关系 -/

/-- **第 4 级（恰 r ⇒ 至少 r）**：把 `RTrigger.RMachine` 的**后继关系统原样保留**、
丢掉 `trigger` 的覆盖性（第三个合取项），即得"至少 r"机器。

由于两个结构使用相同的格局类型 `RConfig r`，这个嵌入在关系层面是**恒等**
（`exact_implies_atLeast_next_iff`），因此两套 `κ⃗` 理论可以逐条比较。 -/
def exact_implies_atLeast (M : RTrigger.RMachine r) : RMachineAtLeast r where
  next := M.next
  triggerAtLeast := by
    intro c hc
    obtain ⟨f, hf, hinj, -⟩ := M.trigger c hc
    exact ⟨f, hf, hinj⟩
  quiet := M.quiet
  frame := M.frame
  project := M.project

/-- 第 4 级：嵌入是后继关系层面的恒等。 -/
theorem exact_implies_atLeast_next_iff (M : RTrigger.RMachine r) (c c' : RConfig r) :
    (exact_implies_atLeast M).next c c' ↔ M.next c c' :=
  Iff.rfl

/-- 第 4 级：`RTrigger.RMachine` 的精确计数 run 搬入"至少 r"理论（层数不变）。 -/
theorem atLeastRunsExact_of_rrunsExact {M : RTrigger.RMachine r} :
    ∀ {c : RConfig r} {n : ℕ} {c' : RConfig r},
      RTrigger.RRunsExact M c n c' →
      AtLeastRunsExact (exact_implies_atLeast M) c n c' := by
  intro c n c' h
  induction h with
  | refl c => exact AtLeastRunsExact.refl c
  | quiet hstep _ ih => exact AtLeastRunsExact.quiet ⟨hstep.1, hstep.2⟩ ih
  | branch hstep _ ih => exact AtLeastRunsExact.branch ⟨hstep.1, hstep.2⟩ ih

/-- 第 4 级："至少 r"理论的精确计数 run 搬回 `RTrigger.RMachine`（层数不变）。 -/
theorem rrunsExact_of_atLeastRunsExact {M : RTrigger.RMachine r} :
    ∀ {c : RConfig r} {n : ℕ} {c' : RConfig r},
      AtLeastRunsExact (exact_implies_atLeast M) c n c' →
      RTrigger.RRunsExact M c n c' := by
  intro c n c' h
  induction h with
  | refl c => exact RTrigger.RRunsExact.refl c
  | quiet hstep _ ih => exact RTrigger.RRunsExact.quiet ⟨hstep.1, hstep.2⟩ ih
  | branch hstep _ ih => exact RTrigger.RRunsExact.branch ⟨hstep.1, hstep.2⟩ ih

/-- **第 4 级（`κ⃗` 层数刻画一致）**：把"恰 r"机器看成"至少 r"机器后，相对 `κ⃗` 的
**每一层**界都完全相同（不只是 0 层）。 -/
theorem exact_kappa_iff_atLeast_kappa (M : RTrigger.RMachine r) (c₀ : RConfig r) (k : ℕ) :
    AtLeastLeFrom (exact_implies_atLeast M) c₀ k ↔ RTrigger.RLeFrom M c₀ k := by
  constructor
  · intro h c n hr
    exact h c n (atLeastRunsExact_of_rrunsExact hr)
  · intro h c n hr
    exact h c n (rrunsExact_of_atLeastRunsExact hr)

/-- **第 4 级（`exact_zero_iff_atLeast_zero`，两种变体的 0 层刻画一致）**：对任何
`RTrigger.RMachine r`，把它嵌入"至少 r"理论后，`κ⃗` 的 0 层判定**完全相同**。

这是文件头结论"`κ⃗` 理论不依赖 '至少 r' 与 '恰 r' 的选择"的机检形式。 -/
theorem exact_zero_iff_atLeast_zero (M : RTrigger.RMachine r) (c₀ : RConfig r) :
    AtLeastLeFrom (exact_implies_atLeast M) c₀ 0 ↔ RTrigger.RLeFrom M c₀ 0 :=
  exact_kappa_iff_atLeast_kappa M c₀ 0

/-! ### 第 4 级：反向不成立（机检包装 `atLeast_not_implies_exact`）

`RTwo.threeSuccMachine` 是一台在标记处有 **3** 个互异后继的二元 CBTM。把它经
`toAtLeastOfMachine` 拉回，得到一台"至少 2"机器（3 个后继当然 ≥ 2 个）；但 `Fin 2`
索引的单射枚举无法覆盖 3 个互异后继，所以它不对应任何 `RTrigger.RMachine 2`。
这与 `RTwo.no_faithful_rmachine_of_threeSucc`（三路分支机器不对应 `RMachine 2`）是同一
事实在两套公理语言中的表述。 -/

/-- 第 4 级：由 `RTwo.threeSuccMachine` 拉回的"至少 2"反例机器（在标记处有 3 个后继）。 -/
def threeSuccAtLeastMachine : RMachineAtLeast 2 :=
  toAtLeastOfMachine RTwo.threeSuccMachine

/-- **第 4 级（`atLeast_not_implies_exact`）**：存在一台 `RMachineAtLeast 2`，它不对应
任何 `RTrigger.RMachine 2`（即没有任何"恰 2"机器的后继关系与它逐点相同）。

因此"至少 r"严格弱于"恰 r"：第 4 级的正向嵌入 `exact_implies_atLeast` 不是满射。 -/
theorem atLeast_not_implies_exact :
    ∃ M : RMachineAtLeast 2,
      ¬ ∃ R : RTrigger.RMachine 2, ∀ c c', R.next c c' ↔ M.next c c' := by
  refine ⟨toAtLeastOfMachine RTwo.threeSuccMachine, ?_⟩
  rintro ⟨R, hR⟩
  have hq : (RRead (RTwo.decCfg RTwo.markedCfg)).lab ≠ 0 := by
    rw [RTwo.rRead_decCfg_lab_ne_zero_iff]
    exact RTwo.markedCfg_read
  have h1 : R.next (RTwo.decCfg RTwo.markedCfg) (RTwo.decCfg (RTwo.markedSucc 1)) := by
    rw [hR, toAtLeastOfMachine_next_iff, RTwo.decCfg_encCfg]
    exact RTwo.markedSucc_next.1
  have h2 : R.next (RTwo.decCfg RTwo.markedCfg) (RTwo.decCfg (RTwo.markedSucc 2)) := by
    rw [hR, toAtLeastOfMachine_next_iff, RTwo.decCfg_encCfg]
    exact RTwo.markedSucc_next.2.1
  have h3 : R.next (RTwo.decCfg RTwo.markedCfg) (RTwo.decCfg (RTwo.markedSucc 3)) := by
    rw [hR, toAtLeastOfMachine_next_iff, RTwo.decCfg_encCfg]
    exact RTwo.markedSucc_next.2.2
  have ha : RTwo.decCfg (RTwo.markedSucc 1) ≠ RTwo.decCfg (RTwo.markedSucc 2) :=
    fun h => RTwo.markedSucc_distinct.1 (RTwo.decCfg_injective h)
  have hb : RTwo.decCfg (RTwo.markedSucc 1) ≠ RTwo.decCfg (RTwo.markedSucc 3) :=
    fun h => RTwo.markedSucc_distinct.2.1 (RTwo.decCfg_injective h)
  have hc : RTwo.decCfg (RTwo.markedSucc 2) ≠ RTwo.decCfg (RTwo.markedSucc 3) :=
    fun h => RTwo.markedSucc_distinct.2.2 (RTwo.decCfg_injective h)
  obtain ⟨f, hf, hinj, hcov⟩ := R.trigger (RTwo.decCfg RTwo.markedCfg) hq
  exact RTwo.no_two_enum_of_three (R := R.next) (q := RTwo.decCfg RTwo.markedCfg)
    h1 h2 h3 ha hb hc ⟨f, hf, hinj, hcov⟩

/-- 第 4 级：`atLeast_not_implies_exact` 的"非满射"包装形式——嵌入
`exact_implies_atLeast` 不是满射。 -/
theorem not_every_atLeast_is_exact :
    ¬ ∀ M : RMachineAtLeast 2,
      ∃ R : RTrigger.RMachine 2, ∀ c c', R.next c c' ↔ M.next c c' := by
  intro h
  obtain ⟨M, hM⟩ := atLeast_not_implies_exact
  exact hM (h M)

end RAtLeast
end QC

/-! ## 公理审计：全部主定理只用 Lean 核心公理

本文件没有自造公理、没有 `sorry`/`admit`/`native_decide`。

* 第 1、2、4 级（"至少 r"机器、`κ⃗` 理论、"恰 r ⇒ 至少 r"与 `κ⃗` 零层一致）的定理
  只依赖 `propext`、`Quot.sound`；
* 第 3 级的搬运定理（`toMachineAtLeast`、`toAtLeastOfMachine`、`kappa_preserved_atLeast`
  等）的审计输出额外含 `Classical.choice`。这一项**不是**本文件在标记处挑选后继所致
  （恰好相反：`toAtLeastOfMachine` 不需要 `RTwo.pick` 式的挑选），而是继承自 `RTwo` 的
  `ZMod 2` 可判定性/编解码引理：例如 `RTwo.encCfg_decCfg`、`RTwo.encSym_decSym`
  本身就已依赖 `Classical.choice`（Mathlib 的 `ZMod` 的 `DecidableEq` 是经典实例，见
  `RTwo.zmod2_eq_zero_or_eq_one` 的 `decide` 证明），这些引理是格局编解码桥的组成部分。
  `Classical.choice` 是 Lean 核心公理，与 `propext`、`Quot.sound` 同属标准公理集。 -/

#print axioms QC.RAtLeast.RMachineAtLeast
#print axioms QC.RAtLeast.RMachineAtLeast.noMark_step
#print axioms QC.RAtLeast.RMachineAtLeast.deterministic_of_classical
#print axioms QC.RAtLeast.AtLeastRunsExact
#print axioms QC.RAtLeast.atLeastLeFrom_zero_iff
#print axioms QC.RAtLeast.atLeastLeFrom_zero_det
#print axioms QC.RAtLeast.atLeastLeFrom_zero_no_branch
#print axioms QC.RAtLeast.atLeastLeFrom_mono
#print axioms QC.RAtLeast.atLeastLeFrom_trans
#print axioms QC.RAtLeast.atLeastLeFrom_succ
#print axioms QC.RAtLeast.toMachineAtLeast
#print axioms QC.RAtLeast.toMachineAtLeast_next_iff
#print axioms QC.RAtLeast.toAtLeastOfMachine
#print axioms QC.RAtLeast.toAtLeastOfMachine_next_iff
#print axioms QC.RAtLeast.toMachineAtLeast_toAtLeastOfMachine_next_iff
#print axioms QC.RAtLeast.toAtLeastOfMachine_toMachineAtLeast_next_iff
#print axioms QC.RAtLeast.r2_unconditional_iso
#print axioms QC.RAtLeast.atLeastRunsExact_to_binary
#print axioms QC.RAtLeast.atLeastRunsExact_of_binaryRunsExact
#print axioms QC.RAtLeast.kappa_preserved_atLeast
#print axioms QC.RAtLeast.atLeast_two_zero_iff_binary_zero
#print axioms QC.RAtLeast.exact_implies_atLeast
#print axioms QC.RAtLeast.exact_implies_atLeast_next_iff
#print axioms QC.RAtLeast.exact_kappa_iff_atLeast_kappa
#print axioms QC.RAtLeast.exact_zero_iff_atLeast_zero
#print axioms QC.RAtLeast.threeSuccAtLeastMachine
#print axioms QC.RAtLeast.atLeast_not_implies_exact
#print axioms QC.RAtLeast.not_every_atLeast_is_exact
