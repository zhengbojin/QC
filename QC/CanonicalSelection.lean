/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.CBTM
import QC.KappaRelative
import QC.SelectionNondet
import QC.FactorArith
import QC.PrimeAtom
import QC.CBTMPoly

/-!
# QC.CanonicalSelection：读法 B —— 多值选择不能被单值函数表达；唯一可确定化的是
规范选择（取最小）；规范选择的代价是公开问题

本文件在 ACC₀-CBTM 四公理框架（`QC.CBTM`）与已有算术层（`QC.FactorArith`、
`QC.PrimeAtom`）上机检「读法 B」的三句话：

1. **多值选择不能被单值函数表达。** 读到虚部标记 `1` 的格局（选择点）按
   `Machine.trigger` 公理必须分裂为两个相异后继；于是「当前格局的后继关系」不是
   任何函数 `f` 的图（`multi_valued_needs_branch`）。等价的正面形式：
   `HasMultipleSucc M c ↔ ¬ ∃ f, ∀ c', M.next c c' → c' = f c`
   （`multiple_iff_not_functional`）——「后继是多值的」与「后继不能写成函数」是同一件事。
2. **确定性运行是函数。** 读到虚部 `0` 的格局后继**唯一**（`Machine.quiet` 公理，
   `det_step_function`）；相对 κ = 0 的运行在「有后继」的可达格局上可构造出唯一的后继
   选择函数（`det_run_selector`），并用 `KappaRelative.kappaLeFrom_zero_iff` 把
   0 层直接翻译成「一切步都读到虚部 0」。
3. **唯一可确定化的是规范选择（取最小）。** 一般的关系（如「`p` 是 `N` 的任一素因子」）
   是多值的，不能是函数（`prime_factor_relation_not_functional`；反例 `N = 6` 有素因子
   `2` 与 `3`）。但**规范选择** `N ↦ smallestPrimeFactor N` 是总函数
   （`canonical_selector_exists`、`canonical_selector_total`），其关系是单值的
   （`canonical_is_functional`、`canonical_relation_single_valued`），且最小元唯一
   （`canonical_selection_exists_and_unique`）。这恰是第 3 级纯逻辑二分
   （`selection_dichotomy`）的左支（`canonical_is_functional_via_dichotomy`）。
4. **规范选择的代价是公开问题。** 本文件只给出 `CanonicalCostOpen` 的**显式 Prop 接口**
   （第 5 级），**不证明也不否定**它。对「无代价限制」的退化模型它为假
   （`not_canonicalCostOpen_trivial`），故接口不空洞。

## 分级机检清单

**第 1 级（多值 ⟹ 非函数）**
* `unique_succ_of_quiet`：`Machine.quiet` 的直接包装（quiet 步后继唯一）；
* `multi_valued_needs_branch`：有两个相异后继的格局，其后继关系不是任何函数 `f` 的图
  （任务规定的形式：`∀ c', M.next c c' → c' = f c`）；
* `not_functional_of_two_values` / `relation_not_functional_of_multiple`：一般关系版本；
* `multiple_iff_not_functional`：上述的**逆否**——后继不是函数图 ⟺ 存在两个相异后继；
* `selection_not_functional`：选择点（读到虚部 `1`）上的后继必非函数。

**第 2 级（确定性运行是函数）**
* `det_step_function`：quiet 格局的后继**条件唯一**（存在后继 ⇒ 唯一）。
  任务原本要求的无条件形式 `∃! c', M.next c c'` **不可证**——见
  `det_step_function_unconditional_fails`（反例为 `CBTMPoly.haltMachine`，
  它在安静格局 `haltCfg` 上立即停机：`Machine.quiet` 只要求唯一性、不要求存在性）；
* `kappa_zero_run_function`：相对 κ = 0 时，可达而且**有后继**的安静格局上后继唯一
  （条件化的最强版本）；`kappa_zero_run_function_of_kappa` 把 `(Read c).im = false`
  从 `h0` **推出**（引用 `KappaRelative.kappaLeFrom_zero_iff`）；
* `kappa_zero_run_atMostOne`：无条件形式——可达格局上至多一个后继
  （`KappaRelative.kappaLeFrom_zero_det` 的重述）；
* `det_run_selector`：**函数形式**的最强版本——在子类型
  `{c // Reach … ∧ ∃ c', M.next c c'}` 上存在**唯一**的后继选择函数；
* `haltMachine_kappaLeFrom_zero` + `kappa_zero_run_function_unconditional_fails`：
  无条件的 `∃!` 形式同样不可证（机器可以一步都不走）。

**第 3 级（纯逻辑二分，主定理之一）**
* `selection_dichotomy`：关系要么是函数图、要么有两点两值（**需要 `[Nonempty β]`**）；
* `selection_dichotomy_option`：`β` 可以为空的无条件版本（左支换成 `Option` 值选取函数）；
* `selection_dichotomy_without_nonempty_fails`：机检反例，说明 `[Nonempty β]` 假设
  **不能去掉**（`α = Unit`、`β = Empty` 时两个分支都为假）；
* `functional_iff_no_multiple`：两种表述的等价。

**第 4 级（规范选择是函数）**
* `PrimeFactorRelation` / `prime_factor_relation_multivalued` /
  `prime_factor_relation_not_functional`：任意素因子选择是多值的、不能函数化；
* `canonical_selector_exists`：`∀ N, 2 ≤ N → Nat.Prime (smallestPrimeFactor N) ∧
  smallestPrimeFactor N ∣ N`（引用 `FactorArith.spf_prime`、`spf_dvd`）；
* `canonical_selector_total`：最小素因子是**总函数**的显式形式；
* `CanonicalSelectionRel` / `canonical_is_functional` / `canonical_relation_single_valued`：
  规范选择关系是单值关系（第 3 级二分的左支）；
* `canonical_dichotomy_left` / `canonical_is_functional_via_dichotomy`：把第 3 级二分
  应用到规范选择关系上，**右支被机检排除**、左支成立；
* `canonical_selection_exists`：`∀ N p, 2 ≤ N → Nat.Prime p → p ∣ N →
  smallestPrimeFactor N ≤ p`（引用 `FactorArith.spf_min`）；
* `canonical_min_unique` / `canonical_selection_exists_and_unique`：最小元唯一，
  且在 `SelectionSet N` 中**存在唯一**的最小元；
* `canonical_selector_yields_factor`：规范选择立即给出非平凡因子
  （引用 `FactorArith.factoring_iff_selection`）；
* `selection_witness_necessary`：引用零公理的 `PrimeAtom.selection_necessary`——
  任何「由选择定义」的接受都有一个被选出的原子见证。

**第 5 级（代价是公开问题）**
* `CostModel` / `CanonicalCostOpen Cost`：**抽象代价模型**上的公开问题接口
  （`Cost : (ℕ → ℕ) → Prop` 是模型参数，`Cost f` 读作「函数 `f` 在该模型下可行」）；
* `PolyCost StepCount`：由本工程 `CBTMPoly.IsPolynomial` 参数化的多项式代价模型，
  `canonicalCostOpen_poly_iff` 给出其展开形式；
* `canonical_selection_cost_open_interface`：任务规定的 Prop 值接口（+ `_iff` 展开）；
* `not_canonicalCostOpen_trivial`：**非空洞性**——对 `Cost := fun _ => True` 命题为假
  （`smallestPrimeFactor` 就是见证）；`canonicalCostOpen_false_cost` /
  `canonicalCostOpen_nontrivial_true`：命题也可为真，故它是一个真实的两值命题；
* 诚实边界（**为什么第 5 级必须用抽象接口**）：`oneStepResult` / `oneStepNext` /
  `oneStepMachine` 机检 —— CBTM 的 `next` 是任意关系、不要求可计算，因此**任意**函数
  `f` 都能被一台「机器」在**一步**内算出（`any_function_computable_in_one_step`），
  特别地 `smallestPrimeFactor` 也在一步内（`spf_computable_in_one_step`）。所以
  「计算 `smallestPrimeFactor N` 的步数」**不能**在本工程的 CBTM 上形式化为复杂度量；
  把它写进 `CanonicalCostOpen` 会得到一个**可证为假**的命题（不是公开问题），
  故本文件改用抽象代价模型 `Cost`（及其多项式实例 `PolyCost`）。

**第 6 级（合成主陈述）**
* `ReadingB`：读法 B 的**五条陈述**（作为命题数据，不是证明）；
* `readingB`：按代价模型参数化地给出这五条陈述；
* `ReadingBProven` + `readingB_proven`：前四条（已机检）打包为结构；
* `readingB_first_four_proven`：逐条核对 `readingB` 的前四个字段确实已被证明；
* `readingB_statement Cost := ReadingBProven ∧ CanonicalCostOpen Cost`：
  作为**陈述**（`def`，不是定理）；
* `readingB_statement_iff` / `readingB_of_cost_open`：它等价于代价接口；若代价接口被
  填上，则整个读法 B 成立；
* `not_readingB_statement_trivial`：`Cost = ⊤` 时该陈述**为假**，故它不能被无条件断言；
  `readingB_statement_false_cost`：`Cost = ⊥` 时成立——真值确实依赖代价模型。

## 诚实边界

1. **`selection_dichotomy` 需要 `[Nonempty β]`。** 任务给出的签名在 `β` 为空时是**假命题**
   （`α = Unit`、`β = Empty`），机检反例见
   `selection_dichotomy_without_nonempty_fails`。本文件给出带假设的最强版本，以及
   `Option` 值选取函数的无条件版本。**卡点已如实机检，而非跳过。**
2. **`∃!` 的存在性不能从 `Machine.quiet` / `KappaLeFrom … 0` 推出。**
   `haltMachine` 在安静格局上立即停机，是无条件形式的反例。因此第 2 级的两条定理都是
   **条件形式**（「存在后继」⇒ 唯一）或子类型上的函数形式；无条件的「至多一个」版本
   `kappa_zero_run_atMostOne` 已给出。
3. **第 5 级的代价接口是抽象的、未证明也未否定。** 本文件不证明「整数分解不属于 P」、
   也不证明其反面；`CanonicalCostOpen Cost` 只是一个显式接口。对真实计算模型
   `Cost`，它就是公开问题；接口非空洞（见上），且对退化 `Cost` 其真值可两面取到，
   故它不是恒真/恒假的空洞命题。
4. **不声称任何复杂性分离。** 本文件不涉及 P、NP、BQP 的类包含关系，不声称
   `P ≠ BQP` 或任何下界；第 3 级的二分是纯逻辑事实，第 4 级是纯算术事实。
5. 本文件只新增 `QC/CanonicalSelection.lean`；**不修改** `lakefile.toml` / `QC.lean` /
   `Main.lean`，不 commit。
6. 全文无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；文件末 `#print axioms`
   给出审计。

## 关于任务提示中常量的说明（以 `#check` 为准）

* `Function.update_same` / `Function.update_noteq` 在本工程所用 Lean/Mathlib 中**不存在**，
  实际常量是 `Function.update_self` / `Function.update_of_ne`（本文件已改用后者）；
* `KappaRelative.kappaLeFrom_zero_iff`、`KappaRelative.kappaLeFrom_zero_det`、
  `SelectionNondet.HasMultipleSucc` / `selection_iff_multiple`、
  `FactorArith.spf_prime` / `spf_dvd` / `spf_min` / `factoring_iff_selection`、
  `PrimeAtom.selection_necessary`、`CBTMPoly.IsPolynomial` / `haltMachine` 等
  均按任务要求先 `#check` 后使用（签名见各自文件）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace CanonSel

/-! ## 第 1 级：多值选择不能被单值函数表达 -/

/-- **第 1 级（quiet 步后继唯一）**：读到虚部 `0` 的格局后继唯一。

这是 `QC.CBTM` 的公理 `Machine.quiet` 的逐字包装。 -/
theorem unique_succ_of_quiet {M : Machine} {c c₁ c₂ : Config}
    (h : (Read c).im = false) (h₁ : M.next c c₁) (h₂ : M.next c c₂) : c₁ = c₂ :=
  M.quiet c h c₁ c₂ h₁ h₂

/-- **第 1 级（一般关系，固定点的两值形式）**：若在点 `x` 处关系 `R` 有两个相异值
`y₁ ≠ y₂`，则 `R` 不是任何函数的图。 -/
theorem not_functional_of_two_values {α β : Type} {R : α → β → Prop} {x : α} {y₁ y₂ : β}
    (h₁ : R x y₁) (h₂ : R x y₂) (hne : y₁ ≠ y₂) :
    ¬ ∃ f : α → β, ∀ x y, R x y → y = f x := by
  rintro ⟨f, hf⟩
  exact hne ((hf x y₁ h₁).trans (hf x y₂ h₂).symm)

/-- **第 1 级（一般关系版本）**：存在两点两值时关系不是函数图。 -/
theorem relation_not_functional_of_multiple {α β : Type} {R : α → β → Prop}
    (h : ∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂) :
    ¬ ∃ f : α → β, ∀ x y, R x y → y = f x := by
  obtain ⟨x, y₁, y₂, hR₁, hR₂, hne⟩ := h
  exact not_functional_of_two_values hR₁ hR₂ hne

/-- **第 1 级（主定理 `multi_valued_needs_branch`）**：有两个相异后继的格局，其后继关系
不能被单值函数表达。

即：不存在函数 `f`，使当前格局的**每个**后继 `c'` 都满足 `c' = f c`——两个相异后继会
同时等于 `f c`，矛盾。 -/
theorem multi_valued_needs_branch {M : Machine} {c : Config}
    (h : SelectionNondet.HasMultipleSucc M c) :
    ¬ ∃ f : Config → Config, ∀ c', M.next c c' → c' = f c := by
  obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := h
  rintro ⟨f, hf⟩
  exact hne ((hf c₁ h₁).trans (hf c₂ h₂).symm)

/-- **第 1 级（二分法的逆否，等价形式）**：后继关系是函数图，当且仅当没有两个相异后继。

左向：多值 ⇒ 非函数（`multi_valued_needs_branch`）；右向：若不存在两个相异后继，则在
「有后继」时取一个后继、无后继时取任意格局，即得函数化——「多值」与「非函数」在逻辑上
完全等价。 -/
theorem multiple_iff_not_functional {M : Machine} {c : Config} :
    SelectionNondet.HasMultipleSucc M c ↔
      ¬ ∃ f : Config → Config, ∀ c', M.next c c' → c' = f c := by
  constructor
  · exact fun h => multi_valued_needs_branch h
  · intro hnf
    by_contra hno
    have huniq : ∀ c₁ c₂ : Config, M.next c c₁ → M.next c c₂ → c₁ = c₂ := by
      intro c₁ c₂ h₁ h₂
      by_contra hne
      exact hno ⟨c₁, c₂, h₁, h₂, hne⟩
    classical
    apply hnf
    refine ⟨fun _ =>
      if hex : ∃ c', M.next c c' then Classical.choose hex else CBTMPoly.haltCfg, ?_⟩
    intro c' hc'
    have hex : ∃ c', M.next c c' := ⟨c', hc'⟩
    have hval : (if hex : ∃ c', M.next c c' then Classical.choose hex
        else CBTMPoly.haltCfg) = Classical.choose hex := by
      rw [dif_pos hex]
    rw [hval]
    exact huniq c' _ hc' (Classical.choose_spec hex)

/-- **第 1 级（选择点上的后继非函数）**：读到虚部 `1` 的格局（选择点）按 `trigger` 公理
分裂为两个相异后继，故其后继关系不是函数图。 -/
theorem selection_not_functional {M : Machine} {c : Config} (h : (Read c).im = true) :
    ¬ ∃ f : Config → Config, ∀ c', M.next c c' → c' = f c :=
  multi_valued_needs_branch (SelectionNondet.selection_implies_multiple M h)

/-! ## 第 2 级：确定性运行是函数 -/

/-- **第 2 级（条件形式 `det_step_function`）**：安静格局的后继**条件唯一**：
若存在后继，则恰好存在唯一一个。

**诚实说明**：任务要求的无条件形式 `∃! c', M.next c c'` **不能**从 `Machine.quiet` 推出
——`quiet` 只给唯一性、不给存在性；反例见
`det_step_function_unconditional_fails`。这里给出条件化的最强可证版本。 -/
theorem det_step_function {M : Machine} {c : Config} (h : (Read c).im = false) :
    (∃ c', M.next c c') → ∃! c', M.next c c' := by
  rintro ⟨c₀, hc₀⟩
  exact ⟨c₀, hc₀, fun c' hc' => M.quiet c h c' c₀ hc' hc₀⟩

/-- **第 2 级（诚实边界）**：无条件的 `det_step_function` **为假**——`haltMachine` 在安静
格局 `haltCfg` 上立即停机（没有后继）。所以「存在性」必须作为假设显式加入。 -/
theorem det_step_function_unconditional_fails :
    ¬ ∀ (M : Machine) (c : Config), (Read c).im = false → ∃! c', M.next c c' := by
  intro hall
  obtain ⟨c', hc', -⟩ :=
    hall CBTMPoly.haltMachine CBTMPoly.haltCfg CBTMPoly.haltCfg_read_im
  exact CBTMPoly.haltMachine_no_next_from_haltCfg c' hc'

/-- **第 2 级（`kappa_zero_run_function`，条件形式）**：相对 κ = 0 时，从 `c₀` 可达的
安静格局在有后继时后继唯一。 -/
theorem kappa_zero_run_function {M : Machine} {c₀ : Config}
    (h0 : KappaRelative.KappaLeFrom M c₀ 0) :
    ∀ c, Reach M.next c₀ c → (Read c).im = false → (∃ c', M.next c c') →
      ∃! c', M.next c c' := by
  intro c _hr hf hex
  exact det_step_function hf hex

/-- **第 2 级（强化版：`kappaLeFrom_zero_iff` 的应用）**：相对 κ = 0 时，可达而且有后继
的格局**必然**读到虚部 `0`，故后继唯一。

这里 `(Read c).im = false` 不是假设，而是从 `KappaRelative.kappaLeFrom_zero_iff` 与存在性
**推出**的。 -/
theorem kappa_zero_run_function_of_kappa {M : Machine} {c₀ : Config}
    (h0 : KappaRelative.KappaLeFrom M c₀ 0) :
    ∀ c, Reach M.next c₀ c → (∃ c', M.next c c') → ∃! c', M.next c c' := by
  intro c hr hex
  obtain ⟨c', hc'⟩ := hex
  have hf : (Read c).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M c₀).mp h0 c hr c' hc'
  exact det_step_function hf ⟨c', hc'⟩

/-- **第 2 级（无条件的「至多一个」形式）**：相对 κ = 0 时，可达格局上后继至多一个。

这是**不需要存在性假设**的无条件陈述（`KappaRelative.kappaLeFrom_zero_det` 的重述）；
「恰好一个」需要额外假设，见 `kappa_zero_run_function_unconditional_fails`。 -/
theorem kappa_zero_run_atMostOne {M : Machine} {c₀ : Config}
    (h0 : KappaRelative.KappaLeFrom M c₀ 0) :
    ∀ c, Reach M.next c₀ c → ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ :=
  KappaRelative.kappaLeFrom_zero_det h0

/-- **第 2 级（函数形式的最强版本 `det_run_selector`）**：相对 κ = 0 时，后继关系在
「可达且有后继」的子类型上由**唯一**的函数实现。

域取子类型 `{c // Reach M.next c₀ c ∧ ∃ c', M.next c c'}`：在这个域上每一步都有后继，
故存在性由定义给出；唯一性由 `Machine.quiet` 与 0 层刻画（`kappaLeFrom_zero_iff`）给出。
这把「确定性运行是函数」形式化成了真正的函数存在唯一性，而不是只绕过健全性。 -/
theorem det_run_selector {M : Machine} {c₀ : Config}
    (h0 : KappaRelative.KappaLeFrom M c₀ 0) :
    ∃! F : {c : Config // Reach M.next c₀ c ∧ ∃ c', M.next c c'} → Config,
      ∀ x, M.next x.1 (F x) := by
  classical
  refine ⟨fun x => Classical.choose x.2.2, fun x => Classical.choose_spec x.2.2, ?_⟩
  intro G hG
  funext x
  have hf : (Read x.1).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M c₀).mp h0 x.1 x.2.1
      (Classical.choose x.2.2) (Classical.choose_spec x.2.2)
  exact M.quiet x.1 hf (G x) (Classical.choose x.2.2) (hG x)
    (Classical.choose_spec x.2.2)

/-- `haltMachine` 从 `haltCfg` 出发的相对 κ 为 0（它一步都不走）。 -/
theorem haltMachine_kappaLeFrom_zero :
    KappaRelative.KappaLeFrom CBTMPoly.haltMachine CBTMPoly.haltCfg 0 := by
  refine (KappaRelative.kappaLeFrom_zero_iff _ _).mpr ?_
  intro c hr c' hnext
  have hc : c = CBTMPoly.haltCfg :=
    CBTMPoly.reach_eq_of_no_next CBTMPoly.haltMachine_no_next_from_haltCfg c hr
  rw [hc] at hnext
  exact absurd hnext (CBTMPoly.haltMachine_no_next_from_haltCfg c')

/-- **第 2 级（诚实边界）**：无条件的「κ = 0 ⇒ 可达安静格局后继唯一存在」**为假**
——`haltMachine`/`haltCfg` 是反例（相对 κ = 0，但安静格局一步都不走）。 -/
theorem kappa_zero_run_function_unconditional_fails :
    ¬ ∀ (M : Machine) (c₀ : Config), KappaRelative.KappaLeFrom M c₀ 0 →
      ∀ c, Reach M.next c₀ c → (Read c).im = false → ∃! c', M.next c c' := by
  intro hall
  obtain ⟨c', hc', -⟩ :=
    hall CBTMPoly.haltMachine CBTMPoly.haltCfg haltMachine_kappaLeFrom_zero
      CBTMPoly.haltCfg (Reach.refl _) CBTMPoly.haltCfg_read_im
  exact CBTMPoly.haltMachine_no_next_from_haltCfg c' hc'

/-! ## 第 3 级：纯逻辑二分（主定理之一） -/

/-- **第 3 级（二分主定理 `selection_dichotomy`）**：对任意关系 `R : α → β → Prop`，
要么 `R` 是某个函数 `f` 的图（单值），要么存在一点取到两个相异值（多值）。

证明是经典逻辑的直接展开：若右支不成立，则每点的所有 `R`-值都相同；用
`Classical.choose` 从「存在值」中取值、空纤维时取 `β` 的任意元素（需要 `[Nonempty β]`）。

**诚实说明**：任务原文没有 `[Nonempty β]`，但该假设**不能去掉**——`β` 为空时两个分支
都可能为假（见 `selection_dichotomy_without_nonempty_fails`）。这已如实机检。 -/
theorem selection_dichotomy {α β : Type} [Nonempty β] (R : α → β → Prop) :
    (∃ f : α → β, ∀ x y, R x y → y = f x) ∨
    (∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂) := by
  classical
  by_cases h : ∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂
  · exact Or.inr h
  · let f : α → β := fun x =>
      if hx : ∃ y, R x y then Classical.choose hx
      else Classical.choice (inferInstance : Nonempty β)
    refine Or.inl ⟨f, ?_⟩
    intro x y hxy
    have hx : ∃ y, R x y := ⟨y, hxy⟩
    have hch : R x (Classical.choose hx) := Classical.choose_spec hx
    have hval : f x = Classical.choose hx := by
      show (if hx : ∃ y, R x y then Classical.choose hx
        else Classical.choice (inferInstance : Nonempty β)) = Classical.choose hx
      rw [dif_pos hx]
    rw [hval]
    by_contra hne
    exact h ⟨x, y, Classical.choose hx, hxy, hch, hne⟩

/-- **第 3 级（无条件版本）**：不假设 `β` 非空——左支换成 `Option β` 值的选取函数，
把「无值」编码为 `none`。这个版本对**任意** `α`、`β` 成立，不需任何非空假设。 -/
theorem selection_dichotomy_option {α β : Type} (R : α → β → Prop) :
    (∃ f : α → Option β, ∀ x y, R x y → f x = some y) ∨
    (∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂) := by
  classical
  by_cases h : ∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂
  · exact Or.inr h
  · let f : α → Option β := fun x =>
      if hx : ∃ y, R x y then some (Classical.choose hx) else none
    refine Or.inl ⟨f, ?_⟩
    intro x y hxy
    have hx : ∃ y, R x y := ⟨y, hxy⟩
    have hch : R x (Classical.choose hx) := Classical.choose_spec hx
    have hval : f x = some (Classical.choose hx) := by
      show (if hx : ∃ y, R x y then some (Classical.choose hx) else none)
        = some (Classical.choose hx)
      rw [dif_pos hx]
    rw [hval]
    congr 1
    by_contra hne
    exact h ⟨x, Classical.choose hx, y, hch, hxy, hne⟩

/-- **第 3 级（诚实边界，机检反例）**：去掉 `[Nonempty β]` 后，`selection_dichotomy`
的完整陈述**为假**。

取 `α = Unit`、`β = Empty`、`R := fun _ e => e.elim`：右支需要 `β` 的元素（不可能），
左支需要函数 `Unit → Empty`（不可能）。 -/
theorem selection_dichotomy_without_nonempty_fails :
    ¬ (∀ (α β : Type) (R : α → β → Prop),
        (∃ f : α → β, ∀ x y, R x y → y = f x) ∨
        (∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂)) := by
  intro hall
  have h := hall Unit Empty (fun _ e => e.elim)
  rcases h with ⟨f, _⟩ | ⟨_x, y₁, _y₂, _⟩
  · exact (f ()).elim
  · exact y₁.elim

/-- **第 3 级（二分的函数式表述）**：`R` 是函数图 ⟺ `R` 没有两点两值。 -/
theorem functional_iff_no_multiple {α β : Type} [Nonempty β] (R : α → β → Prop) :
    (∃ f : α → β, ∀ x y, R x y → y = f x) ↔
      ¬ ∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂ := by
  constructor
  · intro hf hm
    exact relation_not_functional_of_multiple hm hf
  · intro h
    exact (selection_dichotomy R).resolve_right h

/-! ## 第 4 级：规范选择是函数 -/

/-- **任意素因子关系**：`p` 是 `N` 的素因子（`SelectionSet N` 的谓词版）。 -/
def PrimeFactorRelation (N p : ℕ) : Prop := Nat.Prime p ∧ p ∣ N

/-- **第 4 级（任意素因子选择是多值的）**：`N = 6` 同时有素因子 `2` 与 `3`。 -/
theorem prime_factor_relation_multivalued :
    ∃ N p₁ p₂, PrimeFactorRelation N p₁ ∧ PrimeFactorRelation N p₂ ∧ p₁ ≠ p₂ :=
  ⟨6, 2, 3, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- **第 4 级（任意素因子选择不能函数化）**：「选一个素因子」是多值关系，不能被单值函数
表达。这是第 1 级论点在算术层的实例。 -/
theorem prime_factor_relation_not_functional :
    ¬ ∃ f : ℕ → ℕ, ∀ N p, PrimeFactorRelation N p → p = f N :=
  relation_not_functional_of_multiple prime_factor_relation_multivalued

/-- **第 4 级（`canonical_selector_exists`）**：最小素因子是总函数，且对每个 `N ≥ 2`，
`smallestPrimeFactor N` 是素数且整除 `N`（引用 `FactorArith.spf_prime`、`spf_dvd`）。 -/
theorem canonical_selector_exists :
    ∀ N, 2 ≤ N → Nat.Prime (FactorArith.smallestPrimeFactor N) ∧
      FactorArith.smallestPrimeFactor N ∣ N :=
  fun N hN => ⟨FactorArith.spf_prime hN, FactorArith.spf_dvd hN⟩

/-- **第 4 级（总函数形式）**：存在一个对每个 `N ≥ 2` 都给出素因子的总函数——它就是
最小素因子。 -/
theorem canonical_selector_total :
    ∃ f : ℕ → ℕ, ∀ N, 2 ≤ N → Nat.Prime (f N) ∧ f N ∣ N :=
  ⟨FactorArith.smallestPrimeFactor,
    fun N hN => ⟨FactorArith.spf_prime hN, FactorArith.spf_dvd hN⟩⟩

/-- **规范选择关系**：`p` 是 `N` 的**最小**素因子。 -/
def CanonicalSelectionRel (N p : ℕ) : Prop :=
  Nat.Prime p ∧ p ∣ N ∧ p = FactorArith.smallestPrimeFactor N

/-- **第 4 级（`canonical_is_functional`）**：规范选择关系是单值的——它是函数
`smallestPrimeFactor` 的图。 -/
theorem canonical_is_functional :
    ∃ f : ℕ → ℕ, ∀ N p, CanonicalSelectionRel N p → p = f N :=
  ⟨FactorArith.smallestPrimeFactor, fun N p h => h.2.2⟩

/-- **第 4 级**：规范选择关系在每一点至多一个值。 -/
theorem canonical_relation_single_valued {N p₁ p₂ : ℕ}
    (h₁ : CanonicalSelectionRel N p₁) (h₂ : CanonicalSelectionRel N p₂) : p₁ = p₂ :=
  h₁.2.2.trans h₂.2.2.symm

/-- **第 4 级（二分应用于规范选择）**：对规范选择关系执行第 3 级二分，得到左支或右支。 -/
theorem canonical_dichotomy_left :
    (∃ f : ℕ → ℕ, ∀ N p, CanonicalSelectionRel N p → p = f N) ∨
      (∃ N p₁ p₂, CanonicalSelectionRel N p₁ ∧ CanonicalSelectionRel N p₂ ∧ p₁ ≠ p₂) :=
  selection_dichotomy CanonicalSelectionRel

/-- **第 4 级（二分右支被排除、左支成立）**：把第 3 级二分应用到规范选择关系上，右支
（两个相异最小素因子）被单值性机检排除，故**左支成立**——规范选择是函数。 -/
theorem canonical_is_functional_via_dichotomy :
    ∃ f : ℕ → ℕ, ∀ N p, CanonicalSelectionRel N p → p = f N :=
  canonical_dichotomy_left.resolve_right (by
    rintro ⟨N, p₁, p₂, h₁, h₂, hne⟩
    exact hne (canonical_relation_single_valued h₁ h₂))

/-- **第 4 级（`canonical_selection_exists`）**：素数集上的规范选择（取最小）存在且唯一
——最小素因子不超过任何素因子（引用 `FactorArith.spf_min`）。 -/
theorem canonical_selection_exists :
    ∀ N p, 2 ≤ N → Nat.Prime p → p ∣ N → FactorArith.smallestPrimeFactor N ≤ p :=
  fun N p hN hp hdvd => FactorArith.spf_min hp hdvd hN

/-- **第 4 级（最小元的唯一性）**：若素数 `p` 是 `N` 的因子且不超过所有素因子
（即 `p` 是选择集合的最小元），则 `p` 就是 `smallestPrimeFactor N`。 -/
theorem canonical_min_unique {N p : ℕ} (hN : 2 ≤ N) (hp : Nat.Prime p) (hdvd : p ∣ N)
    (hmin : ∀ q, Nat.Prime q → q ∣ N → p ≤ q) :
    p = FactorArith.smallestPrimeFactor N :=
  le_antisymm (hmin _ (FactorArith.spf_prime hN) (FactorArith.spf_dvd hN))
    (FactorArith.spf_min hp hdvd hN)

/-- **第 4 级（规范选择在 `SelectionSet N` 上存在唯一最小元）**：`N ≥ 2` 时，选择集合
`SelectionSet N`（`N` 的素因子全体）有**唯一**的最小元，它就是 `smallestPrimeFactor N`。 -/
theorem canonical_selection_exists_and_unique {N : ℕ} (hN : 2 ≤ N) :
    ∃! p : ℕ, p ∈ FactorArith.SelectionSet N ∧
      ∀ q, q ∈ FactorArith.SelectionSet N → p ≤ q := by
  refine ⟨FactorArith.smallestPrimeFactor N,
    ⟨FactorArith.spf_mem_selectionSet hN, ?_⟩, ?_⟩
  · intro q hq
    rw [FactorArith.mem_selectionSet_iff] at hq
    exact FactorArith.spf_min hq.1 hq.2 hN
  · intro p hp
    have hpmin : p ≤ FactorArith.smallestPrimeFactor N :=
      hp.2 _ (FactorArith.spf_mem_selectionSet hN)
    have hspfmin : FactorArith.smallestPrimeFactor N ≤ p := by
      rw [FactorArith.mem_selectionSet_iff] at hp
      exact FactorArith.spf_min hp.1.1 hp.1.2 hN
    exact le_antisymm hpmin hspfmin

/-- **第 4 级（规范选择 ⇒ 非平凡因子）**：合数 `N ≥ 2` 的最小素因子是非平凡真因子，
故规范选择立即给出因子（引用 `FactorArith.factoring_iff_selection`）。 -/
theorem canonical_selector_yields_factor {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    FactorArith.HasNontrivialFactor N := by
  rw [FactorArith.hasNontrivialFactor_iff_dvd]
  exact (FactorArith.factoring_iff_selection hN).mpr
    ⟨FactorArith.smallestPrimeFactor N, FactorArith.spf_prime hN,
      FactorArith.spf_dvd hN, FactorArith.spf_lt_self hN hcomp⟩

/-- **第 4 级（选择见证的必要性，引用零公理定理 `PrimeAtom.selection_necessary`）**：
若验证对候选可靠（通过则整除），则任何「由选择定义」的接受都有一个被选出的原子见证。
这正是「选择层不能被验证层替代」的机检形式。 -/
theorem selection_witness_necessary {P : PrimeAtom.SelectionProblem}
    (hsound : ∀ N p, P.V.verify N p = true → p ∣ N) (N : ℕ)
    (hN : P.decidesBySelection N) :
    ∃ i : ℕ, P.V.verify N (P.atom.sel i) = true ∧ P.atom.atom (P.atom.sel i) ∧
      P.atom.sel i ∣ N :=
  PrimeAtom.selection_necessary hsound N hN

/-! ## 第 5 级：规范选择的代价是公开问题（显式接口，不证明也不否定） -/

/-- **代价模型**：`Cost f` 读作「函数 `f` 在该代价模型下是可行的」（例如多项式时间可实现）。

`Cost` 是**参数**而不是定义：本工程的 CBTM 后继关系是任意关系（不要求可计算），
不能承担「计算代价」的语义（见 `any_function_computable_in_one_step`），
故本文件把代价模型接口化。 -/
abbrev CostModel := (ℕ → ℕ) → Prop

/-- **第 5 级（`CanonicalCostOpen`，公开问题接口）**：在代价模型 `Cost` 下，
**不存在**可行的函数计算规范选择（最小素因子）。

* 本文件**不证明也不否定**它；
* 对 `Cost := fun _ => True` 它为假（`not_canonicalCostOpen_trivial`）；
* 对 `Cost := fun _ => False` 它为真（`canonicalCostOpen_false_cost`）——
  故它是一个真实的两值命题，不是恒真/恒假；
* 对「多项式时间可计算」的 `Cost`，它就是「整数分解/最小素因子是否属于 P」的
  公开问题所在。 -/
def CanonicalCostOpen (Cost : CostModel) : Prop :=
  ¬ ∃ f : ℕ → ℕ, Cost f ∧ ∀ N, 2 ≤ N → f N = FactorArith.smallestPrimeFactor N

/-- **多项式代价模型（接口）**：`StepCount f N` 是函数 `f` 在输入 `N` 上的步数
（**代价模型参数**，本文件不固定它）；`PolyCost StepCount f` 表示「存在多项式 `p` 逐点
控制 `f` 的步数」。这里的多项式性直接使用本工程的 `CBTMPoly.IsPolynomial`。 -/
def PolyCost (StepCount : (ℕ → ℕ) → ℕ → ℕ) : CostModel :=
  fun f => ∃ p : ℕ → ℕ, CBTMPoly.IsPolynomial p ∧ ∀ N, StepCount f N ≤ p N

/-- **第 5 级（多项式接口展开）**：`CanonicalCostOpen (PolyCost StepCount)` 等价于
「不存在函数 `f` 与多项式步数界 `p`，使 `f` 在 `p` 步内算出最小素因子」。 -/
theorem canonicalCostOpen_poly_iff (StepCount : (ℕ → ℕ) → ℕ → ℕ) :
    CanonicalCostOpen (PolyCost StepCount) ↔
      ¬ ∃ f : ℕ → ℕ, (∃ p : ℕ → ℕ, CBTMPoly.IsPolynomial p ∧
        ∀ N, StepCount f N ≤ p N) ∧
        ∀ N, 2 ≤ N → f N = FactorArith.smallestPrimeFactor N :=
  Iff.rfl

/-- **第 5 级（`canonical_selection_cost_open_interface`）**：任务规定的 Prop 值公开问题
接口——它就是 `CanonicalCostOpen Cost` 的显式包装。本文件**不证明也不否定**它。 -/
def canonical_selection_cost_open_interface (Cost : CostModel) : Prop :=
  CanonicalCostOpen Cost

/-- 接口展开：`canonical_selection_cost_open_interface Cost ↔ CanonicalCostOpen Cost`。 -/
theorem canonical_selection_cost_open_interface_iff (Cost : CostModel) :
    canonical_selection_cost_open_interface Cost ↔ CanonicalCostOpen Cost :=
  Iff.rfl

/-- **第 5 级（非空洞性检查 `not_canonicalCostOpen_trivial`）**：对「无代价限制」的
退化模型 `Cost := fun _ => True`，`CanonicalCostOpen` 为**假**——最小素因子本身就是
可行的选取函数。故该接口不是空洞真命题。 -/
theorem not_canonicalCostOpen_trivial : ¬ CanonicalCostOpen (fun _ => True) := by
  intro h
  exact h ⟨FactorArith.smallestPrimeFactor, trivial, fun N _ => rfl⟩

/-- **第 5 级（非空洞性，真的方向）**：对 `Cost := fun _ => False`（什么都不允许），
`CanonicalCostOpen` 为真。与 `not_canonicalCostOpen_trivial` 合起来说明该接口的
真值确实依赖代价模型、不是恒真或恒假。 -/
theorem canonicalCostOpen_false_cost : CanonicalCostOpen (fun _ => False) := by
  rintro ⟨f, hf, -⟩
  exact hf

/-- 最小素因子在 `2` 处恰为 `2`。 -/
theorem spf_two : FactorArith.smallestPrimeFactor 2 = 2 := by
  have h2le : 2 ≤ FactorArith.smallestPrimeFactor 2 :=
    (FactorArith.spf_prime (N := 2) (by norm_num)).two_le
  have hle : FactorArith.smallestPrimeFactor 2 ≤ 2 :=
    FactorArith.spf_le_self (N := 2) (by norm_num)
  omega

/-- **第 5 级（非空洞性，另一个真实例）**：对「只允许函数 `N ↦ N + 1`」的代价模型，
`CanonicalCostOpen` 为真——`N + 1` 不可能在所有点上都等于最小素因子（`N = 2` 处
`3 ≠ 2`）。 -/
theorem canonicalCostOpen_nontrivial_true :
    CanonicalCostOpen (fun f => f = fun N => N + 1) := by
  rintro ⟨f, rfl, hspf⟩
  have h2 := hspf 2 (by norm_num)
  rw [spf_two] at h2
  norm_num at h2

/-- **第 5 级（零步退化模型下 `PolyCost` 为假）**：若步数恒为 `0`，则最小素因子是
多项式时间（零步）可算的，故 `CanonicalCostOpen (PolyCost …)` 为假——多项式接口不是
恒真的空洞命题。 -/
theorem not_canonicalCostOpen_zeroStep :
    ¬ CanonicalCostOpen (PolyCost (fun _ _ => 0)) := by
  intro h
  apply h
  refine ⟨FactorArith.smallestPrimeFactor, ?_, fun N _ => rfl⟩
  exact ⟨fun _ => 0, CBTMPoly.isPolynomial_const 0, fun N => Nat.zero_le 0⟩

/-! ### 第 5 级（续）：为什么代价必须接口化——CBTM 的"一步实现任意函数"

本工程的 `Machine.next` 是**任意关系**（四条公理只约束「读到什么符号」与「带的变化」，
不要求 `next` 可计算/可判定）。因此「计算步数」在这个模型上没有区分力：任何函数都能被
一台机器在一步内算出。下面的机检说明，若把 `CanonicalCostOpen` 直接建立在
`CBTMPoly.TimeBoundedFrom` 上，就会得到一个**可证为假**的命题，而不是公开问题。 -/

/-- 一步"计算"任意函数 `f` 的后继格局：把 `f N` 写在读写头格位的实部。 -/
def oneStepResult (f : ℕ → ℕ) (c : Config) (N : ℕ) : Config where
  tape := Function.update c.tape c.head ⟨(f N : ℚ), false⟩
  head := c.head
  state := c.state + 1

/-- "一步计算任意函数"的后继关系：
读到虚部 `1` 时按公理 2.1 分裂；读到虚部 `0` 且控制状态 `= 0` 时把 `f N` 写到头上并
停机（后继格局控制状态为 `1`，此后无后继）。 -/
def oneStepNext (f : ℕ → ℕ) (c c' : Config) : Prop :=
  ((Read c).im = true ∧ (c' = CBTMPoly.advance c 1 ∨ c' = CBTMPoly.advance c 2)) ∨
  ((Read c).im = false ∧ c.state = 0 ∧
    ∃ N : ℕ, (Read c).re = (N : ℚ) ∧ c' = oneStepResult f c N)

/-- `oneStepNext` 满足 `trigger` 公理。 -/
theorem oneStepNext_trigger (f : ℕ → ℕ) (c : Config) (h : (Read c).im = true) :
    ∃ c₁ c₂ : Config, oneStepNext f c c₁ ∧ oneStepNext f c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨CBTMPoly.advance c 1, CBTMPoly.advance c 2,
    Or.inl ⟨h, Or.inl rfl⟩, Or.inl ⟨h, Or.inr rfl⟩, ?_⟩
  intro heq
  have hstate : c.state + 1 = c.state + 2 := congrArg Config.state heq
  omega

/-- `oneStepNext` 满足 `quiet` 公理（读到虚部 `0` 时第二条分支唯一，且两条分支互补）。 -/
theorem oneStepNext_quiet (f : ℕ → ℕ) (c : Config) (h : (Read c).im = false) :
    ∀ c₁ c₂ : Config, oneStepNext f c c₁ → oneStepNext f c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  rcases h₁ with ⟨ht, _⟩ | ⟨_, _, N₁, hre₁, hc₁⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  rcases h₂ with ⟨ht, _⟩ | ⟨_, _, N₂, hre₂, hc₂⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  have hN : N₁ = N₂ := Nat.cast_injective (hre₁.symm.trans hre₂)
  have hres : oneStepResult f c N₁ = oneStepResult f c N₂ := by rw [hN]
  exact hc₁.trans (hres.trans hc₂.symm)

/-- 结果格局在读写头格位的内容。 -/
theorem oneStepResult_head_tape (f : ℕ → ℕ) (c : Config) (N : ℕ) :
    (oneStepResult f c N).tape c.head = (⟨(f N : ℚ), false⟩ : Symbol) := by
  show (Function.update c.tape c.head ⟨(f N : ℚ), false⟩) c.head = _
  rw [Function.update_self]

/-- `oneStepNext` 满足 `frame` 公理（只有读写头格位可能改变）。 -/
theorem oneStepNext_frame (f : ℕ → ℕ) {c c' : Config} (h : oneStepNext f c c')
    {n : ℕ} (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨_, _, N, _, rfl⟩
  · rfl
  · rfl
  · show (Function.update c.tape c.head ⟨(f N : ℚ), false⟩) n = c.tape n
    exact Function.update_of_ne hn _ _

/-- `oneStepNext` 满足 `project` 公理（quiet 步写回的符号虚部为零）。 -/
theorem oneStepNext_project (f : ℕ → ℕ) {c c' : Config} (h : oneStepNext f c c')
    (him : (Read c).im = false) : (c'.tape c.head).im = false := by
  rcases h with ⟨ht, _⟩ | ⟨_, _, N, _, rfl⟩
  · rw [him] at ht
    exact absurd ht (by decide)
  · rw [oneStepResult_head_tape]

/-- 任意函数的"一步机器"：满足 `QC.Machine` 的四条公理。 -/
def oneStepMachine (f : ℕ → ℕ) : Machine where
  next := oneStepNext f
  trigger := oneStepNext_trigger f
  quiet := oneStepNext_quiet f
  frame := fun _ _ h _ hn => oneStepNext_frame f h hn
  project := fun _ _ h him => oneStepNext_project f h him

/-- 输入格局：读写头在 `0` 号格位，格位实部是输入 `N`。 -/
def oneStepInput (N : ℕ) : Config where
  tape := fun n => if n = 0 then (⟨(N : ℚ), false⟩ : Symbol) else ⟨(0 : ℚ), false⟩
  head := 0
  state := 0

/-- 输入格局的读数。 -/
theorem oneStepInput_read (N : ℕ) :
    Read (oneStepInput N) = (⟨(N : ℚ), false⟩ : Symbol) := by
  simp [Read, oneStepInput]

/-- 输入格局读数的虚部为零。 -/
theorem oneStepInput_read_im (N : ℕ) : (Read (oneStepInput N)).im = false := by
  rw [oneStepInput_read]

/-- 从输入格局一步到达"已算出 `f N`"的结果格局。 -/
theorem oneStepInput_next (f : ℕ → ℕ) (N : ℕ) :
    oneStepNext f (oneStepInput N) (oneStepResult f (oneStepInput N) N) := by
  refine Or.inr ⟨oneStepInput_read_im N, rfl, N, ?_, rfl⟩
  rw [oneStepInput_read]

/-- 输入格局的后继唯一：只能是"算出 `f N`"的结果格局。 -/
theorem oneStepInput_next_iff (f : ℕ → ℕ) (N : ℕ) (c' : Config) :
    oneStepNext f (oneStepInput N) c' ↔ c' = oneStepResult f (oneStepInput N) N := by
  constructor
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨_, _, M, hre, hc⟩
    · rw [oneStepInput_read_im N] at ht
      exact absurd ht (by decide)
    · rw [oneStepInput_read] at hre
      have hMN : M = N := Nat.cast_injective hre.symm
      rw [hMN] at hc
      exact hc
  · rintro rfl
    exact oneStepInput_next f N

/-- 结果格局读数的虚部为零（故它停机：控制状态 `= 1`，不在计算分支）。 -/
theorem oneStepResult_read_im (f : ℕ → ℕ) (c : Config) (N : ℕ) :
    (Read (oneStepResult f c N)).im = false := by
  show ((oneStepResult f c N).tape c.head).im = false
  rw [oneStepResult_head_tape]

/-- 结果格局没有后继（控制状态 `= 1`，不在计算分支）。 -/
theorem oneStepResult_no_next (f : ℕ → ℕ) (c : Config) (N : ℕ) :
    ∀ c' : Config, ¬ oneStepNext f (oneStepResult f c N) c' := by
  intro c' h
  rcases h with ⟨ht, _⟩ | ⟨_, hstate, _⟩
  · rw [oneStepResult_read_im f c N] at ht
    exact absurd ht (by decide)
  · exact Nat.succ_ne_zero c.state hstate

/-- 从输入格局可达的格局只有两个：输入本身与结果格局。 -/
theorem reach_input_cases (f : ℕ → ℕ) (N : ℕ) {c : Config}
    (hr : Reach (oneStepNext f) (oneStepInput N) c) :
    c = oneStepInput N ∨ c = oneStepResult f (oneStepInput N) N := by
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      rcases ih with h | h
      · rw [h] at hstep
        exact Or.inr ((oneStepInput_next_iff f N _).mp hstep)
      · rw [h] at hstep
        exact absurd hstep (oneStepResult_no_next f (oneStepInput N) N _)

/-- 终止格局的 0 号格位实部就是 `f N`。 -/
theorem terminal_output (f : ℕ → ℕ) (N : ℕ) {c : Config}
    (hr : Reach (oneStepNext f) (oneStepInput N) c)
    (hterm : ∀ c', ¬ oneStepNext f c c') : (c.tape 0).re = (f N : ℚ) := by
  rcases reach_input_cases f N hr with h | h
  · rw [h] at hterm
    exact absurd (oneStepInput_next f N) (hterm _)
  · rw [h]
    have hsym : (oneStepResult f (oneStepInput N) N).tape 0
        = (⟨(f N : ℚ), false⟩ : Symbol) := by
      have hhead : (oneStepInput N).head = 0 := rfl
      rw [← hhead]
      exact oneStepResult_head_tape f (oneStepInput N) N
    rw [hsym]

/-- 没有后继的格局上，任何步数的 run 都只能是零步。 -/
theorem runSteps_eq_zero_of_no_next {M : Machine} {c : Config}
    (h : ∀ c', ¬ M.next c c') {c' : Config} {k : ℕ}
    (hr : CBTMPoly.RunSteps M c k c') : k = 0 := by
  cases hr with
  | refl => rfl
  | step hnext _ => exact absurd hnext (h _)

/-- 一步机器从输入格局出发在 `1` 步内停机。 -/
theorem oneStep_timeBounded (f : ℕ → ℕ) (N : ℕ) :
    CBTMPoly.TimeBoundedFrom (oneStepMachine f) (oneStepInput N) 1 := by
  intro c k hr
  cases hr with
  | refl => exact Nat.zero_le 1
  | step hnext hrest =>
      have hc' : _ = oneStepResult f (oneStepInput N) N :=
        (oneStepInput_next_iff f N _).mp hnext
      rw [hc'] at hrest
      have hk : _ = 0 :=
        runSteps_eq_zero_of_no_next (oneStepResult_no_next f (oneStepInput N) N) hrest
      omega

/-- **第 5 级诚实边界（主定理）**：**任意**函数 `f : ℕ → ℕ` 都存在一台 CBTM 与一族
输入格局，使机器在**一步**内把 `f N` 写到带上并停机（终止格局的 `0` 号格位实部为
`f N`，且一切 run 长度 ≤ 1）。

因此本工程的 CBTM 后继关系不能形式化「计算最小素因子的步数」：`next` 是任意关系、
无计算约束，复杂度量在它上面会坍缩。这就是第 5 级必须使用抽象代价接口的原因。 -/
theorem any_function_computable_in_one_step (f : ℕ → ℕ) :
    ∃ (M : Machine) (c₀ : ℕ → Config),
      (∀ N, CBTMPoly.TimeBoundedFrom M (c₀ N) 1) ∧
      (∀ N, ∀ c, Reach M.next (c₀ N) c → (∀ c', ¬ M.next c c') →
        (c.tape 0).re = (f N : ℚ)) :=
  ⟨oneStepMachine f, oneStepInput, fun N => oneStep_timeBounded f N,
   fun N c hr hterm => terminal_output f N hr hterm⟩

/-- **第 5 级诚实边界（规范选择版本）**：特别地，`smallestPrimeFactor` 也在**一步**内
被某台 CBTM "算出"。故 CBTM 时间界不能作为规范选择代价的语义。 -/
theorem spf_computable_in_one_step :
    ∃ (M : Machine) (c₀ : ℕ → Config),
      ∀ N, 2 ≤ N → CBTMPoly.TimeBoundedFrom M (c₀ N) 1 ∧
        (∀ c, Reach M.next (c₀ N) c → (∀ c', ¬ M.next c c') →
          (c.tape 0).re = (FactorArith.smallestPrimeFactor N : ℚ)) := by
  obtain ⟨M, c₀, hT, hout⟩ :=
    any_function_computable_in_one_step FactorArith.smallestPrimeFactor
  exact ⟨M, c₀, fun N _hN => ⟨hT N, fun c hr hterm => hout N c hr hterm⟩⟩

/-! ## 第 6 级：合成主陈述 -/

/-- **第 6 级（`ReadingB`）：读法 B 的五条陈述**——注意这是**命题数据**，不是对它们的
证明；第五条的代价开放问题只有接口（`CanonicalCostOpen Cost`）。 -/
structure ReadingB where
  /-- 第 1 级：多值选择不能被单值函数表达 -/
  multi_valued_not_functional : Prop
  /-- 第 2 级：确定性运行是函数 -/
  deterministic_run_is_function : Prop
  /-- 第 3 级：纯逻辑二分 -/
  dichotomy : Prop
  /-- 第 4 级：规范选择是函数（存在且唯一） -/
  canonical_selector_exists : Prop
  /-- 第 5 级：规范选择的代价是公开问题（未证接口） -/
  canonical_cost_open : Prop

/-- 按代价模型参数化地给出读法 B 的五条陈述。 -/
def readingB (Cost : CostModel) : ReadingB where
  multi_valued_not_functional :=
    ∀ (M : Machine) (c : Config), SelectionNondet.HasMultipleSucc M c →
      ¬ ∃ f : Config → Config, ∀ c', M.next c c' → c' = f c
  deterministic_run_is_function :=
    ∀ (M : Machine) (c : Config), (Read c).im = false →
      (∃ c', M.next c c') → ∃! c', M.next c c'
  dichotomy :=
    ∀ (α β : Type) (hβ : Nonempty β) (R : α → β → Prop),
      (∃ f : α → β, ∀ x y, R x y → y = f x) ∨
        (∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂)
  canonical_selector_exists :=
    (∀ N, 2 ≤ N → Nat.Prime (FactorArith.smallestPrimeFactor N) ∧
      FactorArith.smallestPrimeFactor N ∣ N) ∧
      (∀ N p, 2 ≤ N → Nat.Prime p → p ∣ N →
        FactorArith.smallestPrimeFactor N ≤ p)
  canonical_cost_open := CanonicalCostOpen Cost

/-- **第 6 级（`ReadingBProven`）：读法 B 的前四条（已机检）打包**。

每条都是相应定理的**命题**（不是值），结构元素是一个四元组证明。 -/
structure ReadingBProven : Prop where
  /-- 第 1 级：多值选择不能被单值函数表达（`multi_valued_needs_branch`） -/
  multi_valued_not_functional : ∀ (M : Machine) (c : Config),
    SelectionNondet.HasMultipleSucc M c →
      ¬ ∃ f : Config → Config, ∀ c', M.next c c' → c' = f c
  /-- 第 2 级：确定性运行是函数（`det_step_function`，条件形式） -/
  deterministic_run_is_function : ∀ (M : Machine) (c : Config), (Read c).im = false →
    (∃ c', M.next c c') → ∃! c', M.next c c'
  /-- 第 3 级：纯逻辑二分（`selection_dichotomy`，需要 `Nonempty β`） -/
  dichotomy : ∀ (α β : Type), Nonempty β → ∀ (R : α → β → Prop),
    (∃ f : α → β, ∀ x y, R x y → y = f x) ∨
      (∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂)
  /-- 第 4 级：规范选择存在且唯一（`canonical_selector_exists`、
  `canonical_selection_exists`） -/
  canonical_selector_exists :
    (∀ N, 2 ≤ N → Nat.Prime (FactorArith.smallestPrimeFactor N) ∧
      FactorArith.smallestPrimeFactor N ∣ N) ∧
      (∀ N p, 2 ≤ N → Nat.Prime p → p ∣ N →
        FactorArith.smallestPrimeFactor N ≤ p)

/-- **第 6 级（`readingB_proven`）：读法 B 的前四条已全部机检**。 -/
theorem readingB_proven : ReadingBProven :=
  { multi_valued_not_functional := fun _ _ h => multi_valued_needs_branch h
    deterministic_run_is_function := fun _ _ h he => det_step_function h he
    dichotomy := fun α β hβ R => @selection_dichotomy α β hβ R
    canonical_selector_exists :=
      ⟨fun N hN => ⟨FactorArith.spf_prime hN, FactorArith.spf_dvd hN⟩,
       fun N p hN hp hd => FactorArith.spf_min hp hd hN⟩ }

/-- **第 6 级（逐条核对）**：`readingB` 的前四个字段（作为命题）确实就是
`ReadingBProven` 中被证明的四条陈述。 -/
theorem readingB_first_four_proven (Cost : CostModel) :
    (readingB Cost).multi_valued_not_functional ∧
      (readingB Cost).deterministic_run_is_function ∧
      (readingB Cost).dichotomy ∧
      (readingB Cost).canonical_selector_exists :=
  ⟨readingB_proven.multi_valued_not_functional,
   readingB_proven.deterministic_run_is_function,
   readingB_proven.dichotomy,
   readingB_proven.canonical_selector_exists⟩

/-- **第 6 级（`readingB_statement`）：读法 B 的完整陈述**——前四条已证、第五条作为
显式未证接口。这是**陈述**（`def`），不是定理：本文件不能证明它（第五条未决）。 -/
def readingB_statement (Cost : CostModel) : Prop :=
  ReadingBProven ∧ CanonicalCostOpen Cost

/-- **第 6 级（条件合成，最强可证形式）**：若代价接口对某个模型成立，则整个读法 B
（前四条 + 第五条的该实例）成立。 -/
theorem readingB_of_cost_open {Cost : CostModel} (h : CanonicalCostOpen Cost) :
    readingB_statement Cost :=
  ⟨readingB_proven, h⟩

/-- **第 6 级（`readingB_statement` 等价于第五条的接口）**：前四条已经无条件证明，故
整条陈述的真值**完全**由代价开放接口决定。 -/
theorem readingB_statement_iff (Cost : CostModel) :
    readingB_statement Cost ↔ CanonicalCostOpen Cost :=
  ⟨fun h => h.2, fun h => ⟨readingB_proven, h⟩⟩

/-- **第 6 级（诚实标注）**：`readingB_statement` 在 `Cost = ⊤` 时为**假**，故它不能被
无条件断言；它不是可以「打包成定理」的对象。 -/
theorem not_readingB_statement_trivial :
    ¬ readingB_statement (fun _ => True) := by
  intro h
  exact not_canonicalCostOpen_trivial h.2

/-- **第 6 级（可满足性）**：在退化代价模型 `Cost := fun _ => False` 下
`readingB_statement` 成立——说明该陈述不是恒假，其真值确实依赖代价模型。 -/
theorem readingB_statement_false_cost :
    readingB_statement (fun _ => False) :=
  ⟨readingB_proven, canonicalCostOpen_false_cost⟩

/-! ## 公理审计 -/

#print axioms unique_succ_of_quiet
#print axioms multi_valued_needs_branch
#print axioms multiple_iff_not_functional
#print axioms selection_not_functional
#print axioms det_step_function
#print axioms det_step_function_unconditional_fails
#print axioms kappa_zero_run_function
#print axioms kappa_zero_run_function_of_kappa
#print axioms kappa_zero_run_atMostOne
#print axioms det_run_selector
#print axioms haltMachine_kappaLeFrom_zero
#print axioms kappa_zero_run_function_unconditional_fails
#print axioms selection_dichotomy
#print axioms selection_dichotomy_option
#print axioms selection_dichotomy_without_nonempty_fails
#print axioms functional_iff_no_multiple
#print axioms prime_factor_relation_not_functional
#print axioms canonical_selector_exists
#print axioms canonical_selector_total
#print axioms canonical_is_functional
#print axioms canonical_relation_single_valued
#print axioms canonical_is_functional_via_dichotomy
#print axioms canonical_selection_exists
#print axioms canonical_min_unique
#print axioms canonical_selection_exists_and_unique
#print axioms canonical_selector_yields_factor
#print axioms selection_witness_necessary
#print axioms canonicalCostOpen_poly_iff
#print axioms canonical_selection_cost_open_interface_iff
#print axioms not_canonicalCostOpen_trivial
#print axioms canonicalCostOpen_false_cost
#print axioms canonicalCostOpen_nontrivial_true
#print axioms not_canonicalCostOpen_zeroStep
#print axioms any_function_computable_in_one_step
#print axioms spf_computable_in_one_step
#print axioms readingB_proven
#print axioms readingB_first_four_proven
#print axioms readingB_of_cost_open
#print axioms readingB_statement_iff
#print axioms not_readingB_statement_trivial
#print axioms readingB_statement_false_cost

end CanonSel
end QC
