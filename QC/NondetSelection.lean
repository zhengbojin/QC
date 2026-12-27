/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.CanonicalSelection
import QC.FactorArith
import QC.PrimeAtom
import QC.SelectionNondet

/-!
# QC.NondetSelection：多值选择关系不可函数化，但搜索规格可被确定性规范函数满足

本文件把下面两条**并列**的命题同时机检：

1. **多值选择关系不是函数。** 对含两个相异元素的集合 `S : Set β`，关系
   `NondetSel S : α → β → Prop := fun _ y => y ∈ S` 不能等于任何单值函数
   `f : α → β` 的图：不存在 `f` 使 `∀ y, (y ∈ S) ↔ y = f ()`（`Unit` 作输入类型），
   也不存在 `f` 使 `∀ y, (y ∈ S) → y = f ()`。
2. **搜索规格可被确定性规范函数满足。** 对非空 `S`，存在确定性函数
   `f : α → β` 使 `∀ x, f x ∈ S`（`Classical.choose`）；在素数选择集
   `SelectionSet N`（`2 ≤ N`）上，规范解就是 `N ↦ smallestPrimeFactor N`，
   它总在 `SelectionSet N` 中、是素数、整除 `N`，并且是最小元。

两条命题并不矛盾：前者说**关系**不是函数图，后者说存在函数 `f` 其**图包含于**该关系
（`graph_subset_nondet`）。更具体地，`f` 的图是 `NondetSel S` 的真子集
（`graph_proper_subset_nondet`）。因此「`|S| ≥ 2`（关系多值）」**不能**推出
「不存在确定性算法解该搜索问题」（`multivalued_does_not_imply_no_det_solver`），
更不能推出任何分离命题 `P ≠ BQP`。

## 分级机检清单

**第 1 级（多值选择关系不是函数）**
* `NondetSel`：多值选择关系，每个输入纤维都等于 `S`；
* `nondet_sel_not_functional`：`S` 含两元时，不存在函数 `f` 使
  `∀ y, NondetSel S () y ↔ y = f ()`（**零公理**，`#print axioms` 见文末）；
* `nondet_sel_not_functional_at`：一般输入 `x : α` 的版本（零公理，不要求 `α = Unit`）；
* `no_det_equals_nondet`：用 `y ∈ S` 直接书写的「确定性算法的图 = 关系」之否定；
* `graph_eq_nondet_iff`：「图 = 关系」与逐点 `∀ y, (y ∈ S) ↔ y = f ()` 的等价；
* `nondet_sel_ge_two`：`S` 含两元 ⟹ 关系不能由单值函数表达（两种形式：iff 形式与
  「函数图包含关系」形式）。

**第 2 级（搜索规格可被确定性规范函数满足）**
* `canonicalSolver` / `canonicalSolver_mem`：非空 `S` 上的规范选取函数
  （`Classical.choose`）；
* `canonical_det_solver`：`S.Nonempty → ∃ f : α → β, ∀ x, f x ∈ S`；
* `canonical_det_solver_spf`：素数集上的**更强**版本——存在 `f : ℕ → ℕ`，
  `f N := smallestPrimeFactor N` 对每个 `2 ≤ N` 满足 `f N ∈ SelectionSet N`、
  `f N` 素、`f N ∣ N`、且是 `SelectionSet N` 的最小元（引 `spf_prime`、`spf_dvd`、
  `spf_min`）；
* `canonical_det_solver_spf_mem`：只保留成员性的版本；
* `canonical_min_unique_selectionSet`：`SelectionSet N` 有唯一最小元
  （引 `CanonSel.canonical_selection_exists_and_unique`）；
* `canonical_selector_prime_and_dvd`：引 `CanonSel.canonical_selector_exists`；
* `canonical_solver_is_function`：确定性求解器是函数——在每个输入上有唯一输出，
  且其图是单值关系；
* 对照说明见下方「图 ⊂ 关系但不等」（`graph_subset_nondet`、
  `graph_proper_subset_nondet`）。

**第 3 级（并列表述：不可函数化 ≠ 不可确定性求解）**
* `nondet_vs_det_gap`：两条已证定理的合取——
  `(S 含两元 → ¬ ∃ f : Unit → β, ∀ y, (y ∈ S) ↔ y = f ()) ∧
   (S.Nonempty → ∃ f : α → β, ∀ x, f x ∈ S)`；
* `graph_subset_nondet`：`f x ∈ S → ∀ y, y = f x → y ∈ S`（图 ⊂ 关系）；
* `graph_subset_nondet_relation`：全局形式 `Graph f ≤ NondetSel S`；
* `graph_proper_subset_nondet`：含两元时图是**真**子集（图 ≠ 关系）；
* `nondet_and_det_compatible`：两条并列事实的合取（同一点上同时成立，不矛盾）；
* `multivalued_does_not_imply_no_det_solver`：多值性推不出「不存在确定性求解器」；
* `card_two_does_not_imply_arbitrary`：从 `|S| ≥ 2` 推出任意命题的推理模式无效
  （取 `Q := (P ≠ BQP)` 即得「从 `|S| ≥ 2` 推不出 `P ≠ BQP`」的机检代用品）。

**第 4 级（半素数：选择集合至少两元）**
* `semiprime_two_elements`：`p, q` 素、`p ≠ q`、`N = p * q` ⟹
  `∃ a b, a ∈ SelectionSet N ∧ b ∈ SelectionSet N ∧ a ≠ b`（取 `a = p, b = q`）；
* `semiprime_selectionSet_eq`：`SelectionSet (p * q) = {r | r = p ∨ r = q}`；
* `semiprime_selectionSet_eq_pair`：`SelectionSet (p * q) = {p, q}`；
* `semiprime_selectionSet_two`：`SelectionSet (p * q)` 恰有两个元素 `p, q`；
* `semiprime_selectionSet_ncard_two`：`(SelectionSet (p * q)).ncard = 2`；
* `semiprime_pair_unique` / `semiprime_selectionSet_pair_unique`：引
  `FactorArith.semiprime_unique`，说明半素数的素因子对在交换意义下唯一；
* `semiprime_two_elements_and_canonical_min`：两元选择集与确定性最小选择**并存**：
  `smallestPrimeFactor (p * q) = p`（`p ≤ q`，引 `FactorArith.minimal_selection_determines`）。

**第 5 级（结论与诚实边界）**
* `provable_statement`：可证的是「多值选择**关系**不能等于任何单值函数的图」；
* `NoDetSolverForSelection` / `unprovable_statement_doc`：
  「不存在确定性算法解该搜索问题」的**形式化否定**——它是**假**的（取最小素因子即可）；
* `selection_point_not_functional`：机器层对照，引
  `SelectionNondet.selection_iff_multiple` 与 `CanonSel.multi_valued_needs_branch`；
* `canonical_solver_yields_factor`：引 `FactorArith.factoring_iff_selection`，确定性
  最小素因子选择给出非平凡因子；
* `selection_dichotomy_nondet` / `selection_dichotomy_nondet_right`：引
  `CanonSel.selection_dichotomy` 的纯逻辑二分；
* `canonical_selection_functional_ref`：引 `CanonSel.canonical_is_functional`；
* `selection_witness_necessary_ref`：引零公理定理 `PrimeAtom.selection_necessary`；
* `kappa_zero_no_selection_ref`：引 `SelectionNondet.kappa_zero_iff_no_selection`；
* `card_two_and_det_solver_coexist`：含两元与确定性求解器并存；
* `no_P_ne_BQP_from_card_two`：本文件能机检的「不推出分离」的机检代理。

## 诚实边界

1. **`nondet_sel_not_functional` 的输入类型固定为 `α = Unit`。** 任务给出的签名
   `{α β : Type}` 里出现 `()`，它只能是 `Unit` 的元素；对任意 `α` 的版本必须额外给出
   输入点 `x : α`（`nondet_sel_not_functional_at`）。一般化时若允许 `α` 为空，
   「`∃ f : α → β`」在 `α` 为空时是空函数，`∀ x y` 的前件永假，故不能无条件陈述为
   `¬ ∃ f : α → β, ∀ x y, NondetSel S x y ↔ y = f x`；固定一个输入点（或取 `Unit`）
   才是正确的一般形式。这一点已如实机检，而不是跳过。
2. **`P ≠ BQP` 不被形式化。** 本文件没有定义 `P`、`BQP` 的类、也没有任何下界论证。
   因此不能字面证明 `¬ (|S| ≥ 2 → P ≠ BQP)`；本文件机检的是：
   (i) 多值性推不出「不存在确定性求解器」（`multivalued_does_not_imply_no_det_solver`）；
   (ii) 从 `|S| ≥ 2` 推出任意命题的推理模式无效（`card_two_does_not_imply_arbitrary`）；
   (iii) 规范选择是确定性函数（`canonical_det_solver`、`canonical_det_solver_spf`）。
   故任何从 `|S| ≥ 2` 或「关系多值」到 `P ≠ BQP` 的论证都必须使用多值性之外的前提
   （复杂度类定义、下界定理）；本文件不提供、也不声称提供这种前提。
3. **`selection_dichotomy` 需要 `[Nonempty β]`。** 这是 `CanonSel.selection_dichotomy`
   的既有假设（其文件已机检该假设不能去掉）；`selection_dichotomy_nondet` 原样继承。
4. **半素数「`|S_N| = 2`」在 `p = q` 时退化为 `|S_N| = 1`。** 因此
   `semiprime_two_elements`、`semiprime_selectionSet_two`、`semiprime_selectionSet_ncard_two`
   都显式假设 `p ≠ q`；`semiprime_selectionSet_eq` 对 `p = q` 也成立（`{p, p} = {p}`）。
5. **半素数情形只涉及算术层的「选择集合」；不含任何算法代价或复杂度断言。**
   「最小素因子是确定性函数」是纯数学事实，不说明计算它的代价；本文件不声称
   `P = BQP`、`P ≠ BQP` 或整数分解是否属于 `P`/`BQP`。
6. **`unprovable_statement_doc` 证明的是「不存在确定性算法解该搜索问题」为假。**
   这里「确定性算法」被形式化为「函数 `f : ℕ → ℕ` 在每个 `2 ≤ N` 上输出
   `SelectionSet N` 的元素」；不涉及计算模型或运行时间。`smallestPrimeFactor` 就是
   该陈述的反例（`#print axioms` 中可见它只用标准公理）。
7. 本文件只新增 `QC/NondetSelection.lean`；**不修改** `lakefile.toml`、`QC.lean`、
   `Main.lean`，不 commit。
8. 全文无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；文件末 `#print axioms`
   给出审计。所有引用的常量都已先用 `#check` 核对（见各定理签名）。

## 关于任务提示中常量的说明（以 `#check` 为准）

* `QC/CanonicalSelection.lean` 的命名空间是 `QC.CanonSel`（不是 `QC.CanonicalSelection`）；
* `selection_dichotomy` 的签名是
  `∀ {α β : Type} [Nonempty β] (R : α → β → Prop), (∃ f, ∀ x y, R x y → y = f x) ∨ (∃ x y₁ y₂, R x y₁ ∧ R x y₂ ∧ y₁ ≠ y₂)`；
* `FactorArith.SelectionSet` 是 `ℕ → Set ℕ`，`mem_selectionSet_iff` 是 `@[simp]`；
* `FactorArith.semiprime_unique` 的四个素数参数是隐式 `{p q p' q'}`，结论为
  `(p = p' ∧ q = q') ∨ (p = q' ∧ q = p')`；
* `PrimeAtom.selection_necessary` 的假设仅为 `p ∣ N`（比任务原文的
  `atom p ∧ p ∣ N` 更弱，故更强），因为 `atom (sel i)` 已由 `sel_prime` 自动成立。
-/

set_option autoImplicit false
set_option linter.dupNamespace false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace NondetSel

/-! ## 基本定义：多值选择关系与函数图 -/

/-- **多值选择关系**：对任意输入 `x : α`，允许的输出恰为 `S` 的元素；
关系不依赖输入，每个纤维都等于 `S`。

这里 `α` 是输入的占位类型（搜索问题从 `α` 中取输入）；`β` 是候选解的类型，
`S : Set β` 是规格（可接受解集）。 -/
def NondetSel {α β : Type} (S : Set β) : α → β → Prop := fun _ y => y ∈ S

/-- **函数图**：函数 `f : α → β` 的图，作为关系 `α → β → Prop`。 -/
def Graph {α β : Type} (f : α → β) : α → β → Prop := fun x y => y = f x

@[simp] theorem nondetSel_apply {α β : Type} {S : Set β} (x : α) (y : β) :
    NondetSel S x y ↔ y ∈ S :=
  Iff.rfl

@[simp] theorem graph_apply {α β : Type} (f : α → β) (x : α) (y : β) :
    Graph f x y ↔ y = f x :=
  Iff.rfl

/-! ## 第 1 级：多值选择关系不是函数 -/

/-- **第 1 级（主定理 `nondet_sel_not_functional`，零公理）**：
若 `S` 含两个相异元素 `a ≠ b`，则不存在函数 `f : Unit → β` 使
`∀ y, NondetSel S () y ↔ y = f ()`。

证明：`a ∈ S` 与 `b ∈ S` 分别给出 `a = f ()` 与 `b = f ()`，故 `a = b`，矛盾。
`Unit` 作输入类型；一般输入点版本见 `nondet_sel_not_functional_at`。 -/
theorem nondet_sel_not_functional {β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    ¬ ∃ f : Unit → β, ∀ y, NondetSel S () y ↔ y = f () := by
  rintro ⟨f, hf⟩
  obtain ⟨a, b, ha, hb, hne⟩ := h
  have ha' : a = f () := (hf a).mp ha
  have hb' : b = f () := (hf b).mp hb
  exact hne (ha'.trans hb'.symm)

/-- **第 1 级（一般输入点版本）**：对任意类型 `α` 与任意输入 `x : α`，若 `S` 含两元，
则不存在 `f : α → β` 使 `∀ y, NondetSel S x y ↔ y = f x`。

与 `nondet_sel_not_functional` 同样只用等式推理（零公理）。一般化是必要的：若 `α`
为空，`∃ f : α → β` 是空函数且前件永假，故无输入点的无条件版本不成立。 -/
theorem nondet_sel_not_functional_at {α β : Type} {S : Set β} (x : α)
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    ¬ ∃ f : α → β, ∀ y, NondetSel S x y ↔ y = f x := by
  rintro ⟨f, hf⟩
  obtain ⟨a, b, ha, hb, hne⟩ := h
  have ha' : a = f x := (hf a).mp ha
  have hb' : b = f x := (hf b).mp hb
  exact hne (ha'.trans hb'.symm)

/-- **第 1 级（`no_det_equals_nondet`）**：把「确定性算法的图 = 关系」写成等价后取否定：
不存在函数 `f : Unit → β` 使 `∀ y, (y ∈ S) ↔ y = f ()`。

这与 `nondet_sel_not_functional` 是同一内容的直接成员形式；证明不依赖任何公理。 -/
theorem no_det_equals_nondet {β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    ¬ ∃ f : Unit → β, ∀ y, (y ∈ S) ↔ y = f () := by
  rintro ⟨f, hf⟩
  obtain ⟨a, b, ha, hb, hne⟩ := h
  have ha' : a = f () := (hf a).mp ha
  have hb' : b = f () := (hf b).mp hb
  exact hne (ha'.trans hb'.symm)

/-- **第 1 级（「图 = 关系」的等价写法）**：对 `f : Unit → β`，
`NondetSel S = Graph f` 当且仅当逐点 `∀ y, (y ∈ S) ↔ y = f ()`。

这把「确定性算法的图 = 关系」的两种写法机检为等价；于是 `no_det_equals_nondet`
及其 `Graph` 版本是同一命题的不同表述。 -/
theorem graph_eq_nondet_iff {β : Type} {S : Set β} (f : Unit → β) :
    NondetSel S = Graph f ↔ ∀ y, (y ∈ S) ↔ y = f () := by
  constructor
  · intro heq y
    exact Eq.to_iff (congrFun (congrFun heq ()) y)
  · intro hiff
    funext x y
    cases x
    exact propext (hiff y)

/-- **第 1 级（推论 `nondet_sel_ge_two`）**：`S` 含两元 ⟹ 不存在单值函数表达该选择关系。

两种形式一并给出：

1. 不存在 `f` 使 `∀ y, NondetSel S () y ↔ y = f ()`（关系不等于函数图）；
2. 不存在 `f` 使 `∀ y, NondetSel S () y → y = f ()`（没有单值函数的值域覆盖整个关系）。 -/
theorem nondet_sel_ge_two {β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    (¬ ∃ f : Unit → β, ∀ y, NondetSel S () y ↔ y = f ()) ∧
      (¬ ∃ f : Unit → β, ∀ y, NondetSel S () y → y = f ()) := by
  refine ⟨nondet_sel_not_functional h, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨a, b, ha, hb, hne⟩ := h
  have ha' : a = f () := hf a (show NondetSel S () a from ha)
  have hb' : b = f () := hf b (show NondetSel S () b from hb)
  exact hne (ha'.trans hb'.symm)

/-! ## 第 2 级：搜索规格可被确定性规范函数满足 -/

/-- 规范选取函数（非空集合版）：用 `Classical.choose` 从非空 `S` 取一个元素，
并作为常值函数返回。它是「确定性规范函数」的显式构造。 -/
noncomputable def canonicalSolver {α β : Type} (S : Set β) (hS : S.Nonempty) : α → β :=
  fun _ => Classical.choose hS

/-- 规范选取函数的值属于 `S`（`Classical.choose_spec`）。 -/
theorem canonicalSolver_mem {α β : Type} {S : Set β} (hS : S.Nonempty) (x : α) :
    canonicalSolver S hS x ∈ S :=
  Classical.choose_spec hS

/-- **第 2 级（`canonical_det_solver`）**：对任意非空 `S : Set β` 与任意输入类型 `α`，
存在确定性函数 `f : α → β` 使 `∀ x, f x ∈ S`（用 `Classical.choose` 构造）。

这就是「搜索规格可被确定性规范函数满足」的最一般形式。 -/
theorem canonical_det_solver {α β : Type} {S : Set β} (hS : S.Nonempty) :
    ∃ f : α → β, ∀ x, f x ∈ S :=
  ⟨canonicalSolver S hS, fun x => canonicalSolver_mem hS x⟩

/-- **第 2 级（素数选择集上的规范确定性求解器，强版本）**：存在函数
`f : ℕ → ℕ`（取 `f N := smallestPrimeFactor N`），使每个 `2 ≤ N` 满足：

* `f N ∈ SelectionSet N`（是 `N` 的素因子）；
* `f N` 是素数（`spf_prime`）；
* `f N ∣ N`（`spf_dvd`）；
* `f N` 是 `SelectionSet N` 中的最小元（`spf_min`）。

这是「确定性规范函数满足搜索规格」在算术层的具体实例。 -/
theorem canonical_det_solver_spf :
    ∃ f : ℕ → ℕ, ∀ N, 2 ≤ N → f N ∈ FactorArith.SelectionSet N ∧
      Nat.Prime (f N) ∧ f N ∣ N ∧
      ∀ p, p ∈ FactorArith.SelectionSet N → f N ≤ p := by
  refine ⟨FactorArith.smallestPrimeFactor, fun N hN => ?_⟩
  refine ⟨FactorArith.spf_mem_selectionSet hN, FactorArith.spf_prime hN,
    FactorArith.spf_dvd hN, ?_⟩
  intro p hp
  rw [FactorArith.mem_selectionSet_iff] at hp
  exact FactorArith.spf_min hp.1 hp.2 hN

/-- **第 2 级（素数选择集：成员性版本）**：`N ↦ smallestPrimeFactor N` 是
`SelectionSet N` 的确定性规范解。 -/
theorem canonical_det_solver_spf_mem :
    ∃ f : ℕ → ℕ, ∀ N, 2 ≤ N → f N ∈ FactorArith.SelectionSet N :=
  ⟨FactorArith.smallestPrimeFactor, fun N hN => FactorArith.spf_mem_selectionSet hN⟩

/-- **第 2 级（引 `CanonSel.canonical_selector_exists`）**：`N ↦ smallestPrimeFactor N`
是总函数，且对每个 `2 ≤ N` 输出素数并整除 `N`。 -/
theorem canonical_selector_prime_and_dvd :
    ∀ N, 2 ≤ N → Nat.Prime (FactorArith.smallestPrimeFactor N) ∧
      FactorArith.smallestPrimeFactor N ∣ N :=
  QC.CanonSel.canonical_selector_exists

/-- **第 2 级（引 `CanonSel.canonical_selection_exists_and_unique`）**：
`N ≥ 2` 时 `SelectionSet N` 有唯一的最小元（它就是 `smallestPrimeFactor N`）。 -/
theorem canonical_min_unique_selectionSet {N : ℕ} (hN : 2 ≤ N) :
    ∃! p : ℕ, p ∈ FactorArith.SelectionSet N ∧
      ∀ q, q ∈ FactorArith.SelectionSet N → p ≤ q :=
  QC.CanonSel.canonical_selection_exists_and_unique hN

/-- **第 2 级（`canonical_solver_is_function`）**：确定性求解器是函数。

形式化三条：
1. 存在求解函数 `F : α → β` 使 `∀ x, F x ∈ S`；
2. 每个输入 `x` 有**唯一**输出 `y = f x`；
3. `f` 的图 `Graph f` 是单值关系：同一点上的两个值必相等。

这正是「确定性算法能解搜索问题」与「关系多值不能函数化」的对照：算法侧的图是单值的。 -/
theorem canonical_solver_is_function {α β : Type} {S : Set β} {f : α → β}
    (hf : ∀ x, f x ∈ S) :
    (∃ F : α → β, ∀ x, F x ∈ S) ∧
      (∀ x, ∃! y : β, y = f x) ∧
      (∀ x y₁ y₂, Graph f x y₁ → Graph f x y₂ → y₁ = y₂) := by
  refine ⟨⟨f, hf⟩, ?_, ?_⟩
  · intro x
    exact ⟨f x, rfl, fun y hy => hy⟩
  · intro x y₁ y₂ h₁ h₂
    exact h₁.trans h₂.symm

/-! ## 第 3 级：并列表述——不可函数化 ≠ 不可确定性求解 -/

/-- **第 3 级（`graph_subset_nondet`）**：确定性求解函数的图包含于多值选择关系。

若 `f x ∈ S`，则对任意 `y = f x` 都有 `y ∈ S`——即 `(x, y)` 既在 `Graph f` 中，
也在 `NondetSel S` 中。这是「图 ⊂ 关系」的逐点形式。 -/
theorem graph_subset_nondet {α β : Type} {S : Set β} {f : α → β} {x : α}
    (hfx : f x ∈ S) : ∀ y, y = f x → y ∈ S := by
  intro y hy
  rw [hy]
  exact hfx

/-- **第 3 级（图的全局包含）**：若 `f` 是求解函数（`∀ x, f x ∈ S`），则
`Graph f ≤ NondetSel S`。 -/
theorem graph_subset_nondet_relation {α β : Type} {S : Set β} {f : α → β}
    (hf : ∀ x, f x ∈ S) : Graph f ≤ NondetSel S := by
  intro x y hy
  exact graph_subset_nondet (hf x) y hy

/-- **第 3 级（图是关系的真子集）**：若 `S` 含两元、`f` 是求解函数，则
`Graph f ≤ NondetSel S` 且 `Graph f ≠ NondetSel S`（在任一输入 `x` 处，`S` 中必有一个
元素不同于 `f x`）。

这精确说明了「图 ⊂ 关系，但不等」：确定性求解器的图只覆盖关系的一部分。 -/
theorem graph_proper_subset_nondet {α β : Type} {S : Set β} {f : α → β} (x : α)
    (hf : ∀ x, f x ∈ S) (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    Graph f ≤ NondetSel S ∧ Graph f ≠ NondetSel S := by
  refine ⟨graph_subset_nondet_relation hf, ?_⟩
  intro heq
  obtain ⟨a, b, ha, hb, hne⟩ := h
  by_cases hxa : f x = a
  · have hxb : NondetSel S x b := hb
    rw [← heq] at hxb
    have hxb' : b = f x := hxb
    exact hne (hxa.symm.trans hxb'.symm)
  · have hxa' : NondetSel S x a := ha
    rw [← heq] at hxa'
    have hxa'' : a = f x := hxa'
    exact hxa hxa''.symm

/-- **第 3 级（主定理 `nondet_vs_det_gap`）**：两条已证定理的合取：

* 若 `S` 含两元，则关系不能被单值函数表达（`no_det_equals_nondet`，输入 `Unit`）；
* 若 `S` 非空，则存在确定性函数选出 `S` 的元素（`canonical_det_solver`，任意输入 `α`）。

左支是「多值关系不可函数化」，右支是「搜索规格可被确定性规范函数满足」；
两者同时为真，因此「不可函数化」≠「不可确定性求解」。 -/
theorem nondet_vs_det_gap {α β : Type} {S : Set β} :
    ((∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) →
        ¬ ∃ f : Unit → β, ∀ y, (y ∈ S) ↔ y = f ()) ∧
      (S.Nonempty → ∃ f : α → β, ∀ x, f x ∈ S) :=
  ⟨fun h => no_det_equals_nondet h, fun hS => canonical_det_solver hS⟩

/-- **第 3 级（不矛盾性）**：在同一个 `S` 上，「关系不是函数图」与「存在确定性求解器」
可以同时成立。证明直接给出：含两元时 `NondetSel S` 不等于任何 `Graph f`，同时常值函数
`fun _ => a` 是求解器。 -/
theorem nondet_and_det_compatible {α β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    (¬ ∃ f : Unit → β, NondetSel S = Graph f) ∧
      (∃ g : α → β, ∀ x, g x ∈ S) := by
  obtain ⟨a, b, ha, hb, hne⟩ := h
  refine ⟨?_, ⟨fun _ => a, fun _ => ha⟩⟩
  rintro ⟨f, heq⟩
  have hx : NondetSel S () a := ha
  rw [heq] at hx
  have hy : NondetSel S () b := hb
  rw [heq] at hy
  have hx' : a = f () := hx
  have hy' : b = f () := hy
  exact hne (hx'.trans hy'.symm)

/-- **第 3 级（多值性推不出「不存在确定性求解器」）**：设 `S` 含两元。虽然
`NondetSel S` 不是任何函数图（`no_det_equals_nondet`），但「关系不可函数化」
**不能**推出「不存在确定性求解器」——后者的否定恰是 `canonical_det_solver`。

这机检了常见的推理错误：把「非确定性选择关系不能写成函数图」误读为
「该搜索问题没有确定性算法」。 -/
theorem multivalued_does_not_imply_no_det_solver {α β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    ¬ ((¬ ∃ f : Unit → β, ∀ y, (y ∈ S) ↔ y = f ()) →
        ¬ ∃ g : α → β, ∀ x, g x ∈ S) := by
  intro himp
  have hnon : S.Nonempty := by
    obtain ⟨a, _, ha, _, _⟩ := h
    exact ⟨a, ha⟩
  exact himp (no_det_equals_nondet h) (canonical_det_solver hnon)

/-- **第 3 级（`|S| ≥ 2` 推不出任意命题）**：给定含两元的 `S`，不存在「从 `|S| ≥ 2`
推出任意命题 `Q`」的有效模式。形式化：`¬ ∀ Q : Prop, (S 含两元 → Q)`。

取 `Q := (P ≠ BQP)` 即得「从 `|S| ≥ 2` 推不出 `P ≠ BQP`」的机检代用品；本文件不定义
`P`/`BQP`，故不声称字面上证明了该具体命题（见「诚实边界」第 2 条）。 -/
theorem card_two_does_not_imply_arbitrary {β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    ¬ ∀ Q : Prop, ((∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) → Q) := by
  intro hall
  exact hall False h

/-! ## 第 4 级：半素数——选择集合至少两元，但不阻碍确定性最小选择 -/

/-- **第 4 级（`semiprime_two_elements`）**：若 `p, q` 是相异素数且 `N = p * q`，
则 `SelectionSet N` 至少含两个元素（取 `a = p, b = q`）。

证明只用素数整除乘积的 Euclid 引理之外的最基本事实：`p ∣ p * q`、`q ∣ p * q`；
不需要 `smallestPrimeFactor`。 -/
theorem semiprime_two_elements {p q N : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hN : p * q = N) :
    ∃ a b : ℕ, a ∈ FactorArith.SelectionSet N ∧
      b ∈ FactorArith.SelectionSet N ∧ a ≠ b := by
  refine ⟨p, q, ?_, ?_, hne⟩
  · rw [FactorArith.mem_selectionSet_iff]
    exact ⟨hp, by rw [← hN]; exact dvd_mul_right p q⟩
  · rw [FactorArith.mem_selectionSet_iff]
    exact ⟨hq, by rw [← hN]; exact dvd_mul_left q p⟩

/-- **第 4 级（半素数的选择集合恰为 `{p, q}`）**：若 `p, q` 素，则
`SelectionSet (p * q) = {r | r = p ∨ r = q}`。

证明：任何素因子 `r` 整除 `p * q`，故由 `Nat.Prime.dvd_mul` 整除 `p` 或 `q`；
再由 `FactorArith.prime_eq_of_dvd_prime` 得 `r = p` 或 `r = q`。 -/
theorem semiprime_selectionSet_eq {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    FactorArith.SelectionSet (p * q) = {r : ℕ | r = p ∨ r = q} := by
  ext r
  rw [FactorArith.mem_selectionSet_iff]
  constructor
  · rintro ⟨hr, hdvd⟩
    rcases (hr.dvd_mul).mp hdvd with h | h
    · exact Or.inl (FactorArith.prime_eq_of_dvd_prime hr hp h)
    · exact Or.inr (FactorArith.prime_eq_of_dvd_prime hr hq h)
  · rintro (h | h)
    · rw [h]
      exact ⟨hp, dvd_mul_right p q⟩
    · rw [h]
      exact ⟨hq, dvd_mul_left q p⟩

/-- **第 4 级（集合对记号）**：`SelectionSet (p * q) = {p, q}`。 -/
theorem semiprime_selectionSet_eq_pair {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    FactorArith.SelectionSet (p * q) = {p, q} := by
  rw [semiprime_selectionSet_eq hp hq]
  ext r
  simp

/-- **第 4 级（`semiprime_selectionSet_two`）**：`p ≠ q` 素时，`SelectionSet (p * q)`
恰有两个元素 `p, q`。 -/
theorem semiprime_selectionSet_two {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) :
    ∃ a b : ℕ, a ∈ FactorArith.SelectionSet (p * q) ∧
      b ∈ FactorArith.SelectionSet (p * q) ∧ a ≠ b ∧
      ∀ c, c ∈ FactorArith.SelectionSet (p * q) → c = a ∨ c = b := by
  refine ⟨p, q, ?_, ?_, hne, ?_⟩
  · rw [FactorArith.mem_selectionSet_iff]
    exact ⟨hp, dvd_mul_right p q⟩
  · rw [FactorArith.mem_selectionSet_iff]
    exact ⟨hq, dvd_mul_left q p⟩
  · intro c hc
    rw [semiprime_selectionSet_eq hp hq] at hc
    exact hc

/-- **第 4 级（`|S_N| = 2`）**：`p ≠ q` 素时，`(SelectionSet (p * q)).ncard = 2`。 -/
theorem semiprime_selectionSet_ncard_two {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) :
    (FactorArith.SelectionSet (p * q)).ncard = 2 := by
  rw [semiprime_selectionSet_eq_pair hp hq]
  exact Set.ncard_pair hne

/-- **第 4 级（引 `FactorArith.semiprime_unique`）**：若 `a, b, p, q` 均为素数且
`a * b = p * q`，则 `(a, b) = (p, q)` 或 `(a, b) = (q, p)`。 -/
theorem semiprime_pair_unique {p q a b : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hprod : a * b = p * q) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) :=
  FactorArith.semiprime_unique ha hb hp hq hprod

/-- **第 4 级（`semiprime_unique` 在选择集合上的应用）**：半素数 `N = p * q` 的两个
相异素因子 `a, b ∈ SelectionSet (p * q)` 若乘积仍为 `N`，则它们恰为 `p, q`（至多交换）。

结合 `semiprime_selectionSet_two`，半素数情形的素因子选择只有两个候选，但
「选最小」把它们确定化为唯一的 `p`（见 `semiprime_two_elements_and_canonical_min`）。 -/
theorem semiprime_selectionSet_pair_unique {p q a b : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (ha : a ∈ FactorArith.SelectionSet (p * q))
    (hb : b ∈ FactorArith.SelectionSet (p * q))
    (hprod : a * b = p * q) :
    (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
  rw [FactorArith.mem_selectionSet_iff] at ha hb
  exact FactorArith.semiprime_unique ha.1 hb.1 hp hq hprod

/-- **第 4 级（两元选择集 + 确定性最小选择并存）**：若 `p ≤ q` 是相异素数，
则 `SelectionSet (p * q)` 至少含两元，但规范最小选择 `smallestPrimeFactor` 仍是
**确定性**的：它恰选出 `p`（引 `FactorArith.minimal_selection_determines`）。

这就是「`|S_N| = 2` 不阻碍确定性最小选择」的机检形式：选择集的多值性（两个候选）
与规范解的确定性（取最小元）同时成立。 -/
theorem semiprime_two_elements_and_canonical_min {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (hpq : p ≤ q) :
    (∃ a b : ℕ, a ∈ FactorArith.SelectionSet (p * q) ∧
      b ∈ FactorArith.SelectionSet (p * q) ∧ a ≠ b) ∧
      FactorArith.smallestPrimeFactor (p * q) = p := by
  refine ⟨semiprime_two_elements hp hq hne rfl, ?_⟩
  exact FactorArith.minimal_selection_determines rfl hpq hp hq

/-! ## 第 5 级：结论与诚实边界 -/

/-- **第 5 级（可证陈述 `provable_statement`）**：对任意含两元的 `S`，多值选择**关系**
`NondetSel S` 不能等于任何单值函数的图：

* 不存在 `f` 使 `∀ y, NondetSel S () y ↔ y = f ()`；
* 不存在 `f` 使 `NondetSel S = Graph f`（作为关系的相等）。

这是本文件「可证」的那一半；它只谈**关系**，不谈搜索问题的可解性。 -/
theorem provable_statement :
    ∀ (β : Type) (S : Set β), (∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) →
      (¬ ∃ f : Unit → β, ∀ y, NondetSel S () y ↔ y = f ()) ∧
      (¬ ∃ f : Unit → β, NondetSel S = Graph f) := by
  intro β S h
  refine ⟨nondet_sel_not_functional h, ?_⟩
  rintro ⟨f, heq⟩
  obtain ⟨a, b, ha, hb, hne⟩ := h
  have hx : NondetSel S () a := ha
  rw [heq] at hx
  have hy : NondetSel S () b := hb
  rw [heq] at hy
  have hx' : a = f () := hx
  have hy' : b = f () := hy
  exact hne (hx'.trans hy'.symm)

/-- 「不存在确定性算法解该搜索问题」的形式化：没有函数 `f : ℕ → ℕ` 在每个
`2 ≤ N` 上输出 `SelectionSet N` 的元素。

这里「确定性算法」只取其在数学层的函数语义（不涉及计算模型与运行时间）。 -/
def NoDetSolverForSelection : Prop :=
  ¬ ∃ f : ℕ → ℕ, ∀ N, 2 ≤ N → f N ∈ FactorArith.SelectionSet N

/-- **第 5 级（`unprovable_statement_doc`）**：非形式说法「不存在确定性算法解该搜索
问题」**为假**——取最小素因子即可。

形式化给出两件事：

1. `¬ NoDetSolverForSelection`，即该「不可解」陈述的否定；
2. 显式见证：`∀ N, 2 ≤ N → smallestPrimeFactor N ∈ SelectionSet N`。

因此，若把「多值选择关系不可函数化」误读为「不存在确定性算法解该搜索问题」，
那个陈述是可证为**假**的，不是可证的结论。 -/
theorem unprovable_statement_doc :
    (¬ NoDetSolverForSelection) ∧
      (∀ N, 2 ≤ N → FactorArith.smallestPrimeFactor N ∈ FactorArith.SelectionSet N) := by
  refine ⟨?_, fun N hN => FactorArith.spf_mem_selectionSet hN⟩
  intro h
  exact h ⟨FactorArith.smallestPrimeFactor, fun N hN => FactorArith.spf_mem_selectionSet hN⟩

/-- **第 5 级（机器层对照，引 `SelectionNondet.selection_iff_multiple`）**：
机器层里「处于选择点」与「后继关系多值」等价；于是选择点上的后继关系不是任何单值
函数图（`CanonSel.multi_valued_needs_branch`）。

这把 `NondetSel` 的抽象多值性与模型中的选择点对应起来：选择 = 分支，
但分支的多值性不提供任何「计算困难」的结论。 -/
theorem selection_point_not_functional (M : QC.Machine) {c : QC.Config}
    (h : QC.SelectionNondet.SelectionStep M c) :
    QC.SelectionNondet.HasMultipleSucc M c ∧
      ¬ ∃ f : QC.Config → QC.Config, ∀ c', M.next c c' → c' = f c := by
  have hm : QC.SelectionNondet.HasMultipleSucc M c :=
    (QC.SelectionNondet.selection_iff_multiple M c).mp h
  exact ⟨hm, QC.CanonSel.multi_valued_needs_branch hm⟩

/-- **第 5 级（引 `FactorArith.factoring_iff_selection`）**：对合数 `N ≥ 2`，
确定性规范选择 `smallestPrimeFactor N` 是一个素真因子，故 `N` 有非平凡因子。

即：确定性最小选择**立即**给出因子的见证（`factoring_iff_selection` 的 `mpr` 方向），
不需要任何非确定性选择。 -/
theorem canonical_solver_yields_factor {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    FactorArith.HasNontrivialFactor N ∧
      FactorArith.smallestPrimeFactor N ∈ FactorArith.SelectionSet N ∧
      FactorArith.smallestPrimeFactor N < N := by
  refine ⟨?_, FactorArith.spf_mem_selectionSet hN, FactorArith.spf_lt_self hN hcomp⟩
  rw [FactorArith.hasNontrivialFactor_iff_dvd]
  exact (FactorArith.factoring_iff_selection hN).mpr
    ⟨FactorArith.smallestPrimeFactor N, FactorArith.spf_prime hN,
      FactorArith.spf_dvd hN, FactorArith.spf_lt_self hN hcomp⟩

/-- **第 5 级（引 `CanonSel.selection_dichotomy`）**：把纯逻辑二分应用到选择关系
`NondetSel S` 上：要么关系能被某个函数的图覆盖（单值），要么它含两点两值（多值）。

注意 `CanonSel.selection_dichotomy` 需要 `[Nonempty β]`；这是该既有定理的假设，
不是本文件新加的。 -/
theorem selection_dichotomy_nondet {β : Type} [Nonempty β] {S : Set β} :
    (∃ f : Unit → β, ∀ y, NondetSel S () y → y = f ()) ∨
      (∃ y₁ y₂ : β, y₁ ∈ S ∧ y₂ ∈ S ∧ y₁ ≠ y₂) := by
  rcases QC.CanonSel.selection_dichotomy (α := Unit) (R := NondetSel S) with
    ⟨f, hf⟩ | ⟨_, y₁, y₂, h₁, h₂, hne⟩
  · exact Or.inl ⟨f, fun y hy => hf () y hy⟩
  · exact Or.inr ⟨y₁, y₂, h₁, h₂, hne⟩

/-- **第 5 级（二分右支的显式形式）**：`S` 含两元时，二分落入右支（多值），左支
（单值函数表达）不成立。 -/
theorem selection_dichotomy_nondet_right {β : Type} [Nonempty β] {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    (∃ y₁ y₂ : β, y₁ ∈ S ∧ y₂ ∈ S ∧ y₁ ≠ y₂) ∧
      ¬ ∃ f : Unit → β, ∀ y, NondetSel S () y → y = f () := by
  refine ⟨h, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨a, b, ha, hb, hne⟩ := h
  exact hne ((hf a (show NondetSel S () a from ha)).trans
    (hf b (show NondetSel S () b from hb)).symm)

/-- **第 5 级（引 `CanonSel.canonical_is_functional`）**：规范选择关系
`CanonSel.CanonicalSelectionRel` 是单值的——它是 `smallestPrimeFactor` 的函数图。 -/
theorem canonical_selection_functional_ref :
    ∃ f : ℕ → ℕ, ∀ N p, QC.CanonSel.CanonicalSelectionRel N p → p = f N :=
  QC.CanonSel.canonical_is_functional

/-- **第 5 级（引零公理定理 `PrimeAtom.selection_necessary`）**：即使搜索问题有
确定性规范解，**由选择定义的接受**仍然必须有一个被选出的原子见证。

这是「选择层」的语义必要性（不是计算困难性）：确定性最小选择给出见证，
但任何「存在一次选择使验证通过」的接受都离不开某个被选出的见证。 -/
theorem selection_witness_necessary_ref {P : QC.PrimeAtom.SelectionProblem}
    (hsound : ∀ N p, P.V.verify N p = true → p ∣ N) (N : ℕ)
    (hN : P.decidesBySelection N) :
    ∃ i : ℕ, P.V.verify N (P.atom.sel i) = true ∧ P.atom.atom (P.atom.sel i) ∧
      P.atom.sel i ∣ N :=
  QC.PrimeAtom.selection_necessary hsound N hN

/-- **第 5 级（引 `SelectionNondet.kappa_zero_iff_no_selection`）**：相对 κ = 0
（全程无选择）等价于可达格局中没有选择点。 -/
theorem kappa_zero_no_selection_ref (M : QC.Machine) (c₀ : QC.Config) :
    QC.KappaRelative.KappaLeFrom M c₀ 0 ↔
      ∀ c : QC.Config, QC.Reach M.next c₀ c → ¬ QC.SelectionNondet.SelectionStep M c :=
  QC.SelectionNondet.kappa_zero_iff_no_selection M c₀

/-- **第 5 级（含两元与确定性求解器并存）**：`|S| ≥ 2` 与「存在确定性规范求解器」
同时成立（`Unit` 输入版）。

因此，「`|S| ≥ 2`」本身不构成任何「不可确定性求解」或分离结论的依据。 -/
theorem card_two_and_det_solver_coexist {β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    (¬ ∃ f : Unit → β, NondetSel S = Graph f) ∧
      (∃ g : Unit → β, ∀ x, g x ∈ S) :=
  nondet_and_det_compatible (α := Unit) h

/-- **第 5 级（本文件能机检的「不推出 `P ≠ BQP`」的机检代理）**：含两元的 `S` 同时
满足：

1. 「仅从 `|S| ≥ 2` 推出任意命题 `Q`」的模式无效（`card_two_does_not_imply_arbitrary`）；
2. 多值选择关系不等于任何函数图（`nondet_and_det_compatible` 左支）；
3. 存在确定性规范求解器（`nondet_and_det_compatible` 右支）。

**诚实说明**：本文件不定义 `P`、`BQP`，因此不能字面证明
`¬ (|S| ≥ 2 → P ≠ BQP)`；这里把「分离命题」看作任意命题 `Q`，机检了更强的模式性事实
（第 1 条：`|S| ≥ 2` 不推出任意命题）。第 2、3 条说明选择层前提（关系多值）与确定性
规范求解器并存，故无法仅由 `|S| ≥ 2` 得到「不可确定性求解」或任何分离结论。
要得到 `P ≠ BQP`，必须额外使用复杂度类定义与下界论证；本文件不提供、也不声称提供。 -/
theorem no_P_ne_BQP_from_card_two {α β : Type} {S : Set β}
    (h : ∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) :
    (¬ ∀ Q : Prop, ((∃ a b : β, a ∈ S ∧ b ∈ S ∧ a ≠ b) → Q)) ∧
      (¬ ∃ f : Unit → β, NondetSel S = Graph f) ∧
      (∃ g : α → β, ∀ x, g x ∈ S) := by
  refine ⟨card_two_does_not_imply_arbitrary h, ?_⟩
  exact nondet_and_det_compatible h

/-! ## 公理审计

本文件没有 `sorry` / `admit` / 自造 `axiom` / `native_decide`。下面列出主要定理的
公理依赖。第 1 级的主定理（`nondet_sel_not_functional`、`no_det_equals_nondet`、
`nondet_sel_ge_two` 等）只依赖等式推理、不依赖任何公理；`graph_eq_nondet_iff` 把命题
相等与 `↔` 互转，使用 Lean 标准公理 `propext` / `Quot.sound`；涉及 `Classical.choose`
的第 2/3/5 级定理使用 Lean 标准公理 `Classical.choice`（以及 `propext` / `Quot.sound`
中实际需要的部分）。所有输出中都没有 `sorryAx`。
-/

#print axioms nondet_sel_not_functional
#print axioms nondet_sel_not_functional_at
#print axioms no_det_equals_nondet
#print axioms graph_eq_nondet_iff
#print axioms nondet_sel_ge_two
#print axioms canonicalSolver
#print axioms canonicalSolver_mem
#print axioms canonical_det_solver
#print axioms canonical_det_solver_spf
#print axioms canonical_det_solver_spf_mem
#print axioms canonical_selector_prime_and_dvd
#print axioms canonical_min_unique_selectionSet
#print axioms canonical_solver_is_function
#print axioms graph_subset_nondet
#print axioms graph_subset_nondet_relation
#print axioms graph_proper_subset_nondet
#print axioms nondet_vs_det_gap
#print axioms nondet_and_det_compatible
#print axioms multivalued_does_not_imply_no_det_solver
#print axioms card_two_does_not_imply_arbitrary
#print axioms semiprime_two_elements
#print axioms semiprime_selectionSet_eq
#print axioms semiprime_selectionSet_eq_pair
#print axioms semiprime_selectionSet_two
#print axioms semiprime_selectionSet_ncard_two
#print axioms semiprime_pair_unique
#print axioms semiprime_selectionSet_pair_unique
#print axioms semiprime_two_elements_and_canonical_min
#print axioms provable_statement
#print axioms unprovable_statement_doc
#print axioms selection_point_not_functional
#print axioms canonical_solver_yields_factor
#print axioms selection_dichotomy_nondet
#print axioms selection_dichotomy_nondet_right
#print axioms canonical_selection_functional_ref
#print axioms selection_witness_necessary_ref
#print axioms kappa_zero_no_selection_ref
#print axioms card_two_and_det_solver_coexist
#print axioms no_P_ne_BQP_from_card_two

end NondetSel
end QC
