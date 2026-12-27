/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.RootGenerators
import QC.AlphaBridge
import QC.SingleParam
import QC.FactorKappaOne
import QC.LocPEquality
import QC.PTime

/-!
# QC.AlphaAlgebra：token 层（`im`）与代数扩张生成元层（`ι ∉ ℚ`）的语义桥

## 0. 一句话结论

`QC.CBTM.Symbol` 的离散虚部标记 `im : Bool` 可以严格读成代数生成元 `α`
（满足 `α ^ r = (p : ℂ)`，其中 `p` 为素数、`r ≥ 2`）的系数 `b ∈ {0, 1}`：

    (re, im)  ↦  a + b α,    a = re ∈ ℚ,    b = if im then 1 else 0.

因为 `α ∉ ℚ`（`alpha_not_rational`），这个读法 `symEmbed` 是单射
（`symEmbed_injective`），而且

* `im = false` 当且仅当读法落在 `ℚ` 内（`symEmbed_mem_range_iff`）；
* `im = true` 当且仅当读法离开 `ℚ`、进入生成元方向（`symEmbed_not_mem_range_iff`）；
* 符号的全部可能读法恰是 `{a + b α | a ∈ ℚ, b ∈ {0, 1}}`（`symEmbed_range_eq`）；
* 从经典初始格局（整条带 `im = false`）出发，任何可达格局上的符号读法都留在 `ℚ` 内
  （`deterministic_stays_rational`、`deterministic_image_in_Q`）；
* 机器步不能创造 token：可达格局上某格位的 `im = true` 必须来自初始格局同一格位
  （`token_requires_input`，这是 `AlphaBridge.im_step_mono` 的机器/可达版本）。

主打包定理是 `algebraic_reading_matches_token`（返回
`AlgebraicReadingMatchesToken α`）；第 5 级另外打包了与模型退化结论一致的引用
（`ModelDegeneracyCitations`）并如实标注边界。

## 1. 分级机检结果

### 第 1 级：生成元不在 `ℚ`

* `minpoly_eq'`：`α ^ r = (p : ℂ)`、`p` 素数、`r ≥ 2` 时
  `minpoly ℚ α = X ^ r - C (p : ℚ)`（`RootGen.minpoly_eq` 的同陈述搬运，
  `p` 的类型转换在 `ℚ` 侧对齐）；
* `alpha_not_rational`：`α ∉ Set.range (algebraMap ℚ ℂ)`；
* `alpha_not_rational'`：`∀ q : ℚ, (q : ℂ) ≠ α`；
* `alpha_not_rational_exists`：`¬ ∃ q : ℚ, (q : ℂ) = α`；
* `alpha_sq_not_rational`：特例 `r = 2`（`p` 素数、`α ^ 2 = p`）；
* 非空性/具体实例：`exists_complex_root`（`IsAlgClosed`）、`ofReal_rpow_pow` 与
  `exists_real_irrational_root`（`Real.rpow`）、`ofReal_sqrt_prime_sq` 与
  `sqrt_prime_not_rational`（`Real.sqrt`）。

### 第 2 级：符号 → 扩张元素（单射）

* `symEmbed α s = (s.re : ℂ) + (if s.im then α else 0)`；`alphaCoeff s = if s.im then 1 else 0`；
* `symEmbed_classical`：`im = false → symEmbed α s = (s.re : ℂ)`（经典符号落在 `ℚ` 里）；
* `symEmbed_token`：`im = true → symEmbed α s = (s.re : ℂ) + α`（token 带走生成元方向）；
* `symEmbed_injective`：`α ∉ ℚ → Function.Injective (symEmbed α)`；
  `symEmbed_injective_of_pow` 是直接用 `alpha_not_rational` 的特化版本；
* `symEmbed_range_classical` 与 `symEmbed_mem_range_of_classical`：经典符号的像 ⊆ `ℚ`；
* `symEmbed_eq_re_add_coeff`、`alphaCoeff_zero_or_one`、`alphaCoeff_eq_zero_iff`、
  `alphaCoeff_eq_one_iff`：读法即 `a + b α`，其中 `b ∈ {0,1}` 且 `b ↔ im`；
* `symEmbed_mem_range_iff`、`symEmbed_not_mem_range_iff`：`im` 与“是否落在 `ℚ`”精确对应；
* `symEmbed_range_eq`：`Set.range (symEmbed α) = {a + b α | a ∈ ℚ, b ∈ {0,1}}`；
* `symEmbed_eq_iff`、`symEmbed_eq_re_iff_classical`：读法的唯一性与“等于有理解”判据。

### 第 3 级：确定性停在 `ℚ`，主定理

* `deterministic_stays_rational`：初始格局整条带 `NoImag`，则任意可达格局仍 `NoImag`
  （直接引用 `AlphaBridge.noImag_reach_of_noImag`；注意该结论对**所有**机器成立，
  比只对确定性机器成立更强）；
* `deterministic_image_in_Q`：由第 2 级，可达符号经 `symEmbed` 后落在
  `Set.range (algebraMap ℚ ℂ)` 内；
* `deterministic_from_decision_start_in_Q`、`deterministic_from_term_start_in_Q`：
  从经典编码 `Decision.start w` 或无 token 的单参数编码 `SingleParam.startTerm w`
  出发的任意可达符号读法都在 `ℚ` 内；
* `kappaZero_read_classical`：相对 `κ = 0` 的机器在任一可达格局上读到经典符号；
* `token_requires_input_general`：任何机器都不能创造 token（可达格位 token 必来自初始带）；
* `token_requires_input`：`κ = 0` 机器上同时给出“头部读到经典符号 + token 只来自初始带
  + 初始带无 token 则可达带无 token”；
* `AlgebraicReadingMatchesToken` 与 `algebraic_reading_matches_token`：把
  “`(re, im) ↔ a + b α`（`b ∈ {0,1}`）”“`im = false ↔ b = 0 ↔ 落在 ℚ`”
  “`im = true ↔ b = 1 ↔ 离开 ℚ`”“从经典输入出发全程停在 `ℚ`”打包为主定理。

（`token_requires_input` 的“无 token 初始带 ⇒ 可达带无 token”部分实际上也不需要
`κ = 0` 假设；`token_requires_input_general` 给出这一更强版本，并明确标注。）

### 第 4 级：盲性与元数

* `blindness_citation`：包装 `RootGen.blindness`——有理系数多项式不能区分 `α` 与
  `ζ α`（`P(α) = 0 → P(ζ α) = 0`）；
* `blindness_set_citation`：包装 `RootGen.blindness_set`——整个共轭族 `ζ^j α` 都满足
  同一批有理多项式方程；
* `conjugate_pow`、`conjugates_not_rational`：所有共轭 `ζ^j α` 都不在 `ℚ` 中
  （均由 `alpha_not_rational` 应用于仍满足 `(ζ^j α)^r = p` 的共轭得到）；
* `conjugates_distinct`：`ζ^j α`（`j : Fin r`）是 `r` 个互异元素；
* `RArityConjugateBlindness`、`r_arity_conjugate_blindness`：把代数侧
  `RootGen.blindness_set`、共轭不在 `ℚ`、与机器侧 `RTrigger` 的 `r` 元 trigger
  （读到非零标签恰有 `r` 个互异后继，`oneRNext_trigger`）并列打包；
* `r_arity_kappa_one`：引用 `RTrigger.oneR_kappa_eq_one`（一次 `r` 元选择的 `κ` 恰为 `1`）
  与 `RTrigger.r_zero_iff_two_zero_of_two_le`（`0` 层与元数无关）。

`RTrigger` 侧的“r 元分支 ↔ r 个共轭”是**并行打包**：代数侧说有理多项式无法区分共轭，
机器侧用显式公理规定读标记时分裂为 `r` 路。两者方向相反、互为结构对偶，不是互相推导，
也不是完整的机器编码/模拟定理（`RTrigger` 已标注完整二元模拟未构造，需要时间膨胀）。

### 第 5 级：诚实边界

1. **这是语义桥，不是量子算法实现定理。** `im` 是 `ι` 系数 `b ∈ {0,1}` 的离散编码；
   `symEmbed` 形式化的是符号的代数读数。本文件不形式化量子振幅、酉演化、测量，也不证明
   Shor 算法或任何量子机器“产生” `α`；token/选择由 `CBTM` 的公理承载，本桥只说明其
   代数含义。
2. **机检的是“`ℚ` 封闭 + 生成元不可由确定性步骤产生”。** `alpha_not_rational` 给出
   生成元不在 `ℚ`；`deterministic_stays_rational` 与 `token_requires_input` 给出
   无 token 初始带在任意机器步下 token 只减不增、可达符号读法留在 `ℚ`。这些是模型
   公理的推论，不依赖时间界或可计算性假设。
3. **不声称“确定性多项式时间算法不能分解”。** 这是公开问题；本文件没有任何分解下界、
   `P ≠ NP`、`P ≠ BQP` 的定理。相反，`QC.FactorKappaOne` 与 `QC.LocPEquality` 已机检
   当前局部模型中的退化：`minLocKappa FactorLang = 0`、`¬ restricted_question_open`、
   `locTM_P_all`（局部 P 包含所有语言）、`locTM_P_not_classical_P`。这些退化说明
   **任何复杂度结论都必须在受限模型中重新建立**（修复方向见 `InP_LocalFin` 与
   `InP_LocalFin_iff_InP_Classical`）；本文件只做与模型无关的语义/代数不变式。
   `ModelDegeneracyCitations` 打包了上述引用。
4. **盲性是代数不可区分性，不是计算困难性。** `blindness_citation` /
   `blindness_set_citation` 只说明有理系数多项式方程不能区分共轭；它们不涉及计算模型、
   时间界或语言分离，不能推出 `P ≠ NP` 之类的结论。
5. **`r` 元分支的对应是并行打包，不是完整等价。** `r_arity_conjugate_blindness` 同时
   引用 `RootGen.blindness_set` 与 `RTrigger.oneRNext_trigger`；`r_arity_kappa_one` 引用
   `RTrigger.oneR_kappa_eq_one` 与 `RTrigger.r_zero_iff_two_zero_of_two_le`。本文件不声称
   “代数盲性推出机器分支”“`RMachine r` 与 `QC.Machine` 完整模拟”或从元数不变性推出
   Boolean 层分离；`RTrigger` 已说明完整二元编码未构造。
6. **token 的“不能产生”指不能从无 token 的带创造。** 初始带上的 token 是模型原语
   （如 `AlphaBridge.oneCfg`），不是确定性步骤的产物；本文件不构造从经典输入带生成
   `α` 根 token 的算法，也不声称这种生成容易或困难。

## 2. 证明思路

* 不可约性用 `RootGen.irreducible_X_pow_sub_prime`（Eisenstein + Gauss 引理）；
  `minpoly_eq'` 直接由 `RootGen.minpoly_eq` 得到。
* `alpha_not_rational`：若 `α = (q : ℂ)`，则 `minpoly ℚ α = X - C q`（`minpoly.eq_X_sub_C`），
  次数为 `1`；而 `minpoly_eq'` 给出次数 `r ≥ 2`，矛盾。
* `symEmbed_injective`：按 `im` 的四种组合比较 `(s.re : ℂ) + b α`；混合情形会推出
  `α = (q : ℂ)`，与 `alpha_not_rational` 矛盾；纯有理/纯 token 情形用 `Rat.cast_injective`
  或消去 `α`。
* 第 3 级直接引用 `AlphaBridge.im_step_mono` / `im_reach_mono` /
  `noImag_reach_of_noImag`；`token_requires_input` 的 `κ = 0` 部分再用
  `KappaRelative.kappaLeFrom_zero_iff` 与 `Machine.trigger`。
* 共轭不在 `ℚ`：`(ζ^j α)^r = (ζ^j)^r α^r = 1 · p = p`，对共轭再用 `alpha_not_rational`。
* 盲性直接包装 `RootGen.blindness` / `blindness_set`。
* `r` 元分支直接引用 `RTrigger.oneRNext_trigger`；`κ` 的元数不变性引用
  `RTrigger.oneR_kappa_eq_one` 与 `r_zero_iff_two_zero_of_two_le`。
* 模型退化引用打包在 `ModelDegeneracyCitations`，引用 `SingleParam`、`PTime`、
  `FactorKappa`、`LocP` 的既有定理。

## 3. 实现说明

* 依赖：`QC.RootGenerators`、`QC.AlphaBridge`、`QC.SingleParam`、`QC.FactorKappaOne`
  （传递引入 `QC.RTrigger`）、`QC.LocPEquality`、`QC.PTime`；不新增公理，不使用
  `sorry` / `admit` / `native_decide`；
* 只新建/修改本文件 `QC/AlphaAlgebra.lean`；不改 `lakefile.toml`、`QC.lean`、
  `Main.lean`，不 commit；
* 文件末尾 `#print axioms` 给出审计：主定理只依赖 Lean 核心公理 `propext`、
  `Classical.choice`、`Quot.sound`（部分辅助引理更少，`alphaCoeff` 与几个机器引理
  不依赖任何公理）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QC
namespace AlphaAlgebra

open Polynomial

/-! ## 第 1 级：生成元不在 `ℚ` -/

/-- **第 1 级（极小多项式，搬运形式）**：设 `p` 为素数、`r ≥ 2`、`α ^ r = (p : ℂ)`，
则 `minpoly ℚ α = X ^ r - C (p : ℚ)`。

这是 `QC.RootGen.minpoly_eq` 的同陈述搬运：`p` 在 `ℂ` 侧是 `(p : ℂ)`，在 `ℚ[X]`
侧是 `C (p : ℚ)`。假设 `hr : 2 ≤ r` 在本引理中并不需要（`RootGen.minpoly_eq` 对
`r ≥ 1` 成立）；这里保留以与第 1 级的统一假设一致。 -/
theorem minpoly_eq' {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) :
    minpoly ℚ α = X ^ r - C (p : ℚ) :=
  QC.RootGen.minpoly_eq hp hα

/-- **第 1 级（生成元不在 `ℚ`）**：`p` 素数、`r ≥ 2`、`α ^ r = p` 时，
`α ∉ Set.range (algebraMap ℚ ℂ)`。

证明：若 `α = (q : ℂ)`，则 `minpoly ℚ α = X - C q`，次数为 `1`；而 `minpoly_eq'`
给出 `minpoly ℚ α = X ^ r - C p`，次数为 `r ≥ 2`，矛盾。 -/
theorem alpha_not_rational {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : α ∉ Set.range (algebraMap ℚ ℂ) := by
  rintro ⟨q, hq⟩
  have hmin : minpoly ℚ α = X ^ r - C (p : ℚ) := minpoly_eq' hp hr hα
  have hrat : minpoly ℚ α = X - C q := by
    rw [← hq]
    exact minpoly.eq_X_sub_C ℂ q
  have hdeg1 : (minpoly ℚ α).natDegree = 1 := by
    rw [hrat]
    exact Polynomial.natDegree_X_sub_C q
  have hdeg2 : (minpoly ℚ α).natDegree = r := by
    rw [hmin]
    exact Polynomial.natDegree_X_pow_sub_C
  omega

/-- **第 1 级（`α` 不等于任何有理数，逐点形式）**：`∀ q : ℚ, (q : ℂ) ≠ α`。 -/
theorem alpha_not_rational' {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : ∀ q : ℚ, (q : ℂ) ≠ α := by
  intro q hq
  exact alpha_not_rational hp hr hα ⟨q, hq⟩

/-- **第 1 级（不存在有理数等于 `α`）**：`¬ ∃ q : ℚ, (q : ℂ) = α`。 -/
theorem alpha_not_rational_exists {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : ¬ ∃ q : ℚ, (q : ℂ) = α := by
  rintro ⟨q, hq⟩
  exact alpha_not_rational' hp hr hα q hq

/-- **第 1 级（特例 `r = 2`）**：`p` 素数、`α ^ 2 = p` 时 `α ∉ ℚ`。
（这是经典 `±√p` 无理性在 `ℂ` 中的直接推广形式。） -/
theorem alpha_sq_not_rational {p : ℕ} (hp : p.Prime) {α : ℂ}
    (hα : α ^ 2 = (p : ℂ)) : α ∉ Set.range (algebraMap ℚ ℂ) :=
  alpha_not_rational hp (by norm_num) hα

/-! ### 非空性：`α` 的实例（`IsAlgClosed`、`Real.rpow`、`Real.sqrt`） -/

/-- **第 1 级（复根存在）**：对任意 `p : ℕ` 与 `r ≥ 1`，`p` 在 `ℂ` 中有 `r` 次根。
（用 `IsAlgClosed.exists_pow_nat_eq`；这表明第 1 级的假设 `α ^ r = p` 非空。） -/
theorem exists_complex_root {p r : ℕ} (hr : 1 ≤ r) :
    ∃ α : ℂ, α ^ r = (p : ℂ) :=
  IsAlgClosed.exists_pow_nat_eq (p : ℂ) hr

/-- **第 1 级（实根存在，`Real.rpow`）**：对 `p > 0`、`r > 0`，
`(p : ℝ) ^ (1 / r)` 的复嵌入是 `p` 的 `r` 次根。 -/
theorem ofReal_rpow_pow (p r : ℕ) (hp : 0 < p) (hr : 0 < r) :
    ((Real.rpow (p : ℝ) ((r : ℝ)⁻¹) : ℝ) : ℂ) ^ r = (p : ℂ) := by
  have hreal : (Real.rpow (p : ℝ) ((r : ℝ)⁻¹)) ^ r = (p : ℝ) :=
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg p) (Nat.pos_iff_ne_zero.mp hr)
  rw [← Complex.ofReal_pow, hreal]
  norm_num

/-- **第 1 级（非空性，复根版本）**：存在 `α ^ r = p` 且 `α ∉ ℚ`。 -/
theorem exists_irrational_root {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    ∃ α : ℂ, α ^ r = (p : ℂ) ∧ α ∉ Set.range (algebraMap ℚ ℂ) := by
  obtain ⟨α, hα⟩ := exists_complex_root (p := p) (by omega : 1 ≤ r)
  exact ⟨α, hα, alpha_not_rational hp hr hα⟩

/-- **第 1 级（非空性，实根版本）**：存在实数 `x`，使 `(x : ℂ) ^ r = p` 且
`(x : ℂ) ∉ ℚ`。取 `x = p^{1/r}`（`Real.rpow`）。 -/
theorem exists_real_irrational_root {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    ∃ x : ℝ, (x : ℂ) ^ r = (p : ℂ) ∧ (x : ℂ) ∉ Set.range (algebraMap ℚ ℂ) := by
  refine ⟨Real.rpow (p : ℝ) ((r : ℝ)⁻¹), ?_, ?_⟩
  · exact ofReal_rpow_pow p r hp.pos (by omega)
  · exact alpha_not_rational hp hr (ofReal_rpow_pow p r hp.pos (by omega))

/-- **第 1 级（`r = 2` 的实根实例，`Real.sqrt`）**：`(√p : ℂ) ^ 2 = p`。 -/
theorem ofReal_sqrt_prime_sq (p : ℕ) :
    ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  norm_num

/-- **第 1 级（`r = 2` 的经典实例）**：`(√p : ℂ) ∉ ℚ`（`p` 素数）。 -/
theorem sqrt_prime_not_rational {p : ℕ} (hp : p.Prime) :
    ((Real.sqrt (p : ℝ) : ℝ) : ℂ) ∉ Set.range (algebraMap ℚ ℂ) :=
  alpha_not_rational hp (by norm_num) (ofReal_sqrt_prime_sq p)

/-! ## 第 2 级：符号 → 扩张元素（单射） -/

/-- **第 2 级（读法）**：把带虚部标记的符号 `(re, im)` 读成代数扩张元素
`re + (if im then α else 0)`。

`im = false` 时得到 `(re : ℂ)`（留在 `ℚ` 内）；`im = true` 时得到 `(re : ℂ) + α`
（带走生成元 `α` 的方向）。 -/
def symEmbed (α : ℂ) (s : QC.Symbol) : ℂ :=
  (s.re : ℂ) + (if s.im then α else 0)

/-- **第 2 级（生成元系数）**：`im = false ↦ 0`、`im = true ↦ 1`，即离散的
`b ∈ {0,1}`。 -/
def alphaCoeff (s : QC.Symbol) : ℕ := if s.im then 1 else 0

/-- **第 2 级（经典符号落在 `ℚ` 里）**：`im = false → symEmbed α s = (s.re : ℂ)`。 -/
theorem symEmbed_classical (α : ℂ) {s : QC.Symbol} (h : s.im = false) :
    symEmbed α s = (s.re : ℂ) := by
  simp [symEmbed, h]

/-- **第 2 级（token 带走生成元方向）**：`im = true → symEmbed α s = (s.re : ℂ) + α`。 -/
theorem symEmbed_token (α : ℂ) {s : QC.Symbol} (h : s.im = true) :
    symEmbed α s = (s.re : ℂ) + α := by
  simp [symEmbed, h]

/-- **第 2 级（`(re, im) ↔ a + b α`）**：读法等于 `re + b α`，其中 `b = alphaCoeff s`。 -/
theorem symEmbed_eq_re_add_coeff (α : ℂ) (s : QC.Symbol) :
    symEmbed α s = (s.re : ℂ) + (alphaCoeff s : ℂ) * α := by
  cases s with
  | mk re im =>
    cases im <;> simp [symEmbed, alphaCoeff]

/-- **第 2 级（`b ∈ {0,1}`）**：`alphaCoeff s` 只能取 `0` 或 `1`。 -/
theorem alphaCoeff_zero_or_one (s : QC.Symbol) :
    alphaCoeff s = 0 ∨ alphaCoeff s = 1 := by
  cases s with
  | mk re im => cases im <;> simp [alphaCoeff]

/-- **第 2 级（`b = 0 ↔ im = false`）**。 -/
theorem alphaCoeff_eq_zero_iff (s : QC.Symbol) : alphaCoeff s = 0 ↔ s.im = false := by
  cases s with
  | mk re im => cases im <;> simp [alphaCoeff]

/-- **第 2 级（`b = 1 ↔ im = true`）**。 -/
theorem alphaCoeff_eq_one_iff (s : QC.Symbol) : alphaCoeff s = 1 ↔ s.im = true := by
  cases s with
  | mk re im => cases im <;> simp [alphaCoeff]

/-- **第 2 级（经典符号的像落在 `ℚ`）**：若 `s.im = false`，则 `symEmbed α s` 是某个
有理数的像。 -/
theorem symEmbed_mem_range_of_classical (α : ℂ) {s : QC.Symbol} (h : s.im = false) :
    symEmbed α s ∈ Set.range (algebraMap ℚ ℂ) :=
  ⟨s.re, by rw [symEmbed_classical α h]; rfl⟩

/-- **第 2 级（经典符号的像 ⊆ `ℚ`，集合形式）**。 -/
theorem symEmbed_range_classical (α : ℂ) :
    symEmbed α '' {s : QC.Symbol | s.im = false} ⊆ Set.range (algebraMap ℚ ℂ) := by
  rintro z ⟨s, hs, rfl⟩
  exact symEmbed_mem_range_of_classical α hs

/-- **第 2 级（单射）**：若 `α ∉ ℚ`，则读法 `symEmbed α` 是单射——不同的符号给出
不同的扩张元素，信息没有损失。

证明：按 `im` 的四种组合展开 `(s.re : ℂ) + b α = (t.re : ℂ) + b' α`。两边都经典时用
`Rat.cast_injective`；两边都带 token 时消去 `α`；一边带 token 一边经典时会推出
`α = (q : ℂ)`，与 `hα` 矛盾。 -/
theorem symEmbed_injective {α : ℂ} (hα : α ∉ Set.range (algebraMap ℚ ℂ)) :
    Function.Injective (symEmbed α) := by
  intro s t h
  rcases s with ⟨sr, si⟩
  rcases t with ⟨tr, ti⟩
  cases si <;> cases ti
  · simp only [symEmbed, Bool.false_eq_true, if_false, if_true, _root_.add_zero] at h
    have hsr : sr = tr := Rat.cast_injective h
    subst hsr
    rfl
  · simp only [symEmbed, Bool.false_eq_true, if_false, if_true, _root_.add_zero] at h
    have hαmem : α ∈ Set.range (algebraMap ℚ ℂ) := by
      refine ⟨sr - tr, ?_⟩
      have hα' : (sr : ℂ) - (tr : ℂ) = α := by
        rw [sub_eq_iff_eq_add']
        exact h
      simpa [map_sub] using hα'
    exact absurd hαmem hα
  · simp only [symEmbed, Bool.false_eq_true, if_false, if_true, _root_.add_zero] at h
    have hαmem : α ∈ Set.range (algebraMap ℚ ℂ) := by
      refine ⟨tr - sr, ?_⟩
      have hα' : (tr : ℂ) - (sr : ℂ) = α := by
        rw [sub_eq_iff_eq_add']
        exact h.symm
      simpa [map_sub] using hα'
    exact absurd hαmem hα
  · simp only [symEmbed, Bool.false_eq_true, if_false, if_true, _root_.add_zero] at h
    have hsr : (sr : ℂ) = (tr : ℂ) := add_right_cancel h
    have hsr' : sr = tr := Rat.cast_injective hsr
    subst hsr'
    rfl

/-- **第 2 级（单射，生成元假设版本）**：`p` 素数、`r ≥ 2`、`α ^ r = p` 时读法单射；
非退化假设直接由 `alpha_not_rational` 给出。 -/
theorem symEmbed_injective_of_pow {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : Function.Injective (symEmbed α) :=
  symEmbed_injective (alpha_not_rational hp hr hα)

/-- **第 2 级（读法唯一）**：`α ∉ ℚ` 时，`symEmbed α s = symEmbed α t ↔ s = t`。 -/
theorem symEmbed_eq_iff {α : ℂ} (hα : α ∉ Set.range (algebraMap ℚ ℂ))
    {s t : QC.Symbol} : symEmbed α s = symEmbed α t ↔ s = t :=
  (symEmbed_injective hα).eq_iff

/-- **第 2 级（`im = false ↔ 落在 ℚ`）**：`α ∉ ℚ` 时，符号的读法落在 `ℚ` 内当且仅当
该符号是经典符号（`im = false`）。

正向：若 `symEmbed α s = (q : ℂ)` 且 `s.im = true`，则 `α = (q - s.re : ℂ) ∈ ℚ`，
与 `hα` 矛盾。反向即 `symEmbed_mem_range_of_classical`。 -/
theorem symEmbed_mem_range_iff {α : ℂ} (hα : α ∉ Set.range (algebraMap ℚ ℂ))
    (s : QC.Symbol) :
    symEmbed α s ∈ Set.range (algebraMap ℚ ℂ) ↔ s.im = false := by
  constructor
  · rintro ⟨q, hq⟩
    by_cases hs : s.im = false
    · exact hs
    · have htrue : s.im = true := by
        cases hh : s.im
        · exact absurd hh hs
        · rfl
      have hq' : (q : ℂ) = (s.re : ℂ) + α := by
        simpa [symEmbed, htrue] using hq
      have hαmem : α ∈ Set.range (algebraMap ℚ ℂ) := by
        refine ⟨q - s.re, ?_⟩
        have hα' : (q : ℂ) - (s.re : ℂ) = α := by
          rw [sub_eq_iff_eq_add']
          exact hq'
        simpa [map_sub] using hα'
      exact absurd hαmem hα
  · intro hs
    exact symEmbed_mem_range_of_classical α hs

/-- **第 2 级（`im = true ↔ 离开 ℚ`）**：`α ∉ ℚ` 时，读法不在 `ℚ` 内当且仅当该符号
带 token（`im = true`）。 -/
theorem symEmbed_not_mem_range_iff {α : ℂ} (hα : α ∉ Set.range (algebraMap ℚ ℂ))
    (s : QC.Symbol) :
    symEmbed α s ∉ Set.range (algebraMap ℚ ℂ) ↔ s.im = true := by
  constructor
  · intro hnot
    cases hh : s.im
    · exact absurd (symEmbed_mem_range_of_classical α hh) hnot
    · rfl
  · intro htrue hmem
    have hfalse : s.im = false := (symEmbed_mem_range_iff hα s).mp hmem
    rw [htrue] at hfalse
    exact absurd hfalse (by decide)

/-- **第 2 级（读法的像恰是 `{a + b α | a ∈ ℚ, b ∈ {0,1}}`）**：这把
“符号层 `(re, im)` ↔ `a + b α`，`b ∈ {0,1}`”形式化为集合等式。 -/
theorem symEmbed_range_eq (α : ℂ) :
    Set.range (symEmbed α) =
      {z : ℂ | ∃ (a : ℚ) (b : ℕ), b ≤ 1 ∧ z = (a : ℂ) + (b : ℂ) * α} := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s.re, alphaCoeff s, ?_, ?_⟩
    · have h := alphaCoeff_zero_or_one s
      omega
    · exact symEmbed_eq_re_add_coeff α s
  · rintro ⟨a, b, hb, rfl⟩
    have hb0 : b = 0 ∨ b = 1 := by omega
    rcases hb0 with hb0 | hb0
    · refine ⟨⟨a, false⟩, ?_⟩
      subst hb0
      simp [symEmbed]
    · refine ⟨⟨a, true⟩, ?_⟩
      subst hb0
      simp [symEmbed]

/-- **第 2 级（读法等于其有理部分 ↔ 无生成元分量）**：`α ∉ ℚ` 时，
`symEmbed α s = (s.re : ℂ) ↔ s.im = false`。 -/
theorem symEmbed_eq_re_iff_classical {α : ℂ} (hα : α ∉ Set.range (algebraMap ℚ ℂ))
    (s : QC.Symbol) : symEmbed α s = (s.re : ℂ) ↔ s.im = false := by
  constructor
  · intro h
    by_contra hnot
    have htrue : s.im = true := by
      cases hh : s.im
      · exact absurd hh hnot
      · rfl
    have hα0 : α = 0 := by
      have h' : (s.re : ℂ) + α = (s.re : ℂ) := by
        simpa [symEmbed, htrue] using h
      have h'' : (s.re : ℂ) + α = (s.re : ℂ) + 0 := by simpa using h'
      exact add_left_cancel h''
    have hαmem : α ∈ Set.range (algebraMap ℚ ℂ) := by
      rw [hα0]
      exact ⟨0, by simp⟩
    exact hα hαmem
  · intro h
    exact symEmbed_classical α h

/-! ## 第 3 级：确定性停在 `ℚ`，主定理 -/

/-- **第 3 级（`ℚ` 封闭）**：若初始格局整条带 `NoImag`（所有符号 `im = false`），
则任意可达格局的带仍 `NoImag`。

直接引用 `AlphaBridge.noImag_reach_of_noImag`（其核心是 `im_step_mono`：token 只减不增）。
注意这里**没有**对机器加确定性假设：任何机器从无 token 的带出发都不能造出 token，
因此该结论比“确定性机器停在 `ℚ`”更强。 -/
theorem deterministic_stays_rational {M : QC.Machine} {c c' : QC.Config}
    (hr : QC.Reach M.next c c') (h : QC.NoImag c.tape) : QC.NoImag c'.tape :=
  QC.AlphaBridge.noImag_reach_of_noImag hr h

/-- **第 3 级（可达符号读法全在 `ℚ` 内）**：从 `NoImag` 初始格局出发，任何可达格局上
任何格位的符号经 `symEmbed α` 后都落在 `Set.range (algebraMap ℚ ℂ)` 内。 -/
theorem deterministic_image_in_Q {α : ℂ} {M : QC.Machine} {c c' : QC.Config}
    (hr : QC.Reach M.next c c') (h : QC.NoImag c.tape) (n : ℕ) :
    symEmbed α (c'.tape n) ∈ Set.range (algebraMap ℚ ℂ) :=
  symEmbed_mem_range_of_classical α (deterministic_stays_rational hr h n)

/-- **第 3 级（从经典编码 `Decision.start w` 出发）**：任意机器在任意可达格局上的
所有符号读法都在 `ℚ` 内。 -/
theorem deterministic_from_decision_start_in_Q {α : ℂ} (M : QC.Machine)
    (w : QC.Decision.Word) {c : QC.Config}
    (hreach : QC.Reach M.next (QC.Decision.start w) c) (n : ℕ) :
    symEmbed α (c.tape n) ∈ Set.range (algebraMap ℚ ℂ) :=
  deterministic_image_in_Q hreach (QC.Decision.start_noImag w) n

/-- **第 3 级（从无 token 的单参数编码 `SingleParam.startTerm w` 出发）**：任意机器在
任意可达格局上的所有符号读法都在 `ℚ` 内。 -/
theorem deterministic_from_term_start_in_Q {α : ℂ} (M : QC.Machine)
    (w : QC.Decision.Word) {c : QC.Config}
    (hreach : QC.Reach M.next (QC.SingleParam.startTerm w) c) (n : ℕ) :
    symEmbed α (c.tape n) ∈ Set.range (algebraMap ℚ ℂ) :=
  deterministic_image_in_Q hreach (QC.SingleParam.startTerm_noImag w) n

/-- **第 3 级（`κ = 0` 的头部读数经典）**：若从 `c₀` 出发的相对 `κ` 为 `0`，则任一
可达格局读到的符号虚部为 `false`（不会在头部读到 token）。

证明：若读到 token，`Machine.trigger` 给出两个相异后继；把到该格局的 run 接上这条
分支步就得到分支数 `≥ 1` 的 run，与 `KappaLeFrom M c₀ 0` 矛盾
（`KappaRelative.kappaLeFrom_zero_iff`）。 -/
theorem kappaZero_read_classical {M : QC.Machine} {c₀ c : QC.Config}
    (hκ : QC.KappaRelative.KappaLeFrom M c₀ 0) (hr : QC.Reach M.next c₀ c) :
    (QC.Read c).im = false := by
  by_cases h : (QC.Read c).im = true
  · obtain ⟨c₁, _c₂, h₁, _h₂, _hne⟩ := M.trigger c h
    have hf : (QC.Read c).im = false :=
      (QC.KappaRelative.kappaLeFrom_zero_iff M c₀).mp hκ c hr c₁ h₁
    rw [hf] at h
    exact absurd h (by decide)
  · cases hh : (QC.Read c).im
    · rfl
    · exact absurd hh h

/-- **第 3 级（token 只来自初始带，最一般版本）**：任何机器、任何可达格局上某一格位
若有 token，则初始格局同一格位已有 token；特别地，初始带无 token 时可达带始终无 token。

这是 `AlphaBridge.im_step_mono` 的机器/可达版本，不需要 `κ = 0` 或确定性假设。 -/
theorem token_requires_input_general {M : QC.Machine} {c₀ c : QC.Config}
    (hr : QC.Reach M.next c₀ c) :
    (∀ n : ℕ, (c.tape n).im = true → (c₀.tape n).im = true) ∧
      (QC.NoImag c₀.tape → QC.NoImag c.tape) :=
  ⟨fun n h => QC.AlphaBridge.im_reach_mono hr n h,
    fun h => QC.AlphaBridge.noImag_reach_of_noImag hr h⟩

/-- **第 3 级（`token_requires_input`，`κ = 0` 机器版本）**：若从 `c₀` 出发的相对
`κ` 为 `0`，`c` 是从 `c₀` 可达的格局，则：

* 头部读到的是经典符号（`(Read c).im = false`）；
* 可达格局上的 token 都必须来自初始带同一格位；
* 若初始带无 token，则可达带无 token。

这是任务要求的“`κ = 0` 机器不能产生 `im = true`”的机器/可达版本；其中 token 单调性
本身无条件成立（`token_requires_input_general`），这里与 `κ = 0` 的头部经典性一起打包。 -/
theorem token_requires_input {M : QC.Machine} {c₀ c : QC.Config}
    (hκ : QC.KappaRelative.KappaLeFrom M c₀ 0) (hr : QC.Reach M.next c₀ c) :
    (QC.Read c).im = false ∧
      (∀ n : ℕ, (c.tape n).im = true → (c₀.tape n).im = true) ∧
        (QC.NoImag c₀.tape → QC.NoImag c.tape) :=
  ⟨kappaZero_read_classical hκ hr,
    fun n h => QC.AlphaBridge.im_reach_mono hr n h,
    fun h => QC.AlphaBridge.noImag_reach_of_noImag hr h⟩

/-- **第 3 级（主结论的打包）**：token 层与代数生成元层语义对应的完整内容。

* `not_rational`：`α ∉ ℚ`（桥的非退化条件）；
* `coeff_zero_or_one`、`reading_eq`、`image_eq`、`injective`：
  `(re, im) ↔ a + b α`，`b ∈ {0,1}`，且该读法单射、像恰为 `{a + b α | b ∈ {0,1}}`；
* `classical_iff_coeff_zero`、`token_iff_coeff_one`：`im` 与系数 `b` 的精确对应；
* `classical_iff_mem_Q`、`token_iff_not_mem_Q`：`im = false ↔ b = 0 ↔ 落在 ℚ`，
  `im = true ↔ b = 1 ↔ 离开 ℚ`（生成元方向）；
* `deterministic_stays_rational`、`deterministic_image_in_Q`、`classical_input_in_Q`：
  从经典初始输入出发，任意机器可达的符号读法全程留在 `ℚ` 内；
* `token_requires_input`、`kappa_zero_read_classical`：token 不能被机器步创造，
  `κ = 0` 机器在头部读到的必是经典符号。 -/
structure AlgebraicReadingMatchesToken (α : ℂ) : Prop where
  /-- `α ∉ ℚ`：生成元不在基域内。 -/
  not_rational : α ∉ Set.range (algebraMap ℚ ℂ)
  /-- `b ∈ {0,1}`。 -/
  coeff_zero_or_one : ∀ s : QC.Symbol, alphaCoeff s = 0 ∨ alphaCoeff s = 1
  /-- 读法：`(re, im) ↦ re + b α`。 -/
  reading_eq : ∀ s : QC.Symbol,
    symEmbed α s = (s.re : ℂ) + (alphaCoeff s : ℂ) * α
  /-- 像的精确刻画：`{a + b α | a ∈ ℚ, b ∈ {0,1}}`。 -/
  image_eq : Set.range (symEmbed α) =
    {z : ℂ | ∃ (a : ℚ) (b : ℕ), b ≤ 1 ∧ z = (a : ℂ) + (b : ℂ) * α}
  /-- 读法单射（信息无损）。 -/
  injective : Function.Injective (symEmbed α)
  /-- `im = false ↔ b = 0`。 -/
  classical_iff_coeff_zero : ∀ s : QC.Symbol,
    s.im = false ↔ alphaCoeff s = 0
  /-- `im = true ↔ b = 1`。 -/
  token_iff_coeff_one : ∀ s : QC.Symbol,
    s.im = true ↔ alphaCoeff s = 1
  /-- `im = false ↔ 读法落在 ℚ`。 -/
  classical_iff_mem_Q : ∀ s : QC.Symbol,
    s.im = false ↔ symEmbed α s ∈ Set.range (algebraMap ℚ ℂ)
  /-- `im = true ↔ 读法离开 ℚ`。 -/
  token_iff_not_mem_Q : ∀ s : QC.Symbol,
    s.im = true ↔ symEmbed α s ∉ Set.range (algebraMap ℚ ℂ)
  /-- 经典初始格局 ⇒ 可达格局仍经典。 -/
  deterministic_stays_rational : ∀ (M : QC.Machine) (c c' : QC.Config),
    QC.Reach M.next c c' → QC.NoImag c.tape → QC.NoImag c'.tape
  /-- 经典初始格局 ⇒ 可达符号读法全在 `ℚ` 内。 -/
  deterministic_image_in_Q : ∀ (M : QC.Machine) (c c' : QC.Config),
    QC.Reach M.next c c' → QC.NoImag c.tape → ∀ n : ℕ,
      symEmbed α (c'.tape n) ∈ Set.range (algebraMap ℚ ℂ)
  /-- 从经典编码 `Decision.start w` 出发 ⇒ 可达符号读法全在 `ℚ` 内。 -/
  classical_input_in_Q : ∀ (M : QC.Machine) (w : QC.Decision.Word) (c : QC.Config),
    QC.Reach M.next (QC.Decision.start w) c → ∀ n : ℕ,
      symEmbed α (c.tape n) ∈ Set.range (algebraMap ℚ ℂ)
  /-- token 只来自初始带（不能被机器步创造）。 -/
  token_requires_input : ∀ (M : QC.Machine) (c₀ c : QC.Config),
    QC.Reach M.next c₀ c → ∀ n : ℕ,
      (c.tape n).im = true → (c₀.tape n).im = true
  /-- `κ = 0` 机器在可达格局的头部读到经典符号。 -/
  kappa_zero_read_classical : ∀ (M : QC.Machine) (c₀ c : QC.Config),
    QC.KappaRelative.KappaLeFrom M c₀ 0 → QC.Reach M.next c₀ c →
      (QC.Read c).im = false

/-- **第 3 级（主定理）**：设 `p` 素数、`r ≥ 2`、`α ^ r = (p : ℂ)`，则 token 层 `im`
的语义恰是代数扩张生成元 `α` 的系数 `b ∈ {0,1}`：

* `(re, im)` 读成 `re + b α`，且该读法单射、像为 `{a + b α | b ∈ {0,1}}`；
* `im = false ↔ b = 0 ↔ 落在 ℚ`；`im = true ↔ b = 1 ↔ 离开 ℚ` 的生成元方向；
* 确定性（实际上任意）机器从经典输入出发，全程停在 `ℚ` 内，不能产生 `ι` 分量。 -/
theorem algebraic_reading_matches_token {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    {α : ℂ} (hα : α ^ r = (p : ℂ)) : AlgebraicReadingMatchesToken α :=
  { not_rational := alpha_not_rational hp hr hα
    coeff_zero_or_one := alphaCoeff_zero_or_one
    reading_eq := symEmbed_eq_re_add_coeff α
    image_eq := symEmbed_range_eq α
    injective := symEmbed_injective (alpha_not_rational hp hr hα)
    classical_iff_coeff_zero := fun s => (alphaCoeff_eq_zero_iff s).symm
    token_iff_coeff_one := fun s => (alphaCoeff_eq_one_iff s).symm
    classical_iff_mem_Q := fun s =>
      (symEmbed_mem_range_iff (alpha_not_rational hp hr hα) s).symm
    token_iff_not_mem_Q := fun s =>
      (symEmbed_not_mem_range_iff (alpha_not_rational hp hr hα) s).symm
    deterministic_stays_rational := fun M c c' hreach h =>
      deterministic_stays_rational hreach h
    deterministic_image_in_Q := fun M c c' hreach h n =>
      deterministic_image_in_Q hreach h n
    classical_input_in_Q := fun M w c hreach n =>
      deterministic_from_decision_start_in_Q M w hreach n
    token_requires_input := fun M c₀ c hreach n h =>
      (token_requires_input_general hreach).1 n h
    kappa_zero_read_classical := fun M c₀ c hκ hreach =>
      kappaZero_read_classical hκ hreach }

/-! ## 第 4 级：盲性与元数 -/

/-- **第 4 级（与 `RootGen` 的对接）**：设 `α ^ r = p`、`ζ` 是本原 `r` 次单位根。
若有理系数多项式 `P` 在 `α` 处为零，则 `P` 在共轭 `ζ α` 处也为零。
即 **有理多项式方程不能区分 `α` 与 `ζ α`**。 -/
theorem blindness_citation {p r : ℕ} (hp : p.Prime) {α ζ : ℂ}
    (hα : α ^ r = (p : ℂ)) (hζ : IsPrimitiveRoot ζ r) (P : Polynomial ℚ)
    (hP : (Polynomial.aeval α) P = 0) :
    (Polynomial.aeval (ζ * α)) P = 0 :=
  QC.RootGen.blindness hp hα hζ P hP

/-- **第 4 级（共轭族整体盲）**：对每个 `j : ℕ`，`ζ ^ j * α` 都是同一批有理多项式的
根（`RootGen.blindness_set` 的包装）。 -/
theorem blindness_set_citation {p r : ℕ} (hp : p.Prime) {α ζ : ℂ}
    (hα : α ^ r = (p : ℂ)) (hζ : IsPrimitiveRoot ζ r) :
    ∀ j : ℕ, ∀ P : Polynomial ℚ, (Polynomial.aeval α) P = 0 →
      (Polynomial.aeval (ζ ^ j * α)) P = 0 :=
  QC.RootGen.blindness_set hp hα hζ

/-- 共轭 `ζ ^ j * α` 仍满足 `(ζ ^ j * α) ^ r = p`。 -/
theorem conjugate_pow {p r : ℕ} {α ζ : ℂ} (hα : α ^ r = (p : ℂ))
    (hζ : IsPrimitiveRoot ζ r) (j : ℕ) :
    (ζ ^ j * α) ^ r = (p : ℂ) := by
  have hζj : (ζ ^ j) ^ r = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [mul_pow, hζj, _root_.one_mul, hα]

/-- **第 4 级（所有共轭都不在 `ℚ`）**：`p` 素数、`r ≥ 2`、`α ^ r = p`、`ζ` 本原
`r` 次单位根时，对每个 `j : ℕ`，`ζ ^ j * α ∉ Set.range (algebraMap ℚ ℂ)`。

证明：共轭仍满足 `(ζ ^ j * α) ^ r = p`（`conjugate_pow`），再对共轭应用
`alpha_not_rational`。 -/
theorem conjugates_not_rational {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α ζ : ℂ}
    (hα : α ^ r = (p : ℂ)) (hζ : IsPrimitiveRoot ζ r) (j : ℕ) :
    ζ ^ j * α ∉ Set.range (algebraMap ℚ ℂ) :=
  alpha_not_rational hp hr (conjugate_pow hα hζ j)

/-- **第 4 级（共轭互异）**：`α ≠ 0` 且 `ζ` 本原时，`j ↦ ζ ^ j * α`（`j : Fin r`）
给出 `r` 个互异的共轭。 -/
theorem conjugates_distinct {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α ζ : ℂ}
    (hα : α ^ r = (p : ℂ)) (hζ : IsPrimitiveRoot ζ r) :
    Function.Injective (fun j : Fin r => ζ ^ (j : ℕ) * α) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : r ≠ 0)] at hα
    exact hp0 hα.symm
  intro i j hij
  apply Fin.ext
  apply hζ.pow_inj i.isLt j.isLt
  exact (mul_left_inj' hα0).mp hij

/-- **第 4 级（`r` 元分支 ↔ `r` 个共轭，并行打包）**：

* 代数侧：`blindness_set` 给出 `r` 个共轭 `ζ^j α` 落在同一批有理多项式的零点集里；
  `conjugates_not_rational` 给出它们都离开 `ℚ`；
* 机器侧：`r_successors` 引用 `RTrigger.oneRNext_trigger`——读到非零标签时恰有 `r` 个
  互异后继（`r` 元 trigger 公理）。

**注意**：这是两侧事实的并列打包，不是从代数盲性推出机器分支，也不是
`RMachine r` 与 `QC.Machine` 的完整编码/模拟定理（`RTrigger` 已标注完整二元模拟未构造）。 -/
structure RArityConjugateBlindness (p r : ℕ) : Prop where
  /-- 共轭族落在同一批有理多项式的零点集中（代数盲性）。 -/
  blindness_set : ∀ {α ζ : ℂ}, α ^ r = (p : ℂ) → IsPrimitiveRoot ζ r →
    ∀ j : ℕ, ∀ P : Polynomial ℚ, (Polynomial.aeval α) P = 0 →
      (Polynomial.aeval (ζ ^ j * α)) P = 0
  /-- 所有共轭都不在 `ℚ`。 -/
  conjugates_not_rational : ∀ {α ζ : ℂ}, α ^ r = (p : ℂ) → IsPrimitiveRoot ζ r →
    ∀ j : ℕ, ζ ^ j * α ∉ Set.range (algebraMap ℚ ℂ)
  /-- `r` 元分支：读到非零标签时恰有 `r` 个互异后继。 -/
  r_successors : ∀ c : QC.RTrigger.RConfig r, (QC.RTrigger.RRead c).lab ≠ 0 →
    ∃ f : Fin r → QC.RTrigger.RConfig r,
      (∀ i, QC.RTrigger.oneRNext c (f i)) ∧ Function.Injective f ∧
        ∀ c' : QC.RTrigger.RConfig r, QC.RTrigger.oneRNext c c' → ∃ i, f i = c'

/-- **第 4 级（打包定理）**：`p` 素数、`r ≥ 2` 时，`r` 元分支与 `r` 个共轭的并行对应
成立（`RArityConjugateBlindness p r`）。 -/
theorem r_arity_conjugate_blindness {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) :
    RArityConjugateBlindness p r :=
  { blindness_set := fun hα hζ => QC.RootGen.blindness_set hp hα hζ
    conjugates_not_rational := fun hα hζ j =>
      QC.AlphaAlgebra.conjugates_not_rational hp hr hα hζ j
    r_successors := fun c hc => QC.RTrigger.oneRNext_trigger c hc }

/-- **第 4 级（元数不变性引用）**：一次 `r` 元选择的 `κ` 恰为 `1`；并且 `0` 层判定
与元数无关（`RTrigger.r_zero_iff_two_zero_of_two_le`）。 -/
theorem r_arity_kappa_one {r : ℕ} (hr : 2 ≤ r) :
    (QC.RTrigger.RLeFrom (QC.RTrigger.oneRMachine hr)
        (QC.RTrigger.oneRCfg : QC.RTrigger.RConfig r) 1 ∧
      ¬ QC.RTrigger.RLeFrom (QC.RTrigger.oneRMachine hr)
        (QC.RTrigger.oneRCfg : QC.RTrigger.RConfig r) 0) ∧
    (∀ (M : QC.RTrigger.RMachine r) (c₀ : QC.RTrigger.RConfig r),
      QC.RTrigger.RLeFrom M c₀ 0 ↔ QC.RTrigger.RBinLeFrom M c₀ 0) :=
  ⟨QC.RTrigger.oneR_kappa_eq_one hr,
    fun M c₀ => QC.RTrigger.r_zero_iff_two_zero_of_two_le hr⟩

/-! ## 第 5 级：模型退化引用与诚实边界 -/

/-- **第 5 级（模型退化引用）**：本工程已机检的模型退化事实，用来划定本桥的诚实边界。

* `encTerm_classical`、`single_param_P_top`、`single_param_P_degenerate`：
  `QC.SingleParam` 的单参数编码全经典（无 token），而在任意 `next` 下 P 类仍退化到 top；
* `local_P_all`、`local_P_not_classical_P`：`LocTM` 的局部 P 类包含全部语言且不等于旧
  `InP_Classical`（状态无界 + 转移表任意的产物）；
* `local_fin_matches_classical`：修复模型 `FinLocTM`（有限状态、有限字母表、双向移动）
  在匹配的经典 P 类下给出 `InP_LocalFin ↔ InP_Classical`；
* `factor_min_kappa_zero`、`factor_det_deterministic`、`factor_det_poly`、
  `not_restricted_question_open`：分解在局部模型中 `min κ = 0`，且“公开问题”接口可证为假；
* `inPUniform_univ`：`PTime.InPUniform` 非空（恒真语言在 P 中）。 -/
structure ModelDegeneracyCitations : Prop where
  /-- 单参数编码 `encTerm` 整条带无 token。 -/
  encTerm_classical : ∀ (w : QC.Decision.Word) (n : ℕ),
    (QC.SingleParam.encTerm w n).im = false
  /-- 单参数编码 `startTerm` 单射。 -/
  startTerm_injective : Function.Injective QC.SingleParam.startTerm
  /-- 任意 `next` 下，`startTerm` 的 P 类包含所有语言（退化）。 -/
  single_param_P_top : ∀ L : QC.Decision.Word → Prop,
    QC.PTrivial.InPUniformOn QC.SingleParam.startTerm L
  /-- 任意 `next` 下，`Local.start'` 的 P 类也包含所有语言。 -/
  single_param_P_degenerate : ∀ L : QC.Decision.Word → Prop,
    QC.PTrivial.InPUniformOn (fun w => QC.Local.start' w) L
  /-- 当前局部模型 `LocTM` 的 P 类包含所有语言。 -/
  local_P_all : ∀ L : QC.Decision.Word → Prop,
    QC.Restricted.LocDetPolyDecidesAt (fun w => QC.Local.start' w) L
  /-- 当前局部模型的 P 类不等于旧 `PEq.InP_Classical`。 -/
  local_P_not_classical_P : ¬ ∀ L : QC.Decision.Word → Prop,
    QC.Restricted.LocDetPolyDecidesAt (fun w => QC.Local.start' w) L ↔ QC.PEq.InP_Classical L
  /-- 修复模型 `FinLocTM` 与匹配版经典 P 类逐语言等价。 -/
  local_fin_matches_classical : ∀ L : QC.Decision.Word → Prop,
    QC.LocP.InP_LocalFin L ↔ QC.LocP.InP_Classical L
  /-- 分解在局部模型中的 `min κ` 为 `0`。 -/
  factor_min_kappa_zero :
    QC.Restricted.minLocKappa QC.Restricted.FactorLang = ((0 : ℕ) : WithTop ℕ)
  /-- 分解的确定性局部机器是确定性的。 -/
  factor_det_deterministic :
    QC.Restricted.LocDeterministic QC.FactorKappa.factorDetMachine
  /-- 分解属于局部 P。 -/
  factor_det_poly : QC.Restricted.LocDetPolyDecides QC.Restricted.FactorLang
  /-- “`restricted_question_open`”接口可证为假（模型退化）。 -/
  not_restricted_question_open : ¬ QC.Restricted.restricted_question_open
  /-- `PTime.InPUniform` 非空（恒真语言在 P 中）。 -/
  inPUniform_univ : QC.PTime.InPUniform (fun _ : QC.Decision.Word => True)

/-- **第 5 级（模型退化引用打包）**：引用 `SingleParam`、`LocPEquality`、`FactorKappaOne`、
`PTime` 的既有退化/修复结论。它们说明：本桥不提供任何复杂度下界，任何复杂度结论都须在
受限模型中另行建立；本文件只机检与模型无关的语义/代数不变式。 -/
theorem model_degeneracy_citations : ModelDegeneracyCitations :=
  { encTerm_classical := QC.SingleParam.encTerm_classical
    startTerm_injective := QC.SingleParam.startTerm_injective
    single_param_P_top := QC.SingleParam.single_param_needs_restricted_next
    single_param_P_degenerate := QC.SingleParam.single_param_P_degenerate
    local_P_all := QC.LocP.locTM_P_all
    local_P_not_classical_P := QC.LocP.locTM_P_not_classical_P
    local_fin_matches_classical := QC.LocP.InP_LocalFin_iff_InP_Classical
    factor_min_kappa_zero := QC.FactorKappa.minLocKappa_factor_eq_zero
    factor_det_deterministic := QC.FactorKappa.factorDet_deterministic
    factor_det_poly := QC.FactorKappa.locDetPolyDecides_factorLang
    not_restricted_question_open := QC.FactorKappa.not_restricted_question_open
    inPUniform_univ := QC.PTime.InPUniform_univ }

/-! ## 公理审计 -/

#print axioms minpoly_eq'
#print axioms alpha_not_rational
#print axioms alpha_not_rational'
#print axioms alpha_not_rational_exists
#print axioms alpha_sq_not_rational
#print axioms exists_complex_root
#print axioms ofReal_rpow_pow
#print axioms exists_irrational_root
#print axioms exists_real_irrational_root
#print axioms ofReal_sqrt_prime_sq
#print axioms sqrt_prime_not_rational
#print axioms symEmbed
#print axioms symEmbed_classical
#print axioms symEmbed_token
#print axioms symEmbed_eq_re_add_coeff
#print axioms alphaCoeff
#print axioms alphaCoeff_zero_or_one
#print axioms alphaCoeff_eq_zero_iff
#print axioms alphaCoeff_eq_one_iff
#print axioms symEmbed_mem_range_of_classical
#print axioms symEmbed_range_classical
#print axioms symEmbed_injective
#print axioms symEmbed_injective_of_pow
#print axioms symEmbed_eq_iff
#print axioms symEmbed_mem_range_iff
#print axioms symEmbed_not_mem_range_iff
#print axioms symEmbed_range_eq
#print axioms symEmbed_eq_re_iff_classical
#print axioms deterministic_stays_rational
#print axioms deterministic_image_in_Q
#print axioms deterministic_from_decision_start_in_Q
#print axioms deterministic_from_term_start_in_Q
#print axioms kappaZero_read_classical
#print axioms token_requires_input_general
#print axioms token_requires_input
#print axioms algebraic_reading_matches_token
#print axioms blindness_citation
#print axioms blindness_set_citation
#print axioms conjugate_pow
#print axioms conjugates_not_rational
#print axioms conjugates_distinct
#print axioms r_arity_conjugate_blindness
#print axioms r_arity_kappa_one
#print axioms model_degeneracy_citations

end AlphaAlgebra
end QC
