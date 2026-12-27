/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.RootGenerators
import QC.RTrigger
import QC.TokenChoice
import QC.ShorKappa
import QC.PCharacterization
import QC.QFT
import QC.AlphaAlgebra
import QC.RTwoIso
import QC.FactorKappaOne
import QC.PTrivial
import QC.RestrictedNext
import QC.Separation

/-!
# QC.KappaDim：`κ⃗` 维度、独立生成元个数与扩张维数（塔律）

本文件把下面两句话形式化到同一个可机检的框架里：

> **`κ⃗` 维度 = 独立生成元（独立选择）的个数；空间维数 = 各步扩张次数之积（塔律）。**

更具体地说，本文件把一条"代数—计算"对应的两个方向分别机检：

* **代数侧（塔律与次数）**：若生成元 `αᵢ` 逐个满足二次关系 `αᵢ² = pᵢ`（`pᵢ` 素数），
  且每个新生成元不在前一个生成域里，则
  `[ℚ(α₀,…,α_{n-1}) : ℚ] = 2ⁿ`（`n_generators_degree`）；
  `r` 次根 `α^r = p` 给出 `[ℚ(α):ℚ] = r`（`finrank_adjoin_prime_root`）；
  `r = 2` 时 `{1, α}` 是一组基（`finrank_quadratic`）。
* **计算侧（`κ⃗` 计数）**：一次 `r` 元选择 ⇒ `κ⃗ = 1`（`one_generator_kappa_one`）；
  `n` 个独立选择（`n` 个 token）⇒ `κ⃗ ≥ n`（`n_generators_kappa_ge_n`）；
  `κ⃗ = 0` ⇔ 确定性 / 无可达选择点（`kappa_zero_P`）；
  Shor 的一次测量 ⇒ `κ⃗ = 1`（`shor_one_generator`）。

两句话的**精确对应**在 `npc_dimension` 与 `shor_dimension_dual` 中打包：
`n` 个独立二次生成元同时给出维数 `2ⁿ` 与 `κ⃗ ≥ n`；Shor 的二次生成元同时给出
维数 `2` 与 `κ⃗ = 1`。`kappa_dimension_table` 把 `P`、Shor、NPC 三行并列成一张表。

## 分级机检内容

**第 1 级（塔律）**

* `finrank_adjoin_mul`：有限扩张塔 `K ⊆ L ⊆ M` 的塔律
  `[M:K] = [M:L] * [L:K]`（Mathlib 的 `Module.finrank_mul_finrank`，见其 `#check` 形式）；
* `finrank_adjoin_of_minpoly`：`IsIntegral ℚ α` 且 `minpoly ℚ α = X^r - C p` 时
  `[ℚ(α):ℚ] = r`（`IntermediateField.adjoin.finrank` + `natDegree`）；
* `finrank_adjoin_prime_root`：`p` 素数、`r ≥ 1`、`α^r = p` 时 `[ℚ(α):ℚ] = r`
  （由 `RootGen.minpoly_eq` 与上一条得到；`minpoly` 的公式由 `minpoly_eq` 给出）；
* `finrank_quadratic`：`r = 2` 时 `[ℚ(α):ℚ] = 2`，并且存在以 `{1, α}` 为第 `0, 1` 个
  元素的 `ℚ`-基（`Module.Basis (Fin 2) ℚ ℚ⟮α⟯`）。

**第 2 级（相关生成元 vs 独立生成元）**

* `roots_of_unity_dependent`：`r ≥ 2`、`ζ` 为本原 `r` 次单位根时
  `∑_{j<r} ζ^j = 0`；并且对任意 `α ≠ 0`，`∑_{j<r} ζ^j * α = 0`，
  即共轭族 `{ζ^j α}` 在 `ℚ` 上**线性相关**（`¬ LinearIndependent ℚ (fun j : Fin r => ζ^j * α)`）；
* `qft_geom_sum_pow_eq_zero_ref`：引 `QFT.geom_sum_pow_eq_zero` 的特例引用；
* `sqrt_prime_not_rational`、`alpha_symEmbed_injective`：引用 `AlphaAlgebra.alpha_not_rational`
  与 `symEmbed`（生成元不在 `ℚ` 中，故含生成元的符号嵌入单射）；
* `prime_mul_not_isSquare`：不同素数 `p ≠ q` 的积 `p q` 不是有理数中的平方（也不是 `ℕ` 中平方）
  ——这是 `sqrt_two_independent` 的数论核心；
* `sqrt_prime_linear_independent`：对 `α² = p`、`β² = q`（`p ≠ q` 素数），
  `a α + b β = 0 → a = 0 ∧ b = 0`（`a, b : ℚ`）；
* `sqrt_two_independent`：`Real.sqrt` 版本
  `a √p + b √q = 0 → a = 0 ∧ b = 0`；
* `finrank_adjoin_quadratic`：一般的二次扩张次数引理（对任意域扩张 `K ⊆ E` 与
  `α² = c ∈ K`、`α ∉ K`，有 `[K(α):K] = 2`），用于塔律归纳的每一步；
* `towerField`、`towerField_succ`、`towerField_finrank_aux`、
  `n_generators_degree`：**条件形式**的 `n` 个独立二次生成元 ⇒ `[ℚ(α₀,…,α_{n-1}):ℚ] = 2ⁿ`
  （以"每个新生成元不在前一个域中"为显式假设，用塔律归纳）；
* `n_generators_degree_range`：同一结论用 `IntermediateField.adjoin ℚ (Set.range α)` 表述；
* `sqrt_prime_not_mem_adjoin_sqrt_prime`：`n = 2` 的独立性——不同素数的平方根
  `β ∉ ℚ(α)`（用 `finrank_quadratic` 的基 `{1, α}` 与 `prime_mul_not_isSquare`）；
* `two_generators_degree`：**`n = 2` 的具体化**——不同素数平方根生成 `4` 维扩张
  `[ℚ(α, β):ℚ] = 4`（无需把独立性当假设，由上面两条推出）。

**第 3 级（`κ⃗` = 独立生成元/独立选择步数）**

* `IndependentSteps`、`KappaDim`、`KappaDimGe`：二元 CBTM 的"至多 `k` 个独立选择步"
  与 `κ⃗` 值（`WithTop ℕ`；没有有限上界时为 `⊤`）；
* `kappaDim_le_iff`、`kappaDim_eq_zero_iff`、`kappaDim_eq_one_iff`、`kappaDim_ge_iff`：
  `κ⃗` 值与 `KappaRelative.KappaLeFrom` 的精确换算；
* `RIndependentSteps`、`RKappaDim`：`r` 元机器的对应定义（用于 `r` 元分支的"一个生成元"）；
* `one_generator_kappa_one`：一个 `r` 元分支（`r ≥ 2`）⇒ `r` 元 `κ⃗ = 1`
  （引 `RTrigger.oneR_kappa_eq_one`）；
* `one_generator_kappa_one_binary`：`r = 2` 时经 `RTwoIso.toMachine` 的二元版本；
* `n_generators_kappa_ge_n`：一条读了 `n` 个 token 的 run ⇒ `κ⃗ ≥ n`
  （引 `TokenChoice.token_branch_multi`）；
* `kappa_zero_P`：`κ⃗ = 0` ⇔ 确定性 / 无可达选择点；以及 `P` 的 `κ` 刻画
  `IsP_CBTM ↔ 多项式时间 ∧ κ⃗ = 0`（引 `PChar.isP_CBTM_iff`、
  `SelectionNondet.kappa_zero_iff_no_selection`）；
* `shor_one_generator`：Shor 一次测量 ⇒ `κ⃗ = 1` 且 `ShorKappa.ShorHasKappaOne`
  （引 `ShorKappa.shor_kappa_eq_one`，并由本文件独立机检相对 `κ⃗`）。

**第 4 级（对照表）**

* `shor_dimension_dual`：Shor 的二次扩张 `[ℚ(α):ℚ] = 2`（`{1, α}` 为基，1 个生成元）
  与 `κ⃗ = 1` 并列，即 `1 generator, dim 2, kappa 1`；
* `shor_dimension_r`：`r` 次根版本 `1 generator, dim r, kappa 1`；
* `npc_dimension`：`n` 个独立二次生成元 ⇒ 维数 `2ⁿ` 且 `κ⃗ ≥ n`（条件/理想化形式）；
* `kappa_dimension_table`：打包 `P`（`0` 个生成元、`κ⃗ = 0`、维数 `1`）、
  Shor（`1` 个生成元、`κ⃗ = 1`、维数 `2`）、
  NPC（`n` 个独立生成元、`κ⃗ ≥ n`、维数 `2ⁿ`）三条陈述。

**第 5 级（诚实边界，全部机检引用）**

* `boundary_kappa_counts_steps_not_width`：引 `FactorKappa.kappa_counts_steps_not_width`；
* `boundary_arity_invariance`：引 `RTrigger.kappa_arity_invariance_of_two_le`；
* `boundary_PTrivial_degenerate`：引 `PTrivial.framework_P_degenerate`；
* `boundary_locTM_min_kappa_is_P_question`：引 `Restricted.restricted_min_kappa_is_P_question`；
* `boundary_factoring_search_not_FP`：引 `Separation.factoring_search_not_FP_imp_P_ne_BQP`。

## 诚实边界（重要）

1. **"维数决定复杂度"是纲领，不是本文件的定理。** 本文件机检的是两件彼此独立的事实：
   （a）代数上独立生成元的个数给出扩张维数（塔律）；（b）机器上独立选择步的个数给出
   `κ⃗` 的下界/精确值。把它们读成"维数决定了计算复杂度"需要额外的计算下界，本文件
   **不**声称也不证明任何 `P ≠ NP`、`P ≠ BQP` 或因子分解不在 `P` 中的结论。
2. **`κ⃗` 计数的是"发生分支的步数"，不含宽度。** `FactorKappa.kappa_counts_steps_not_width`
   机检：对任意宽度 `r ≥ 2`，存在一台一步分支机器，其 `κ⃗ = 1` 而分支宽度恰为 `r`。
   所以"`κ⃗` 大"不能直接读成"状态空间/维数大"；宽度信息不在 `κ⃗` 里。
3. **元数只改 `log` 因子，不改"是否有选择"。** `RTrigger.kappa_arity_invariance` 机检：
   一个 `r` 元分支步在二元分辨率下需要 `⌈log₂ r⌉` 个二元分支步，但 `0` 层判定与元数
   无关。一般 `r` 的完整二元模拟未在本文构造；本文只对 `r = 2` 使用 `RTwoIso` 的
   完整保持 `κ⃗` 的桥（`one_generator_kappa_one_binary`），其余 `r` 的结论留在 `r` 元
   框架 `RKappaDim` 中。
4. **模型退化说明"还需要下界"。** `PTrivial.framework_P_degenerate` 机检：在任意 `next`
   的框架下当前编码的 P 类退化为与复杂度无关的 `StartInvariant`，改成单射编码后又退化
   为全体语言；`Restricted.restricted_min_kappa_is_P_question` 机检：局部模型
   `LocTM` 下 `κ⃗ ≥ 1` 恰是"不存在确定性局部多项式时间判定器"，但该局部 P 类是否等于
   标准 P 未被证明。恰因这些退化，`κ⃗` 的上/下界本身不能代替真正的计算下界。
5. **真正未决的是搜索版 `∉ FP`。** `Separation.factoring_search_not_FP_imp_P_ne_BQP`
   机检：`¬ SearchFP FactorSearch polyComp → ¬ P_eq_BQP`。也就是说，本文件能给出的是
   `κ⃗` 与维数的对应以及若干已证的选择机器实例；要把它们变成分离结论，仍须证明
   "分解搜索不在 `FP`"（或相应的搜索下界）。本文件不假设这一未决命题。
6. **一般 `n` 的线性无关性未在本文证明。** `n_generators_degree` 是**条件形式**：
   显式假设每一步的新生成元不在前一个生成域中。对 `n = 2` 的不同素数情形，本文
   **无条件**机检了 `two_generators_degree : [ℚ(α, β):ℚ] = 4`，其中独立性由
   `sqrt_prime_not_mem_adjoin_sqrt_prime` 与 `sqrt_two_independent` 的数论核心
   （`prime_mul_not_isSquare`）给出；对一般 `n ≥ 3` 的不同素数平方根的多二次独立
   （Besicovitch 型定理）未在本文形式化，故 `n_generators_degree` 对一般 `n` 仍是
   条件形式。
7. **`sqrt_two_independent` 的证明路径。** 由 `b ≠ 0` 得 `β = c α`（`c = -a/b ∈ ℚ`），
   平方后得 `q = c² p`，于是 `p q` 是有理平方；再用 `p, q` 为不同素数推出 `p q` 不是
   `ℕ` 中平方（`prime_mul_not_isSquare`）。这里 `AlphaAlgebra.alpha_not_rational`
   提供了"素数的平方根不是有理数"这一基础事实（`sqrt_prime_not_rational`），但
   `p q` 不是素数，故比值情形的最后一步仍需上述数论事实；本文没有把这步误写成
   `alpha_not_rational` 的直接推论。
8. **`r` 次根次数的假设。** `finrank_adjoin_prime_root` 中 `r ≥ 1` 已作为显式假设；
   实际上由 `α^r = p` 与 `p` 素数可自动推出（`RootGen.one_le_of_pow_eq_prime`）。
   `minpoly ℚ α = X^r - C p` 的公式由 `RootGen.minpoly_eq` 给出，本文另给出以极小
   多项式为假设的 `finrank_adjoin_of_minpoly`。
9. **未修改工程配置。** 本文件只新增 `QC/KappaDimension.lean`；不修改
   `lakefile.toml` / `QC.lean` / `Main.lean`，不 commit。全文无 `sorry` / `admit` /
   自造 `axiom` / `native_decide`；文件末 `#print axioms` 给出审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.dupNamespace false

namespace QC
namespace KappaDim

open Polynomial
open IntermediateField

/-! ## 第 1 级：塔律与素数 `r` 次根的扩张次数 -/

/-- **第 1 级（塔律，精确 Mathlib 形式）**：对有限扩张塔 `K ⊆ L ⊆ M`，
`[M:K] = [M:L] * [L:K]`。

`#check Module.finrank_mul_finrank` 给出的确切形式是
`finrank K L * finrank L M = finrank K M`（三个类型 `K L M` 为 `Field`，
带 `Algebra` 与 `IsScalarTower`；`FiniteDimensional` 保证有限维）。本定理只是把乘法
交换到题目要求的方向。旧名 `IntermediateField.finrank_mul_finrank` 在本 Mathlib
版本不存在；塔律的正式名字是 `Module.finrank_mul_finrank`。 -/
theorem finrank_adjoin_mul (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional L M] :
    Module.finrank K M = Module.finrank L M * Module.finrank K L := by
  have h := Module.finrank_mul_finrank K L M
  rw [← h, mul_comm]

/-- **第 1 级（极小多项式给次数）**：若 `α` 在 `ℚ` 上整且
`minpoly ℚ α = X^r - C p`，则 `[ℚ(α):ℚ] = r`。

证明：`IntermediateField.adjoin.finrank` 给出
`[ℚ(α):ℚ] = (minpoly ℚ α).natDegree`，再代入极小多项式公式并用
`Polynomial.natDegree_X_pow_sub_C`。 -/
theorem finrank_adjoin_of_minpoly {p r : ℕ} {α : ℂ}
    (hint : IsIntegral ℚ α) (hmin : minpoly ℚ α = X ^ r - C (p : ℚ)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = r := by
  have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) =
      (minpoly ℚ α).natDegree := IntermediateField.adjoin.finrank hint
  rw [hfin, hmin, Polynomial.natDegree_X_pow_sub_C]

/-- **第 1 级（辅助：`α^r = p` 推出整性）**：`p` 素数、`r ≥ 1`、`α ^ r = p` 时，
`α` 是 `X^r - C p` 的根，故在 `ℚ` 上整。 -/
theorem isIntegral_of_pow_eq_prime {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : IsIntegral ℚ α := by
  refine ⟨X ^ r - C (p : ℚ), monic_X_pow_sub_C (p : ℚ) (by omega), ?_⟩
  simp [hα]

/-- **第 1 级（素数 `r` 次根）**：`p` 素数、`r ≥ 1`、`α ^ r = p` 时
`[ℚ(α):ℚ] = r`。

证明：`RootGen.minpoly_eq` 给出 `minpoly ℚ α = X^r - C p`，代入
`finrank_adjoin_of_minpoly`；其中整性由 `isIntegral_of_pow_eq_prime` 给出。 -/
theorem finrank_adjoin_prime_root {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = r := by
  have hint : IsIntegral ℚ α := isIntegral_of_pow_eq_prime hp hr hα
  have hmin : minpoly ℚ α = X ^ r - C (p : ℚ) := QC.RootGen.minpoly_eq hp hα
  exact finrank_adjoin_of_minpoly hint hmin

/-- **第 1 级（二次情形）**：`p` 素数、`α ^ 2 = p` 时，
`[ℚ(α):ℚ] = 2`，且存在一组以 `{1, α}` 为第 `0, 1` 个元素的 `ℚ`-基。

证明：次数由 `finrank_adjoin_prime_root` 取 `r = 2` 得到；基由
`IntermediateField.adjoin.powerBasis` 的幂基 `1, α` 重新编号得到
（`PowerBasis.basis_eq_pow` 与 `adjoin.powerBasis_gen`）。 -/
theorem finrank_quadratic {p : ℕ} (hp : p.Prime) {α : ℂ} (hα : α ^ 2 = (p : ℂ)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = 2 ∧
      ∃ b : Module.Basis (Fin 2) ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)),
        b 0 = 1 ∧ b 1 = (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ :
          IntermediateField.adjoin ℚ ({α} : Set ℂ)) := by
  have hint : IsIntegral ℚ α := isIntegral_of_pow_eq_prime hp (by norm_num) hα
  have hmin : minpoly ℚ α = X ^ 2 - C (p : ℚ) := QC.RootGen.minpoly_eq hp hα
  have hdim : (IntermediateField.adjoin.powerBasis hint).dim = 2 := by
    rw [IntermediateField.adjoin.powerBasis_dim, hmin, Polynomial.natDegree_X_pow_sub_C]
  have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = 2 := by
    have h := PowerBasis.finrank (IntermediateField.adjoin.powerBasis hint)
    rw [h, IntermediateField.adjoin.powerBasis_dim, hmin,
      Polynomial.natDegree_X_pow_sub_C]
  refine ⟨hfin, ?_⟩
  let e : Fin (IntermediateField.adjoin.powerBasis hint).dim ≃ Fin 2 :=
    finCongr hdim
  let b : Module.Basis (Fin 2) ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) :=
    (IntermediateField.adjoin.powerBasis hint).basis.reindex e
  refine ⟨b, ?_, ?_⟩
  · -- `b 0 = 1`
    dsimp only [b]
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    have h0 : (e.symm 0 : Fin (IntermediateField.adjoin.powerBasis hint).dim).val = 0 := by
      simp [e]
    rw [h0]
    simp
  · -- `b 1 = α`
    dsimp only [b]
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    have h1 : (e.symm 1 : Fin (IntermediateField.adjoin.powerBasis hint).dim).val = 1 := by
      simp [e]
    rw [h1]
    simp only [pow_one]
    have hgen : (IntermediateField.adjoin.powerBasis hint).gen =
        IntermediateField.AdjoinSimple.gen ℚ α :=
      IntermediateField.adjoin.powerBasis_gen hint
    rw [hgen]
    rfl

/-! ## 第 2 级：相关生成元 vs 独立生成元 -/

/-- **第 2 级（单位根和）**：`r ≥ 2`、`ζ` 为本原 `r` 次单位根时，
`∑_{j<r} ζ^j = 0`；且对任意 `α ≠ 0`，共轭族 `{ζ^j α | j < r}` 在 `ℚ` 上线性相关。

证明：几何和由 `IsPrimitiveRoot.geom_sum_eq_zero` 给出（亦可用
`QFT.geom_sum_pow_eq_zero` 的特例 `qft_geom_sum_pow_eq_zero_ref`）；线性相关由系数
全为 `1` 的 `ℚ`-线性组合 `∑_{j<r} 1 • (ζ^j α) = (∑_{j<r} ζ^j) α = 0` 直接得到。 -/
theorem roots_of_unity_dependent {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) :
    (∑ j ∈ Finset.range r, ζ ^ j = 0) ∧
      (∀ α : ℂ, α ≠ 0 → (∑ j ∈ Finset.range r, ζ ^ j * α) = 0) ∧
      (∀ α : ℂ, α ≠ 0 → ¬ LinearIndependent ℚ (fun j : Fin r => ζ ^ (j : ℕ) * α)) := by
  have hsum : ∑ j ∈ Finset.range r, ζ ^ j = 0 := hζ.geom_sum_eq_zero (by omega)
  refine ⟨hsum, ?_, ?_⟩
  · intro α _hα
    rw [← Finset.sum_mul, hsum]
    simp
  · intro α _hα hlin
    have hsumα : (∑ j : Fin r, ζ ^ (j : ℕ) * α) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j * α) r]
      rw [← Finset.sum_mul, hsum]
      simp
    have h1 : (∑ j : Fin r, (1 : ℚ) • (ζ ^ (j : ℕ) * α)) = 0 := by
      simpa using hsumα
    have hzero := (Fintype.linearIndependent_iff.mp hlin) (fun _ : Fin r => (1 : ℚ)) h1
    have h10 : (1 : ℚ) = 0 := hzero ⟨0, by omega⟩
    norm_num at h10

/-- 引用 `QFT.geom_sum_pow_eq_zero`：`0 < d < 2^n` 时
`∑_{k<2^n} (ω_n^d)^k = 0`。 -/
theorem qft_geom_sum_pow_eq_zero_ref (n d : ℕ) (hd0 : 0 < d) (hdN : d < 2 ^ n) :
    ∑ k ∈ Finset.range (2 ^ n), (QC.QFT.omega n ^ d) ^ k = 0 :=
  QC.QFT.geom_sum_pow_eq_zero n d hd0 hdN

/-- 引用 `AlphaAlgebra.alpha_not_rational`：`p` 素数、`r ≥ 2`、`α ^ r = p` 时
`α` 不是有理数（不在 `ℚ → ℂ` 的像中）。 -/
theorem sqrt_prime_not_rational {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : α ∉ Set.range (algebraMap ℚ ℂ) :=
  QC.AlphaAlgebra.alpha_not_rational hp hr hα

/-- 引用 `AlphaAlgebra.symEmbed`：非有理生成元使符号嵌入 `symEmbed α` 单射
（`symEmbed_injective_of_pow`）。 -/
theorem alpha_symEmbed_injective {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : Function.Injective (QC.AlphaAlgebra.symEmbed α) :=
  QC.AlphaAlgebra.symEmbed_injective_of_pow hp hr hα

/-- **第 2 级（数论核心）**：不同素数 `p ≠ q` 的积 `p * q` 不是平方。

证明：若 `p q = k²`，则 `p ∣ k²`，故 `p ∣ k`（`Nat.Prime.dvd_of_dvd_pow`）；
写 `k = p m`，约去 `p` 得 `q = p m²`，于是 `p ∣ q`，由
`Nat.prime_dvd_prime_iff_eq` 得 `p = q`，矛盾。 -/
theorem prime_mul_not_isSquare {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ IsSquare (p * q) := by
  rintro ⟨k, hk⟩
  have hpdvd : p ∣ k := by
    apply hp.dvd_of_dvd_pow (n := 2)
    have h1 : p ∣ k * k := by rw [← hk]; exact dvd_mul_right p q
    simpa [pow_two] using h1
  obtain ⟨m, rfl⟩ := hpdvd
  have hqeq : q = p * m ^ 2 := by
    have h : p * q = p * (p * m ^ 2) := by
      rw [hk]
      ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hpq' : p ∣ q := ⟨m ^ 2, hqeq⟩
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq')

/-- **第 2 级（抽象 `α, β` 版本）**：若 `α² = p`、`β² = q`（`p ≠ q` 为素数），
则 `α, β` 在 `ℚ` 上线性无关：`a α + b β = 0 → a = 0 ∧ b = 0`。

证明：若 `b ≠ 0`，则 `b β = -a α`；平方并用 `α² = p, β² = q` 得
`b² q = a² p`。于是 `p q = (a p / b)²` 是有理平方；由 `Rat.isSquare_natCast_iff`
得到 `p q` 是自然数平方，与 `prime_mul_not_isSquare` 矛盾。故 `b = 0`，再由
`α ≠ 0`（因为 `α² = p > 0`）得 `a = 0`。 -/
theorem sqrt_prime_linear_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {α β : ℂ} (hα : α ^ 2 = (p : ℂ)) (hβ : β ^ 2 = (q : ℂ)) :
    ∀ a b : ℚ, (a : ℂ) * α + (b : ℂ) * β = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hαne : α ≠ 0 := by
    intro h
    rw [h] at hα
    have hp0 : (p : ℂ) = 0 := by simpa using hα.symm
    exact hp.ne_zero (by exact_mod_cast hp0)
  have hb0 : b = 0 := by
    by_contra hb
    have h1 : (b : ℂ) * β = -((a : ℂ) * α) := by linear_combination hab
    have h2 : ((b : ℂ) ^ 2) * (q : ℂ) = ((a : ℂ) ^ 2) * (p : ℂ) := by
      have hsq := congrArg (fun x : ℂ => x ^ 2) h1
      calc ((b : ℂ) ^ 2) * (q : ℂ) = ((b : ℂ) * β) ^ 2 := by rw [mul_pow, hβ]
        _ = (-((a : ℂ) * α)) ^ 2 := hsq
        _ = ((a : ℂ) ^ 2) * (p : ℂ) := by rw [neg_sq, mul_pow, hα]
    have hqmul : q * b ^ 2 = a ^ 2 * p := by
      apply Rat.cast_injective (α := ℂ)
      push_cast
      simpa [mul_comm] using h2
    have hsqQ : IsSquare ((p * q : ℕ) : ℚ) := by
      refine ⟨a * (p : ℚ) / b, ?_⟩
      have hbQ : b ≠ 0 := hb
      field_simp [hbQ]
      push_cast
      nlinarith [hqmul]
    have hsqNat : IsSquare (p * q) := Rat.isSquare_natCast_iff.mp hsqQ
    exact prime_mul_not_isSquare hp hq hpq hsqNat
  have ha0 : a = 0 := by
    have h1 : (a : ℂ) * α = 0 := by
      have h := hab
      rw [hb0] at h
      simpa using h
    rcases mul_eq_zero.mp h1 with h | h
    · exact Rat.cast_injective (α := ℂ) (by simpa using h)
    · exact absurd h hαne
  exact ⟨ha0, hb0⟩

/-- **第 2 级（`Real.sqrt` 版本，题目要求的陈述）**：`p ≠ q` 为素数时，
`a √p + b √q = 0 → a = 0 ∧ b = 0`（`a, b : ℚ`）。

证明：把 `√p, √q` 视为 `ℂ` 中元素，用平方关系
`(√p)² = p`、`(√q)² = q` 套用 `sqrt_prime_linear_independent`。 -/
theorem sqrt_two_independent {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∀ a b : ℚ, (a : ℝ) * Real.sqrt p + (b : ℝ) * Real.sqrt q = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hα : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    simp
  have hβ : ((Real.sqrt q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    simp
  have habC : (a : ℂ) * ((Real.sqrt p : ℝ) : ℂ) +
      (b : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = 0 := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hab
    simpa using h
  exact sqrt_prime_linear_independent hp hq hpq hα hβ a b habC

/-- **第 2 级（一般二次扩张的塔律步）**：对域扩张 `K ⊆ E`，若 `α` 在 `K` 上满足
`α² = c`（`c ∈ K`）且 `α ∉ K`，则 `[K(α):K] = 2`。

证明：`α` 在 `K` 上整，`minpoly K α` 整除 `X² - C c`，故次数 `≤ 2`；又
`α ∉ K` 使 `[K(α):K] ≠ 1`（`IntermediateField.finrank_adjoin_simple_eq_one_iff`）；
由 `IntermediateField.adjoin.finrank` 与正整数性得次数恰为 `2`。 -/
theorem finrank_adjoin_quadratic {K E : Type*} [Field K] [Field E] [Algebra K E]
    {c : K} {α : E} (hα : α ^ 2 = algebraMap K E c)
    (hnot : α ∉ Set.range (algebraMap K E)) :
    Module.finrank K (IntermediateField.adjoin K {α}) = 2 := by
  have hint : IsIntegral K α := by
    refine ⟨X ^ 2 - C c, monic_X_pow_sub_C c (by norm_num), ?_⟩
    simp [hα]
  have hfin : Module.finrank K (IntermediateField.adjoin K {α}) = (minpoly K α).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hdvd : minpoly K α ∣ X ^ 2 - C c :=
    minpoly.dvd K α (by simp [hα])
  have hdeg_le : (minpoly K α).natDegree ≤ 2 := by
    have hne : (X ^ 2 - C c : K[X]) ≠ 0 :=
      (monic_X_pow_sub_C c (by norm_num : (2 : ℕ) ≠ 0)).ne_zero
    calc (minpoly K α).natDegree ≤ (X ^ 2 - C c).natDegree := natDegree_le_of_dvd hdvd hne
      _ = 2 := natDegree_X_pow_sub_C
  have hne1 : Module.finrank K (IntermediateField.adjoin K {α}) ≠ 1 := by
    intro h1
    have hmem : α ∈ (⊥ : IntermediateField K E) :=
      IntermediateField.finrank_adjoin_simple_eq_one_iff.mp h1
    rw [IntermediateField.mem_bot] at hmem
    exact hnot hmem
  have hpos : 0 < Module.finrank K (IntermediateField.adjoin K {α}) := by
    rw [hfin]
    exact minpoly.natDegree_pos hint
  omega

/-- `i` 步部分生成域 `ℚ(α 0, …, α (i-1))`。 -/
noncomputable def towerField (α : ℕ → ℂ) (i : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (α '' Set.Iio i)

/-- 零步生成域是 `ℚ`（在 `ℂ` 中即 `⊥`）。 -/
theorem towerField_zero (α : ℕ → ℂ) : towerField α 0 = ⊥ := by
  simp [towerField]

/-- **第 2 级（塔的每一步）**：`towerField α (i+1)` 是把 `α i` 添到
`towerField α i` 上得到的域（作为 `ℚ`-子扩张）。

证明：展开 `towerField`，用 `adjoin_adjoin_left` 得
`adjoin ℚ ((α '' Iio i) ∪ {α i}) = adjoin ℚ (α '' Iio (i+1))`；
集合等式 `α '' Iio (i+1) = α '' Iio i ∪ {α i}` 由 `Nat.lt_succ_iff_lt_or_eq` 得到。 -/
theorem towerField_succ (α : ℕ → ℂ) (i : ℕ) :
    towerField α (i + 1) =
      IntermediateField.restrictScalars ℚ
        (IntermediateField.adjoin (towerField α i) ({α i} : Set ℂ)) := by
  rw [towerField, towerField]
  have himg : α '' Set.Iio (i + 1) = α '' Set.Iio i ∪ {α i} := by
    ext x
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · exact ⟨i, Nat.lt_succ_self i, rfl⟩
  rw [himg]
  exact (IntermediateField.adjoin_adjoin_left ℚ (α '' Set.Iio i) ({α i} : Set ℂ)).symm

/-- **第 2 级（塔律归纳的核心）**：若 `α₀, …, α_{n-1}` 逐个满足 `αᵢ² = pᵢ`，且每个
`αᵢ` 不在前一个生成域 `ℚ(α₀, …, α_{i-1})` 中，则
`[ℚ(α₀, …, α_{n-1}) : ℚ] = 2ⁿ`。

证明：对 `n` 归纳。归纳步中令 `K = towerField α n`、`L = K(α n)`。由
`finrank_adjoin_quadratic` 得 `[L:K] = 2`；由塔律 `Module.finrank_mul_finrank`
得 `[L:ℚ] = [K:ℚ] * [L:K] = 2ⁿ * 2 = 2^{n+1}`；最后用 `towerField_succ` 把 `L`
识别为 `towerField α (n+1)`。 -/
theorem towerField_finrank_aux (p : ℕ → ℕ) (α : ℕ → ℂ) :
    ∀ n : ℕ, (∀ i < n, α i ^ 2 = (p i : ℂ)) →
      (∀ i < n, α i ∉ (towerField α i : Set ℂ)) →
      Module.finrank ℚ (towerField α n) = 2 ^ n := by
  intro n
  induction n with
  | zero =>
      intro _ _
      simp [towerField_zero]
  | succ n ih =>
      intro hα hind
      have ih' : Module.finrank ℚ (towerField α n) = 2 ^ n :=
        ih (fun i hi => hα i (Nat.lt_succ_of_lt hi))
          (fun i hi => hind i (Nat.lt_succ_of_lt hi))
      let K : IntermediateField ℚ ℂ := towerField α n
      let L : IntermediateField K ℂ := IntermediateField.adjoin K ({α n} : Set ℂ)
      have hstep : Module.finrank K L = 2 := by
        apply finrank_adjoin_quadratic (K := K) (E := ℂ) (c := algebraMap ℚ K (p n))
        · have h1 : algebraMap K ℂ (algebraMap ℚ K (p n)) = (p n : ℂ) := by simp
          rw [h1]
          exact hα n (Nat.lt_succ_self n)
        · have hrange : Set.range (algebraMap K ℂ) = (K : Set ℂ) := by
            ext x
            constructor
            · rintro ⟨y, rfl⟩
              exact y.2
            · intro hx
              exact ⟨⟨x, hx⟩, rfl⟩
          rw [hrange]
          exact hind n (Nat.lt_succ_self n)
      have htower : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
        (Module.finrank_mul_finrank ℚ K L).symm
      have hsucc : towerField α (n + 1) = IntermediateField.restrictScalars ℚ L :=
        towerField_succ α n
      rw [hsucc]
      change Module.finrank ℚ L = 2 ^ (n + 1)
      rw [htower, ih', hstep, pow_succ]

/-- **第 2 级（`n` 个独立二次生成元 ⇒ 次数 `2ⁿ`，条件形式）**：`pᵢ` 为素数，
`αᵢ² = pᵢ`，且每个新生成元不在前一个生成域中，则
`[ℚ(α₀, …, α_{n-1}):ℚ] = 2ⁿ`。

注意：本定理是**条件形式**；"每个新生成元不在前一个域中"是显式假设。一般 `n` 时
不同素数平方根的多二次独立性未在本文证明；`n = 2` 的无条件版本见
`two_generators_degree`（其数论核心由 `sqrt_prime_linear_independent` 给出）。
见文件头边界第 6 条。 -/
theorem n_generators_degree (n : ℕ) (p : ℕ → ℕ) (hp : ∀ i < n, (p i).Prime)
    (α : ℕ → ℂ) (hα : ∀ i < n, α i ^ 2 = (p i : ℂ))
    (hind : ∀ i < n, α i ∉ (towerField α i : Set ℂ)) :
    Module.finrank ℚ (towerField α n) = 2 ^ n :=
  towerField_finrank_aux p α n hα hind

/-- `towerField α n` 与 `adjoin ℚ (Set.range (fun i : Fin n => α i))` 是同一个域。 -/
theorem towerField_eq_adjoin_range (α : ℕ → ℂ) (n : ℕ) :
    towerField α n = IntermediateField.adjoin ℚ (Set.range (fun i : Fin n => α i)) := by
  apply le_antisymm
  · rw [towerField, IntermediateField.adjoin_le_iff]
    rintro x ⟨j, hj, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩
  · rw [towerField, IntermediateField.adjoin_le_iff]
    rintro x ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ (α '' Set.Iio n) ⟨i.val, i.isLt, rfl⟩

/-- **第 2 级（`Fin n` 指标版本）**：`n` 个独立二次生成元 ⇒
`[ℚ(α₀,…,α_{n-1}):ℚ] = 2ⁿ`，其中生成域写成
`IntermediateField.adjoin ℚ (Set.range (fun i : Fin n => α i))`。 -/
theorem n_generators_degree_range (n : ℕ) (p : ℕ → ℕ) (hp : ∀ i < n, (p i).Prime)
    (α : ℕ → ℂ) (hα : ∀ i < n, α i ^ 2 = (p i : ℂ))
    (hind : ∀ i < n, α i ∉ (towerField α i : Set ℂ)) :
    Module.finrank ℚ
      (IntermediateField.adjoin ℚ (Set.range (fun i : Fin n => α i))) = 2 ^ n := by
  rw [← towerField_eq_adjoin_range]
  exact n_generators_degree n p hp α hα hind

/-- **第 2 级（`n = 2` 的具体独立性）**：不同素数 `p ≠ q` 的平方根 `α, β`
（`α² = p`、`β² = q`）中，`β` 不在 `ℚ(α)` 中。

证明：若 `β ∈ ℚ(α)`，由 `finrank_quadratic` 的基 `{1, α}` 可写 `β = a + c α`
（`a, c ∈ ℚ`）。若 `c = 0`，则 `β = a ∈ ℚ`，与 `sqrt_prime_not_rational`（`β² = q`
素数）矛盾。若 `c ≠ 0`，则 `α β = (q - a² + c² p) / (2 c) ∈ ℚ`，于是
`(α β)² = p q` 是有理平方，与 `prime_mul_not_isSquare` 矛盾。 -/
theorem sqrt_prime_not_mem_adjoin_sqrt_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {α β : ℂ} (hα : α ^ 2 = (p : ℂ)) (hβ : β ^ 2 = (q : ℂ)) :
    β ∉ IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
  intro hmem
  obtain ⟨_, b, hb0, hb1⟩ := finrank_quadratic hp hα
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let y : K := ⟨β, hmem⟩
  let a : ℚ := (b.repr y) 0
  let c : ℚ := (b.repr y) 1
  have hrepr : a • b 0 + c • b 1 = y := by
    have h := b.sum_repr y
    rw [Fin.sum_univ_two] at h
    simpa [a, c] using h
  have hreprC : (a : ℂ) + (c : ℂ) * α = β := by
    have h := congrArg (fun z : K => (z : ℂ)) hrepr
    simpa [hb0, hb1, a, c, K, Algebra.smul_def] using h
  by_cases hc : c = 0
  · have hβa : β = (a : ℂ) := by rw [← hreprC, hc]; simp
    have hmem' : β ∈ Set.range (algebraMap ℚ ℂ) := ⟨a, hβa.symm⟩
    exact sqrt_prime_not_rational hq (by norm_num) hβ hmem'
  · have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have hqeq : (q : ℂ) = (a : ℂ)^2 + 2*(a : ℂ)*(c : ℂ)*α + (c : ℂ)^2*(p : ℂ) := by
      have h := congrArg (fun z : ℂ => z ^ 2) hreprC
      rw [hβ] at h
      calc (q : ℂ) = ((a : ℂ) + (c : ℂ) * α) ^ 2 := h.symm
        _ = (a : ℂ)^2 + 2*(a : ℂ)*(c : ℂ)*α + (c : ℂ)^2*(α ^ 2) := by ring
        _ = (a : ℂ)^2 + 2*(a : ℂ)*(c : ℂ)*α + (c : ℂ)^2*(p : ℂ) := by rw [hα]
    have h2cαβ : (2 : ℂ) * (c : ℂ) * (α * β) =
        (q : ℂ) - (a : ℂ)^2 + (c : ℂ)^2 * (p : ℂ) := by
      have hβ' : β = (a : ℂ) + (c : ℂ) * α := hreprC.symm
      calc (2 : ℂ) * (c : ℂ) * (α * β)
          = (2 : ℂ) * (c : ℂ) * (α * ((a : ℂ) + (c : ℂ) * α)) := by rw [hβ']
        _ = 2*(a : ℂ)*(c : ℂ)*α + 2*(c : ℂ)^2*(α ^ 2) := by ring
        _ = 2*(a : ℂ)*(c : ℂ)*α + 2*(c : ℂ)^2*(p : ℂ) := by rw [hα]
        _ = (q : ℂ) - (a : ℂ)^2 + (c : ℂ)^2 * (p : ℂ) := by rw [hqeq]; ring
    let N : ℚ := (q : ℚ) - a^2 + c^2 * (p : ℚ)
    let r : ℚ := N / (2 * c)
    have hsqQ : IsSquare ((p * q : ℕ) : ℚ) := by
      refine ⟨r, ?_⟩
      apply Rat.cast_injective (α := ℂ)
      have hαβsq : (α * β)^2 = (p : ℂ) * (q : ℂ) := by rw [mul_pow, hα, hβ]
      have hN : (2 : ℂ) * (c : ℂ) * (α * β) = (N : ℂ) := by
        simpa [N] using h2cαβ
      have hN2 : ((2 : ℂ) * (c : ℂ))^2 * ((p : ℂ) * (q : ℂ)) = (N : ℂ)^2 := by
        calc ((2 : ℂ) * (c : ℂ))^2 * ((p : ℂ) * (q : ℂ))
            = ((2 : ℂ) * (c : ℂ))^2 * (α * β)^2 := by rw [hαβsq]
          _ = (((2 : ℂ) * (c : ℂ)) * (α * β))^2 := by ring
          _ = (N : ℂ)^2 := by rw [hN]
      have h2c : (2 : ℂ) * (c : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hcC
      have hgoal : ((N : ℂ) / (2 * (c : ℂ)))^2 = (p : ℂ) * (q : ℂ) := by
        have h2c2 : ((2 : ℂ) * (c : ℂ))^2 ≠ 0 := pow_ne_zero 2 h2c
        rw [div_pow, div_eq_iff h2c2]
        simpa [mul_comm, mul_left_comm, mul_assoc] using hN2.symm
      push_cast
      dsimp only [r, N]
      simpa [N, pow_two] using hgoal.symm
    have hsqNat : IsSquare (p * q) := Rat.isSquare_natCast_iff.mp hsqQ
    exact prime_mul_not_isSquare hp hq hpq hsqNat

/-- **第 2 级（`n = 2` 的具体情形）**：不同素数 `p ≠ q` 的平方根 `α, β` 生成
`4` 维扩张：`[ℚ(α, β):ℚ] = 4`。

证明：把 `α, β` 看作 `n = 2` 的序列，用 `n_generators_degree_range`；
第一步的独立性由 `sqrt_prime_not_rational` 给出，第二步由
`sqrt_prime_not_mem_adjoin_sqrt_prime` 给出。 -/
theorem two_generators_degree {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {α β : ℂ} (hα : α ^ 2 = (p : ℂ)) (hβ : β ^ 2 = (q : ℂ)) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({α, β} : Set ℂ)) = 4 := by
  let αs : ℕ → ℂ := fun i => if i = 0 then α else β
  let ps : ℕ → ℕ := fun i => if i = 0 then p else q
  have hαs : ∀ i < 2, αs i ^ 2 = (ps i : ℂ) := by
    intro i hi
    interval_cases i <;> simp [αs, ps, hα, hβ]
  have hind : ∀ i < 2, αs i ∉ (towerField αs i : Set ℂ) := by
    intro i hi
    interval_cases i
    · simp only [αs, if_true]
      rw [towerField_zero, IntermediateField.coe_bot]
      exact sqrt_prime_not_rational hp (by norm_num) hα
    · simp only [αs, if_neg (by norm_num : (1 : ℕ) ≠ 0)]
      have hK1 : towerField αs 1 = IntermediateField.adjoin ℚ ({α} : Set ℂ) := by
        rw [towerField]
        have hset : αs '' Set.Iio 1 = ({α} : Set ℂ) := by
          ext x
          constructor
          · rintro ⟨j, hj, rfl⟩
            have hj' : j < 1 := hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp [αs]
          · intro hx
            rw [Set.mem_singleton_iff] at hx
            exact ⟨0, by show (0 : ℕ) < 1; norm_num, by simpa [αs] using hx.symm⟩
        rw [hset]
      rw [hK1]
      exact sqrt_prime_not_mem_adjoin_sqrt_prime hp hq hpq hα hβ
  have hp2 : ∀ i < 2, (ps i).Prime := by
    intro i hi
    interval_cases i
    · simpa [ps] using hp
    · simpa [ps] using hq
  have hdeg := n_generators_degree_range 2 ps hp2 αs hαs hind
  have hrange : Set.range (fun i : Fin 2 => αs i) = ({α, β} : Set ℂ) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [αs]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, by simp [αs]⟩
      · exact ⟨1, by simp [αs]⟩
  rw [hrange] at hdeg
  norm_num at hdeg ⊢
  exact hdeg

/-! ## 第 3 级：`κ⃗` 值与独立选择步数 -/

/-- 二元 CBTM 的"至多 `k` 个独立选择步"：从 `c₀` 出发的每条 run 的分支步数都 ≤ `k`。
这是 `KappaRelative.KappaLeFrom` 的别名，便于把 `κ⃗` 读成"独立选择步数"。 -/
def IndependentSteps (M : QC.Machine) (c₀ : QC.Config) (k : ℕ) : Prop :=
  QC.KappaRelative.KappaLeFrom M c₀ k

/-- **`κ⃗` 值（二元 CBTM）**：使 `IndependentSteps M c₀ k` 成立的最小 `k`；若没有有限上界
则为 `⊤`。即"独立选择步数"的最小上界。 -/
noncomputable def KappaDim (M : QC.Machine) (c₀ : QC.Config) : WithTop ℕ := by
  classical
  exact if h : ∃ k : ℕ, IndependentSteps M c₀ k then (Nat.find h : WithTop ℕ) else ⊤

/-- `κ⃗` 的最小上界刻画：`KappaDim M c₀ ≤ k ↔ IndependentSteps M c₀ k`。 -/
theorem kappaDim_le_iff {M : QC.Machine} {c₀ : QC.Config} {k : ℕ} :
    KappaDim M c₀ ≤ (k : WithTop ℕ) ↔ IndependentSteps M c₀ k := by
  classical
  unfold KappaDim
  split_ifs with h
  · constructor
    · intro hle
      have hfind : Nat.find h ≤ k := WithTop.coe_le_coe.mp hle
      exact QC.KappaRelative.kappaLeFrom_mono (Nat.find_spec h) hfind
    · intro hk
      exact WithTop.coe_le_coe.mpr (Nat.find_min' h hk)
  · constructor
    · intro hle
      simp at hle
    · intro hk
      exact absurd ⟨k, hk⟩ h

/-- `κ⃗ = 0` ⇔ 从 `c₀` 出发的每条 run 都不含分支步（即 `KappaLeFrom M c₀ 0`）。 -/
theorem kappaDim_eq_zero_iff (M : QC.Machine) (c₀ : QC.Config) :
    KappaDim M c₀ = 0 ↔ IndependentSteps M c₀ 0 := by
  constructor
  · intro h
    have hle : KappaDim M c₀ ≤ (0 : WithTop ℕ) := by rw [h]
    exact kappaDim_le_iff.mp hle
  · intro h
    have hle : KappaDim M c₀ ≤ (0 : WithTop ℕ) := kappaDim_le_iff.mpr h
    cases hK : KappaDim M c₀ with
    | top => rw [hK] at hle; simp at hle
    | coe n =>
        have hn : n ≤ 0 := WithTop.coe_le_coe.mp (by simpa [hK] using hle)
        have hn0 : n = 0 := Nat.le_zero.mp hn
        rw [hn0]
        rfl

/-- `κ⃗ = 1` ⇔ 至多 1 个独立选择步，且不是 0 层。 -/
theorem kappaDim_eq_one_iff (M : QC.Machine) (c₀ : QC.Config) :
    KappaDim M c₀ = 1 ↔ IndependentSteps M c₀ 1 ∧ ¬ IndependentSteps M c₀ 0 := by
  constructor
  · intro h
    have h1 : KappaDim M c₀ ≤ 1 := by rw [h]
    have h0 : ¬ KappaDim M c₀ ≤ 0 := by rw [h]; norm_num
    exact ⟨kappaDim_le_iff.mp h1, fun hz => h0 (kappaDim_le_iff.mpr hz)⟩
  · rintro ⟨h1, h0⟩
    have hle : KappaDim M c₀ ≤ 1 := kappaDim_le_iff.mpr h1
    have hnot : ¬ KappaDim M c₀ ≤ 0 := fun hle0 => h0 (kappaDim_le_iff.mp hle0)
    cases hK : KappaDim M c₀ with
    | top => rw [hK] at hle; simp at hle
    | coe n =>
        have hn1 : n ≤ 1 := WithTop.coe_le_coe.mp (by simpa [hK] using hle)
        have hn0 : n ≠ 0 := by
          intro hn; apply hnot; rw [hK, hn]; exact le_rfl
        have hn1' : n = 1 := by omega
        rw [hn1']
        rfl

/-- "独立选择步数至少 `n`"：任何有限上界都 ≥ `n`。 -/
def KappaDimGe (M : QC.Machine) (c₀ : QC.Config) (n : ℕ) : Prop :=
  ∀ k : ℕ, IndependentSteps M c₀ k → n ≤ k

/-- `κ⃗ ≥ n` 的下界形式与 `WithTop ℕ` 值 `KappaDim` 的换算。 -/
theorem kappaDim_ge_iff (M : QC.Machine) (c₀ : QC.Config) (n : ℕ) :
    (n : WithTop ℕ) ≤ KappaDim M c₀ ↔ KappaDimGe M c₀ n := by
  classical
  by_cases h : ∃ k : ℕ, IndependentSteps M c₀ k
  · have hK : KappaDim M c₀ = (Nat.find h : WithTop ℕ) := by simp [KappaDim, h]
    rw [hK]
    constructor
    · intro hle k hk
      have hnk : Nat.find h ≤ k := Nat.find_min' h hk
      have hle' : (n : WithTop ℕ) ≤ (k : WithTop ℕ) :=
        le_trans hle (WithTop.coe_le_coe.mpr hnk)
      exact WithTop.coe_le_coe.mp hle'
    · intro hge
      exact WithTop.coe_le_coe.mpr (hge (Nat.find h) (Nat.find_spec h))
  · have hK : KappaDim M c₀ = ⊤ := by simp [KappaDim, h]
    rw [hK]
    constructor
    · intro _ k hk; exact absurd ⟨k, hk⟩ h
    · intro _; exact le_top

/-- **第 3 级（`n` 个独立选择 ⇒ `κ⃗ ≥ n`）**：若一条从 `c₀` 出发的 run 读了 `n` 个
token，则 `κ⃗ ≥ n`。

证明：`TokenChoice.token_branch_multi` 把读了 `n` 个 token 的 run 映到一条分支步数
`k' ≥ n` 的精确计数 run；而 `IndependentSteps M c₀ k` 是全称上界，给出 `k' ≤ k`，
故 `n ≤ k`。 -/
theorem n_generators_kappa_ge_n {M : QC.Machine} {c₀ c' : QC.Config} {n : ℕ}
    (h : QC.TokenChoice.ReadsToken M c₀ n c') :
    (n : WithTop ℕ) ≤ KappaDim M c₀ := by
  rw [kappaDim_ge_iff]
  intro k hk
  obtain ⟨k', hrun, hnk⟩ := QC.TokenChoice.token_branch_multi h
  exact Nat.le_trans hnk (hk c' k' hrun)

/-- **第 3 级（`κ⃗ = 0` ⇔ 确定性 / 无选择；`P` 的 `κ` 刻画）**：

1. `κ⃗ = 0` ⇔ 从 `c₀` 可达格局的每一步都是确定性步（`CBTMPoly.DeterministicFrom`);
2. `κ⃗ = 0` ⇔ 从 `c₀` 可达的格局中没有选择点
   （`SelectionNondet.kappa_zero_iff_no_selection`）；
3. `IsP_CBTM ↔ 多项式时间 ∧ κ⃗ = 0`（`PChar.isP_CBTM_iff`，把
   `KappaRelative.KappaLeFrom … 0` 换成本文件的 `KappaDim … = 0`）。 -/
theorem kappa_zero_P (M : QC.Machine) (c₀ : QC.Config) (n : ℕ) :
    (KappaDim M c₀ = 0 ↔ QC.CBTMPoly.DeterministicFrom M c₀) ∧
      (KappaDim M c₀ = 0 ↔
        ∀ c, QC.Reach M.next c₀ c → ¬ QC.SelectionNondet.SelectionStep M c) ∧
      (QC.CBTMPoly.IsP_CBTM M c₀ n ↔
        QC.CBTMPoly.PolyTimeOnInput M c₀ n ∧ KappaDim M c₀ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kappaDim_eq_zero_iff]
    exact (QC.PChar.deterministicFrom_iff_kappaLeFrom_zero M c₀).symm
  · rw [kappaDim_eq_zero_iff]
    exact QC.SelectionNondet.kappa_zero_iff_no_selection M c₀
  · rw [kappaDim_eq_zero_iff]
    exact QC.PChar.isP_CBTM_iff M c₀ n

/-- `r` 元机器的"至多 `k` 个独立选择步"（`RTrigger.RLeFrom` 的别名）。 -/
def RIndependentSteps {r : ℕ} (M : QC.RTrigger.RMachine r) (c₀ : QC.RTrigger.RConfig r)
    (k : ℕ) : Prop :=
  QC.RTrigger.RLeFrom M c₀ k

/-- **`κ⃗` 值（`r` 元机器）**：使 `RIndependentSteps M c₀ k` 成立的最小 `k`；无有限上界
时为 `⊤`。 -/
noncomputable def RKappaDim {r : ℕ} (M : QC.RTrigger.RMachine r) (c₀ : QC.RTrigger.RConfig r) :
    WithTop ℕ := by
  classical
  exact if h : ∃ k : ℕ, RIndependentSteps M c₀ k then (Nat.find h : WithTop ℕ) else ⊤

/-- `r` 元 `κ⃗` 的最小上界刻画。 -/
theorem rKappaDim_le_iff {r : ℕ} {M : QC.RTrigger.RMachine r} {c₀ : QC.RTrigger.RConfig r}
    {k : ℕ} :
    RKappaDim M c₀ ≤ (k : WithTop ℕ) ↔ RIndependentSteps M c₀ k := by
  classical
  unfold RKappaDim
  split_ifs with h
  · constructor
    · intro hle
      have hfind : Nat.find h ≤ k := WithTop.coe_le_coe.mp hle
      exact QC.RTrigger.rLeFrom_mono (Nat.find_spec h) hfind
    · intro hk
      exact WithTop.coe_le_coe.mpr (Nat.find_min' h hk)
  · constructor
    · intro hle
      simp at hle
    · intro hk
      exact absurd ⟨k, hk⟩ h

/-- `r` 元 `κ⃗ = 1` 的刻画。 -/
theorem rKappaDim_eq_one_iff {r : ℕ} {M : QC.RTrigger.RMachine r}
    {c₀ : QC.RTrigger.RConfig r} :
    RKappaDim M c₀ = 1 ↔ RIndependentSteps M c₀ 1 ∧ ¬ RIndependentSteps M c₀ 0 := by
  constructor
  · intro h
    have h1 : RKappaDim M c₀ ≤ 1 := by rw [h]
    have h0 : ¬ RKappaDim M c₀ ≤ 0 := by rw [h]; norm_num
    exact ⟨rKappaDim_le_iff.mp h1, fun hz => h0 (rKappaDim_le_iff.mpr hz)⟩
  · rintro ⟨h1, h0⟩
    have hle : RKappaDim M c₀ ≤ 1 := rKappaDim_le_iff.mpr h1
    have hnot : ¬ RKappaDim M c₀ ≤ 0 := fun hle0 => h0 (rKappaDim_le_iff.mp hle0)
    cases hK : RKappaDim M c₀ with
    | top => rw [hK] at hle; simp at hle
    | coe n =>
        have hn1 : n ≤ 1 := WithTop.coe_le_coe.mp (by simpa [hK] using hle)
        have hn0 : n ≠ 0 := by
          intro hn; apply hnot; rw [hK, hn]; exact le_rfl
        have hn1' : n = 1 := by omega
        rw [hn1']
        rfl

/-- **第 3 级（一个生成元 ⇒ `κ⃗ = 1`）**：一个 `r` 元分支（`r ≥ 2`，即一次 `r` 次扩张
的独立选择）对应 `r` 元 `κ⃗` 恰为 1。

证明：直接引用 `RTrigger.oneR_kappa_eq_one`（上界 1 与下界 ≥ 1 的合取）。 -/
theorem one_generator_kappa_one {r : ℕ} (hr : 2 ≤ r) :
    RKappaDim (QC.RTrigger.oneRMachine hr) (QC.RTrigger.oneRCfg : QC.RTrigger.RConfig r) = 1 := by
  rw [rKappaDim_eq_one_iff]
  exact QC.RTrigger.oneR_kappa_eq_one hr

/-- **第 3 级（`r = 2` 的二元版本）**：把 `r = 2` 的一次选择机器经
`RTwoIso.toMachine` 搬到二元 CBTM，`κ⃗` 仍恰为 1。

证明：`RTwoIso.kappa_preserved` 对 `r = 2` 严格保持相对 `κ`，再套
`RTrigger.oneR_kappa_eq_one`。 -/
theorem one_generator_kappa_one_binary :
    KappaDim (QC.RTwo.toMachine (QC.RTrigger.oneRMachine (r := 2) (by norm_num)))
      (QC.RTwo.encCfg (QC.RTrigger.oneRCfg : QC.RTrigger.RConfig 2)) = 1 := by
  rw [kappaDim_eq_one_iff]
  constructor
  · unfold IndependentSteps
    rw [← QC.RTwo.kappa_preserved]
    exact (QC.RTrigger.oneR_kappa_eq_one (r := 2) (by norm_num)).1
  · intro h0
    unfold IndependentSteps at h0
    rw [← QC.RTwo.kappa_preserved] at h0
    exact (QC.RTrigger.oneR_kappa_eq_one (r := 2) (by norm_num)).2 h0

/-- 辅助：从 `ShorKappa.Inv` 格局出发的任何精确计数 run 都不含分支步。 -/
theorem runsExact_zero_of_inv {c c' : QC.Config} {n : ℕ}
    (h : QC.KappaRelative.RunsExact QC.ShorKappa.oneMachine c n c') :
    QC.ShorKappa.Inv c → n = 0 := by
  induction h with
  | refl c => intro _; rfl
  | quiet hs _ ih =>
      intro hinv
      exact ih (QC.ShorKappa.inv_step hinv hs.1)
  | branch hs _ _ =>
      intro hinv
      have hfalse : (QC.Read _).im = false := hinv _
      exact absurd hs.2 (by rw [hfalse]; decide)

/-- **第 3 级（Shor 相对 `κ⃗ ≤ 1`）**：Shor 一次选择机器从初始格局出发的一切 run
至多含一个分支步。

证明：若 run 为空则显然；若首步为确定性步，则与初始格局读到虚部 `1` 矛盾；若首步为
分支步，则一步之后整条带虚部全零（`ShorKappa.inv_of_oneCfg_next`），此后由
`runsExact_zero_of_inv` 不再有分支步。 -/
theorem shor_relative_kappa_le_one :
    QC.KappaRelative.KappaLeFrom QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg 1 := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le 1
  | quiet hs _ =>
      have hfalse : (QC.Read QC.ShorKappa.oneCfg).im = false := hs.2
      exact absurd QC.ShorKappa.oneCfg_read_im (by rw [hfalse]; decide)
  | branch hs hrest =>
      have hinv : QC.ShorKappa.Inv _ := QC.ShorKappa.inv_of_oneCfg_next hs.1
      have h0 : _ = 0 := runsExact_zero_of_inv hrest hinv
      omega

/-- **第 3 级（Shor 相对 `κ⃗ ≥ 1`）**：Shor 初始格局确实有分支步，故相对 `κ⃗` 不为 0。 -/
theorem not_shor_relative_kappa_zero :
    ¬ QC.KappaRelative.KappaLeFrom QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg 0 := by
  intro hk
  obtain ⟨c₁, _, hb₁, _, _⟩ := QC.ShorKappa.one_branch_pair
  have hrun : QC.KappaRelative.RunsExact QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg 1 c₁ :=
    QC.KappaRelative.RunsExact.branch hb₁ (QC.KappaRelative.RunsExact.refl c₁)
  exact (Nat.not_succ_le_zero 0) (hk c₁ 1 hrun)

/-- **第 3 级（Shor 相对 `κ⃗ = 1`）**：Shor 一次选择机器的相对 `κ⃗` 恰为 1。 -/
theorem shor_relative_kappa_eq_one :
    QC.KappaRelative.KappaLeFrom QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg 1 ∧
      ¬ QC.KappaRelative.KappaLeFrom QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg 0 :=
  ⟨shor_relative_kappa_le_one, not_shor_relative_kappa_zero⟩

/-- Shor 一次选择机器的 `KappaDim` 值恰为 1。 -/
theorem shor_dimension_eq_one :
    KappaDim QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg = 1 :=
  (kappaDim_eq_one_iff _ _).mpr shor_relative_kappa_eq_one

/-- **第 3 级（Shor 一次测量 ⇒ `κ⃗ = 1`）**：打包 Shor 的 `KappaDim` 值与
`ShorKappa.shor_kappa_eq_one`（其中含 Shor 的概率内容与机器识别）。 -/
theorem shor_one_generator :
    KappaDim QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg = 1 ∧
      QC.ShorKappa.ShorHasKappaOne :=
  ⟨shor_dimension_eq_one, QC.ShorKappa.shor_kappa_eq_one⟩

/-! ## 第 4 级：Shor / NPC 对照表 -/

/-- `√2` 作为复数。 -/
noncomputable def sqrtTwoC : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)

/-- `√2`（视为复数）的平方是 `2`。 -/
theorem sqrt_two_complex_sq : sqrtTwoC ^ 2 = (2 : ℂ) := by
  rw [sqrtTwoC, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **第 4 级（Shor 的二维对偶）**：一个二次生成元 `α`（`α² = p`，`p` 素数）同时给出

* `[ℚ(α):ℚ] = 2`，且 `{1, α}` 是一组基（1 个生成元、维数 2）；
* Shor 一次选择机器 `κ⃗ = 1`。

即 `1 generator, dim 2, kappa 1`。 -/
theorem shor_dimension_dual {p : ℕ} (hp : p.Prime) {α : ℂ} (hα : α ^ 2 = (p : ℂ)) :
    KappaDim QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg = 1 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = 2 ∧
      ∃ b : Module.Basis (Fin 2) ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)),
        b 0 = 1 ∧ b 1 = (⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩ :
          IntermediateField.adjoin ℚ ({α} : Set ℂ)) :=
  ⟨shor_dimension_eq_one, (finrank_quadratic hp hα).1, (finrank_quadratic hp hα).2⟩

/-- **第 4 级（Shor 的 `r` 次根版本）**：`r` 次根生成元给出 `[ℚ(α):ℚ] = r` 与
`r` 元一次选择机器的 `κ⃗ = 1`，即 `1 generator, dim r, kappa 1`。 -/
theorem shor_dimension_r {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) :
    RKappaDim (QC.RTrigger.oneRMachine hr) (QC.RTrigger.oneRCfg : QC.RTrigger.RConfig r) = 1 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = r :=
  ⟨one_generator_kappa_one hr, finrank_adjoin_prime_root hp (by omega) hα⟩

/-- **第 4 级（NPC 的维数与 `κ⃗` 下界，条件/理想化形式）**：`n` 个独立二次生成元
（`αᵢ² = pᵢ`，且每个新生成元不在前一个域中）给出

* 维数 `[ℚ(α₀,…,α_{n-1}):ℚ] = 2ⁿ`；
* 任意读了 `n` 个 token 的机器从 `c₀` 出发的 `κ⃗ ≥ n`。

两条结论分别来自代数侧的 `n_generators_degree` 与机器侧的 `n_generators_kappa_ge_n`；
这是"独立生成元个数 = `κ⃗` 维度 = 扩张次数之积"的并列表述。 -/
theorem npc_dimension (n : ℕ) (p : ℕ → ℕ) (hp : ∀ i < n, (p i).Prime)
    (α : ℕ → ℂ) (hα : ∀ i < n, α i ^ 2 = (p i : ℂ))
    (hind : ∀ i < n, α i ∉ (towerField α i : Set ℂ))
    (M : QC.Machine) (c₀ c' : QC.Config) (htok : QC.TokenChoice.ReadsToken M c₀ n c') :
    Module.finrank ℚ (towerField α n) = 2 ^ n ∧ (n : WithTop ℕ) ≤ KappaDim M c₀ :=
  ⟨n_generators_degree n p hp α hα hind, n_generators_kappa_ge_n htok⟩

/-- **第 4 级（`κ⃗`–维数对照表）**：把 `P`、Shor、NPC 三行并列打包。

* **P 行**：确定性/多项式时间 ⇔ 多项式时间 ∧ `κ⃗ = 0`；“0 个生成元”的域 `ℚ` 的维数为 `1`。
* **Shor 行**：一次选择机器 `κ⃗ = 1`；二次生成元 `√2` 的域 `ℚ(√2)` 的维数为 `2`
  （`{1, √2}` 为基）；一般 `r` 次根生成元给出维数 `r` 与 `r` 元 `κ⃗ = 1`。
* **NPC 行**：`n` 个独立二次生成元给出维数 `2ⁿ`，任意读 `n` 个 token 的机器 `κ⃗ ≥ n`。 -/
theorem kappa_dimension_table :
    -- P 行：`0` 个生成元、`κ⃗ = 0`、维数 `1`
    ((∀ (M : QC.Machine) (c₀ : QC.Config) (n : ℕ),
        QC.CBTMPoly.IsP_CBTM M c₀ n ↔
          QC.CBTMPoly.PolyTimeOnInput M c₀ n ∧ KappaDim M c₀ = 0) ∧
      Module.finrank ℚ (⊥ : IntermediateField ℚ ℂ) = 1) ∧
    -- Shor 行：`1` 个生成元、`κ⃗ = 1`、维数 `2`（或 `r`）
    (KappaDim QC.ShorKappa.oneMachine QC.ShorKappa.oneCfg = 1 ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ ({sqrtTwoC} : Set ℂ)) = 2 ∧
      (∀ (p r : ℕ) (hr : 2 ≤ r), p.Prime → ∀ (α : ℂ), α ^ r = (p : ℂ) →
        RKappaDim (QC.RTrigger.oneRMachine hr) (QC.RTrigger.oneRCfg : QC.RTrigger.RConfig r) = 1 ∧
          Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set ℂ)) = r)) ∧
    -- NPC 行：`n` 个独立生成元、`κ⃗ ≥ n`、维数 `2ⁿ`
    (∀ (n : ℕ) (p : ℕ → ℕ) (hp : ∀ i < n, (p i).Prime) (α : ℕ → ℂ)
        (hα : ∀ i < n, α i ^ 2 = (p i : ℂ))
        (hind : ∀ i < n, α i ∉ (towerField α i : Set ℂ))
        (M : QC.Machine) (c₀ c' : QC.Config) (htok : QC.TokenChoice.ReadsToken M c₀ n c'),
        Module.finrank ℚ (towerField α n) = 2 ^ n ∧ (n : WithTop ℕ) ≤ KappaDim M c₀) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro M c₀ n
    exact (kappa_zero_P M c₀ n).2.2
  · exact IntermediateField.finrank_bot
  · exact shor_dimension_eq_one
  · exact (finrank_quadratic Nat.prime_two sqrt_two_complex_sq).1
  · intro p r hr hp α hα
    exact shor_dimension_r hp hr hα
  · intro n p hp α hα hind M c₀ c' htok
    exact npc_dimension n p hp α hα hind M c₀ c' htok

/-! ## 第 5 级：诚实边界（机检引用） -/

/-- 引用 `FactorKappa.kappa_counts_steps_not_width`：对任意分支宽度 `r ≥ 2`，存在
一台一步分支机器，`κ⃗ = 1` 而分支宽度恰为 `r`。故 `κ⃗` 数的是"发生分支的步数"，
不数"这一步有多少个选项"。 -/
theorem boundary_kappa_counts_steps_not_width :
    ∀ r : ℕ, 2 ≤ r →
      ∃ (M : QC.Restricted.LocTM) (c₀ : QC.Config) (L : List (ℕ × QC.Symbol × Bool)),
        M.δ c₀.state (QC.Read c₀) = L ∧ L.Nodup ∧ L.length = r ∧
          QC.Restricted.LocKappaLeFrom M c₀ 1 ∧ ¬ QC.Restricted.LocKappaLeFrom M c₀ 0 :=
  QC.FactorKappa.kappa_counts_steps_not_width

/-- 引用 `RTrigger.kappa_arity_invariance_of_two_le`：`r` 元分支步与二元分支步只差
`⌈log₂ r⌉` 因子，且 0 层判定与元数无关。 -/
theorem boundary_arity_invariance {r : ℕ} {M : QC.RTrigger.RMachine r}
    {c₀ : QC.RTrigger.RConfig r} {k : ℕ} (hr : 2 ≤ r) :
    (QC.RTrigger.RLeFrom M c₀ 0 ↔ QC.RTrigger.RBinLeFrom M c₀ 0) ∧
      (QC.RTrigger.RLeFrom M c₀ k ↔
        QC.RTrigger.RBinLeFrom M c₀ (k * QC.RTrigger.arityFactor r)) :=
  QC.RTrigger.kappa_arity_invariance_of_two_le hr

/-- 引用 `PTrivial.framework_P_degenerate`：任意 `next` 的框架下，当前有损编码使
P 类退化为与复杂度无关的 `StartInvariant`；改成单射编码后又退化为全体语言。这说明
"模型没有退化"本身需要论证，也说明仅靠 `κ⃗` 计数不足以得到复杂度下界。 -/
theorem boundary_PTrivial_degenerate :
    (∀ L : QC.Decision.Word → Prop, QC.PTime.InPUniform L ↔ QC.PTrivial.StartInvariant L) ∧
      (∀ L : QC.Decision.Word → Prop,
        QC.PTrivial.InPUniformOn (fun w => QC.Local.start' w) L) ∧
        ¬ ∀ (L : QC.Decision.Word → Prop), DecidablePred L → QC.PTime.InPUniform L :=
  QC.PTrivial.framework_P_degenerate

/-- 引用 `Restricted.restricted_min_kappa_is_P_question`：在局部转移模型 `LocTM` 中，
`κ⃗ ≥ 1` 恰是"不存在确定性局部多项式时间判定器"；该局部 P 类是否等于标准 P 类
未被证明。 -/
theorem boundary_locTM_min_kappa_is_P_question (L : QC.Decision.Word → Prop) :
    QC.Restricted.minLocKappa L ≥ ((1 : ℕ) : WithTop ℕ) ↔
      ¬ ∃ (M : QC.Restricted.LocTM) (F : QC.Config → Prop) (T : ℕ → ℕ),
        QC.Restricted.LocDeterministic M ∧
          QC.Restricted.LocDecidesInPolyTime M F T L :=
  QC.Restricted.restricted_min_kappa_is_P_question L

/-- 引用 `Separation.factoring_search_not_FP_imp_P_ne_BQP`：若分解搜索不在 `FP`，
则 `P ≠ BQP`。真正未决的是搜索版 `∉ FP`（以及相应的搜索下界）；本文件不假设它，
也不从 `κ⃗`/维数对应直接推出分离结论。 -/
theorem boundary_factoring_search_not_FP :
    ∀ {M : ℕ → ℕ} {polyComp : (ℕ → ℕ) → Prop},
      QC.Separation.BinarySearchReduction QC.Separation.FactorSearch M polyComp →
      QC.Separation.SearchBQP QC.Separation.FactorSearch →
      ¬ QC.Separation.SearchFP QC.Separation.FactorSearch polyComp →
      ¬ QC.Separation.P_eq_BQP := by
  intro M polyComp hred hSearch hnot
  exact QC.Separation.factoring_search_not_FP_imp_P_ne_BQP hred hSearch hnot

/-! ## 公理审计 -/

#print axioms finrank_adjoin_mul
#print axioms finrank_adjoin_of_minpoly
#print axioms finrank_adjoin_prime_root
#print axioms finrank_quadratic
#print axioms roots_of_unity_dependent
#print axioms sqrt_prime_linear_independent
#print axioms sqrt_two_independent
#print axioms finrank_adjoin_quadratic
#print axioms n_generators_degree
#print axioms n_generators_degree_range
#print axioms sqrt_prime_not_mem_adjoin_sqrt_prime
#print axioms two_generators_degree
#print axioms kappaDim_le_iff
#print axioms kappaDim_eq_zero_iff
#print axioms kappaDim_eq_one_iff
#print axioms kappaDim_ge_iff
#print axioms n_generators_kappa_ge_n
#print axioms kappa_zero_P
#print axioms one_generator_kappa_one
#print axioms one_generator_kappa_one_binary
#print axioms shor_one_generator
#print axioms shor_dimension_dual
#print axioms shor_dimension_r
#print axioms npc_dimension
#print axioms kappa_dimension_table
#print axioms boundary_kappa_counts_steps_not_width
#print axioms boundary_arity_invariance
#print axioms boundary_PTrivial_degenerate
#print axioms boundary_locTM_min_kappa_is_P_question
#print axioms boundary_factoring_search_not_FP

end KappaDim
end QC
