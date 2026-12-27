/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPDegeneracy
import QC.Choice
import QC.Separation
import QC.LocPEquality
import QC.PTime
import QC.ShorEnd
import QC.ShorProb
import QC.ShorKappa
import QC.Shor
import QC.BQPClass
import QC.FactorWitness
import QC.PTrivial

/-!
# `QC.BQPRepair`：`BQP_F` 退化的修复方案（E2 第一步：接口与关键事实）

本文件是路线图 **E2 的第一步**：把 `BQP_F` 的**修复方案**形式化为"模型 schema + 关键事实"，
而**不是**声称已经得到经典 $\mathbf{BQP}$。全部内容在 namespace `QC.BQPRepair` 中；
不修改 `lakefile.toml`、`QC.lean`、`Main.lean`，不使用 `sorry`/`admit`/自造 axiom/`native_decide`。

## 为什么要修复（第 1 级）

`QC/BQPDegeneracy.lean` 机检了 `BQP_F_aligned` 的退化：

* `bqp_aligned_top`：对任意语言 `L`，`IsBQP_aligned L` 成立；
* `bqp_F_aligned_eq_univ`：`BQP_F_aligned = Set.univ`；
* `p_F_lt_top`：`P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F)`，在 `BQP_F_aligned = univ`
  下实际是 `P_F ⊊ univ`，不是 `P ≠ BQP` 的证据。

根因（第 1 级 `reason_list` 打包为三条）：

1. **`check` 任意**：`QChoiceMachine.check : List Bool → List Bool → Bool` 无计算性/时间约束；
   `IsBQP_aligned` 的语义只看 `check` 的取值，`cost`/`h_poly`/`h_cost` 只是伴随数据。
   `check_arbitrary_is_top` 直接给出：任意实现某语言的布尔函数都能充当 `check`。
2. **接受是 `∃`**：接受语义为 `∃ v : Fin (2 ^ |w|), check (toBits w) (bitsOf |w| v) = true`，
   即"一次猜测 + 确定性验证"的 **NP 型**语义，没有概率/振幅层。
3. **没有均匀电路族与概率层**：`QChoiceMachine` 没有电路族、振幅或 Born 概率字段；
   Shor 链的 Born 质量在另一条链（`QC/ShorEnd.lean`）上，二者当前没有接口连接。

## 修复 schema（第 2 级）

* `ProbVerifier`：`prob : List Bool → List Bool → ℝ`（给定 `(w, v)` 的成功概率/权重）与 `nonneg`；
* `AmpVerifier`：`amp : List Bool → List Bool → ℂ` 与 `normalized`（对每个 `w : List F4`，
  `∑ v : Fin (2 ^ w.length), ‖amp (toBits w) (bitsOf w.length v)‖² = 1`）；
* `ExistAcceptSpec`：`∃ v, check = true`（NP 型）；
* `ProbAcceptSpec`：`2/3 ≤ ∑ prob`（均匀概率/BPP 型，未加接受区域）；
* `AmpAcceptSpec A accept w`：`2/3 ≤ ∑_{v : accept} ‖amp‖²`（**Born 概率的振幅之和**）。
  这里 `accept : List Bool → List Bool → Bool` 是接受区域；`AmpTotalMass` 是总质量，由
  `normalized` 恒为 `1`（`ampTotalMass_eq_one`、`ampTotalMass_ge_two_thirds`）。因此"字面的
  `2/3 ≤ ∑ |amp|²`"若对全部见证求和会恒真，必须把接受区域显式化；`AmpAcceptSpec` 的
  `2/3 ≤ ∑ |amp|²` 是**在接受区域上**的求和，这才是 BQP 的正确语义。
* `exist_is_not_prob`：有限例子（`w = [F4.zero]`，`n = 1`，一个 check 在两个见证上一个真、
  一个假）：存在性接受成立，而均匀概率只有 `1/2 < 2/3`，故 `ExistAcceptSpec` 不等价于
  `ProbAcceptSpec`。
* `amp_generalizes_prob`：若 `P : ProbVerifier` 是**归一化**的（每个 `w` 上 `∑ prob = 1`），
  则 `A = sqrt(P.prob)` 给出一个 `AmpVerifier`，且对**任意接受区域** `accept`，
  `AmpAcceptMass A accept w = ProbAcceptMass P accept w`；从而 `AmpAcceptSpec` 精确表示
  `ProbAcceptSpecOn`（带接受区域），特别地全接受区域时表示 `ProbAcceptSpec`。

结论（文档）：BQP 的正确语义是 **`AmpAcceptSpec`**（Born 概率的振幅之和），
不是 `ExistAcceptSpec`（NP 型），也不是均匀 `ProbAcceptSpec`（BPP 型）。

## 与 Shor 链的对接（第 3 级）

* `shorAmpVerifier n N a`：把 `ShorEnd.mass` 的 Born 质量写成振幅平方和：取
  `amp (toBits w) (bitsOf |w| v) = sqrt (measProbNat n N (ψ3' n N a) (bitsToNat v))`（当 `|w| = n`），
  其余字长用均匀振幅补全以保持全局归一化；
* `shor_amp_mass_eq`：对 `|w| = n` 与窗口接受区域 `shorGood n (orderOf a)`，
  `AmpAcceptMass (shorAmpVerifier n N a) (shorGood n (orderOf a)) w = ShorEnd.mass n N a`；
* `shor_amp_ge_phi`：`φ(r)/(3π²r) ≤ AmpAcceptMass …`（引 `ShorEnd.mass_ge_phi_over_r`）；
* `shor_is_amp`：显式陈述"Shor 链提供 `AmpAcceptSpec` 实例"：存在 `AmpVerifier`、接受区域与
  字长为 `n` 的词 `w₀ = replicate n F4.zero`，使接受质量等于 Born 窗口质量、严格为正，并且
  存在重复次数 `t` 使 `1 - (1 - mass)^t ≥ 2/3`；
* `amplification_to_two_thirds`：`p > 0 → ∃ t, 2/3 ≤ 1 - errProb p t`（引
  `BQPClass.amplification`）；**张量幂重复振幅验证器本身未构造**，此处只机检概率层算术；
* `shor_amp_accept_spec_of_mass_ge`：一步条件形式——若 `2/3 ≤ ShorEnd.mass`，则直接得到
  `AmpAcceptSpec`；
* `factor_le_in_amp_class`（条件形式）：以 `ShorAmpSpecForFactorLe`（Shor 链对阈值语言
  `FactorWitness.FactorLe` 的振幅规格接口）为前提，得 `FactorLe` 在振幅概率类 `InAmpClass` 中。

## 与 repaired P 的关系（第 4 级）

* 引用 `LocPEquality.InP_LocalFin_iff_InP_Classical`：P 侧检查类固定为
  `QC.LocP.InP_LocalFin`（有限状态 + 有限字母表 + 双向 + 有限表），本文件记作 `P_localFin`；
  并给出其展开 `P_localFin_finite_machine` 与 `P_localFin_iff_InP_Classical`。
* `BQPModel (Word : Type)`：字段 `enc : Word → List F4`、`checkFamily`、`amp`、`h_norm`、
  语义 `decides : (Word → Prop) → Prop`（并由 `decides_iff` 与 Born 验收质量 `bornAccept`
  的两侧误差 `≤ 1/3` 绑定）。`bqpModelOf` 构造模型，`bqpModelOfAmpVerifier` 与
  `bqpModelOfAmpVerifierEnc` 从 `AmpVerifier` 得到模型。
* **非空洞实例**：
  - `uniformSingletonModel w₀`（无条件，`List F4` 上）：均匀振幅 + 单点接受区域，判定单点
    语言 `{w₀}`；`uniformSingletonModel_decides` 机检；
  - `uniformWordSingletonModel w₀`（无条件，`Decision.Word` 上）：词级单点编码 + 均匀振幅，
    判定单点语言 `{w₀}`；`uniformWordSingletonModel_decides`、`inBQPModel_nonempty` 机检；
  - `shorSingletonModel n N a w₀`（在 `2/3 ≤ ShorEnd.mass n N a` 下）：由 Shor 的
    `shorAmpVerifier` 与窗口接受区域给出，判定 `{w₀}`；`shorSingletonModel_decides` 机检。
* `inAmpClass_to_bqpModel`：`InAmpClass L → ∃ M : BQPModel Decision.Word, M.decides L`。
* `P_ne_BQP_of_factorLe`：给定 `FactorLe ∈ BQP 振幅类` 与 `FactorLe ∉ P_localFin`，
  得 P 与 BQP 的语言类分离。文档明确：`BQPModel` 只是**有意义的 BQP 陈述的 schema**；
  证明 `P ≠ BQP` 仍需"搜索版分解 ∉ FP"（`QC/Separation`、`QC/FactorWitness` 的归约骨架），
  并且需要把 `InP_LocalFin` 与 `FactorWitness` 所用的 `InPUniform` 归约骨架对接。

## 诚实边界（第 5 级，必读）

1. **本文件是 E2 的接口/结构，不是"已修复的 BQP 类 = 经典 BQP"**。`AmpVerifier`、
   `AmpAcceptSpec`、`BQPModel` 是 schema；`shor_is_amp` 只给出一个具体 Shor 实例的振幅
   质量等式与概率层面的放大算术，没有构造均匀电路族、没有完成 Shor 链到 `FactorLe`
   的归约。
2. **均匀电路族（S2b）未完成**：`AmpVerifier` 的 `amp` 仍是任意函数，没有"由统一电路族
   生成"的约束；`BQPModel` 的 `enc`/`checkFamily`/`amp` 也仍是任意数据。
3. **`FinLocTM` 与标准电路的对应未做**：`P_localFin` 固定为 `InP_LocalFin`，其与
   `InP_Classical` 的等价已由 `LocPEquality.InP_LocalFin_iff_InP_Classical` 机检；但与
   `BQPModel` 的编译/编码对应（输入编码 `enc`、见证长度、均匀性）未做。
4. **当前框架退化记录在案**：`BQPClass.InBQP` 是 top（`Separation.inBQP_any`），
   `PTime.InPUniform ↔ StartInvariant`（`PTrivial.startInvariant_iff_InPUniform`），
   `IsBQP_aligned = top`（`BQPDegeneracy.bqp_F_aligned_eq_univ`），
   `SearchBQP` 是 top（`Separation.searchBQP_any`）。因此旧框架内的 `P_eq_BQP` 可被证伪
   （`Separation.not_P_eq_BQP`），但这不是经典 `P ≠ BQP`。
5. **经典 `P ≠ BQP` 未证**：需要"搜索版分解 ∉ FP"（`¬ SearchFP FactorSearch polyComp`），
   并完成 Shor 搜索 → 阈值判定（`FactorWitness` 的 `SearchToThresholdBQP` / 二分归约）
   与 `InP_LocalFin` 侧 P 类的对接。`FactorWitness.factorLe_in_P_iff_search_FP` 等骨架
   目前以 `InPUniform` 为 P 侧（该侧在框架内退化），不能直接用于 `P_localFin`。
6. **`shor_is_amp` 的放大是概率层算术**：`BQPClass.amplification` 只断言存在 `t` 使
   `1 - (1-p)^t ≥ 2/3`；本文件没有把 `AmpVerifier` 做 `t` 次张量幂/重复，也没有证明重复后
   的 `AmpAcceptSpec`。单次 Born 窗口质量下界 `φ(r)/(3π²r)` 对一般 `r` 远小于 `2/3`；
   把 Shor 链变成 `AmpAcceptSpec` 实例需要重复或额外的接受区域，这是后继工作。
7. `shorAmpFun` 在 `|w| ≠ n` 的分支使用均匀振幅以维持 `AmpVerifier.normalized` 的全局
   归一化；这是 schema 的归一化补全，不表示 Shor 算法在其它字长上的行为。
8. 未使用 `sorry`/`admit`/自造 axiom/`native_decide`；文末 `#print axioms` 审计。

## 定理一览

* 第 1 级：`check_arbitrary_is_top`、`reason_list`、`bqp_aligned_top_citation`、
  `bqp_F_aligned_eq_univ_citation`、`framework_p_lt_top_citation`、`framework_p_ne_top_citation`、
  `degeneracy_pack`。
* 第 2 级：`AmpTotalMass`、`ampTotalMass_eq_one`、`ampTotalMass_ge_two_thirds`、
  `AmpTotalSpec`、`ampTotalSpec_true`、`exist_is_not_prob`、`uniformProbVerifier`、
  `amp_generalizes_prob`、`ampAcceptMass_ampVerifierOfProb`。
* 第 3 级：`bitsToNat`、`bitsToNat_bitsOf`、`toBits_length`、`shorAmpFun`、
  `shorAmpFun_normalized`、`shorAmpVerifier`、`shorGood`、`shor_amp_mass_eq`、
  `shor_amp_ge_phi`、`shor_is_amp`、`shor_amp_accept_spec_of_mass_ge`、
  `amplification_to_two_thirds`、`shor_amp_amplified`、`shor_end_to_end_citation`、
  `shor_kappa_eq_one_citation`、`InAmpClass`、`ShorAmpSpecForFactorLe`、
  `factor_le_in_amp_class`。
* 第 4 级：`bornAccept`、`BQPModel`、`bqpModelOf`、`bqpModelOfAmpVerifier`、
  `bqpModelOfAmpVerifierEnc`、`uniformSingletonModel`、`uniformSingletonModel_decides`、
  `uniformWordSingletonModel`、`uniformWordSingletonModel_decides`、`inBQPModel_nonempty`、
  `shorSingletonModel`、`shorSingletonModel_decides`、`InBQPModel`、`inAmpClass_to_bqpModel`、
  `factor_le_in_bqpModel`、`P_localFin`、`P_localFin_iff_InP_Classical`、
  `P_localFin_finite_machine`、`P_ne_BQP_of_factorLe`、`factoring_separation_skeleton_citation`。
* 第 5 级：`honest_boundaries`、`P_localFin_singleton_nil`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC.BQPRepair

open scoped BigOperators

open Mp

/-! ## 第 1 级：退化事实的打包 -/

/-- **`check` 任意**：`QChoiceMachine.check` 没有计算性/时间约束，`cost`/`h_poly`/`h_cost`
只是伴随数据，不参与 `IsBQP_aligned` 的语义。因此：

1. 对任意语言 `L`，`IsBQP_aligned L` 成立（`bqp_aligned_top`）；
2. 更直接地，任意布尔函数 `f : List Bool → List Bool → Bool`，只要它实现 `L` 的
   "一次存在性验证"语义，就可作为某台 `QChoiceMachine` 的 `check`。

这条定理把"退化原因是 `check` 任意"形式化为一个可复用的接口。 -/
theorem check_arbitrary_is_top :
    (∀ L : Set (List F4), Mp.QChoice.IsBQP_aligned L) ∧
      Mp.QChoice.BQP_F_aligned = Set.univ ∧
      (∀ (f : List Bool → List Bool → Bool) (L : Set (List F4)),
        (∀ w : List F4, L w ↔ ∃ v : Fin (2 ^ w.length),
          f (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = true) →
        Mp.QChoice.IsBQP_aligned L) := by
  refine ⟨QC.BQPDegeneracy.bqp_aligned_top, QC.BQPDegeneracy.bqp_F_aligned_eq_univ, ?_⟩
  intro f L h
  refine ⟨{
    check := f
    cost := fun _ => 1
    h_poly := ⟨1, fun n => Nat.le_add_left 1 (n ^ 1)⟩
    h_cost := fun w v => Nat.le_add_left 1 _ }, ?_⟩
  intro w _hal
  exact h w

/-- 退化的三条原因（打包）。 -/
structure DegeneracyReasons : Prop where
  /-- 原因 1：`check` 任意。 -/
  check_arbitrary : ∀ (f : List Bool → List Bool → Bool) (L : Set (List F4)),
      (∀ w : List F4, L w ↔ ∃ v : Fin (2 ^ w.length),
        f (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = true) →
      Mp.QChoice.IsBQP_aligned L
  /-- 原因 2：接受语义是存在量词 `∃ v`（NP 型，无概率层）。 -/
  accept_exists : ∀ L : Set (List F4), Mp.QChoice.IsBQP_aligned L →
      ∃ Q : Mp.QChoice.QChoiceMachine, ∀ w : List F4, Mp.IsSymbolAligned w →
        (L w ↔ ∃ v : Fin (2 ^ w.length),
          Q.check (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = true)
  /-- 原因 3：没有均匀电路族/概率层；框架内 BQP 类等于全集。 -/
  no_uniform_probability : Mp.QChoice.BQP_F_aligned = Set.univ

/-- **三条原因打包**：`check` 任意；接受为 `∃`；无均匀电路族/概率层。 -/
theorem reason_list : DegeneracyReasons where
  check_arbitrary := check_arbitrary_is_top.2.2
  accept_exists := fun _ h => h
  no_uniform_probability := QC.BQPDegeneracy.bqp_F_aligned_eq_univ

/-- 引用 `BQPDegeneracy.bqp_aligned_top`：`IsBQP_aligned` 是 top。 -/
theorem bqp_aligned_top_citation (L : Set (List F4)) : Mp.QChoice.IsBQP_aligned L :=
  QC.BQPDegeneracy.bqp_aligned_top L

/-- 引用 `BQPDegeneracy.bqp_F_aligned_eq_univ`：框架内 BQP 类等于全集。 -/
theorem bqp_F_aligned_eq_univ_citation : Mp.QChoice.BQP_F_aligned = Set.univ :=
  QC.BQPDegeneracy.bqp_F_aligned_eq_univ

/-- 引用 `BQPDegeneracy.p_F_lt_top`：框架内分离实际是 `P_F ⊊ univ`。 -/
theorem framework_p_lt_top_citation :
    Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧ ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F) :=
  QC.BQPDegeneracy.p_F_lt_top

/-- 引用 `BQPDegeneracy.p_F_ne_top`：`P_F ≠ univ`（但见证不在 `P_F` 并不等于经典分离）。 -/
theorem framework_p_ne_top_citation : Mp.P_F ≠ Set.univ :=
  QC.BQPDegeneracy.p_F_ne_top

/-- 第 1 级退化事实的打包：top、全集、`P_F` 严格包含于全集且 `P_F ≠ univ`。 -/
theorem degeneracy_pack :
    (∀ L : Set (List F4), Mp.QChoice.IsBQP_aligned L) ∧
      Mp.QChoice.BQP_F_aligned = Set.univ ∧
        (Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧
          ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F)) ∧
          Mp.P_F ≠ Set.univ :=
  ⟨QC.BQPDegeneracy.bqp_aligned_top, QC.BQPDegeneracy.bqp_F_aligned_eq_univ,
    QC.BQPDegeneracy.p_F_lt_top, QC.BQPDegeneracy.p_F_ne_top⟩

/-! ## 第 2 级：修复 schema（结构定义与接受语义） -/

/-- 概率/振幅验证器抽象：`prob w v` 是给定 `(w, v)` 的成功概率/权重。 -/
structure ProbVerifier where
  prob : List Bool → List Bool → ℝ
  nonneg : ∀ w v, 0 ≤ prob w v

/-- 振幅验证器抽象：`amp w v` 是给定 `(w, v)` 的振幅，`normalized` 断言对每个输入 `w`
（符号串 `List F4`），全部见证上的 Born 质量之和为 `1`。 -/
structure AmpVerifier where
  amp : List Bool → List Bool → ℂ
  normalized : ∀ w : List F4,
    ∑ v : Fin (2 ^ w.length),
      Complex.normSq (amp (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v)) = 1

/-- **存在性接受语义（NP 型）**：`∃ v, check = true`。 -/
def ExistAcceptSpec (check : List Bool → List Bool → Bool) (w : List F4) : Prop :=
  ∃ v : Fin (2 ^ w.length),
    check (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = true

/-- **概率接受语义（BPP 型，未加接受区域）**：`2/3 ≤ ∑ prob`。 -/
def ProbAcceptSpec (P : ProbVerifier) (w : List F4) : Prop :=
  2 / 3 ≤ ∑ v : Fin (2 ^ w.length),
    P.prob (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v)

/-- **振幅接受质量（Born 概率的振幅之和）**：在接受区域 `accept` 上对 `‖amp‖²` 求和。 -/
noncomputable def AmpAcceptMass (A : AmpVerifier) (accept : List Bool → List Bool → Bool)
    (w : List F4) : ℝ :=
  ∑ v : Fin (2 ^ w.length),
    if accept (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) then
      Complex.normSq (A.amp (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v))
    else 0

/-- **BQP 的正确接受语义（振幅）**：Born 接受质量 `≥ 2/3`。 -/
def AmpAcceptSpec (A : AmpVerifier) (accept : List Bool → List Bool → Bool) (w : List F4) : Prop :=
  2 / 3 ≤ AmpAcceptMass A accept w

/-- 全部见证上的总 Born 质量（无接受区域）。 -/
noncomputable def AmpTotalMass (A : AmpVerifier) (w : List F4) : ℝ :=
  ∑ v : Fin (2 ^ w.length),
    Complex.normSq (A.amp (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v))

/-- 总 Born 质量恒为 `1`（即 `AmpVerifier.normalized`）。 -/
theorem ampTotalMass_eq_one (A : AmpVerifier) (w : List F4) : AmpTotalMass A w = 1 :=
  A.normalized w

/-- 字面的 `2/3 ≤ ∑ |amp|²`（对全部见证求和）对任意归一化振幅验证器恒成立；
这说明把接受区域显式化（`AmpAcceptSpec` 的 `accept` 参数）是必要的。 -/
theorem ampTotalMass_ge_two_thirds (A : AmpVerifier) (w : List F4) :
    2 / 3 ≤ AmpTotalMass A w := by
  rw [ampTotalMass_eq_one]
  norm_num

/-- 字面（无接受区域）的振幅接受谓词：`2/3 ≤ ∑ |amp|²`。如上所述，它对归一化
振幅验证器恒真；仅作对照与接口保留。 -/
def AmpTotalSpec (A : AmpVerifier) (w : List F4) : Prop :=
  2 / 3 ≤ AmpTotalMass A w

/-- 字面振幅接受谓词恒真（因为总 Born 质量为 `1`）。 -/
theorem ampTotalSpec_true (A : AmpVerifier) (w : List F4) : AmpTotalSpec A w :=
  ampTotalMass_ge_two_thirds A w

/-- 从接受谓词 `check` 诱导的**均匀概率验证器**：`check` 为真的见证各得
`(1/2)^(|w|)` 的权重（因为 `toBits w` 的长度为 `2|w|`），其余为 `0`。 -/
noncomputable def uniformProbVerifier (check : List Bool → List Bool → Bool) : ProbVerifier where
  prob := fun x v => if check x v then (1 / 2 : ℝ) ^ (x.length / 2) else 0
  nonneg := by
    intro x v
    split_ifs with h
    · positivity
    · exact le_refl 0

/-- **`ExistAcceptSpec` 与 `ProbAcceptSpec` 不同**：有限例子 `w = [F4.zero]`（`n = 1`），
`check` 在两个见证 `[false]`、`[true]` 上一个真、一个假。存在性接受成立；而均匀概率
恰为 `1/2 < 2/3`，故概率接受不成立。 -/
theorem exist_is_not_prob :
    ∃ (check : List Bool → List Bool → Bool) (w : List F4),
      ExistAcceptSpec check w ∧
        (∑ v : Fin (2 ^ w.length),
          (uniformProbVerifier check).prob (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v)) = 1 / 2 ∧
        ¬ ProbAcceptSpec (uniformProbVerifier check) w := by
  refine ⟨fun _ v => decide (v = [true]), [F4.zero], ?_, ?_, ?_⟩
  · refine ⟨⟨1, by norm_num⟩, ?_⟩
    simp [Mp.QChoice.bitsOf]
  · simp [uniformProbVerifier, Mp.QChoice.toBits, Mp.QChoice.bitsOf, Fin.sum_univ_two]
  · rw [ProbAcceptSpec,
      show (∑ v : Fin (2 ^ ([F4.zero] : List F4).length),
          (uniformProbVerifier (fun _ v => decide (v = [true]))).prob
            (Mp.QChoice.toBits [F4.zero])
            (Mp.QChoice.bitsOf ([F4.zero] : List F4).length v)) = 1 / 2 from by
        simp [uniformProbVerifier, Mp.QChoice.toBits, Mp.QChoice.bitsOf, Fin.sum_univ_two]]
    norm_num

/-- 概率验证器的"成功振幅"：`√(prob w v)`。 -/
noncomputable def ampOfProb (P : ProbVerifier) (x v : List Bool) : ℂ :=
  (Real.sqrt (P.prob x v) : ℂ)

/-- `ampOfProb` 的 Born 质量还原 `P.prob`。 -/
theorem normSq_ampOfProb (P : ProbVerifier) (x v : List Bool) :
    Complex.normSq (ampOfProb P x v) = P.prob x v := by
  rw [ampOfProb, Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (P.nonneg x v)]

/-- 若 `P` 是归一化概率验证器（每个 `w` 上概率和为 `1`），则 `√(P.prob)` 构成
`AmpVerifier`。 -/
noncomputable def ampVerifierOfProb (P : ProbVerifier)
    (hsum : ∀ w : List F4, ∑ v : Fin (2 ^ w.length),
      P.prob (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = 1) : AmpVerifier where
  amp := ampOfProb P
  normalized := by
    intro w
    refine Eq.trans ?_ (hsum w)
    exact Finset.sum_congr rfl fun v _ => normSq_ampOfProb P _ _

/-- 带接受区域的概率接受质量（用于与振幅版本比较）。 -/
noncomputable def ProbAcceptMass (P : ProbVerifier) (accept : List Bool → List Bool → Bool)
    (w : List F4) : ℝ :=
  ∑ v : Fin (2 ^ w.length),
    if accept (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) then
      P.prob (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v)
    else 0

/-- 带接受区域的概率接受语义：`2/3 ≤ ∑_{v : accept} prob`。 -/
def ProbAcceptSpecOn (P : ProbVerifier) (accept : List Bool → List Bool → Bool)
    (w : List F4) : Prop :=
  2 / 3 ≤ ProbAcceptMass P accept w

/-- `ampVerifierOfProb` 的接受质量等于概率接受质量（对任意接受区域）。 -/
theorem ampAcceptMass_ampVerifierOfProb (P : ProbVerifier)
    (hsum : ∀ w : List F4, ∑ v : Fin (2 ^ w.length),
      P.prob (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = 1)
    (accept : List Bool → List Bool → Bool) (w : List F4) :
    AmpAcceptMass (ampVerifierOfProb P hsum) accept w = ProbAcceptMass P accept w := by
  unfold AmpAcceptMass ProbAcceptMass
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [ampVerifierOfProb, normSq_ampOfProb]

/-- **`AmpAcceptSpec` 表示 `ProbAcceptSpec`**（条件形式）：若 `P` 归一化，则存在
`AmpVerifier A`，使对任意接受区域 `accept` 与输入 `w`：

* `AmpAcceptMass A accept w = ProbAcceptMass P accept w`（质量逐点相等）；
* `AmpAcceptSpec A accept w ↔ ProbAcceptSpecOn P accept w`；
* 全接受区域 `fun _ _ => true` 时 `AmpAcceptSpec A _ w ↔ ProbAcceptSpec P w`。

条件 `hsum` 是必要的：`ProbVerifier` 只要求非负；若 `P` 是次归一化的成功权重，
要补成归一化振幅还需额外的失败分支（未在本文件构造）。 -/
theorem amp_generalizes_prob (P : ProbVerifier)
    (hsum : ∀ w : List F4, ∑ v : Fin (2 ^ w.length),
      P.prob (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v) = 1) :
    ∃ A : AmpVerifier,
      (∀ (accept : List Bool → List Bool → Bool) (w : List F4),
        AmpAcceptMass A accept w = ProbAcceptMass P accept w) ∧
      (∀ (accept : List Bool → List Bool → Bool) (w : List F4),
        AmpAcceptSpec A accept w ↔ ProbAcceptSpecOn P accept w) ∧
      (∀ w : List F4, AmpAcceptSpec A (fun _ _ => true) w ↔ ProbAcceptSpec P w) := by
  refine ⟨ampVerifierOfProb P hsum, ?_, ?_, ?_⟩
  · intro accept w
    exact ampAcceptMass_ampVerifierOfProb P hsum accept w
  · intro accept w
    unfold AmpAcceptSpec ProbAcceptSpecOn
    rw [ampAcceptMass_ampVerifierOfProb P hsum accept w]
  · intro w
    unfold AmpAcceptSpec ProbAcceptSpec
    rw [ampAcceptMass_ampVerifierOfProb P hsum (fun _ _ => true) w]
    rfl

/-! ## 第 3 级：与 Shor 链的对接 -/

/-- 把比特串按高位在前解释为自然数（右端为最低位）；用于从 `bitsOf` 还原见证下标。 -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToNat bs

/-- `bitsOf` 的递归展开（`k + 1` 层）。 -/
lemma bitsOf_succ (k : ℕ) (v : Fin (2 ^ (k + 1))) :
    Mp.QChoice.bitsOf (k + 1) v
      = decide ((v.val / 2 ^ k) % 2 = 1) ::
          Mp.QChoice.bitsOf k
            ⟨v.val % 2 ^ k, Nat.mod_lt _ (pow_pos (by decide : (0 : ℕ) < 2) k)⟩ := rfl

/-- `bitsOf n v` 的长度为 `n`。 -/
theorem bitsOf_length : ∀ (n : ℕ) (v : Fin (2 ^ n)), (Mp.QChoice.bitsOf n v).length = n := by
  intro n
  induction n with
  | zero => intro v; rfl
  | succ k ih =>
      intro v
      rw [bitsOf_succ]
      simp only [List.length_cons]
      rw [ih]

/-- **`bitsToNat` 是 `bitsOf` 的还原**：`bitsToNat (bitsOf n v) = v.val`。 -/
theorem bitsToNat_bitsOf : ∀ (n : ℕ) (v : Fin (2 ^ n)),
    bitsToNat (Mp.QChoice.bitsOf n v) = v.val := by
  intro n
  induction n with
  | zero =>
      intro v
      have h := v.isLt
      norm_num at h
      simp [Mp.QChoice.bitsOf, bitsToNat]
  | succ k ih =>
      intro v
      have hkpos : 0 < 2 ^ k := by positivity
      have hq_lt : v.val / 2 ^ k < 2 := by
        rw [Nat.div_lt_iff_lt_mul hkpos]
        omega
      have hv_eq : v.val = 2 ^ k * (v.val / 2 ^ k) + v.val % 2 ^ k :=
        (Nat.div_add_mod v.val (2 ^ k)).symm
      have hq_mod : (v.val / 2 ^ k) % 2 = v.val / 2 ^ k := Nat.mod_eq_of_lt hq_lt
      let v' : Fin (2 ^ k) :=
        ⟨v.val % 2 ^ k, Nat.mod_lt _ (pow_pos (by decide : (0 : ℕ) < 2) k)⟩
      have hih : bitsToNat (Mp.QChoice.bitsOf k v') = v.val % 2 ^ k := ih v'
      have hlen : (Mp.QChoice.bitsOf k v').length = k := bitsOf_length k v'
      rw [bitsOf_succ]
      change bitsToNat (decide ((v.val / 2 ^ k) % 2 = 1) :: Mp.QChoice.bitsOf k v') = v.val
      simp only [bitsToNat]
      rw [hlen, hih, hq_mod]
      by_cases hq : v.val / 2 ^ k = 1
      · have hq' : 2 ^ k * (v.val / 2 ^ k) = 2 ^ k := by simp [hq]
        simp [hq]
        omega
      · have hq0 : v.val / 2 ^ k = 0 := by omega
        have hq' : 2 ^ k * (v.val / 2 ^ k) = 0 := by simp [hq0]
        simp [hq0]
        omega

/-- `toBits w` 的长度是 `2 * |w|`。 -/
theorem toBits_length (w : List F4) :
    (Mp.QChoice.toBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons s t ih =>
      simp only [Mp.QChoice.toBits, List.length_append, List.length_cons, List.length_nil]
      rw [ih]
      omega

/-- `toBits` 是单射（由 `fromBits_toBits`）。 -/
theorem toBits_injective : Function.Injective (Mp.QChoice.toBits) := by
  intro w w' h
  have h' := congrArg Mp.QChoice.fromBits h
  simpa [Mp.QChoice.fromBits_toBits] using h'

/-- **Shor 的 Born 振幅函数**：当 `x = toBits w` 且 `|w| = n` 时，用
`√(measProbNat n N (ψ3' n N a) (bitsToNat y))`；否则用均匀振幅补全（见诚实边界 7）。 -/
noncomputable def shorAmpFun (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (x y : List Bool) : ℂ :=
  if x.length / 2 = n then
    if bitsToNat y < 2 ^ n then
      ((Real.sqrt (QC.CircuitEnd.measProbNat n N (QC.CircuitEnd.ψ3' n N a) (bitsToNat y)) : ℝ) : ℂ)
    else 0
  else
    (((1 / Real.sqrt ((2 : ℝ) ^ (x.length / 2)) : ℝ)) : ℂ)

/-- `shorAmpFun` 在 Shor 层（`|x|/2 = n`）的 Born 质量等于测量边缘概率。 -/
theorem normSq_shorAmpFun_of_layer (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    {x y : List Bool} (hx : x.length / 2 = n) (hy : bitsToNat y < 2 ^ n) :
    Complex.normSq (shorAmpFun n N a x y)
      = QC.CircuitEnd.measProbNat n N (QC.CircuitEnd.ψ3' n N a) (bitsToNat y) := by
  unfold shorAmpFun
  rw [if_pos hx, if_pos hy]
  rw [Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt
    (QC.CircuitEnd.measProbNat_nonneg n N (QC.CircuitEnd.ψ3' n N a) (bitsToNat y))]

/-- `shorAmpFun` 在非 Shor 层的 Born 质量为均匀值 `1 / 2^(|x|/2)`。 -/
theorem normSq_shorAmpFun_of_uniform (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    {x y : List Bool} (hx : x.length / 2 ≠ n) :
    Complex.normSq (shorAmpFun n N a x y) = 1 / (2 : ℝ) ^ (x.length / 2) := by
  unfold shorAmpFun
  rw [if_neg hx]
  rw [Complex.normSq_ofReal]
  have hpos : Real.sqrt ((2 : ℝ) ^ (x.length / 2)) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- **`shorAmpFun` 全局归一化**：对每个 `w : List F4`，全部见证上的 Born 质量为 `1`。
（`|w| = n` 时由 `measProb_sum_one'`；否则为均匀分布。） -/
theorem shorAmpFun_normalized (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (w : List F4) :
    ∑ v : Fin (2 ^ w.length),
      Complex.normSq (shorAmpFun n N a (Mp.QChoice.toBits w)
        (Mp.QChoice.bitsOf w.length v)) = 1 := by
  have hx : (Mp.QChoice.toBits w).length / 2 = w.length := by
    rw [toBits_length]; omega
  by_cases hw : w.length = n
  · subst hw
    have hterm : ∀ v : Fin (2 ^ w.length),
        Complex.normSq (shorAmpFun w.length N a (Mp.QChoice.toBits w)
          (Mp.QChoice.bitsOf w.length v))
          = QC.CircuitEnd.measProbNat w.length N (QC.CircuitEnd.ψ3' w.length N a) v.val := by
      intro v
      have hy : bitsToNat (Mp.QChoice.bitsOf w.length v) < 2 ^ w.length := by
        rw [bitsToNat_bitsOf]; exact v.isLt
      rw [normSq_shorAmpFun_of_layer w.length N a hx hy, bitsToNat_bitsOf]
    trans ∑ v : Fin (2 ^ w.length),
        QC.CircuitEnd.measProbNat w.length N (QC.CircuitEnd.ψ3' w.length N a) v.val
    · exact Finset.sum_congr rfl fun v _ => hterm v
    · rw [← QC.CircuitEnd.measProb_sum_one' w.length N a]
      refine Finset.sum_congr rfl fun v _ => ?_
      simpa using (QC.CircuitEnd.measProbNat_of_lt w.length N
        (QC.CircuitEnd.ψ3' w.length N a) v.isLt)
  · have hxne : (Mp.QChoice.toBits w).length / 2 ≠ n := by
      rw [hx]; exact hw
    have hterm : ∀ v : Fin (2 ^ w.length),
        Complex.normSq (shorAmpFun n N a (Mp.QChoice.toBits w)
          (Mp.QChoice.bitsOf w.length v)) = 1 / (2 : ℝ) ^ w.length := by
      intro v
      rw [normSq_shorAmpFun_of_uniform n N a hxne, hx]
    trans ∑ _v : Fin (2 ^ w.length), (1 / (2 : ℝ) ^ w.length)
    · exact Finset.sum_congr rfl fun v _ => hterm v
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpos : ((2 : ℝ) ^ w.length) ≠ 0 := by positivity
      field_simp
      push_cast
      norm_num

/-- **Shor 链的振幅验证器**：把 Shor Born 窗口质量写成 `AmpVerifier` 的接受质量。 -/
noncomputable def shorAmpVerifier (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : AmpVerifier where
  amp := shorAmpFun n N a
  normalized := shorAmpFun_normalized n N a

/-- Shor 的接受区域：在 Shor 层（`|x|/2 = n`）选择连分数可恢复窗口
`cfWindow (2^n) r` 中的测量结果；其余层全接受（保持总质量 `1`，便于归一化补全）。 -/
noncomputable def shorGood (n r : ℕ) (x y : List Bool) : Bool :=
  if x.length / 2 = n then
    decide (bitsToNat y ∈ QC.ShorBridge.cfWindow (2 ^ n) r)
  else true

/-- 把 `Fin (2^n)` 上的窗口指示求和化成 `Finset` 上的窗口质量和（= `ShorEnd.mass`）。 -/
theorem sum_fin_ite_mem_cfWindow (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    (∑ v : Fin (2 ^ n),
      if (v.val : ℕ) ∈ QC.ShorBridge.cfWindow (2 ^ n) (orderOf a) then
        QC.CircuitEnd.measProbNat n N (QC.CircuitEnd.ψ3' n N a) v.val else 0)
      = QC.ShorEnd.mass n N a := by
  unfold QC.ShorEnd.mass
  rw [Fin.sum_univ_eq_sum_range
    (fun k => if k ∈ QC.ShorBridge.cfWindow (2 ^ n) (orderOf a) then
      QC.CircuitEnd.measProbNat n N (QC.CircuitEnd.ψ3' n N a) k else 0) (2 ^ n)]
  have hsub : QC.ShorBridge.cfWindow (2 ^ n) (orderOf a) ⊆ Finset.range (2 ^ n) :=
    fun k hk => Finset.mem_range.mpr (QC.CircuitEnd.mem_cfWindow_lt hk)
  have hW : (Finset.range (2 ^ n)).filter
      (fun k => k ∈ QC.ShorBridge.cfWindow (2 ^ n) (orderOf a))
      = QC.ShorBridge.cfWindow (2 ^ n) (orderOf a) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hk => ⟨Finset.mem_range.mp (hsub hk), hk⟩⟩
  rw [← Finset.sum_filter, hW]

/-- **Shor 的 Born 质量就是振幅接受质量**：对 `|w| = n`，
`AmpAcceptMass (shorAmpVerifier n N a) (shorGood n (orderOf a)) w = ShorEnd.mass n N a`。 -/
theorem shor_amp_mass_eq (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (w : List F4) (hw : w.length = n) :
    AmpAcceptMass (shorAmpVerifier n N a) (shorGood n (orderOf a)) w
      = QC.ShorEnd.mass n N a := by
  subst hw
  have hx : (Mp.QChoice.toBits w).length / 2 = w.length := by
    rw [toBits_length]; omega
  unfold AmpAcceptMass
  trans ∑ v : Fin (2 ^ w.length),
      if (v.val : ℕ) ∈ QC.ShorBridge.cfWindow (2 ^ w.length) (orderOf a) then
        QC.CircuitEnd.measProbNat w.length N (QC.CircuitEnd.ψ3' w.length N a) v.val else 0
  · refine Finset.sum_congr rfl fun v _ => ?_
    have hlt : bitsToNat (Mp.QChoice.bitsOf w.length v) < 2 ^ w.length := by
      rw [bitsToNat_bitsOf]; exact v.isLt
    have hterm : Complex.normSq (shorAmpFun w.length N a (Mp.QChoice.toBits w)
        (Mp.QChoice.bitsOf w.length v))
        = QC.CircuitEnd.measProbNat w.length N (QC.CircuitEnd.ψ3' w.length N a) v.val := by
      rw [normSq_shorAmpFun_of_layer w.length N a hx hlt, bitsToNat_bitsOf]
    have hgood : shorGood w.length (orderOf a) (Mp.QChoice.toBits w)
        (Mp.QChoice.bitsOf w.length v)
        = decide ((v.val : ℕ) ∈ QC.ShorBridge.cfWindow (2 ^ w.length) (orderOf a)) := by
      unfold shorGood
      rw [if_pos hx, bitsToNat_bitsOf]
    rw [hgood]
    by_cases hv : (v.val : ℕ) ∈ QC.ShorBridge.cfWindow (2 ^ w.length) (orderOf a)
    · simp only [hv, decide_true, if_true]
      exact hterm
    · simp only [hv, decide_false, Bool.false_eq_true, if_false]
  · exact sum_fin_ite_mem_cfWindow (w.length) N a

/-- **`shor_amp_ge_phi`**：Shor 振幅接受质量满足 `φ(r)/(3π²r) ≤ mass`
（引 `ShorEnd.mass_ge_phi_over_r`；`r = orderOf a`）。 -/
theorem shor_amp_ge_phi (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) ≤
      AmpAcceptMass (shorAmpVerifier n N a) (shorGood n (orderOf a))
        (List.replicate n F4.zero) := by
  rw [shor_amp_mass_eq n N a _ (by simp)]
  exact QC.ShorEnd.mass_ge_phi_over_r n N a hr h2r2

/-- **误差放大到 `2/3`**：任意正的成功概率 `p > 0`，存在重复次数 `t` 使
`1 - errProb p t ≥ 2/3`（引 `BQPClass.amplification` 的 `errProb p t ≤ 1/3` 形式）。 -/
theorem amplification_to_two_thirds {p : ℝ} (hp : 0 < p) :
    ∃ t : ℕ, 2 / 3 ≤ 1 - QC.BQPClass.errProb p t := by
  obtain ⟨t, ht⟩ := QC.BQPClass.amplification hp
  exact ⟨t, by linarith⟩

/-- `1 - (1-p)^t` 的显式形式。 -/
theorem amplification_to_two_thirds_explicit {p : ℝ} (hp : 0 < p) :
    ∃ t : ℕ, 2 / 3 ≤ 1 - (1 - p) ^ t := by
  obtain ⟨t, ht⟩ := amplification_to_two_thirds hp
  exact ⟨t, by simpa [QC.BQPClass.errProb] using ht⟩

/-- Shor 的 Born 质量严格为正（在 `φ/(3π²r)` 下界假设下）可以放大到 `≥ 2/3`。 -/
theorem shor_amp_amplified (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ∃ t : ℕ, 2 / 3 ≤ 1 - QC.BQPClass.errProb (QC.ShorEnd.mass n N a) t :=
  amplification_to_two_thirds (QC.ShorEnd.mass_pos_of_phi_over_r n N a hr h2r2)

/-- 引用 `ShorEnd.end_to_end`：Shor 链的端到端结论（质量下界 + 可恢复 + 非平凡因子）。 -/
theorem shor_end_to_end_citation {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : QC.ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
        ≤ QC.ShorEnd.mass n (p * q) a ∧
      ∃ k ∈ QC.ShorBridge.cfWindow (2 ^ n) (orderOf a),
        (∃ s : ℕ, s < orderOf a ∧ Nat.Coprime s (orderOf a) ∧ ∃ m : ℕ,
          ((s : ℚ) / (orderOf a : ℚ)) =
            ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (orderOf a : ℚ)).den = orderOf a) ∧
        QC.ShorEnd.HasNontrivialFactor (p * q) :=
  QC.ShorEnd.end_to_end hp hq hp2 hq2 a hgood h2r2

/-- 引用 `ShorKappa.shor_kappa_eq_one`：Shor 求阶过程是一次选择（`κ⃗ = 1`）加确定性后处理。 -/
theorem shor_kappa_eq_one_citation : QC.ShorKappa.ShorHasKappaOne :=
  QC.ShorKappa.shor_kappa_eq_one

/-- 引用 `ShorProb.div_cast_ge`：ℕ 除法与实数除法的桥（Born 概率层的算术接口）。 -/
theorem shor_prob_div_cast_ge_citation {n r : ℕ} (hr : 0 < r) :
    (n : ℝ) / (r : ℝ) - 1 ≤ ((n / r : ℕ) : ℝ) :=
  QC.ShorProb.div_cast_ge hr

/-- **`shor_is_amp`**：显式陈述"Shor 链提供 `AmpAcceptSpec` 实例"。

在 `0 < orderOf a`、`2·(orderOf a)² ≤ 2^n` 下，取 `A = shorAmpVerifier n N a`、
接受区域 `accept = shorGood n (orderOf a)`、输入词 `w₀ = replicate n F4.zero`，则：

1. `w₀.length = n`；
2. 接受质量 `AmpAcceptMass A accept w₀ = ShorEnd.mass n N a`（Born 窗口质量）；
3. 该质量严格为正（由 `φ(r)/(3π²r) ≤ mass` 与 `φ > 0`）；
4. 存在重复次数 `t` 使 `1 - (1 - mass)^t ≥ 2/3`（概率层放大）。

注意：第 4 条是概率层算术；本文件**没有**构造 `t` 次重复的振幅验证器（见诚实边界 6）。 -/
theorem shor_is_amp (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ∃ (A : AmpVerifier) (accept : List Bool → List Bool → Bool) (w : List F4),
      w.length = n ∧
      AmpAcceptMass A accept w = QC.ShorEnd.mass n N a ∧
      0 < AmpAcceptMass A accept w ∧
      ∃ t : ℕ, 2 / 3 ≤ 1 - QC.BQPClass.errProb (AmpAcceptMass A accept w) t := by
  refine ⟨shorAmpVerifier n N a, shorGood n (orderOf a), List.replicate n F4.zero,
    by simp, ?_, ?_, ?_⟩
  · exact shor_amp_mass_eq n N a _ (by simp)
  · rw [shor_amp_mass_eq n N a _ (by simp)]
    exact QC.ShorEnd.mass_pos_of_phi_over_r n N a hr h2r2
  · rw [shor_amp_mass_eq n N a _ (by simp)]
    exact amplification_to_two_thirds (QC.ShorEnd.mass_pos_of_phi_over_r n N a hr h2r2)

/-- 一步条件形式：若 `2/3 ≤ ShorEnd.mass`，则 Shor 的振幅接受质量直接满足 `AmpAcceptSpec`。 -/
theorem shor_amp_accept_spec_of_mass_ge (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hmass : 2 / 3 ≤ QC.ShorEnd.mass n N a) :
    AmpAcceptSpec (shorAmpVerifier n N a) (shorGood n (orderOf a))
      (List.replicate n F4.zero) := by
  unfold AmpAcceptSpec
  rw [shor_amp_mass_eq n N a _ (by simp)]
  exact hmass

/-- **振幅概率类**：存在编码 `enc : Decision.Word → List F4`、振幅验证器 `A` 与接受区域，
使正例的 Born 接受质量 `≥ 2/3`、负例的 Born 接受质量 `≤ 1/3`。 -/
def InAmpClass (L : QC.Decision.Word → Prop) : Prop :=
  ∃ (enc : QC.Decision.Word → List F4) (A : AmpVerifier)
    (accept : List Bool → List Bool → Bool),
    ∀ w : QC.Decision.Word,
      (L w → AmpAcceptSpec A accept (enc w)) ∧
      (¬ L w → AmpAcceptMass A accept (enc w) ≤ 1 / 3)

/-- **Shor 链对 `FactorLe` 的振幅规格接口**（E2 的条件前提，**未证**）。

要求存在编码 `enc : Decision.Word → List F4`、振幅验证器 `A` 与接受区域 `accept`，
使 `FactorLe` 的正例 Born 接受质量 `≥ 2/3`、负例 Born 接受质量 `≤ 1/3`。
在忠实模型中，它应由 Shor 的 Born 质量（`shor_is_amp` / `ShorEnd.end_to_end`）与
搜索 → 阈值判定归约（`FactorWitness.SearchToThresholdBQP` 的振幅版）组装而成；
本文件不证明该归约，只把它作为显式接口前提。 -/
def ShorAmpSpecForFactorLe : Prop :=
  ∃ (enc : QC.Decision.Word → List F4) (A : AmpVerifier)
    (accept : List Bool → List Bool → Bool),
    (∀ w : QC.Decision.Word, QC.FactorWitness.FactorLe w →
      AmpAcceptSpec A accept (enc w)) ∧
    (∀ w : QC.Decision.Word, ¬ QC.FactorWitness.FactorLe w →
      AmpAcceptMass A accept (enc w) ≤ 1 / 3)

/-- **`factor_le_in_amp_class`（条件形式）**：给定 Shor 链对阈值语言 `FactorLe` 的振幅
规格接口，则 `FactorLe` 在振幅概率类 `InAmpClass` 中。 -/
theorem factor_le_in_amp_class (h : ShorAmpSpecForFactorLe) :
    InAmpClass QC.FactorWitness.FactorLe := by
  rcases h with ⟨enc, A, accept, hpos, hneg⟩
  exact ⟨enc, A, accept, fun w => ⟨hpos w, hneg w⟩⟩

/-! ## 第 4 级：与 repaired P 的关系 -/

/-- 在一个编码后的输入 `x = toBits (enc w)`、见证数 `2^m` 上，Born 接受质量：
`∑_{v : Fin (2^m)} [checkFamily x (bitsOf m v)] · ‖amp x (bitsOf m v)‖²`。 -/
noncomputable def bornAccept (checkFamily : List Bool → List Bool → Bool)
    (amp : List Bool → List Bool → ℂ) (x : List Bool) (m : ℕ) : ℝ :=
  ∑ v : Fin (2 ^ m),
    if checkFamily x (Mp.QChoice.bitsOf m v) then
      Complex.normSq (amp x (Mp.QChoice.bitsOf m v))
    else 0

/-- **`BQPModel`：有意义的 BQP 陈述的 schema**。

* `enc : Word → List F4`：把外部词编码为 QChoice 的符号串；
* `checkFamily`：一次选择验证器的接受谓词（在编码后的比特串与见证比特上）；
* `amp`：Born 振幅；
* `h_norm`：对每个输入词，在编码后的见证空间上振幅归一化；
* `decides : (Word → Prop) → Prop`：该模型判定的语言类语义；
* `decides_iff`：把 `decides L` 绑定到"正例接受质量 `≥ 2/3`、负例接受质量 `≤ 1/3`"
  （双侧误差 `≤ 1/3`）。

注意：这是**结构 schema**，不是经典 BQP 的完整刻画（缺均匀电路族、计算约束与标准电路
对应；见文件头诚实边界）。 -/
structure BQPModel (Word : Type) where
  /-- 输入编码：外部词 → QChoice 符号串。 -/
  enc : Word → List F4
  /-- 一次选择验证器的接受谓词（编码后的比特串与见证比特）。 -/
  checkFamily : List Bool → List Bool → Bool
  /-- Born 振幅。 -/
  amp : List Bool → List Bool → ℂ
  /-- 振幅归一化。 -/
  h_norm : ∀ w : Word,
    ∑ v : Fin (2 ^ (enc w).length),
      Complex.normSq (amp (Mp.QChoice.toBits (enc w))
        (Mp.QChoice.bitsOf (enc w).length v)) = 1
  /-- 模型判定的语言类语义。 -/
  decides : (Word → Prop) → Prop
  /-- 语义正确性：`decides L` 当且仅当 `L` 由 Born 接受质量以双侧误差 `≤ 1/3` 判定。 -/
  decides_iff : ∀ L : Word → Prop,
    decides L ↔ ∀ w : Word,
      (L w → 2 / 3 ≤ bornAccept checkFamily amp
        (Mp.QChoice.toBits (enc w)) (enc w).length) ∧
      (¬ L w → bornAccept checkFamily amp
        (Mp.QChoice.toBits (enc w)) (enc w).length ≤ 1 / 3)

/-- 从编码、接受谓词与振幅构造 `BQPModel`；`decides` 取标准的双侧误差语义。 -/
noncomputable def bqpModelOf (Word : Type) (enc : Word → List F4)
    (checkFamily : List Bool → List Bool → Bool) (amp : List Bool → List Bool → ℂ)
    (h_norm : ∀ w : Word, ∑ v : Fin (2 ^ (enc w).length),
      Complex.normSq (amp (Mp.QChoice.toBits (enc w))
        (Mp.QChoice.bitsOf (enc w).length v)) = 1) : BQPModel Word where
  enc := enc
  checkFamily := checkFamily
  amp := amp
  h_norm := h_norm
  decides := fun L => ∀ w : Word,
    (L w → 2 / 3 ≤ bornAccept checkFamily amp
      (Mp.QChoice.toBits (enc w)) (enc w).length) ∧
    (¬ L w → bornAccept checkFamily amp
      (Mp.QChoice.toBits (enc w)) (enc w).length ≤ 1 / 3)
  decides_iff := fun _ => Iff.rfl

/-- 从 `AmpVerifier` 得到 `List F4` 上的 `BQPModel`：编码取 `toBits`（即 `enc = id`）。 -/
noncomputable def bqpModelOfAmpVerifier (A : AmpVerifier)
    (accept : List Bool → List Bool → Bool) : BQPModel (List F4) :=
  bqpModelOf (List F4) (fun w => w) accept A.amp A.normalized

/-- 从 `AmpVerifier` 与任意编码 `enc : Decision.Word → List F4` 得到
`Decision.Word` 上的 `BQPModel`。 -/
noncomputable def bqpModelOfAmpVerifierEnc (A : AmpVerifier)
    (accept : List Bool → List Bool → Bool) (enc : QC.Decision.Word → List F4) :
    BQPModel QC.Decision.Word :=
  bqpModelOf QC.Decision.Word enc accept A.amp (fun w => A.normalized (enc w))

/-- `BQPModel` 判定的语言类（`Word = Decision.Word`）。 -/
def InBQPModel (L : QC.Decision.Word → Prop) : Prop :=
  ∃ M : BQPModel QC.Decision.Word, M.decides L

/-- **`InAmpClass` 给出 `BQPModel` 类成员**：把振幅规格的编码、振幅与接受区域组装成
`BQPModel Decision.Word`。 -/
theorem inAmpClass_to_bqpModel {L : QC.Decision.Word → Prop} (h : InAmpClass L) :
    InBQPModel L := by
  obtain ⟨enc, A, accept, hspec⟩ := h
  refine ⟨bqpModelOfAmpVerifierEnc A accept enc, ?_⟩
  intro w
  have hw := hspec w
  constructor
  · intro hLw
    simpa [AmpAcceptSpec, AmpAcceptMass, bornAccept] using hw.1 hLw
  · intro hnLw
    simpa [AmpAcceptMass, bornAccept] using hw.2 hnLw

/-- **`factor_le_in_bqpModel`（条件形式）**：给定 Shor 链对 `FactorLe` 的振幅规格接口，
则存在一个 `BQPModel Decision.Word` 判定 `FactorLe`。 -/
theorem factor_le_in_bqpModel (h : ShorAmpSpecForFactorLe) :
    InBQPModel QC.FactorWitness.FactorLe :=
  inAmpClass_to_bqpModel (factor_le_in_amp_class h)

/-- 均匀振幅函数（对 `List F4` 词 `w`，`x = toBits w`，每个见证的振幅为 `1/√(2^|w|)`）。 -/
noncomputable def uniformAmpFun (x _v : List Bool) : ℂ :=
  (((1 / Real.sqrt ((2 : ℝ) ^ (x.length / 2)) : ℝ)) : ℂ)

/-- 均匀振幅的 Born 质量。 -/
theorem normSq_uniformAmpFun (x v : List Bool) :
    Complex.normSq (uniformAmpFun x v) = 1 / (2 : ℝ) ^ (x.length / 2) := by
  unfold uniformAmpFun
  rw [Complex.normSq_ofReal]
  have hpos : Real.sqrt ((2 : ℝ) ^ (x.length / 2)) ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- 均匀振幅全局归一化。 -/
theorem uniformAmpFun_normalized (w : List F4) :
    ∑ v : Fin (2 ^ w.length),
      Complex.normSq (uniformAmpFun (Mp.QChoice.toBits w)
        (Mp.QChoice.bitsOf w.length v)) = 1 := by
  have hx : (Mp.QChoice.toBits w).length / 2 = w.length := by
    rw [toBits_length]; omega
  simp only [normSq_uniformAmpFun, hx]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : ((2 : ℝ) ^ w.length) ≠ 0 := by positivity
  field_simp
  push_cast
  norm_num

/-- 均匀振幅验证器（BPP 型）——`AmpVerifier` 的非空洞实例。 -/
noncomputable def uniformAmpVerifier : AmpVerifier where
  amp := uniformAmpFun
  normalized := uniformAmpFun_normalized

/-- 全接受区域的 Born 质量等于总质量。 -/
theorem ampAcceptMass_true (A : AmpVerifier) (w : List F4) :
    AmpAcceptMass A (fun _ _ => true) w = 1 := by
  unfold AmpAcceptMass
  have hterm : ∀ v : Fin (2 ^ w.length),
      (if (fun _ _ : List Bool => true) (Mp.QChoice.toBits w)
          (Mp.QChoice.bitsOf w.length v) then
        Complex.normSq (A.amp (Mp.QChoice.toBits w) (Mp.QChoice.bitsOf w.length v))
      else 0) = Complex.normSq (A.amp (Mp.QChoice.toBits w)
        (Mp.QChoice.bitsOf w.length v)) := by
    intro v; simp
  rw [Finset.sum_congr rfl fun v _ => hterm v]
  exact A.normalized w

/-- **均匀单点模型**（无条件非空洞实例）：均匀振幅 + 单点接受区域。 -/
noncomputable def uniformSingletonModel (w₀ : List F4) : BQPModel (List F4) :=
  bqpModelOf (List F4) (fun w => w) (fun x _ => decide (x = Mp.QChoice.toBits w₀))
    uniformAmpFun uniformAmpFun_normalized

/-- 均匀单点模型的 Born 接受质量：`w = w₀` 时为 `1`，否则为 `0`。 -/
theorem bornAccept_uniformSingleton (w₀ w : List F4) :
    bornAccept (fun x _ => decide (x = Mp.QChoice.toBits w₀)) uniformAmpFun
      (Mp.QChoice.toBits w) w.length = if w = w₀ then 1 else 0 := by
  by_cases h : w = w₀
  · subst h
    rw [if_pos rfl]
    unfold bornAccept
    have hterm : ∀ v : Fin (2 ^ w.length),
        (if decide (Mp.QChoice.toBits w = Mp.QChoice.toBits w) = true then
          Complex.normSq (uniformAmpFun (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v)) else 0)
          = Complex.normSq (uniformAmpFun (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v)) := by
      intro v; simp
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    exact uniformAmpFun_normalized w
  · rw [if_neg h]
    have hx : Mp.QChoice.toBits w ≠ Mp.QChoice.toBits w₀ := fun hx => h (toBits_injective hx)
    have hdec : decide (Mp.QChoice.toBits w = Mp.QChoice.toBits w₀) = false :=
      decide_eq_false hx
    unfold bornAccept
    have hterm : ∀ v : Fin (2 ^ w.length),
        (if decide (Mp.QChoice.toBits w = Mp.QChoice.toBits w₀) = true then
          Complex.normSq (uniformAmpFun (Mp.QChoice.toBits w)
            (Mp.QChoice.bitsOf w.length v)) else 0) = 0 := by
      intro v; simp [hdec]
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    simp

/-- **非空洞实例（无条件）**：`uniformSingletonModel w₀` 判定单点语言 `{w₀}`。 -/
theorem uniformSingletonModel_decides (w₀ : List F4) :
    (uniformSingletonModel w₀).decides (fun w : List F4 => w = w₀) := by
  intro w
  dsimp only
  rw [bornAccept_uniformSingleton]
  by_cases h : w = w₀
  · subst h
    constructor
    · intro _
      rw [if_pos rfl]
      norm_num
    · intro hw
      exact absurd rfl hw
  · constructor
    · intro hw
      exact absurd hw h
    · intro _
      rw [if_neg h]
      norm_num

/-- `QC.Decision.Word` 是 `List Bool` 的定义别名；此处登记其可判定相等实例，供词级
单点编码使用（不修改 `QC/Decision.lean`）。 -/
instance instDecidableEqWord : DecidableEq QC.Decision.Word :=
  inferInstanceAs (DecidableEq (List Bool))

/-- 词级单点编码：`w = w₀` 编码为 `[F4.one]`，其余词编码为空串。 -/
noncomputable def wordSingletonEnc (w₀ : QC.Decision.Word) (w : QC.Decision.Word) : List F4 :=
  if w = w₀ then [F4.one] else []

/-- **`Decision.Word` 上的非空洞 `BQPModel` 实例**（无条件）：用均匀振幅与词级单点编码
判定单点语言 `{w₀}`。 -/
noncomputable def uniformWordSingletonModel (w₀ : QC.Decision.Word) :
    BQPModel QC.Decision.Word :=
  bqpModelOf QC.Decision.Word (wordSingletonEnc w₀)
    (fun x _ => decide (x = Mp.QChoice.toBits [F4.one]))
    uniformAmpFun
    (by
      intro w
      by_cases h : w = w₀
      · rw [wordSingletonEnc, if_pos h]
        exact uniformAmpFun_normalized [F4.one]
      · rw [wordSingletonEnc, if_neg h]
        exact uniformAmpFun_normalized [])

/-- 词级单点模型的 Born 接受质量：`w = w₀` 时为 `1`，否则为 `0`。 -/
theorem bornAccept_uniformWordSingleton (w₀ w : QC.Decision.Word) :
    bornAccept (fun x _ => decide (x = Mp.QChoice.toBits [F4.one])) uniformAmpFun
      (Mp.QChoice.toBits (wordSingletonEnc w₀ w))
      (wordSingletonEnc w₀ w).length = if w = w₀ then 1 else 0 := by
  by_cases h : w = w₀
  · subst h
    rw [if_pos rfl, wordSingletonEnc, if_pos rfl]
    unfold bornAccept
    have hterm : ∀ v : Fin (2 ^ ([F4.one] : List F4).length),
        (if decide (Mp.QChoice.toBits [F4.one] = Mp.QChoice.toBits [F4.one]) = true then
          Complex.normSq (uniformAmpFun (Mp.QChoice.toBits [F4.one])
            (Mp.QChoice.bitsOf ([F4.one] : List F4).length v)) else 0)
          = Complex.normSq (uniformAmpFun (Mp.QChoice.toBits [F4.one])
            (Mp.QChoice.bitsOf ([F4.one] : List F4).length v)) := by
      intro v; simp
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    exact uniformAmpFun_normalized [F4.one]
  · rw [if_neg h, wordSingletonEnc, if_neg h]
    unfold bornAccept
    have hdec : decide (Mp.QChoice.toBits ([] : List F4) = Mp.QChoice.toBits [F4.one]) = false := by
      simp [Mp.QChoice.toBits]
    have hterm : ∀ v : Fin (2 ^ ([] : List F4).length),
        (if decide (Mp.QChoice.toBits ([] : List F4) = Mp.QChoice.toBits [F4.one]) = true then
          Complex.normSq (uniformAmpFun (Mp.QChoice.toBits ([] : List F4))
            (Mp.QChoice.bitsOf ([] : List F4).length v)) else 0) = 0 := by
      intro v; simp [hdec]
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    simp

/-- **`Decision.Word` 上的非空洞实例（无条件）**：`uniformWordSingletonModel w₀` 判定
单点语言 `{w₀}`。 -/
theorem uniformWordSingletonModel_decides (w₀ : QC.Decision.Word) :
    (uniformWordSingletonModel w₀).decides (fun w : QC.Decision.Word => w = w₀) := by
  intro w
  rw [bornAccept_uniformWordSingleton]
  by_cases h : w = w₀
  · subst h
    constructor
    · intro _
      rw [if_pos rfl]
      norm_num
    · intro hw
      exact absurd rfl hw
  · constructor
    · intro hw
      exact absurd hw h
    · intro _
      rw [if_neg h]
      norm_num

/-- `InBQPModel` 非空（`Decision.Word` 上的具体单点语言实例）。 -/
theorem inBQPModel_nonempty : ∃ L : QC.Decision.Word → Prop, InBQPModel L :=
  ⟨fun w => w = [], ⟨uniformWordSingletonModel [], uniformWordSingletonModel_decides []⟩⟩

/-- Shor 单点模型的接受谓词：仅在编码为 `toBits w₀` 时使用 `shorGood`，其余拒绝。 -/
noncomputable def shorSingletonCheck (n r : ℕ) (w₀ : List F4) :
    List Bool → List Bool → Bool :=
  fun x v => if x = Mp.QChoice.toBits w₀ then shorGood n r x v else false

/-- **Shor 单点模型**：由 `shorAmpVerifier` 与窗口接受区域给出（在单点上使用 Shor 的
Born 质量，其余输入拒绝）。 -/
noncomputable def shorSingletonModel (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (w₀ : List F4) : BQPModel (List F4) :=
  bqpModelOf (List F4) (fun w => w) (shorSingletonCheck n (orderOf a) w₀)
    (shorAmpVerifier n N a).amp (shorAmpVerifier n N a).normalized

/-- Shor 单点模型的 Born 接受质量：`w = w₀` 时为 Shor 窗口质量，否则为 `0`。 -/
theorem bornAccept_shorSingleton (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (w₀ w : List F4) :
    bornAccept (shorSingletonCheck n (orderOf a) w₀) (shorAmpVerifier n N a).amp
      (Mp.QChoice.toBits w) w.length
      = if w = w₀ then
          AmpAcceptMass (shorAmpVerifier n N a) (shorGood n (orderOf a)) w₀ else 0 := by
  by_cases h : w = w₀
  · subst h
    rw [if_pos rfl]
    unfold bornAccept shorSingletonCheck
    have hterm : ∀ v : Fin (2 ^ w.length),
        (if (if Mp.QChoice.toBits w = Mp.QChoice.toBits w then
              shorGood n (orderOf a) (Mp.QChoice.toBits w)
                (Mp.QChoice.bitsOf w.length v) else false) then
            Complex.normSq ((shorAmpVerifier n N a).amp (Mp.QChoice.toBits w)
              (Mp.QChoice.bitsOf w.length v)) else 0)
          = (if shorGood n (orderOf a) (Mp.QChoice.toBits w)
              (Mp.QChoice.bitsOf w.length v) then
            Complex.normSq ((shorAmpVerifier n N a).amp (Mp.QChoice.toBits w)
              (Mp.QChoice.bitsOf w.length v)) else 0) := by
      intro v; simp
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    rfl
  · rw [if_neg h]
    have hx : Mp.QChoice.toBits w ≠ Mp.QChoice.toBits w₀ := fun hx => h (toBits_injective hx)
    unfold bornAccept shorSingletonCheck
    have hterm : ∀ v : Fin (2 ^ w.length),
        (if (if Mp.QChoice.toBits w = Mp.QChoice.toBits w₀ then
              shorGood n (orderOf a) (Mp.QChoice.toBits w)
                (Mp.QChoice.bitsOf w.length v) else false) then
            Complex.normSq ((shorAmpVerifier n N a).amp (Mp.QChoice.toBits w)
              (Mp.QChoice.bitsOf w.length v)) else 0) = 0 := by
      intro v; simp [hx]
    rw [Finset.sum_congr rfl fun v _ => hterm v]
    simp

/-- **非空洞实例（Shor，条件形式）**：若 `2/3 ≤ ShorEnd.mass n N a`，则
`shorSingletonModel n N a w₀`（`|w₀| = n`）判定单点语言 `{w₀}`。 -/
theorem shorSingletonModel_decides (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (w₀ : List F4) (hw : w₀.length = n)
    (hmass : 2 / 3 ≤ QC.ShorEnd.mass n N a) :
    (shorSingletonModel n N a w₀).decides (fun w : List F4 => w = w₀) := by
  intro w
  dsimp only
  rw [bornAccept_shorSingleton]
  have hspec : 2 / 3 ≤
      AmpAcceptMass (shorAmpVerifier n N a) (shorGood n (orderOf a)) w₀ := by
    rwa [shor_amp_mass_eq n N a w₀ hw]
  by_cases h : w = w₀
  · subst h
    constructor
    · intro _
      rw [if_pos rfl]
      exact hspec
    · intro hw
      exact absurd rfl hw
  · constructor
    · intro hw
      exact absurd hw h
    · intro _
      rw [if_neg h]
      norm_num

/-! ### P 侧：固定为 `InP_LocalFin` -/

/-- **修复后的 P 侧检查类**：`InP_LocalFin`（有限状态 + 有限字母表 + 双向 + 有限表）。 -/
def P_localFin (L : QC.Decision.Word → Prop) : Prop :=
  QC.LocP.InP_LocalFin L

/-- `P_localFin` 的定义展开。 -/
theorem P_localFin_iff_InP_LocalFin (L : QC.Decision.Word → Prop) :
    P_localFin L ↔ QC.LocP.InP_LocalFin L :=
  Iff.rfl

/-- **引用 `LocPEquality.InP_LocalFin_iff_InP_Classical`**：修复后的有限字母表局部 P 类
与本文件的匹配版经典 P 类等价。 -/
theorem P_localFin_iff_InP_Classical (L : QC.Decision.Word → Prop) :
    P_localFin L ↔ QC.LocP.InP_Classical L :=
  QC.LocP.InP_LocalFin_iff_InP_Classical L

/-- `P_localFin` 的有限机器展开：存在有限状态、有限字母表、确定性、多项式时间的
`FinLocTM`。 -/
theorem P_localFin_finite_machine (L : QC.Decision.Word → Prop) :
    P_localFin L ↔
      ∃ (M : QC.LocP.FinLocTM) (F : QC.LocP.FinConfig M → Prop) (T : ℕ → ℕ),
        QC.LocP.FinDeterministic M ∧ QC.LocP.FiniteAlphabet M ∧
          QC.LocP.FinLocDecidesInPolyTime M F T L :=
  QC.LocP.InP_LocalFin_iff L

/-- `{[]}` 属于修复后的 P 类（旧 `InPUniform` 因退化而不包含它，见
`PTrivial.not_inPUniform_singleton_nil`）。 -/
theorem P_localFin_singleton_nil :
    P_localFin (fun w : QC.Decision.Word => w = []) :=
  QC.LocP.inP_LocalFin_singleton_nil

/-- **条件分离 schema**：若 `FactorLe` 在 BQP 振幅类中（`InBQPModel`）且不在修复后的
P 类 `P_localFin` 中，则 P 与 BQP 的语言类分离。 -/
theorem P_ne_BQP_of_factorLe
    (hBQP : InBQPModel QC.FactorWitness.FactorLe)
    (hP : ¬ P_localFin QC.FactorWitness.FactorLe) :
    ∃ L : QC.Decision.Word → Prop, InBQPModel L ∧ ¬ P_localFin L :=
  ⟨QC.FactorWitness.FactorLe, hBQP, hP⟩

/-- 引用 `FactorWitness.factoring_witness_separation_applied`：现有分离骨架的唯一未证前提是
"搜索版分解 ∉ FP"；注意该骨架的 P 侧目前是 `InPUniform`（本框架内退化），把
`P_localFin` 接入该骨架是后继工作。 -/
theorem factoring_separation_skeleton_citation {polyComp : (ℕ → ℕ) → Prop}
    (hred : QC.Separation.BinarySearchReduction QC.Separation.FactorSearch (fun N => N) polyComp)
    (hSearch : QC.Separation.SearchBQP QC.Separation.FactorSearch)
    (hopen : ¬ QC.Separation.SearchFP QC.Separation.FactorSearch polyComp) :
    ¬ QC.PTime.InPUniform QC.FactorWitness.FactorLe ∧ ¬ QC.Separation.P_eq_BQP :=
  QC.FactorWitness.factoring_witness_separation_applied hred hSearch hopen

/-! ## 第 5 级：诚实边界（机检记录） -/

/-- **诚实边界记录**：当前框架的四类退化与修复侧的非空洞性。

* `IsBQP_aligned` / `BQP_F_aligned` 是 top；
* `PTime.InPUniform ↔ StartInvariant`；
* `BQPClass.InBQP` 是 top；
* `SearchBQP` 是 top；
* 旧 P 类不包含 `{[]}`，而修复后的 `P_localFin` 包含 `{[]}`；
* `P_eq_BQP` 在旧框架内被证伪（模型内事实，不是经典分离）。 -/
theorem honest_boundaries :
    Mp.QChoice.BQP_F_aligned = Set.univ ∧
      (∀ L : QC.Decision.Word → Prop,
        QC.PTime.InPUniform L ↔ QC.PTrivial.StartInvariant L) ∧
      (∀ L : QC.Decision.Word → Prop, QC.BQPClass.InBQP L) ∧
      (∀ R : ℕ → ℕ → Prop, QC.Separation.SearchBQP R) ∧
      P_localFin (fun w : QC.Decision.Word => w = []) ∧
      ¬ QC.PTime.InPUniform (fun w : QC.Decision.Word => w = []) ∧
      ¬ QC.Separation.P_eq_BQP :=
  ⟨QC.BQPDegeneracy.bqp_F_aligned_eq_univ,
    QC.PTrivial.startInvariant_iff_InPUniform,
    QC.Separation.inBQP_any,
    QC.Separation.searchBQP_any,
    QC.LocP.inP_LocalFin_singleton_nil,
    QC.PTrivial.not_inPUniform_singleton_nil,
    QC.Separation.not_P_eq_BQP⟩

/-! ## 公理审计（`#print axioms`） -/

#print axioms check_arbitrary_is_top
#print axioms reason_list
#print axioms bqp_aligned_top_citation
#print axioms bqp_F_aligned_eq_univ_citation
#print axioms framework_p_lt_top_citation
#print axioms framework_p_ne_top_citation
#print axioms degeneracy_pack
#print axioms ampTotalMass_eq_one
#print axioms ampTotalMass_ge_two_thirds
#print axioms ampTotalSpec_true
#print axioms exist_is_not_prob
#print axioms amp_generalizes_prob
#print axioms shorAmpFun_normalized
#print axioms shor_amp_mass_eq
#print axioms shor_amp_ge_phi
#print axioms amplification_to_two_thirds
#print axioms amplification_to_two_thirds_explicit
#print axioms shor_amp_amplified
#print axioms shor_end_to_end_citation
#print axioms shor_kappa_eq_one_citation
#print axioms shor_prob_div_cast_ge_citation
#print axioms shor_is_amp
#print axioms shor_amp_accept_spec_of_mass_ge
#print axioms factor_le_in_amp_class
#print axioms factor_le_in_bqpModel
#print axioms inAmpClass_to_bqpModel
#print axioms bornAccept_uniformSingleton
#print axioms uniformSingletonModel_decides
#print axioms bornAccept_uniformWordSingleton
#print axioms uniformWordSingletonModel_decides
#print axioms inBQPModel_nonempty
#print axioms bornAccept_shorSingleton
#print axioms shorSingletonModel_decides
#print axioms P_localFin_iff_InP_Classical
#print axioms P_localFin_finite_machine
#print axioms P_localFin_singleton_nil
#print axioms P_ne_BQP_of_factorLe
#print axioms factoring_separation_skeleton_citation
#print axioms honest_boundaries

end QC.BQPRepair
