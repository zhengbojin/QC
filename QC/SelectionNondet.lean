/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.RTriggerAtLeast
import QC.ShorKappa
import QC.BQPClass
import QC.ShorMinimal

/-!
# QC：选择 = 不确定性分支；以及 κ⃗ = 1 为什么不能区分 NP 型与 BQP 型选择

本文件在 ACC₀-CBTM 四公理框架（`QC.CBTM`）与相对全称选择层数
`QC.KappaRelative.KappaLeFrom` 上机检以下五级结论。

## 核心论点（第 5 级文档）

1. **选择 = 分支（不确定性）是模型层事实。**
   `Machine.trigger`（公理 2.1）说：读到虚部标记 `1` 的格局**必须**分裂为两个相异后继。
   于是"发生选择"（`SelectionStep M c`）与"后继关系分叉"（`HasMultipleSucc M c`）在模型
   里完全等价（`selection_iff_multiple`）；`KappaRelative.RunsExact` 的 `branch` 步恰是
   "在 `SelectionStep` 格局上走一步"（`branch_step_iff_selection`）。选择不是计算之外的
   随机性，而是后继关系本身的分叉。

2. **κ⃗ = 1 是"一次选择"的计数，不携带成功语义。**
   `KappaRelative.KappaLeFrom M c₀ k` 只对分支步计数（`RunsExact`）。它看不见分支
   "意味着什么"：凭什么算成功、成功概率多大、要接受哪条分支。第 2 级给出两台 κ⃗ 恰为 1
   的机器（NP 型 `npMachine`、BQP 型 `ShorKappa.oneMachine`）；第 3 级证明仅凭 κ⃗ = 1
   无法决定通过语义（`kappa_one_not_enough`）。

3. **若要区分 NP 与 BQP，需要概率/成功层。**
   存在层（`ExistsAccept`：存在一条到达见证格局的路径）与概率层
   （`ProbAccept p := 2/3 ≤ p`）是两个不同谓词：`someGood_iff_pos_prob` 表明存在层只是
   概率层的"正性投影"；`probability_layer_strictly_finer` 表明存在层真值相同而概率层
   判决可以不同；`semantics_not_equivalent` 机检二者不可等价。重复只按
   `successProb_repeat` 改变概率层。（第 4 级）

4. **"选择不可消除"（κ⃗ ≥ 1 对所有算法）才是公开问题。**
   本文件只机检**局部**事实：具体机器的一次选择、及其计数。它**不**声称
   "所有算法都必须选择"或任何 Boolean 层下界；区分 NP/BQP 的计算复杂性分离问题不在
   本文件范围内。κ⃗ = 1 的两台实例机器说明：即使有"一次选择"，成功语义仍完全开放。

## 分级机检清单

**第 1 级（选择 = 分支）**
- `SelectionStep` / `HasMultipleSucc` / `selection_implies_multiple`（由 `Machine.trigger`）；
- `multiple_implies_selection`（逆否：有分支 ⟹ 读 token）、`selection_iff_multiple`；
- `branch_step_iff_selection`：`Kappa.BranchStep` ⟺ 在 `SelectionStep` 格局上走一步；
- `selection_counted_by_kappa`：`KappaLeFrom M c₀ 0` ⟹ 从 `c₀` 可达格局中没有选择点；
- `kappa_zero_iff_no_selection`：0 层 ⟺ 可达格局中无选择点（引用 `kappaLeFrom_zero_iff`）；
- `zero_kappa_no_selection_global`：全局形式（引用 `KappaEncoding.zero_kappa_stuck_on_token`）。

**第 2 级（一次选择 ⇒ κ⃗ = 1，两台实例机器）**
- `npMachine` / `npStart`：`RTrigger.oneRMachine`（`r = 2`）经
  `RAtLeast.exact_implies_atLeast`、`RAtLeast.toMachineAtLeast` 搬运成的二元 `QC.Machine`；
- `np_style_kappa_one` / `np_style_kappa_ge_one` / `np_style_kappa_eq_one`（引用
  `RTrigger.oneR_kappa_eq_one`、`RAtLeast.kappa_preserved_atLeast`）；
- `bqp_style_kappa_one` / `bqp_style_kappa_ge_one` / `bqp_style_kappa_eq_one`：
  `ShorKappa.oneMachine` 从 `oneCfg`；
- `bqp_style_global_kappa_one`：`ShorKappa.one_kappa_eq_one` 的全局版本重述
  （见"相对化说明"：全局形式不能直接推出相对全称形式）；
- `two_semantics_same_kappa`：两种语义、同一 κ⃗。

**第 3 级（κ⃗ = 1 不区分 NP/BQP，主定理）**
- `ExistsAccept` / `ProbAccept`；
- `npWitnessCfg` / `npWitness` / `npWitness_next` / `npWitness_re` /
  `np_style_exists_accept`：NP 型存在层通过；
- `halfDevice` / `halfDevice_prob`（`successProb = 1/2`）/ `halfDevice_rejected`
  （`1/2 < 2/3`）：BQP 型概率层不通过；
- **`kappa_one_not_enough`**（主定理）：两台机器起点相对 κ⃗ 均 ≤ 1，一台存在层通过，
  另一台对应的概率层装置不通过；
- `bqp_style_exists_accept`：BQP 型机器自身在存在层也通过（说明差异来自语义解释）。

**第 4 级（成功语义层是必需的）**
- `SomeGood` / `someGood_iff_pos_prob`：存在层 ⟺ 成功概率为正；
- `probability_layer_strictly_finer`：存在层真值不决定概率层判决；
- `halfDevice_repeat_prob` / `amplified_halfDevice_passes`：重复按 `successProb_repeat`
  改变概率层判决（单次 `1/2` 不通过，重复 2 次 `3/4` 通过）；
- `PassData` / `NPPass` / `BQPPass` / `semantics_independent` /
  `semantics_not_equivalent`：两个谓词独立且不可等价；
- **`success_semantics_needed`**：打包第 4 级结论，引用 `ShorMinimal.successProb_le_one`
  与 `BQPClass.successProb_repeat`。

## 诚实边界与实现说明

1. **概率层不是从 `Machine` 的后继关系导出的。** 本文件没有构造从 `QC.Machine` 的分支
   关系到概率测度的形式化桥；概率层使用工程已有的 Shor 一次选择模型
   `Shor.ShorOneChoice` / `Shor.successProb`（`QC.Shor`、`QC.BQPClass`、`QC.ShorMinimal`）。
   因此第 3 级的"两台机器 + 两种语义"是**并列**的机检结论（κ⃗ 相同、语义各异），
   而不是"同一台机器在两种语义下的概率差"的构造性定理。这是本文件最大的局限，
   也是 `kappa_one_not_enough` 与理想形式（直接对同一载体证明 `¬ (P₁ ↔ P₂)`）的差距。
   `PassData` 把机器与装置绑成同一载体，正是对这一差距的部分弥补：`NPPass` 与 `BQPPass`
   在 `PassData` 上确实不可等价（`semantics_not_equivalent`）。
2. **相对化说明。** `ShorKappa.one_kappa_eq_one` 给出的是全局 `Kappa.KappaLe`
   （"存在一条便宜 run"的上界），而 `KappaRelative.KappaLeFrom` 是**全称 + 精确计数**
   定义；后者严格更强，不能从前者直接推出。故 `bqp_style_kappa_one` 直接对
   `RunsExact` 机检（用 `ShorKappa.inv_of_oneCfg_next` 得到"一次选择之后整条带无标记"，
   再用 `KappaRelative.kappaLeFrom_zero_iff` 反推）。`bqp_style_global_kappa_one` 只作
   全局版本的重述，不与相对版本混同。
3. **`npMachine` 是编码机器。** 它经 `RTwo.encCfg` 编码为二元 CBTM，其"验证位"是编码
   格局的 `0` 号格位实部；`npWitness` 是显式见证格局。`r = 2` 时
   `RAtLeast.kappa_preserved_atLeast` 保证 `r` 元 κ⃗ 与二元 κ⃗ **逐层严格相同**
   （无 `log₂ r` 因子损失）。
4. **BQP 门槛常数取 `2/3`。** 标准 BQP 定义使用 `2/3 ≤ p`；本文件的论点与具体常数无关，
   只要 `1/2` 低于门槛、且门槛可被重复放大越过（`amplified_halfDevice_passes`）。
5. **不声称任何复杂性分离。** 本文件不形式化 NP、BQP 的类定义、不声称 NP ≠ BQP，
   也不声称"选择不可消除"。后者（κ⃗ ≥ 1 对所有算法）是公开问题，超出本文件范围。
6. 无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；文件末尾 `#print axioms`
   给出审计。本文件只创建自身，不改动 `lakefile.toml` / `QC.lean` / `Main.lean`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC
namespace SelectionNondet

open QC

/-! ## 第 1 级：选择 = 分支（模型层事实） -/

/-- **选择步**：当前格局读到的符号带虚部标记 `1`，即处于"必须分裂"的选择点。

注意这是**格局层**的谓词：`M` 只在签名里占位，使 `SelectionStep M` 与
`HasMultipleSucc M` 可以放在同一台机器的语境下比较。 -/
def SelectionStep (M : QC.Machine) (c : QC.Config) : Prop :=
  (QC.Read c).im = true

/-- **多后继（分支）**：当前格局有两个相异后继。 -/
def HasMultipleSucc (M : QC.Machine) (c : QC.Config) : Prop :=
  ∃ c₁ c₂, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂

/-- **第 1 级（选择 ⇒ 分支）**：读到虚部 `1` 的格局必然分裂为两个相异后继。

这正是 `QC.Machine.trigger`（公理 2.1）的逐字内容：选择不是"计算之外的随机性"，
而是后继关系本身的分叉。 -/
theorem selection_implies_multiple (M : QC.Machine) {c : QC.Config}
    (h : SelectionStep M c) : HasMultipleSucc M c :=
  M.trigger c h

/-- **第 1 级（分支 ⇒ 选择，逆否形式）**：有相异后继的格局必然读到虚部 `1`。

即：非确定性出现的位置被虚部标记**精确**定位（`QC.Machine.branch_implies_mark` 的重述）。 -/
theorem multiple_implies_selection (M : QC.Machine) {c : QC.Config}
    (h : HasMultipleSucc M c) : SelectionStep M c :=
  M.branch_implies_mark c h

/-- **第 1 级（选择 ⇔ 分支）**：两个方向合并——"是选择点"与"必分裂"在模型的公理下
完全等价。 -/
theorem selection_iff_multiple (M : QC.Machine) (c : QC.Config) :
    SelectionStep M c ↔ HasMultipleSucc M c :=
  ⟨selection_implies_multiple M, multiple_implies_selection M⟩

/-- **第 1 级（`KappaRelative` 的 branch 步 = 在选择点上走一步）**：
`Kappa.BranchStep M c c'` 按定义就是"`c → c'` 且 `c` 读到虚部 `1`"，
即"在 `SelectionStep` 格局上走一步"；而 `KappaRelative.RunsExact` 中只有 `branch`
构造子消耗一层 κ⃗，所以"一次选择"= 计数加一。 -/
theorem branch_step_iff_selection (M : QC.Machine) (c c' : QC.Config) :
    Kappa.BranchStep M c c' ↔ SelectionStep M c ∧ M.next c c' :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **第 1 级（一次选择 ⇒ 不是 0 层）**：若从 `c₀` 可达的某个格局是选择点，则
`KappaRelative.KappaLeFrom M c₀ 0` **不成立**——一次选择必然在该相对 κ⃗ 的计数里留下
至少一层。

证明：选择点上 `Machine.trigger` 给出后继 `c'`，把到该点的精确计数 run 接上这条分支步，
得分支数 ≥ 1 的 run，与 0 层矛盾。 -/
theorem selection_counted_by_kappa (M : QC.Machine) (c₀ : QC.Config)
    (hk : KappaRelative.KappaLeFrom M c₀ 0) :
    ¬ ∃ c, Reach M.next c₀ c ∧ SelectionStep M c := by
  rintro ⟨c, hreach, hsel⟩
  obtain ⟨c', _, hnext, _⟩ := M.trigger c hsel
  have hfalse : (QC.Read c).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M c₀).mp hk c hreach c' hnext
  unfold SelectionStep at hsel
  rw [hfalse] at hsel
  exact Bool.false_ne_true hsel

/-- **第 1 级（一次选择 ⟹ κ⃗ ≥ 1）**：`selection_counted_by_kappa` 的正面表述——只要从
`c₀` 可达的某格局是选择点，相对 κ⃗ 就不可能是 0。 -/
theorem selection_forces_kappa_ge_one (M : QC.Machine) (c₀ : QC.Config) {c : QC.Config}
    (hreach : Reach M.next c₀ c) (hsel : SelectionStep M c) :
    ¬ KappaRelative.KappaLeFrom M c₀ 0 :=
  fun hk => selection_counted_by_kappa M c₀ hk ⟨c, hreach, hsel⟩

/-- **第 1 级（0 层 ⇔ 无可达选择点）**：`KappaRelative.KappaLeFrom M c₀ 0` 与
"从 `c₀` 可达的格局中没有选择点"完全等价。

这是 `KappaRelative.kappaLeFrom_zero_iff` 的"选择点"表述：0 层 = 全程无选择 = 全程确定性。 -/
theorem kappa_zero_iff_no_selection (M : QC.Machine) (c₀ : QC.Config) :
    KappaRelative.KappaLeFrom M c₀ 0 ↔
      ∀ c, Reach M.next c₀ c → ¬ SelectionStep M c := by
  constructor
  · intro hk c hreach
    exact fun hsel => selection_counted_by_kappa M c₀ hk ⟨c, hreach, hsel⟩
  · intro h
    refine (KappaRelative.kappaLeFrom_zero_iff M c₀).mpr ?_
    intro c hreach c' _hnext
    cases him : (QC.Read c).im with
    | false => rfl
    | true => exact absurd him (h c hreach)

/-- **第 1 级（全局形式对照）**：`KappaEncoding.zero_kappa_stuck_on_token` 的全局版本
说明读到 token 的格局在 0 层机器上连后继都没有；由于全局 `KappaLe M 0` 对任何机器都
不成立（`KappaEncoding.not_kappaLe_zero`），本文件只用相对形式
`KappaRelative.KappaLeFrom`。下面把它重述为选择点的形式。 -/
theorem zero_kappa_no_selection_global (M : QC.Machine) (hk : Kappa.KappaLe M 0) :
    ∀ c, ¬ SelectionStep M c := by
  intro c hsel
  obtain ⟨c', _, hnext, _⟩ := M.trigger c hsel
  exact KappaEncoding.zero_kappa_stuck_on_token hk hsel c' hnext

/-! ## 第 2 级：一次选择 ⇒ κ⃗ = 1（NP 型与 BQP 型两个实例）

两台机器都是"一次选择 + 之后全确定性"的实例：

* **NP 型**：`r` 元一次选择机器 `RTrigger.oneRMachine`（`r = 2`，即二元分支）经
  `RAtLeast.exact_implies_atLeast` 与 `RAtLeast.toMachineAtLeast` 搬运为二元 `QC.Machine`；
* **BQP 型**：Shor 的一次选择机器 `ShorKappa.oneMachine`。

两者都从起点取得 `KappaRelative.KappaLeFrom … 1`（并进一步 κ⃗ **恰为** 1）。
这正是第 3 级论点的前提：**同一 κ⃗ 值同时被两种语义的实现共享**。 -/

/-- **第 2 级（NP 型机器）**：由二元 `r` 元一次选择机器搬运得到的二元 CBTM。

`r = 2` 时 `RMachine 2` 的"恰两个后继"直接满足 `Machine.trigger` 的"至少两个"，故
`exact_implies_atLeast` + `toMachineAtLeast` 是无条件搬运（见 `RTriggerAtLeast`）。 -/
def npMachine : QC.Machine :=
  RAtLeast.toMachineAtLeast
    (RAtLeast.exact_implies_atLeast (RTrigger.oneRMachine (by decide : 2 ≤ 2)))

/-- **第 2 级（NP 型起点）**：`r` 元初始格局经 `RTwo.encCfg` 编码成的二元格局。 -/
def npStart : QC.Config := RTwo.encCfg (RTrigger.oneRCfg (r := 2))

/-- **第 2 级（NP 型机器 κ⃗ = 1，上界）**：`npMachine` 从 `npStart` 出发的相对 κ⃗ ≤ 1。

证明链：`RTrigger.oneR_kappa_eq_one`（`r` 元 κ⃗ = 1）→ `exact_kappa_iff_atLeast_kappa`
（"恰 r"嵌入不影响层数）→ `kappa_preserved_atLeast`（`r = 2` 搬运层数严格不变）。 -/
theorem np_style_kappa_one :
    KappaRelative.KappaLeFrom npMachine npStart 1 := by
  have hR : RTrigger.RLeFrom (RTrigger.oneRMachine (by decide : 2 ≤ 2))
      (RTrigger.oneRCfg (r := 2)) 1 :=
    (RTrigger.oneR_kappa_eq_one (by decide : 2 ≤ 2)).1
  have hA : RAtLeast.AtLeastLeFrom
      (RAtLeast.exact_implies_atLeast (RTrigger.oneRMachine (by decide : 2 ≤ 2)))
      (RTrigger.oneRCfg (r := 2)) 1 :=
    (RAtLeast.exact_kappa_iff_atLeast_kappa _ _ 1).mpr hR
  exact (RAtLeast.kappa_preserved_atLeast _ _ 1).mp hA

/-- **第 2 级（NP 型机器 κ⃗ = 1，下界）**：`npMachine` 不是 0 层机器。 -/
theorem np_style_kappa_ge_one :
    ¬ KappaRelative.KappaLeFrom npMachine npStart 0 := by
  intro h
  have hA : RAtLeast.AtLeastLeFrom
      (RAtLeast.exact_implies_atLeast (RTrigger.oneRMachine (by decide : 2 ≤ 2)))
      (RTrigger.oneRCfg (r := 2)) 0 :=
    (RAtLeast.kappa_preserved_atLeast _ _ 0).mpr h
  have hR : RTrigger.RLeFrom (RTrigger.oneRMachine (by decide : 2 ≤ 2))
      (RTrigger.oneRCfg (r := 2)) 0 :=
    (RAtLeast.exact_kappa_iff_atLeast_kappa _ _ 0).mp hA
  exact (RTrigger.oneR_kappa_eq_one (by decide : 2 ≤ 2)).2 hR

/-- **第 2 级（NP 型 κ⃗ 恰为 1）**：上界与下界合并。 -/
theorem np_style_kappa_eq_one :
    KappaRelative.KappaLeFrom npMachine npStart 1 ∧
      ¬ KappaRelative.KappaLeFrom npMachine npStart 0 :=
  ⟨np_style_kappa_one, np_style_kappa_ge_one⟩

/-! ### BQP 型：Shor 的一次选择机器 -/

/-- 辅助引理（BQP 型机器的"一次选择之后全确定性"）：整条带虚部全零的格局出发，
任何精确计数 run 的分支步数都是 `0`——因为 `ShorKappa.Inv` 沿一切后继保持，
故 `c` 的相对 κ⃗ 为 0，任何 run 的精确分支计数只能是 0。 -/
theorem bqp_runsExact_zero_of_inv {c : QC.Config} (hinv : ShorKappa.Inv c) :
    ∀ {n : Nat} {c' : QC.Config},
      KappaRelative.RunsExact ShorKappa.oneMachine c n c' → n = 0 := by
  intro n c' h
  have hk : KappaRelative.KappaLeFrom ShorKappa.oneMachine c 0 :=
    (KappaRelative.kappaLeFrom_zero_iff ShorKappa.oneMachine c).mpr
      (fun d hd e _he =>
        ShorKappa.headQuiet_of_inv (ShorKappa.inv_reach hinv hd))
  exact Nat.le_zero.mp (hk c' n h)

/-- **第 2 级（BQP 型机器 κ⃗ = 1）**：`ShorKappa.oneMachine` 从 `oneCfg` 出发的相对 κ⃗ ≤ 1。

注意 `ShorKappa.one_kappa_eq_one` 是**全局** `Kappa.KappaLe` 的版本；本文件独立地把同一
台机器机检为相对全称版本 `KappaRelative.KappaLeFrom`：一次选择机器第一步读到虚部 `1`
（必为分支步），之后 `ShorKappa.inv_of_oneCfg_next` 保证后继格局整条带虚部全零，
故此后每一步都是安静步。 -/
theorem bqp_style_kappa_one :
    KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 1 := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le 1
  | quiet hstep _ =>
      exact absurd ShorKappa.oneCfg_read_im (by rw [hstep.2]; decide)
  | branch hstep hsub =>
      have hinv : ShorKappa.Inv _ := ShorKappa.inv_of_oneCfg_next hstep.1
      have hk : _ = 0 := bqp_runsExact_zero_of_inv hinv hsub
      omega

/-- **第 2 级（BQP 型机器 κ⃗ = 1，下界）**：`oneMachine` 不是 0 层机器。 -/
theorem bqp_style_kappa_ge_one :
    ¬ KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 0 := by
  intro h
  have hf : (QC.Read ShorKappa.oneCfg).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff ShorKappa.oneMachine ShorKappa.oneCfg).mp h
      ShorKappa.oneCfg (Reach.refl _) ShorKappa.branchCfg₀ ShorKappa.oneBranch.1
  exact absurd ShorKappa.oneCfg_read_im (by rw [hf]; decide)

/-- **第 2 级（BQP 型 κ⃗ 恰为 1）**：上界与下界合并。 -/
theorem bqp_style_kappa_eq_one :
    KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 1 ∧
      ¬ KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 0 :=
  ⟨bqp_style_kappa_one, bqp_style_kappa_ge_one⟩

/-- **第 2 级（BQP 型全局 κ⃗，引用 `ShorKappa.one_kappa_eq_one`）**：`oneMachine` 的
**全局**选择层数恰为 1（工程已有的结论重述）。

注意全局 `Kappa.KappaLe`（存在一条 ≤ k 层的 run）与相对全称的
`KappaRelative.KappaLeFrom`（一切精确计数 run 的层数上界）不是同一个量：前者不蕴含后者。
本文件用 `bqp_style_kappa_one` 独立机检了相对版本，此处只作引用与对照。 -/
theorem bqp_style_global_kappa_one :
    Kappa.KappaLe ShorKappa.oneMachine 1 ∧ ¬ Kappa.KappaLe ShorKappa.oneMachine 0 :=
  ShorKappa.one_kappa_eq_one

/-- **第 2 级（两种语义、同一 κ⃗）**：NP 型机器与 BQP 型机器都从各自起点取得 κ⃗ 恰为 1。

这是本文件的核心观察之一：`κ⃗ = 1` 只说"发生了一次选择"，对选择**意味着什么**
（存在性还是概率）不置一词。 -/
theorem two_semantics_same_kappa :
    (KappaRelative.KappaLeFrom npMachine npStart 1 ∧
        ¬ KappaRelative.KappaLeFrom npMachine npStart 0) ∧
      (KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 1 ∧
        ¬ KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 0) :=
  ⟨np_style_kappa_eq_one, bqp_style_kappa_eq_one⟩

/-! ## 第 3 级：κ⃗ = 1 不区分 NP 型与 BQP 型通过语义

κ⃗ = 1 只计数"发生了一次选择"，它**不携带成功语义**。本级的机检形式：

* 存在层（NP 型）：`ExistsAccept M c₀ F` —— 存在一条到达见证格局的可达路径；
* 概率层（BQP 型）：`ProbAccept p := 2/3 ≤ p` —— 一次选择的成功概率达到 BQP 的常数门槛。

两台机器（`npMachine` 与 `ShorKappa.oneMachine`）的 κ⃗ 都恰为 1，但：

* `npMachine` 在存在层**通过**（存在到达"验证位 = 1"格局的路径）；
* 与 Shor 一次选择机器对应的装置 `halfDevice` 的成功概率是 `1/2 < 2/3`，在概率层
  **不通过**。

这就是"κ⃗ = 1 不区分 NP 型与 BQP 型选择"的可机检内容：同一个 κ⃗ 值下，两种通过语义给出
不同判定；κ⃗ 没有、也不可能有信息区分它们。 -/

/-- **NP 型通过语义（存在层）**：存在从 `c₀` 可达的格局满足 `F`。

注意它完全不提概率、也不提分支被选中的"频率"——这是 NP 式接受的标准存在量化。 -/
def ExistsAccept (M : QC.Machine) (c₀ : QC.Config) (F : QC.Config → Prop) : Prop :=
  ∃ c, Reach M.next c₀ c ∧ F c

/-- **BQP 型通过语义（概率层）**：成功概率 `p` 达到 BQP 的常数门槛 `2/3`。

（标准 BQP 定义使用 `2/3 ≤ p`；门槛常数取多少不影响本文件的论点，只影响具体见证装置。） -/
def ProbAccept (p : ℝ) : Prop :=
  (2 / 3 : ℝ) ≤ p

/-! ### NP 型存在层：`npMachine` 有一个"验证位 = 1"的可达格局 -/

/-- NP 型机器的一次选择分支见证格局（`r = 2` 元机器的第 `1` 个分支，写回实部 `1`）。 -/
def npWitnessCfg : RTrigger.RConfig 2 :=
  ⟨Function.update (RTrigger.oneRTape (r := 2)) 0 ⟨(1 : Q), ((1 : ℕ) : ZMod 2)⟩, 0 + 1, 0 + 1⟩

/-- NP 型机器见证格局的二元编码。 -/
def npWitness : QC.Config := RTwo.encCfg npWitnessCfg

/-- 见证格局确实是 `npStart` 的后继（经由 `toMachineAtLeast` 的逐转移对应）。 -/
theorem npWitness_next : npMachine.next npStart npWitness := by
  unfold npMachine
  rw [RAtLeast.toMachineAtLeast_next_iff]
  change RTrigger.oneRNext (RTwo.decCfg npStart) (RTwo.decCfg npWitness)
  rw [show RTwo.decCfg npStart = RTrigger.oneRCfg (r := 2) from RTwo.encCfg_decCfg _,
    show RTwo.decCfg npWitness = npWitnessCfg from RTwo.encCfg_decCfg _]
  refine ⟨rfl, rfl, Or.inl ⟨RTrigger.oneRCfg_read_ne_zero (by decide),
    ⟨⟨1, by decide⟩, rfl⟩⟩⟩

/-- 见证格局的 `0` 号格位实部为 `1`（"验证位"）。 -/
theorem npWitness_re : (npWitness.tape 0).re = 1 := by
  simp [npWitness, npWitnessCfg, RTwo.encCfg, RTwo.encTape]

/-- **第 3 级（NP 型：存在层通过）**：`npMachine` 从 `npStart` 出发，存在到达
"验证位 = 1"格局的可达路径。 -/
theorem np_style_exists_accept :
    ExistsAccept npMachine npStart (fun c => (c.tape 0).re = 1) :=
  ⟨npWitness, Reach.tail (Reach.refl npStart) npWitness_next, npWitness_re⟩

/-! ### BQP 型概率层：成功概率 `1/2` 的一次选择装置 -/

/-- 均匀二选一的"半成功"装置：`n = 1`，两个结果中恰一个判为成功，故成功概率 `1/2`。 -/
def halfDevice : Shor.ShorOneChoice 1 := ⟨fun k => decide (k = 0)⟩

/-- `halfDevice` 的成功概率恰为 `1/2`（`Shor.successProb` 的定义 + 计算）。 -/
theorem halfDevice_prob : Shor.successProb halfDevice = 1 / 2 := by
  show ((Quantum.successCount 1 halfDevice.good : ℝ) / (2 : ℝ) ^ 1) = 1 / 2
  have h : Quantum.successCount 1 halfDevice.good = 1 := by decide
  rw [h]
  norm_num

/-- **第 3 级（BQP 型：概率层不通过）**：`halfDevice` 的成功概率 `1/2` 达不到
BQP 门槛 `2/3`，故在概率层被拒绝。 -/
theorem halfDevice_rejected : ¬ ProbAccept (Shor.successProb halfDevice) := by
  unfold ProbAccept
  rw [halfDevice_prob]
  norm_num

/-- **第 3 级（BQP 型：概率层的见证）**：存在一个一次选择装置，其成功概率为 `1/2`，
因而在 BQP 门槛下不通过——但它的"存在层"（存在成功结果）显然成立。 -/
theorem bqp_style_prob_rejected :
    ∃ S : Shor.ShorOneChoice 1,
      Shor.successProb S = 1 / 2 ∧ ¬ ProbAccept (Shor.successProb S) :=
  ⟨halfDevice, halfDevice_prob, halfDevice_rejected⟩

/-- `halfDevice` 的存在层：存在判为成功的测量结果。 -/
theorem halfDevice_someGood : ∃ k, halfDevice.good k = true :=
  ⟨0, by decide⟩

/-! ### 主定理：κ⃗ = 1 不够 -/

/-- **第 3 级（主定理 `kappa_one_not_enough`）**：存在两台机器与各自的起点，

1. 二者的相对 κ⃗ 都 ≤ 1（并且都恰为 1，见 `two_semantics_same_kappa`）；
2. NP 型机器在**存在层**通过（存在验证位为 `1` 的可达格局）；
3. BQP 型这边，与一次选择机器对应的一次选择装置成功概率是 `1/2`，在**概率层**不通过。

即：仅凭 κ⃗ = 1 无法决定用哪一种通过语义；两台机器在 κ⃗ 上不可区分，在语义上可区分。 -/
theorem kappa_one_not_enough :
    ∃ (M₁ : QC.Machine) (c₁ : QC.Config) (M₂ : QC.Machine) (c₂ : QC.Config),
      KappaRelative.KappaLeFrom M₁ c₁ 1 ∧
        KappaRelative.KappaLeFrom M₂ c₂ 1 ∧
        ExistsAccept M₁ c₁ (fun c => (c.tape 0).re = 1) ∧
        ShorKappa.ShorHasKappaOne ∧
        (∃ S : Shor.ShorOneChoice 1,
          Shor.successProb S = 1 / 2 ∧ ¬ ProbAccept (Shor.successProb S)) :=
  ⟨npMachine, npStart, ShorKappa.oneMachine, ShorKappa.oneCfg,
    np_style_kappa_one, bqp_style_kappa_one, np_style_exists_accept,
    ShorKappa.shor_kappa_eq_one, bqp_style_prob_rejected⟩

/-- **第 3 级（对照：BQP 型机器自身在存在层也通过）**：`oneMachine` 的分支后继
`branchCfg₁` 读到实部 `1`，故存在层对这台机器同样成立。

它说明"存在层通过 / 概率层不通过"不是两台机器在结构上的差异，而是**语义解释**的差异：
同一台一次选择机器，用存在层读作"存在成功分支"；若按概率层读作"两个分支均匀选一"，
则成功率是 `1/2`（该概率读法由 `halfDevice` 承载，见下文诚实边界第 1 条：本文件没有
从 `Machine` 的后继关系构造概率测度）。 -/
theorem bqp_style_exists_accept :
    ExistsAccept ShorKappa.oneMachine ShorKappa.oneCfg (fun c => (QC.Read c).re = 1) := by
  refine ⟨ShorKappa.branchCfg₁, Reach.tail (Reach.refl _) ShorKappa.oneBranch₂.1, ?_⟩
  simp [QC.Read, ShorKappa.branchCfg₁, ShorKappa.sym]

/-! ## 第 4 级：成功语义层为什么是必需的

`κ⃗ = 1` 是**选择计数**：它只说"发生了一次选择"。要区分 NP 型与 BQP 型，必须再加一层
"选择的结果如何被判定为成功"的语义。本级的机检内容：

* **存在层 ⟺ 正概率**：`SomeGood S`（存在成功结果）等价于 `0 < successProb S`
  （`someGood_iff_pos_prob`）——存在层是概率层的"是否为正"投影；
* **概率层严格更细**：两个装置的存在层都为真，但 BQP 门槛判决可以不同
  （`probability_layer_strictly_finer`）；因此概率层不能归约为存在层；
* **重复只改变概率层**：`successProb_repeat` 给出 `t` 次重复的精确成功率
  `1 - (1-p)^t`；`halfDevice` 单次 `1/2` 不通过、重复 `2` 次后 `3/4` 通过
  （`amplified_halfDevice_passes`），而"一次选择"的结构没有变；
* **概率层有上界 `1`**（`ShorMinimal.successProb_le_one`），存在层只是布尔真值。

结论（机检包装 `success_semantics_needed`）：存在层与概率层是两个不同谓词——不是同一个
命题的不同写法，不能互相归约。 -/

/-- 一次选择装置的**存在层**：存在判为成功的测量结果。 -/
def SomeGood {n : Nat} (S : Shor.ShorOneChoice n) : Prop := ∃ k, S.good k = true

/-- **第 4 级（存在层 = 正概率）**：存在成功结果，当且仅当成功概率为正。

于是"存在层"恰是概率层的**正性投影** `0 < successProb`：它丢掉了概率大小的信息。 -/
theorem someGood_iff_pos_prob {n : Nat} (S : Shor.ShorOneChoice n) :
    SomeGood S ↔ 0 < Shor.successProb S := by
  have h0 : Shor.successProb S = 0 ↔ ∀ k, S.good k = false :=
    ShorMinimal.successProb_eq_zero_iff_forall_false S
  constructor
  · rintro ⟨k, hk⟩
    have hne : Shor.successProb S ≠ 0 := by
      intro hz
      have hk' : S.good k = false := (h0.mp hz) k
      rw [hk'] at hk
      exact Bool.false_ne_true hk
    exact lt_of_le_of_ne (ShorMinimal.successProb_nonneg S) (Ne.symm hne)
  · intro hpos
    by_contra h
    have h' : ∀ k, S.good k = false := by
      intro k
      cases hk : S.good k with
      | false => rfl
      | true => exact absurd ⟨k, hk⟩ h
    exact (ne_of_gt hpos) (h0.mpr h')

/-- **第 4 级（概率层严格更细）**：`halfDevice`（单次成功率 `1/2`）与恒真装置
（成功率 `1`）的**存在层都为真**，但 BQP 门槛判决不同——存在层的真值不决定概率层的真值。 -/
theorem probability_layer_strictly_finer :
    SomeGood halfDevice ∧ SomeGood (ShorMinimal.ShorAll 1) ∧
      ProbAccept (Shor.successProb (ShorMinimal.ShorAll 1)) ∧
      ¬ ProbAccept (Shor.successProb halfDevice) := by
  refine ⟨halfDevice_someGood, ⟨0, ShorMinimal.ShorAll_good 0⟩, ?_, halfDevice_rejected⟩
  unfold ProbAccept
  rw [ShorMinimal.successProb_shorAll]
  norm_num

/-- `t` 次重复的 `halfDevice` 成功概率精确值：`1 - (1/2)^t`（引用 `successProb_repeat`）。 -/
theorem halfDevice_repeat_prob (t : Nat) :
    Shor.successProb (BQPClass.repeatChoice halfDevice t) =
      1 - BQPClass.errProb (1 / 2) t := by
  rw [BQPClass.successProb_repeat, halfDevice_prob]

/-- **第 4 级（重复改变概率层判决，不改变"一次选择"结构）**：`halfDevice` 单次成功率
`1/2` 在 BQP 门槛（`2/3`）下不通过；重复 `2` 次后成功率 `1 - (1/2)^2 = 3/4 ≥ 2/3`，
在概率层通过。 -/
theorem amplified_halfDevice_passes :
    ProbAccept (Shor.successProb (BQPClass.repeatChoice halfDevice 2)) := by
  rw [halfDevice_repeat_prob]
  unfold ProbAccept BQPClass.errProb
  norm_num

/-! ### 存在层与概率层的不可等价性 -/

/-- "通过数据"：把一次计算的机器/起点/见证谓词与一次选择装置的成功概率绑在一起，
使"存在层通过"与"概率层通过"成为**同一载体上的两个谓词**，从而可以陈述二者的不可等价。 -/
structure PassData where
  /-- 计算机器 -/
  machine : QC.Machine
  /-- 初始格局 -/
  start : QC.Config
  /-- 见证谓词（存在层：有没有一条路径到达见证格局） -/
  witness : QC.Config → Prop
  /-- 一次选择装置的层数 -/
  n : Nat
  /-- 一次选择装置（概率层） -/
  device : Shor.ShorOneChoice n

/-- 存在层通过谓词。 -/
def NPPass (d : PassData) : Prop := ExistsAccept d.machine d.start d.witness

/-- 概率层通过谓词（BQP 门槛）。 -/
def BQPPass (d : PassData) : Prop := ProbAccept (Shor.successProb d.device)

/-- 见证"存在层真、概率层假"的通过数据。 -/
def npStyleData : PassData where
  machine := npMachine
  start := npStart
  witness := fun c => (c.tape 0).re = 1
  n := 1
  device := halfDevice

/-- 见证"概率层真、存在层假"的通过数据。 -/
def bqpStyleData : PassData where
  machine := npMachine
  start := npStart
  witness := fun _ => False
  n := 1
  device := ShorMinimal.ShorAll 1

/-- **第 4 级（两个谓词独立）**：存在层与概率层可以一真一假地独立取值——它们不是同一个
谓词，甚至不是彼此的简单函数。 -/
theorem semantics_independent :
    (∃ d : PassData, NPPass d ∧ ¬ BQPPass d) ∧
      (∃ d : PassData, BQPPass d ∧ ¬ NPPass d) := by
  constructor
  · exact ⟨npStyleData, np_style_exists_accept, halfDevice_rejected⟩
  · refine ⟨bqpStyleData, ?_, ?_⟩
    · unfold BQPPass bqpStyleData
      unfold ProbAccept
      rw [ShorMinimal.successProb_shorAll]
      norm_num
    · unfold NPPass bqpStyleData
      rintro ⟨c, _, hc⟩
      exact hc

/-- **第 4 级（不可等价）**：存在层通过谓词 `NPPass` 与概率层通过谓词 `BQPPass`
在任何统一的"通过数据"上都不等价——`npStyleData` 是反例。 -/
theorem semantics_not_equivalent :
    ¬ ∀ d : PassData, NPPass d ↔ BQPPass d := by
  intro h
  exact halfDevice_rejected ((h npStyleData).mp np_style_exists_accept)

/-- **第 4 级（`success_semantics_needed`）**：区分 NP 型与 BQP 型需要成功语义层。

机检内容（打包）：

1. 存在层谓词与概率层通过谓词**不可等价**（`semantics_not_equivalent`）；
2. 概率层有上界 `1`（`ShorMinimal.successProb_le_one`）；
3. 概率层在重复下按 `1 - (1-p)^t` 变化（`BQPClass.successProb_repeat`）——这一层信息
   完全不在 κ⃗ 里。 -/
theorem success_semantics_needed :
    (¬ ∀ d : PassData, NPPass d ↔ BQPPass d) ∧
      (∀ (n : Nat) (S : Shor.ShorOneChoice n), Shor.successProb S ≤ 1) ∧
      (∀ (n : Nat) (S : Shor.ShorOneChoice n) (t : Nat),
        Shor.successProb (BQPClass.repeatChoice S t) =
          1 - BQPClass.errProb (Shor.successProb S) t) :=
  ⟨semantics_not_equivalent, fun n S => ShorMinimal.successProb_le_one S,
    fun n S t => BQPClass.successProb_repeat S t⟩

/-! ## 公理审计

本文件没有 `sorry` / `admit` / 自造 `axiom` / `native_decide`。下面列出主要定理的
公理依赖。工程已有的 `RTrigger` / `RTwoIso` 层会带入 `Classical.choice`（来自 `ZMod 2`
的 `DecidableEq`），它是 Lean 核心标准公理之一，不是本文件引入的。 -/

#print axioms selection_implies_multiple
#print axioms multiple_implies_selection
#print axioms selection_iff_multiple
#print axioms branch_step_iff_selection
#print axioms selection_counted_by_kappa
#print axioms selection_forces_kappa_ge_one
#print axioms kappa_zero_iff_no_selection
#print axioms zero_kappa_no_selection_global
#print axioms np_style_kappa_one
#print axioms np_style_kappa_ge_one
#print axioms bqp_style_kappa_one
#print axioms bqp_style_kappa_ge_one
#print axioms bqp_style_global_kappa_one
#print axioms two_semantics_same_kappa
#print axioms halfDevice_prob
#print axioms halfDevice_rejected
#print axioms npWitness_next
#print axioms npWitness_re
#print axioms np_style_exists_accept
#print axioms bqp_style_exists_accept
#print axioms kappa_one_not_enough
#print axioms someGood_iff_pos_prob
#print axioms probability_layer_strictly_finer
#print axioms halfDevice_repeat_prob
#print axioms amplified_halfDevice_passes
#print axioms semantics_independent
#print axioms semantics_not_equivalent
#print axioms success_semantics_needed

end SelectionNondet
end QC
