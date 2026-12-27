/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaRelative
import QC.CBTMPoly

/-!
# QC：P 的单一刻画——确定性 ⟺ 相对 κ ≤ 0

## 动机：把两个机检刻画合并成一个

P 在 ACC₀-CBTM 框架内原先由两个彼此独立的谓词共同刻画：

* `CBTMPoly.DeterministicFrom M c₀`：从 `c₀` **可达**的每个格局至多一个后继（"确定性"）；
* `CBTMPoly.PolyTimeOnInput M c₀ n`：存在多项式 `p`，使从 `c₀` 出发的**每条** run 的
  长度都不超过 `p n`（"多项式时间"）。

而 `KappaRelative.KappaLeFrom M c₀ 0` 是选择层数向量 `κ⃗` **相对初始格局** `c₀` 的 0 层界：
从 `c₀` 出发的**每一条** run 的分支步数都不超过 0。本文件机检这两件事的**完全等价**：

> `CBTMPoly.DeterministicFrom M c₀ ↔ KappaRelative.KappaLeFrom M c₀ 0`。

于是 "$\mathbf P$ 的框架内刻画 = 多项式时间界 ∧ 相对 $\vec\kappa(M,c_0)=0$"：

> `CBTMPoly.IsP_CBTM M c₀ n ↔
>    CBTMPoly.PolyTimeOnInput M c₀ n ∧ KappaRelative.KappaLeFrom M c₀ 0`

也就是说，P 定义的"确定性"那一半可以**只用 κ 表达**，且与 κ 刻画完全等价：P 的刻画
不再需要"确定性"这个额外谓词，而是"多项式时间界 ∧ 相对 $\vec\kappa(M,c_0)=0$"。

## 诚实标注（第 3 级）

* **相对形式非空**：`relative_zero_not_empty`（引用
  `KappaRelative.kappaLeFrom_zero_nonempty`）——存在 `M, c₀` 使
  `KappaLeFrom M c₀ 0`；于是"多项式时间 ∧ 相对 κ = 0"不是空刻画。
* **全局形式为空**：`global_zero_empty`（引用 `KappaEncoding.not_kappaLe_zero`）——
  在 ACC₀-CBTM 的四条公理下，对**任何**机器都有 `¬ Kappa.KappaLe M 0`：`Machine.trigger`
  是**全局**公理（读到虚部 `1` 必须分裂为两个相异后继），而带可以任意含 token，故任何
  机器都存在被迫分裂的格局。因此 P 的刻画**必须**用相对 κ，而不能用全局 `κ⃗ ≤ 0`。

**结论**：$\mathbf P$ 的框架内刻画 = 多项式时间界 ∧ 相对 $\vec\kappa(M,c_0)=0$；
全局 $\vec\kappa\le0$ 为空，相对形式非空。

## 内容与分级

**第 1 级（核心等价）**
* `deterministicFrom_of_kappaLeFrom_zero`：(←) 相对 κ ≤ 0 ⟹ 确定性；
* `runsExact_branch_zero_of_deterministic`：(→) 的加强归纳——确定性机器从 `c₀` 出发的
  一切精确计数 run 的分支数都是 0；
* `kappaLeFrom_zero_of_deterministic`：(→) 确定性 ⟹ 相对 κ ≤ 0；
* `deterministicFrom_iff_kappaLeFrom_zero`：**核心等价**（双向合成）。

**第 2 级（P 的单一刻画）**
* `isP_CBTM_iff`：`IsP_CBTM M c₀ n ↔ PolyTimeOnInput M c₀ n ∧ KappaLeFrom M c₀ 0`。

**第 3 级（推论与诚实标注）**
* `P_CBTM_deterministic` / `P_CBTM_polyTime`：P 类的两个分量；
* `P_characterization`：三条等价形式并列的总结定理（含第 2 级）；
* `relative_zero_not_empty`：相对 κ = 0 的形式**非空**；
* `global_zero_empty`：全局 κ ≤ 0 的形式**为空**；
* `P_CBTM_nonempty`：`∃ M c₀, IsP_CBTM M c₀ 0`。

## 证明思路

* (←) 用 `KappaRelative.kappaLeFrom_zero_iff` 把 0 层界展开成"每个可达格局的每一步都
  quiet"，再对两个后继用 `Machine.quiet` 公理得相等。
* (→) 对 `KappaRelative.RunsExact` 归纳，动机加强为 `Reach M.next c₀ c → n ≤ 0`：
  `refl` 平凡；`quiet` 用 `Reach.tail` 把可达性传给后继再套归纳假设；`branch` 情形由
  "起点 `c` 可达 + `BranchStep`（读到虚部 `1`）+ `Machine.trigger`（两个相异后继）+
  `DeterministicFrom`" 导出矛盾。

## 实现说明

* 只依赖 `QC.KappaRelative` 与 `QC.CBTMPoly`；不引入新公理，不使用 `sorry`/`admit`/
  `native_decide`（编译期 `decide` 只做 Bool 判定，见 `KappaRelative` 中的用法）；
* 文件末尾 `#print axioms` 给出全部主定理的公理审计。
-/

set_option autoImplicit false

namespace QC
namespace PChar

/-! ## 第 1 级：核心等价 -/

/-- **第 1 级（←）**：相对 κ ≤ 0 蕴含确定性。

0 层界经 `KappaRelative.kappaLeFrom_zero_iff` 展开为"从 `c₀` 可达的每个格局的每一步都
读到虚部 `0`"；对可达格局 `c` 的两个后继用 `Machine.quiet` 公理得它们相等。 -/
theorem deterministicFrom_of_kappaLeFrom_zero {M : Machine} {c₀ : Config}
    (hk : KappaRelative.KappaLeFrom M c₀ 0) : CBTMPoly.DeterministicFrom M c₀ := by
  intro c hreach c₁ c₂ h₁ h₂
  have hf : (Read c).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M c₀).mp hk c hreach c₁ h₁
  exact M.quiet c hf c₁ c₂ h₁ h₂

/-- **第 1 级（→，加强归纳）**：确定性机器从 `c₀` 出发的一切精确计数 run 的分支数都是 0。

证明对 `KappaRelative.RunsExact` 归纳，动机加强为"run 的起点 `c` 从 `c₀` 可达"：

* `refl`：`0 ≤ 0`；
* `quiet`：quiet 步保持可达性（`Reach.tail`），对后继 run 套归纳假设；
* `branch`：run 的起点 `c` 从 `c₀` 可达且读到虚部 `1`，`Machine.trigger` 给出两个相异
  后继，与 `DeterministicFrom` 在可达格局上的后继唯一性矛盾。 -/
theorem runsExact_branch_zero_of_deterministic {M : Machine} {c₀ : Config}
    (hdet : CBTMPoly.DeterministicFrom M c₀) :
    ∀ (c : Config) (n : Nat) (c' : Config),
      KappaRelative.RunsExact M c n c' → Reach M.next c₀ c → n ≤ 0 := by
  intro c n c' hrun
  induction hrun with
  | refl c => intro _; exact Nat.zero_le 0
  | quiet hstep _ ih =>
      intro hreach
      exact ih (Reach.tail hreach hstep.1)
  | branch hstep _ _ =>
      intro hreach
      obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := M.trigger _ hstep.2
      exact absurd (hdet _ hreach c₁ c₂ h₁ h₂) hne

/-- **第 1 级（→）**：确定性蕴含相对 κ ≤ 0。

对从 `c₀` 出发的任一精确计数 run 应用加强归纳（起点取 `c₀`，`Reach.refl` 平凡可达）。 -/
theorem kappaLeFrom_zero_of_deterministic {M : Machine} {c₀ : Config}
    (hdet : CBTMPoly.DeterministicFrom M c₀) : KappaRelative.KappaLeFrom M c₀ 0 := by
  intro c n hrun
  exact runsExact_branch_zero_of_deterministic (M := M) (c₀ := c₀) hdet c₀ n c hrun
    (Reach.refl c₀)

/-- **第 1 级（核心等价）**：确定性 ⟺ 相对 κ ≤ 0。

`CBTMPoly.DeterministicFrom M c₀`（从 `c₀` 可达的每个格局至多一个后继）与
`KappaRelative.KappaLeFrom M c₀ 0`（从 `c₀` 出发的每条 run 的分支步数都不超过 0）
在 ACC₀-CBTM 四公理下完全等价。 -/
theorem deterministicFrom_iff_kappaLeFrom_zero (M : Machine) (c₀ : Config) :
    CBTMPoly.DeterministicFrom M c₀ ↔ KappaRelative.KappaLeFrom M c₀ 0 :=
  ⟨kappaLeFrom_zero_of_deterministic, deterministicFrom_of_kappaLeFrom_zero⟩

/-! ## 第 2 级：P 的单一刻画 -/

/-- **第 2 级（P 的单一 κ 刻画）**：`IsP_CBTM M c₀ n`（"多项式时间 + 确定性"）当且仅当
"多项式时间界 ∧ 相对 κ ≤ 0"。

即 P 的框架内刻画只需 `KappaLeFrom M c₀ 0` 来承担"确定性"那一半，不再需要额外的
`DeterministicFrom` 谓词。证明为 `IsP_CBTM` 的定义展开加第 1 级核心等价。 -/
theorem isP_CBTM_iff (M : Machine) (c₀ : Config) (n : Nat) :
    CBTMPoly.IsP_CBTM M c₀ n ↔
      CBTMPoly.PolyTimeOnInput M c₀ n ∧ KappaRelative.KappaLeFrom M c₀ 0 := by
  have h := deterministicFrom_iff_kappaLeFrom_zero M c₀
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp, h.mp hd⟩
  · rintro ⟨hp, hk⟩
    exact ⟨hp, h.mpr hk⟩

/-! ## 第 3 级：推论与诚实标注 -/

/-- **第 3 级（P 的确定性分量）**：`P_CBTM`（即 `IsP_CBTM`）蕴含确定性。 -/
theorem P_CBTM_deterministic {M : Machine} {c₀ : Config} {n : Nat}
    (h : CBTMPoly.IsP_CBTM M c₀ n) : CBTMPoly.DeterministicFrom M c₀ :=
  CBTMPoly.isP_CBTM_deterministic h

/-- **第 3 级（P 的多项式时间分量）**：`P_CBTM`（即 `IsP_CBTM`）蕴含多项式时间界。 -/
theorem P_CBTM_polyTime {M : Machine} {c₀ : Config} {n : Nat}
    (h : CBTMPoly.IsP_CBTM M c₀ n) : CBTMPoly.PolyTimeOnInput M c₀ n :=
  CBTMPoly.isP_CBTM_polyTime h

/-- **第 3 级（P 刻画的总结定理）**：P 的框架内刻画有三条互相等价的表述：

1. `IsP_CBTM M c₀ n`——即"多项式时间 + 确定性"（P 的原有定义，另见 `CBTMPoly.P_CBTM_iff`）；
2. "多项式时间界 ∧ 相对 κ = 0"（**第 2 级主定理**，本文件的核心结论）；
3. "多项式时间界 ∧ 确定性"与其 κ 形式的并列。

其中 1 ⟺ 2 就是 `isP_CBTM_iff`；2 ⟺ 3 由第 1 级核心等价逐分量给出。 -/
theorem P_characterization (M : Machine) (c₀ : Config) (n : Nat) :
    (CBTMPoly.IsP_CBTM M c₀ n ↔
        CBTMPoly.PolyTimeOnInput M c₀ n ∧ KappaRelative.KappaLeFrom M c₀ 0) ∧
      (CBTMPoly.IsP_CBTM M c₀ n ↔
        CBTMPoly.PolyTimeOnInput M c₀ n ∧ CBTMPoly.DeterministicFrom M c₀) ∧
      (CBTMPoly.PolyTimeOnInput M c₀ n ∧ CBTMPoly.DeterministicFrom M c₀ ↔
        CBTMPoly.PolyTimeOnInput M c₀ n ∧ KappaRelative.KappaLeFrom M c₀ 0) := by
  have h := deterministicFrom_iff_kappaLeFrom_zero M c₀
  refine ⟨isP_CBTM_iff M c₀ n, CBTMPoly.P_CBTM_iff, ?_⟩
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨hp, h.mp hd⟩
  · rintro ⟨hp, hk⟩
    exact ⟨hp, h.mpr hk⟩

/-- **第 3 级（诚实标注：相对形式非空）**：存在机器与初始格局使相对 κ ≤ 0。

引用 `KappaRelative.kappaLeFrom_zero_nonempty`（在 `KappaEncoding.encodingMachine` 的
`e2Cfg` 纯数据初始格局上 0 层界成立）。因此"多项式时间 ∧ 相对 κ = 0"的 P 刻画不是空的。 -/
theorem relative_zero_not_empty :
    ∃ (M : Machine) (c₀ : Config), KappaRelative.KappaLeFrom M c₀ 0 :=
  KappaRelative.kappaLeFrom_zero_nonempty

/-- **第 3 级（诚实标注：全局形式为空）**：在 ACC₀-CBTM 的公理下，**任何**机器的全局
`κ ≤ 0` 都不成立。

引用 `KappaEncoding.not_kappaLe_zero`：`Machine.trigger` 是全局公理（读到虚部 `1` 必须分裂），
而带可以任意含 token，故每台机器都有被迫分裂的格局。这正是 P 的刻画**必须**使用相对
κ（而不是全局 `κ⃗ ≤ 0`）的原因。 -/
theorem global_zero_empty : ∀ M : Machine, ¬ Kappa.KappaLe M 0 :=
  KappaEncoding.not_kappaLe_zero

/-- **第 3 级（非空性）**：`IsP_CBTM` 在 `n = 0` 时可满足。

引用 `CBTMPoly.isP_CBTM_nonempty`：`haltMachine` 在 `haltCfg` 上读到虚部 `0`、立即停机，
故零步内停机且确定性。 -/
theorem P_CBTM_nonempty : ∃ (M : Machine) (c₀ : Config), CBTMPoly.IsP_CBTM M c₀ 0 :=
  CBTMPoly.isP_CBTM_nonempty 0

/-! ## 公理审计 -/

#print axioms deterministicFrom_of_kappaLeFrom_zero
#print axioms runsExact_branch_zero_of_deterministic
#print axioms kappaLeFrom_zero_of_deterministic
#print axioms deterministicFrom_iff_kappaLeFrom_zero
#print axioms isP_CBTM_iff
#print axioms P_CBTM_deterministic
#print axioms P_CBTM_polyTime
#print axioms P_characterization
#print axioms relative_zero_not_empty
#print axioms global_zero_empty
#print axioms P_CBTM_nonempty

end PChar
end QC
