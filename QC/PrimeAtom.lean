/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import QC.AlphaBridge
import QC.KappaEncoding
import QC.KappaMeta
import QC.KappaRelative
import QC.PTime
import QC.ShorKappa
import QC.TokenChoice

/-!
# QC：素数作为原子语句，以及"素数只能通过选择操作产生"（`QC.PrimeAtom`）

本文件形式化如下提议，并把**选择**（generation）与**验证**（verification，AKS 所覆盖的
那一层）严格分开：

> 素数是**原子语句**；素数只能通过**选择**操作产生，验证只能检查已经被选出的候选。

## 提议的三层

* **原子层（模型公理）**：`PrimeAtomModel.atom : ℕ → Prop` 是结构的**参数**，不是定义。
  本文件**不**把 `atom` 定义为 `Nat.Prime`；只给出一个标准实例 `standardModel`
  （`atom := Nat.Prime`、`sel := Nat.nth Nat.Prime`）以及一个备选实例 `evenModel`。
  `atom_independent` 机检"原子谓词不被结构公理所决定"，即原子化是**模型参数/公理**。
* **选择层（generation）**：`PrimeAtomModel.sel : ℕ → ℕ` 从原子集中逐个选出元素：
  所选必原子（`sel_prime`）、选择单射（`sel_injective`）、每个原子都能被选出
  （`sel_surjective`）。由此 `atom p ↔ ∃ i, sel i = p`（`atom_iff_mem_range`）：
  **原子集恰是选择操作的值域**，且每个原子的选择下标唯一（`sel_index_unique`）。
* **验证层（deterministic verification）**：`Verifier.verify : ℕ → ℕ → Bool` 是确定性的
  布尔函数，外加一个显式携带的多项式时间假设字段 `polyTime : Prop`（AKS 对应物）。
  选择问题 `SelectionProblem` 把语言定义为"存在一次选择使验证通过"。

## 分级机检内容

**第 1 级（原子谓词与选择操作）**
* `PrimeAtomModel`：原子谓词 + 选择操作 + 三条选择公理；
* `standardModel`：以 `Nat.Prime` 为原子谓词、`Nat.nth Nat.Prime`（第 `i` 个素数）为选择
  操作的实例。三条公理分别来自本工程所用 Mathlib 版本的
  `Nat.nth_mem_of_infinite Nat.infinite_setOf_prime`、`Nat.nth_injective
  Nat.infinite_setOf_prime`、`Nat.subset_range_nth`；
* `model_nonempty`、`atom_independent`（`evenModel`：原子 = 偶数，同样满足全部公理）、
  `atom_not_unique`。

**第 2 级（验证层与选择层分离）**
* `Verifier` / `SelectionProblem` 结构；
* `verification_computes`：验证是纯计算——单值、只依赖被验证的数值 `(N,p)`，与"哪个模型、
  哪个选择下标选出了它"无关；
* `selection_necessary`（条件形式，任务所要求的最强可证版本）：若验证通过蕴含整除 `N`，
  则任何由选择定义的接受都必有一个**被选出的原子见证**：存在下标 `i`，使 `sel i` 验证
  通过、是原子（由 `sel_prime` 自动）、且整除 `N`；
* 具体实例：`factorSelection` / `factorSelection_witness` / `factorSelection_accepts_iff`
  / `factorSelection_rejects_prime`（选择层决定"是否有非平凡因子"，素数输入没有因子，
  故被拒绝——选择层找到的是复合性见证）。

**第 3 级（选择机器的 κ⃗）**
* `SelMachine`（复用 `QC.Machine`，即 `ShorKappa.oneMachine`）与选择点 `SelCfg`；
* `primeSelTape` / `primeSelCfg`：素数选择点——读写头处的 token（`im = true`）携带被
  选出的素数 `sel i`；
* `prime_selection_kappa_eq_one`：素数选择点读到 token，且 κ⃗ = 1（全局版与相对版），
  即"一次选择 + 确定性后处理"；`sel_postprocessing_kappa_zero`：一次选择之后全带无 token、
  相对 κ = 0；
* `no_global_zero_kappa`：**全局** `KappaLe M 0` 在 ACC₀-CBTM 下不可满足（引用
  `KappaEncoding.not_kappaLe_zero`），故本文件的"κ = 0"一律取**相对形式**
  `KappaRelative.KappaLeFrom M c₀ 0`——这是现有公理下唯一可用的 0 层表述；
* `token_preserved_of_kappa_zero`：κ = 0 的机器在 token 格位上**逐位不变**；
* `no_zero_selection_prime`：κ = 0 的机器**不能产生输入中不存在的素数**——任何"发出"的
  素数原子 token 都必须在输入中同一位置已经存在（同值 token）；从经典输入（无 token）
  出发时，token 根本不会出现（`no_zero_selection_prime_of_classical`）；
* 与 `TokenChoice` 的接口：`selection_point_on_tape`（选择点在带上，`appendToken_token_iff`）、
  `selection_bridge`（`bridge_closes_encoding_gap`）。

**第 4 级（与 α 的对应）**
* `AtomAlphaCorrespondence` / `atom_alpha_correspondence`（结构非空，逐条机检）：
  (i) 原子 ⇔ 可编码为 `im = true` 的 token；(ii) 发出的 token 必承载原子；
  (iii) 选择 ⇔ `trigger` 分支（读到 token 必分裂为两个相异后继，读到经典位后继唯一）；
  (iv) 验证 ⇔ 确定性后处理（一次选择后全带虚部为零、相对 κ = 0）；
* `primes_are_selection_image`：标准模型的选择值域恰是全体素数——素数原子给出了 α 的
  **算术实例**（α 的 token ⇔ 一个可被选出的素数）。

**第 5 级（诚实边界）**
* `aksVerifier`：只验证**单一候选**（`p = N ∧ Nat.Prime p`），不搜索、不选择；
* `aksSelection` / `aksSelection_accepts_iff` / `aksSelection_decides_primes`：选择层
  （标准素数模型）加 AKS 验证层，由选择定义的语言恰是素数集——这是**并置**，不是
  P 成员性证明（选择操作 `sel` 是未计复杂度的模型参数，见下）；
* `aks_verifies_only`：验证层是确定性的、与选择历史无关；原子层由选择枚举给出；
  验证层可以接受非原子候选（原子性来自模型公理，不来自验证）；
* 形式化引用的诚实边界（正文）：AKS 覆盖的是"验证单一候选"，不是"选择"；原子化是模型
  公理；语言是否 ∈ P 是公开问题（`TokenChoice.lower_bound_is_open`、
  `KappaMeta.kappa_lower_bound_cannot_imply_P_membership`）；κ ≥ 1 不推出分离
  （`KappaEncoding.encoding_relativity`）。

## 关于任务提示中引理名的说明（#check 后的修正）

任务提示要求用 `Nat.prime_nth`、`Nat.nth_mem_range`、`Nat.exists_nth_eq`。在本工程所用
Mathlib（Lean v4.32.2 对应版本）中这三个常量**不存在**；经 `#check` 找到并改用：
`Nat.nth_mem_of_infinite`、`Nat.nth_injective`、`Nat.subset_range_nth`
（另有 `Nat.range_nth_of_infinite`）。这是事实性修正，不影响形式化内容。

## 设计说明（家规）

* 不用 `axiom` / `sorry` / `admit` / `native_decide`；"未解释的原子谓词"由结构的**字段**
  `atom` 承载（而不是 `axiom AtomPrime`），因此它是模型参数、可被实例化为任意满足公理的
  谓词——`atom_independent` 正是这一点的机检形式；
* 只新增本文件；不修改 `lakefile.toml` / `QC.lean` / `Main.lean`；不 commit；
* 文件末尾 `#print axioms` 给出审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unnecessarySimpa false

namespace QC
namespace PrimeAtom

/-! ## 第 1 级：原子谓词与选择操作 -/

/-- **第 1 级：素数原子模型**。

`atom` 是**未解释的原子谓词**（模型公理/参数），`sel` 是选择操作：第 `i` 次选择选出
`sel i`。三条选择公理刻画"选择只产生原子、选择不重复、每个原子终会被选出"。 -/
structure PrimeAtomModel where
  /-- 原子谓词（模型参数：本文件不把它定义为 `Nat.Prime`） -/
  atom : ℕ → Prop
  /-- 选择操作：`sel i` 是第 `i` 次选择的结果 -/
  sel : ℕ → ℕ
  /-- 选择只产生原子 -/
  sel_prime : ∀ i, atom (sel i)
  /-- 选择是单射：不同选择选出不同原子 -/
  sel_injective : Function.Injective sel
  /-- 每个原子都能被某次选择选出 -/
  sel_surjective : ∀ p, atom p → ∃ i, sel i = p

namespace PrimeAtomModel

variable {M : PrimeAtomModel}

/-- 原子的选择刻画：`atom p ↔ ∃ i, sel i = p`——原子集恰是选择操作的值域。 -/
theorem atom_iff_mem_range (p : ℕ) : M.atom p ↔ ∃ i, M.sel i = p :=
  ⟨fun hp => M.sel_surjective p hp, fun ⟨i, hi⟩ => hi ▸ M.sel_prime i⟩

/-- 每个原子的选择下标**唯一**（存在性来自 `sel_surjective`，唯一性来自 `sel_injective`）。 -/
theorem sel_index_unique (p : ℕ) (hp : M.atom p) : ∃! i, M.sel i = p := by
  obtain ⟨i, hi⟩ := M.sel_surjective p hp
  exact ⟨i, hi, fun j hj => M.sel_injective (hj.trans hi.symm)⟩

end PrimeAtomModel

/-- **`standardModel`**：以 `Nat.Prime` 为原子谓词、以第 `i` 个素数 `Nat.nth Nat.Prime i`
为选择操作的模型实例（第 1 级要求的四条公理的实例化）。

三条选择公理来自 Mathlib：`Nat.nth_mem_of_infinite Nat.infinite_setOf_prime`（第 `i` 个
素数是素数）、`Nat.nth_injective Nat.infinite_setOf_prime`（`i ↦ 第 i 个素数` 单射）、
`Nat.subset_range_nth`（每个素数都是某个 `Nat.nth Nat.Prime i`）。

注意：任务提示中的 `Nat.prime_nth` / `Nat.nth_mem_range` / `Nat.exists_nth_eq` 在本工程
所用 Mathlib 版本中不存在（见文件头说明）。 -/
noncomputable def standardModel : PrimeAtomModel where
  atom := Nat.Prime
  sel := Nat.nth Nat.Prime
  sel_prime := fun i => Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
  sel_injective := Nat.nth_injective Nat.infinite_setOf_prime
  sel_surjective := fun _p hp => Nat.subset_range_nth (p := Nat.Prime) hp

/-- 标准模型的原子谓词就是 `Nat.Prime`：`standardModel` 是一个**实例**，不是原子性的定义。 -/
theorem standardModel_atom : standardModel.atom = Nat.Prime := rfl

/-- 标准模型的选择就是"第 `i` 个素数"。 -/
theorem standardModel_sel (i : ℕ) : standardModel.sel i = Nat.nth Nat.Prime i := rfl

/-- **`model_nonempty`**：模型类型非空——标准素数模型就是它的一个实例。 -/
theorem model_nonempty : Nonempty PrimeAtomModel := ⟨standardModel⟩

/-- 备选模型的原子谓词：`n` 是偶数（`∃ k, n = 2 * k`）。 -/
def IsEvenAtom (n : ℕ) : Prop := ∃ k, n = 2 * k

/-- **备选模型**：原子谓词取"偶数"、选择取 `i ↦ 2 * i`。它同样满足 `PrimeAtomModel` 的
全部四条公理，故 `atom` 不是被结构决定的谓词，而是**模型参数**。 -/
def evenModel : PrimeAtomModel where
  atom := IsEvenAtom
  sel := fun i => 2 * i
  sel_prime := fun i => ⟨i, rfl⟩
  sel_injective := by
    intro i j h
    exact Nat.mul_left_cancel (by decide : 0 < 2) h
  sel_surjective := by
    intro p hp
    obtain ⟨k, hk⟩ := hp
    exact ⟨k, hk.symm⟩

/-- **`atom_independent`**：`atom` 是**模型参数**，不是定义——存在一个模型，其原子谓词在
`0` 处为真，而标准模型的原子谓词在 `0` 处为假。故 `PrimeAtomModel` 的四条字段并不决定
原子谓词；把"素数"作为原子必须作为**模型公理**引入（本文件的标准模型只是它的一个实例）。 -/
theorem atom_independent :
    ∃ (M : PrimeAtomModel) (n : ℕ), M.atom n ∧ ¬ standardModel.atom n :=
  ⟨evenModel, 0, ⟨0, rfl⟩, fun h => Nat.Prime.ne_zero h rfl⟩

/-- 两个模型的原子谓词不同（作为函数）——`atom_independent` 的函数相等版本。 -/
theorem atom_not_unique : evenModel.atom ≠ standardModel.atom := by
  intro h
  have h0 : evenModel.atom 0 := ⟨0, rfl⟩
  rw [h] at h0
  exact Nat.Prime.ne_zero h0 rfl

/-! ## 第 2 级：验证层与选择层分离 -/

/-- **第 2 级：验证层**。`verify : ℕ → ℕ → Bool` 是确定性布尔函数（验证单一候选）；
`polyTime : Prop` 是**显式携带的多项式时间假设**（AKS 对应物：AKS 定理的内容正是把该
字段填成真正的多项式时间界；本文件不形式化 AKS 算法本身，见第 5 级诚实边界）。 -/
structure Verifier where
  /-- 验证算法：`verify N p` 检查候选 `p` 是否通过输入 `N` 的验证条件 -/
  verify : ℕ → ℕ → Bool
  /-- 显式假设：验证算法是多项式时间的（AKS 定理填这个字段） -/
  polyTime : Prop := True

namespace Verifier

/-- 验证通过：`verify N p = true`。 -/
def Accepts (V : Verifier) (N p : ℕ) : Prop := V.verify N p = true

/-- 验证结果是**单值**的：每个输入对给出唯一的 Bool 结果（确定性）。 -/
theorem verify_deterministic (V : Verifier) (N p : ℕ) : ∃! b : Bool, b = V.verify N p :=
  ⟨V.verify N p, rfl, fun _ hb => hb⟩

end Verifier

/-- 非平凡因子：`p` 整除 `N` 且 `p` 既不是 `1` 也不是 `N`。 -/
def IsNontrivialFactor (N p : ℕ) : Prop := p ∣ N ∧ p ≠ 1 ∧ p ≠ N

/-- 因子验证器：确定性的整除检查（`Nat` 的除法/取模判定是多项式时间的）。 -/
def factorVerifier : Verifier where
  verify := fun N p => decide (p ∣ N) && decide (p ≠ 1) && decide (p ≠ N)
  polyTime := True

/-- 因子验证器接受当且仅当 `p` 是 `N` 的非平凡因子。 -/
theorem factorVerifier_accepts_iff (N p : ℕ) :
    factorVerifier.Accepts N p ↔ IsNontrivialFactor N p := by
  unfold Verifier.Accepts IsNontrivialFactor factorVerifier
  simp [and_assoc]

/-- 因子验证器携带的多项式时间假设（取 `True`：本文件不分析它的真实复杂度）。 -/
theorem factorVerifier_polyTime : factorVerifier.polyTime := trivial

/-- **第 2 级：选择问题**。`decidesBySelection N` 表示"存在**一次**选择使验证通过"：
选择层贡献见证 `sel i`，验证层检查它。字段 `spec` 就是这个定义方程。 -/
structure SelectionProblem where
  /-- 原子模型（选择层） -/
  atom : PrimeAtomModel
  /-- 验证器（验证层） -/
  V : Verifier
  /-- 由选择定义的判定谓词 -/
  decidesBySelection : ℕ → Prop
  /-- 定义方程：接受 ⇔ 存在一次选择使验证通过 -/
  spec : ∀ N, decidesBySelection N ↔ ∃ i, V.verify N (atom.sel i) = true

/-- 具体实例：标准素数模型 + 因子验证器。 -/
noncomputable def factorSelection : SelectionProblem where
  atom := standardModel
  V := factorVerifier
  decidesBySelection := fun N => ∃ i, factorVerifier.verify N (standardModel.sel i) = true
  spec := fun _ => Iff.rfl

/-- **`verification_computes`**：验证层是**纯计算**，不含选择——
(1) 结果是单值 Bool；(2) 接受谓词就是该 Bool 的取值；(3) 验证结果只依赖被验证的数值，
与"哪个模型、哪个选择下标选出了它"无关。 -/
theorem verification_computes (V : Verifier) (N : ℕ) :
    (∀ p, ∃! b : Bool, b = V.verify N p) ∧
      (∀ p, V.Accepts N p ↔ V.verify N p = true) ∧
      (∀ (M₁ M₂ : PrimeAtomModel) (i j : ℕ), M₁.sel i = M₂.sel j →
        (V.Accepts N (M₁.sel i) ↔ V.Accepts N (M₂.sel j))) := by
  refine ⟨fun p => V.verify_deterministic N p, fun p => Iff.rfl, ?_⟩
  intro M₁ M₂ i j h
  rw [h]

/-- **`selection_necessary`（选择见证，条件形式）**：若验证对候选可靠（通过则整除 `N`），
则任何"由选择定义"的接受都**必须**有一个选择见证：存在下标 `i`，使 `sel i` 验证通过、
是原子（由 `sel_prime` 自动）、且整除 `N`。

注：任务原文的假设是 `verify N p = true → atom p ∧ p ∣ N`；这里只需 `→ p ∣ N`——
因为 `atom (sel i)` 由 `sel_prime` 自动成立，所以这是**更强**（假设更弱、结论相同）的版本。 -/
theorem selection_necessary {P : SelectionProblem}
    (hsound : ∀ N p, P.V.verify N p = true → p ∣ N)
    (N : ℕ) (hN : P.decidesBySelection N) :
    ∃ i : ℕ, P.V.verify N (P.atom.sel i) = true ∧
      P.atom.atom (P.atom.sel i) ∧ P.atom.sel i ∣ N := by
  obtain ⟨i, hi⟩ := (P.spec N).mp hN
  exact ⟨i, hi, P.atom.sel_prime i, hsound N (P.atom.sel i) hi⟩

/-- **具体见证（因子验证器）**：`factorSelection` 的接受必有一个"被选出的素数整除 `N`"
的见证。 -/
theorem factorSelection_witness {N : ℕ} (hN : factorSelection.decidesBySelection N) :
    ∃ i : ℕ, factorVerifier.verify N (standardModel.sel i) = true ∧
      Nat.Prime (standardModel.sel i) ∧ standardModel.sel i ∣ N :=
  selection_necessary (P := factorSelection)
    (fun N' p hp => ((factorVerifier_accepts_iff N' p).mp hp).1) N hN

/-- **`factorSelection` 的接受刻画**：接受 ⇔ 存在素数 `p` 是 `N` 的非平凡因子。 -/
theorem factorSelection_accepts_iff (N : ℕ) :
    factorSelection.decidesBySelection N ↔
      ∃ p, Nat.Prime p ∧ IsNontrivialFactor N p := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨standardModel.sel i, standardModel.sel_prime i,
      (factorVerifier_accepts_iff N (standardModel.sel i)).mp hi⟩
  · rintro ⟨p, hp, hfac⟩
    obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
    refine ⟨i, ?_⟩
    show factorVerifier.verify N (standardModel.sel i) = true
    rw [show standardModel.sel i = p from hi]
    exact (factorVerifier_accepts_iff N p).mpr hfac

/-- 素数输入在因子选择问题中被拒绝：素数没有非平凡因子，选择层找不到见证。 -/
theorem factorSelection_rejects_prime {N : ℕ} (hN : Nat.Prime N) :
    ¬ factorSelection.decidesBySelection N := by
  intro h
  obtain ⟨p, hp, hfac⟩ := (factorSelection_accepts_iff N).mp h
  have hNp : N = p := (hN.dvd_iff_eq hfac.2.1).mp hfac.1
  exact hfac.2.2 hNp.symm

/-! ## 第 3 级：选择机器的 κ⃗ -/

/-- **素数选择点**：`primeSelTape M i` 在 `0` 号格位放一个虚部 `im = true` 的 token，其实部
编码被选出的素数 `sel i`；其余格位是经典空白。 -/
def primeSelTape (M : PrimeAtomModel) (i : ℕ) : QC.Tape :=
  fun n => if n = 0 then (⟨(M.sel i : ℚ), true⟩ : QC.Symbol) else ⟨(0 : ℚ), false⟩

/-- 素数选择点的格局：读写头在 `0` 号格位，控制状态 `0`。 -/
def primeSelCfg (M : PrimeAtomModel) (i : ℕ) : QC.Config := ⟨primeSelTape M i, 0, 0⟩

/-- 素数选择点在 `0` 号格位的符号。 -/
theorem primeSelTape_zero (M : PrimeAtomModel) (i : ℕ) :
    primeSelTape M i 0 = (⟨(M.sel i : ℚ), true⟩ : QC.Symbol) := by
  simp [primeSelTape]

/-- 素数选择点在 `0` 号格位的实部就是 `sel i`。 -/
theorem primeSelTape_zero_re (M : PrimeAtomModel) (i : ℕ) :
    (primeSelTape M i 0).re = (M.sel i : ℚ) := rfl

/-- 素数选择点在 `0` 号格位的虚部为 `true`：这是一个 token（选择点）。 -/
theorem primeSelTape_zero_im (M : PrimeAtomModel) (i : ℕ) :
    (primeSelTape M i 0).im = true := by
  simp [primeSelTape]

/-- 素数选择点格局读到 token（`im = true`）。 -/
theorem primeSelCfg_read_im (M : PrimeAtomModel) (i : ℕ) :
    (QC.Read (primeSelCfg M i)).im = true :=
  primeSelTape_zero_im M i

/-- **第 3 级：选择机器**。复用 `QC.Machine` 结构（即 `ShorKappa.oneMachine`）：
初始格局 `SelCfg` 的读写头处是虚部 `true` 的 token（**一次选择点**）；读到 token 时按
`trigger` 公理分裂为两个相异后继（选择发生），读到经典位时后继唯一（确定性后处理）。 -/
def SelMachine : QC.Machine := ShorKappa.oneMachine

/-- 选择机器的初始格局（一次选择点）。 -/
def SelCfg : QC.Config := ShorKappa.oneCfg

/-- 选择机器的 κ⃗ 恰为 1（全局形式，引用 `ShorKappa.one_kappa_eq_one`）。 -/
theorem selMachine_global_kappa :
    Kappa.KappaLe SelMachine 1 ∧ ¬ Kappa.KappaLe SelMachine 0 :=
  ShorKappa.one_kappa_eq_one

/-- **`prime_selection_kappa_eq_one`**：存在机器在**一次选择**之后进入确定性验证/
后处理，且 κ⃗ = 1。三条并列结论：
1. 素数选择点 `primeSelCfg standardModel i` 读到 token（选择点存在）；
2. 选择机器 κ⃗ 恰为 1（全局，`ShorKappa.one_kappa_eq_one`）；
3. 从素数选择点出发的**相对** κ⃗ 恰为 1（`TokenChoice.oneMachine_relative_kappa_eq_one_of_token`）。 -/
theorem prime_selection_kappa_eq_one (i : ℕ) :
    (QC.Read (primeSelCfg standardModel i)).im = true ∧
      (Kappa.KappaLe SelMachine 1 ∧ ¬ Kappa.KappaLe SelMachine 0) ∧
      (KappaRelative.KappaLeFrom SelMachine (primeSelCfg standardModel i) 1 ∧
        ¬ KappaRelative.KappaLeFrom SelMachine (primeSelCfg standardModel i) 0) :=
  ⟨primeSelCfg_read_im standardModel i, ShorKappa.one_kappa_eq_one,
    TokenChoice.oneMachine_relative_kappa_eq_one_of_token _
      (primeSelCfg_read_im standardModel i)⟩

/-- **一次选择之后全确定性**：选择机器的初始格局走一步后，整条带虚部全为零（`NoImag`），
且从该后继出发的相对 κ = 0——此后一切步都是确定性步，不含任何选择（验证/后处理层）。 -/
theorem sel_postprocessing_kappa_zero {c' : QC.Config} (h : SelMachine.next SelCfg c') :
    QC.NoImag c'.tape ∧ KappaRelative.KappaLeFrom SelMachine c' 0 := by
  refine ⟨?_, ?_⟩
  · intro n
    exact ShorKappa.inv_of_oneCfg_next h n
  · exact TokenChoice.oneMachine_zero_of_read_false c' (ShorKappa.oneNext_read_false h)

/-- **相对 κ 是唯一可用的 0 层表述**（引用 `KappaEncoding.not_kappaLe_zero`）：在 ACC₀-CBTM
的四条公理下，**全局** `KappaLe M 0` 对任何机器都不成立（`trigger` 公理是全局的，而带可以
任意含 token）。因此本文件的"κ = 0 机器"一律指**相对初始格局**的
`KappaRelative.KappaLeFrom M c₀ 0`（见 `token_preserved_of_kappa_zero`）。 -/
theorem no_global_zero_kappa (M : Machine) : ¬ Kappa.KappaLe M 0 :=
  KappaEncoding.not_kappaLe_zero M

/-- **token 格位在 κ = 0 的 run 中逐位不变**：若机器从 `c₀` 出发的相对 κ ≤ 0，则任何可达
格局的 token 格位（`im = true`）与初始格局的同一格位**完全相同**。

证明：κ = 0 的 0 层刻画（`kappaLeFrom_zero_iff`）说每个可达格局的每一步都读到经典位；
若某步的读写头落在 token 格位上，该步就读到 token，矛盾。故 token 格位永远不会被写入。 -/
theorem token_preserved_of_kappa_zero {M : Machine} {c₀ : Config}
    (hk : KappaRelative.KappaLeFrom M c₀ 0) :
    ∀ {c : Config}, Reach M.next c₀ c →
      ∀ n, (c.tape n).im = true → c.tape n = c₀.tape n := by
  intro c hr
  refine Reach.rec (motive := fun c _ => ∀ n, (c.tape n).im = true → c.tape n = c₀.tape n)
    (fun n _ => rfl) ?_ hr
  intro b c hreach hstep ih n hm
  have hb : (b.tape n).im = true := AlphaBridge.im_step_mono hstep n hm
  by_cases hn : n = b.head
  · have hhead : (b.tape b.head).im = true := hn ▸ hb
    have hq : (b.tape b.head).im = false :=
      (KappaRelative.kappaLeFrom_zero_iff M c₀).mp hk b hreach c hstep
    rw [hq] at hhead
    cases hhead
  · rw [M.frame b c hstep n hn]
    exact ih n hb

/-- **`no_zero_selection_prime`（条件形式）**：κ = 0（**相对** κ，见 `no_global_zero_kappa`）
的机器不能产生输入中不存在的原子。若某可达格局在位置 `n` 上"发出"了实部为 `p` 的素数原子
token，则该 token 在**输入**的同一位置已经存在（同值）：`(c₀.tape n).re = p` 且
`(c₀.tape n).im = true`。
因此"素数只能通过选择产生"：没有选择（κ = 0）就没有新的原子。 -/
theorem no_zero_selection_prime {M : Machine} {c₀ c' : Config}
    (hk : KappaRelative.KappaLeFrom M c₀ 0) (hr : Reach M.next c₀ c')
    {n p : ℕ} (hre : (c'.tape n).re = (p : ℚ)) (him : (c'.tape n).im = true) :
    (c₀.tape n).re = (p : ℚ) ∧ (c₀.tape n).im = true := by
  have hpres := token_preserved_of_kappa_zero hk hr n him
  rw [hpres] at hre him
  exact ⟨hre, him⟩

/-- **`no_zero_selection_prime`（经典输入版本）**：机器从**无 token 的经典输入**出发且
相对 κ ≤ 0 时，运行中任何位置都不会出现素数原子 token——不可能"产生"新的素数。 -/
theorem no_zero_selection_prime_of_classical {M : Machine} {c₀ c' : Config}
    (hk : KappaRelative.KappaLeFrom M c₀ 0) (hclass : QC.NoImag c₀.tape)
    (hr : Reach M.next c₀ c') (n p : ℕ) :
    ¬ ((c'.tape n).re = (p : ℚ) ∧ (c'.tape n).im = true) := by
  rintro ⟨hre, him⟩
  have htail : (c₀.tape n).im = true := (no_zero_selection_prime hk hr hre him).2
  rw [hclass n] at htail
  cases htail

/-- 同类事实（引用 `QC.Machine.noImag_reach`）：从经典输入出发，任何机器的整条 run 都
不含 token——这比 κ = 0 的版本更强；κ = 0 的额外内容见 `token_preserved_of_kappa_zero`。 -/
theorem noImag_reach_citation {M : Machine} {c₀ c' : Config}
    (hclass : QC.NoImag c₀.tape) (hr : Reach M.next c₀ c') : QC.NoImag c'.tape :=
  M.noImag_reach hr hclass

/-- **选择点在带上**（引用 `TokenChoice.appendToken_token_iff`）：token 选择点的位置由
输入长度唯一确定——选择点在实例数据里，不是编码的产物。 -/
theorem selection_point_on_tape (w : Decision.Word) (n : ℕ) :
    (TokenChoice.appendToken w n).im = true ↔ w.length ≤ n :=
  TokenChoice.appendToken_token_iff w n

/-- **选择桥接**（引用 `TokenChoice.bridge_closes_encoding_gap`）：`1 ≤ r` 时选择点在带上的
桥接上下文构造性成立。 -/
theorem selection_bridge {n r : ℕ} (hr : 1 ≤ r) : TokenChoice.BridgeCtx n r :=
  TokenChoice.bridge_closes_encoding_gap hr

/-! ## 第 4 级：与 α 的对应 -/

/-- token 只承载原子：素数选择带上任何 `im = true` 的 token，其格位实部都是某个原子。 -/
theorem primeSelTape_token_encodes_atom (M : PrimeAtomModel) (i n : ℕ)
    (h : (primeSelTape M i n).im = true) :
    ∃ p, M.atom p ∧ (primeSelTape M i n).re = (p : ℚ) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨M.sel i, M.sel_prime i, rfl⟩
  · have hfalse : (primeSelTape M i n).im = false := by
      show (if n = 0 then (⟨(M.sel i : ℚ), true⟩ : QC.Symbol) else ⟨(0 : ℚ), false⟩).im = false
      rw [if_neg hn]
    rw [hfalse] at h
    cases h

/-- **第 4 级：原子素数 ⇔ `im = true` token；选择 ⇔ `trigger` 分支；验证 ⇔ 确定性后处理**。

四条对应逐条机检：
1. `atom_to_token`：每个原子都可编码为某个 `im = true` 的 token 格位；
2. `token_to_atom`：素数选择带上发出的 token 必承载某个原子；
3. `selection_is_trigger`：读到 token（选择点）必按 `trigger` 公理分裂为两个相异后继；
   读到经典位则后继唯一（确定性）；
4. `verification_is_postprocessing`：一次选择之后全带虚部为零、相对 κ = 0——验证/后处理
   层不含任何选择。 -/
structure AtomAlphaCorrespondence : Prop where
  /-- (i) 原子 → token：每个原子可编码为 `im = true` 的 token 格位 -/
  atom_to_token : ∀ (M : PrimeAtomModel) (p : ℕ), M.atom p →
    ∃ (i n : ℕ), (primeSelTape M i n).im = true ∧ (primeSelTape M i n).re = (p : ℚ)
  /-- (ii) token → 原子：素数选择带上的 token 必承载某个原子 -/
  token_to_atom : ∀ (M : PrimeAtomModel) (i n : ℕ), (primeSelTape M i n).im = true →
    ∃ p, M.atom p ∧ (primeSelTape M i n).re = (p : ℚ)
  /-- (iii) 选择 ⇔ `trigger` 分支：读到 token 必分裂，读到经典位后继唯一 -/
  selection_is_trigger :
    (∀ c : QC.Config, (QC.Read c).im = true →
      ∃ c₁ c₂, SelMachine.next c c₁ ∧ SelMachine.next c c₂ ∧ c₁ ≠ c₂) ∧
    (∀ c : QC.Config, (QC.Read c).im = false →
      ∀ c₁ c₂, SelMachine.next c c₁ → SelMachine.next c c₂ → c₁ = c₂)
  /-- (iv) 验证 ⇔ 确定性后处理：一次选择后全带无 token，且相对 κ = 0 -/
  verification_is_postprocessing : ∀ c' : QC.Config, SelMachine.next SelCfg c' →
    QC.NoImag c'.tape ∧ KappaRelative.KappaLeFrom SelMachine c' 0

/-- **`atom_alpha_correspondence`**：第 4 级的对应结构非空（逐条机检，非空洞）。 -/
theorem atom_alpha_correspondence : AtomAlphaCorrespondence :=
  { atom_to_token := by
      intro M p hp
      obtain ⟨i, hi⟩ := M.sel_surjective p hp
      refine ⟨i, 0, primeSelTape_zero_im M i, ?_⟩
      rw [primeSelTape_zero_re, hi]
    token_to_atom := fun M i n h => primeSelTape_token_encodes_atom M i n h
    selection_is_trigger := ⟨SelMachine.trigger, SelMachine.quiet⟩
    verification_is_postprocessing := fun c' h => sel_postprocessing_kappa_zero h }

/-- 素数原子提供了 α 的**算术实例**：标准模型的选择值域恰是全体素数
（引用 `Nat.range_nth_of_infinite`）——α 的 token 对应一个可被选出的素数。 -/
theorem primes_are_selection_image :
    Set.range standardModel.sel = {p : ℕ | Nat.Prime p} :=
  Nat.range_nth_of_infinite Nat.infinite_setOf_prime

/-! ## 第 5 级：诚实边界（AKS 只验证单一候选；原子化是模型公理；P 成员性开放） -/

/-- **AKS 验证器**：对**单一候选** `p` 验证"`p` 是素数且 `p` 就是输入 `N`"。

AKS 覆盖的正是这一层：给定候选，确定性、多项式时间地回答"它是不是素数"。
`polyTime` 字段取 `True`：AKS 定理的内容（验证算法的多项式时间界）**不被本文件形式化**，
它作为显式假设字段携带——见下面的诚实边界。 -/
def aksVerifier : Verifier where
  verify := fun N p => decide (p = N) && decide (Nat.Prime p)
  polyTime := True

/-- AKS 验证器接受当且仅当候选就是输入且为素数（**单一候选**检查，没有搜索）。 -/
theorem aksVerifier_accepts_iff (N p : ℕ) :
    aksVerifier.Accepts N p ↔ p = N ∧ Nat.Prime p := by
  unfold Verifier.Accepts aksVerifier
  simp

/-- AKS 验证器携带的多项式时间假设。 -/
theorem aksVerifier_polyTime : aksVerifier.polyTime := trivial

/-- AKS 验证 + 素数选择：选择层用标准素数模型，验证层用 `aksVerifier`。 -/
noncomputable def aksSelection : SelectionProblem where
  atom := standardModel
  V := aksVerifier
  decidesBySelection := fun N => ∃ i, aksVerifier.verify N (standardModel.sel i) = true
  spec := fun _ => Iff.rfl

/-- **`aksSelection_accepts_iff`**：选择层（标准素数模型）+ AKS 验证层，由选择定义的
语言恰是素数集。注意：这是**并置**，不是 P 成员性证明——选择操作 `sel` 是未计复杂度的
模型参数，见 `aks_verifies_only` 与下界引用。 -/
theorem aksSelection_accepts_iff (N : ℕ) :
    aksSelection.decidesBySelection N ↔ Nat.Prime N := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := (aksVerifier_accepts_iff N (standardModel.sel i)).mp hi
    rw [← h1]
    exact h2
  · intro hN
    obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) hN
    refine ⟨i, ?_⟩
    show aksVerifier.Accepts N (standardModel.sel i)
    rw [show standardModel.sel i = N from hi]
    exact (aksVerifier_accepts_iff N N).mpr ⟨rfl, hN⟩

/-- **由选择定义的素数语言**：`aksSelection.decidesBySelection = Nat.Prime`。 -/
theorem aksSelection_decides_primes :
    aksSelection.decidesBySelection = Nat.Prime := by
  funext N
  exact propext (aksSelection_accepts_iff N)

/-- **选择见证（AKS 实例）**：`aksSelection` 的接受有一个"被选出的素数 = `N`"的见证。 -/
theorem aksSelection_witness {N : ℕ} (hN : aksSelection.decidesBySelection N) :
    ∃ i : ℕ, aksVerifier.verify N (standardModel.sel i) = true ∧
      standardModel.atom (standardModel.sel i) ∧ standardModel.sel i ∣ N := by
  refine selection_necessary (P := aksSelection) ?_ N hN
  intro N' p hp
  obtain ⟨h1, _h2⟩ := (aksVerifier_accepts_iff N' p).mp hp
  rw [← h1]

/-- 恒接受验证器：用于非空洞性检查——**验证层可以接受任何候选**，原子性并非自动的。 -/
def acceptAllVerifier : Verifier where
  verify := fun _ _ => true
  polyTime := True

/-- 恒接受验证器接受一切候选。 -/
theorem acceptAllVerifier_accepts (N p : ℕ) : acceptAllVerifier.Accepts N p := rfl

/-- **`AKSVerifiesOnly`**：AKS 只验证单一候选，不覆盖选择。五条机检内容：
1. 验证层是确定性的（单值 Bool 计算）；
2. AKS 验证器只检查单一候选：接受 ⇔ 候选就是输入且候选为素数；
3. 验证结果与"候选从哪个选择历史/哪个模型来"无关；
4. 原子层由选择枚举给出：每个原子的选择下标唯一（原子 = 选择的像）；
5. 验证层可以接受非原子候选——原子性来自 `atom` 模型公理，不来自验证。 -/
structure AKSVerifiesOnly : Prop where
  /-- (i) 验证是确定性的（单值 Bool 计算），不涉及选择 -/
  deterministic : ∀ (V : Verifier) (N p : ℕ), ∃! b : Bool, b = V.verify N p
  /-- (ii) AKS 验证器只验证单一候选 -/
  single_candidate : ∀ N p : ℕ, aksVerifier.Accepts N p ↔ p = N ∧ Nat.Prime p
  /-- (iii) 验证与选择历史/模型无关：只依赖被验证的数值 -/
  selection_blind : ∀ (V : Verifier) (N : ℕ) (M₁ M₂ : PrimeAtomModel) (i j : ℕ),
    M₁.sel i = M₂.sel j → (V.Accepts N (M₁.sel i) ↔ V.Accepts N (M₂.sel j))
  /-- (iv) 原子层由选择枚举给出：每个原子的选择下标唯一 -/
  atom_by_selection : ∀ (M : PrimeAtomModel) (p : ℕ), M.atom p → ∃! i, M.sel i = p
  /-- (v) 验证层本身不蕴含原子性：存在验证器接受非原子候选 -/
  verification_not_atom :
    ∃ (V : Verifier) (N p : ℕ), V.Accepts N p ∧ ¬ standardModel.atom p

/-- **`aks_verifies_only`**：AKS 只验证单一候选（验证层是确定性的），原子层是选择的。 -/
theorem aks_verifies_only : AKSVerifiesOnly :=
  { deterministic := fun V N p => V.verify_deterministic N p
    single_candidate := fun N p => aksVerifier_accepts_iff N p
    selection_blind := by
      intro V N M₁ M₂ i j h
      rw [h]
    atom_by_selection := fun M p hp => M.sel_index_unique p hp
    verification_not_atom :=
      ⟨acceptAllVerifier, 0, 0, acceptAllVerifier_accepts 0 0,
        fun h => Nat.Prime.ne_zero h rfl⟩ }

/-- P 成员性用工程的统一定义 `PTime.InPUniform`。本文件**不**对素数原子语言是否属于它
下判断；这里只把接口写出来。 -/
def LanguageInP (L : Decision.Word → Prop) : Prop := PTime.InPUniform L

/-- `InPUniform` 非空洞（常真语言在 P 中，引用 `PTime.InPUniform_univ`）。 -/
theorem languageInP_nonempty : LanguageInP (fun _ : Decision.Word => True) :=
  PTime.InPUniform_univ

/-- 诚实边界：选择层的下界仍是**公开问题**，引用 `TokenChoice.lower_bound_is_open`
（即 `TokenChoice.LowerBoundOpen`）。本文件不证明也不否定它。 -/
def selection_lower_bound_open (L : Decision.Word → Prop) : Prop :=
  TokenChoice.lower_bound_is_open L

/-- `selection_lower_bound_open` 就是 `TokenChoice.LowerBoundOpen`（接口只是包装）。 -/
theorem selection_lower_bound_open_iff (L : Decision.Word → Prop) :
    selection_lower_bound_open L ↔ TokenChoice.LowerBoundOpen L := Iff.rfl

/-- 下界接口非空洞：常真语言有 0 层判定机器，故 `LowerBoundOpen` 对它为假
（引用 `TokenChoice.not_lowerBoundOpen_univ`）。 -/
theorem lower_bound_open_nonvacuous :
    ¬ TokenChoice.LowerBoundOpen (fun _ : Decision.Word => True) :=
  TokenChoice.not_lowerBoundOpen_univ

/-- 诚实边界（引用 `KappaEncoding.encoding_relativity`）：相对最小 κ 依赖编码
（`e1` 为 1、`e2` 为 0），故 κ ≥ 1 不能直接推出经典分离（P ≠ BQP）——这正是本文件的
"κ⃗ = 1"只讲选择层数的原因。 -/
theorem kappa_lower_bound_encoding_relative :
    KappaEncoding.MinKappaRelative KappaEncoding.e1 1 ∧
      KappaEncoding.MinKappaRelative KappaEncoding.e2 0 :=
  ⟨KappaEncoding.encoding_relativity.1, KappaEncoding.encoding_relativity.2.1⟩

/-- 诚实边界（引用 `KappaMeta.kappa_lower_bound_cannot_imply_P_membership`）：κ 下界
不能等价于编码无关的 P 成员性命题——"选择下界 ⇒ 分离"式的推断不成立。 -/
theorem kappa_lb_cannot_imply_P :
    ¬ ∃ c : Prop, ∀ e : KappaEncoding.Encoding, KappaMeta.KLB e ↔ c :=
  KappaMeta.kappa_lower_bound_cannot_imply_P_membership

/-! ## 公理审计 -/

#print axioms standardModel
#print axioms model_nonempty
#print axioms atom_independent
#print axioms atom_not_unique
#print axioms verification_computes
#print axioms selection_necessary
#print axioms factorSelection_accepts_iff
#print axioms factorSelection_rejects_prime
#print axioms prime_selection_kappa_eq_one
#print axioms sel_postprocessing_kappa_zero
#print axioms no_global_zero_kappa
#print axioms token_preserved_of_kappa_zero
#print axioms no_zero_selection_prime
#print axioms no_zero_selection_prime_of_classical
#print axioms atom_alpha_correspondence
#print axioms primes_are_selection_image
#print axioms aksSelection_accepts_iff
#print axioms aksSelection_decides_primes
#print axioms aksSelection_witness
#print axioms aks_verifies_only
#print axioms kappa_lower_bound_encoding_relative
#print axioms kappa_lb_cannot_imply_P

end PrimeAtom
end QC
