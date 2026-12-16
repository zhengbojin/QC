/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QuantumMechanics

/-!
# κ 的修正定义：量子选择层数与 κ = 1

原稿把 κ 定义为"验证语言所需的最小代数维数"，由此得到"量子/非阿贝尔 ⇒ κ = ∞"。
这是把**候选空间的大小**误当成了**选择层数**。修正后的定义是：

> **κ(L) := 判决 L 所需的选择层数。**
> 确定性（受限）判决：κ = 0；量子判决（一次 2^n 选一 + 确定性验证）：κ = 1。

本节机检两条内容：

* `kappa_deterministic` / `kappa_quantum`：κ 的两个取值（定义即证明）；
* **`one_choice_covers`**：一次选择值 `v : Fin (2^n)` 覆盖全部 n 比特赋值——
  即"一次选择即可访问整个指数候选空间"，这正是 κ = 1 的内容：κ 度量选择层数，
  与候选空间的指数大小无关（`choice_space_card`）。

因此量子计算本质上 κ = 1；"κ = ∞"来自旧定义计量错了对象。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Quantum

open Complex

/-- 判决语义模式。 -/
inductive Mode
  | deterministic
  | quantum
  deriving DecidableEq, Repr

/-- **κ 的修正定义**：判决语义中的选择层数。
    - 确定性判决（受限机，无选择）：`κ = 0`；
    - 量子判决（一次 `2^n` 选一 + 确定性验证）：`κ = 1`。 -/
def Mode.kappa : Mode → ℕ
  | .deterministic => 0
  | .quantum => 1

@[simp] theorem kappa_deterministic : Mode.kappa .deterministic = 0 := rfl

@[simp] theorem kappa_quantum : Mode.kappa .quantum = 1 := rfl

/-! ## κ = 1 的内容：一次选择覆盖指数候选空间 -/

/-- 选择值编码：`Fin (2^n)` 与 n 比特赋值同构。 -/
noncomputable def choices (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  ((finFunctionFinEquiv (n := n) (m := 2)).symm).trans
    (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv)

/-- **一次选择覆盖全部 n 比特赋值**：量子计算的一次 `2^n` 选一即可访问整个候选空间，
    因此 κ = 1，而不是随候选数增长的维数。 -/
theorem one_choice_covers (n : ℕ) (f : Fin n → Bool) :
    ∃ v : Fin (2 ^ n), choices n v = f :=
  ⟨(choices n).symm f, (choices n).apply_symm_apply f⟩

/-- 候选空间的大小：`2^n`。 -/
theorem choice_space_card (n : ℕ) : Fintype.card (Fin (2 ^ n)) = 2 ^ n :=
  Fintype.card_fin _

/-- **κ = 1 与指数候选空间并存**：一次选择（κ = 1）覆盖 `2^n` 个候选。 -/
theorem kappa_one_exponential_space (n : ℕ) :
    Mode.kappa .quantum = 1 ∧ Fintype.card (Fin (2 ^ n)) = 2 ^ n := by
  exact ⟨rfl, Fintype.card_fin _⟩

/-- 选择值本身是唯一的（一次选择 = 一个值），故 κ 的"层数"含义与见证的唯一性一致。 -/
theorem one_value_per_choice (n : ℕ) : ∃! (v : Fin (2 ^ n)), choices n v = choices n 0 := by
  refine ⟨0, rfl, ?_⟩
  intro y hy
  exact (choices n).injective hy

end Quantum
end QC
