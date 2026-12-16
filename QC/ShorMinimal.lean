/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorFinal

/-!
# 一次选择类内部的概率最优性（`ShorMinimal`）

本模块机检"一次选择类内部的最优性"这一结论：

* **第 1 级（成功概率只由验证集大小决定）**
  - `successProb_eq_count`：`Shor.successProb S = |good| / 2^n`（定义即此，`rfl`）；
  - **`successProb_depends_only_on_count`**：命中数相同 $\Rightarrow$ 成功概率相同；
  - `successProb_nonneg`、`successProb_le_one`：概率在 $[0,1]$；
  - `successCount_le_pow`：命中数 $\le 2^n$（上界的计数来源）；
  - `successCount_eq_zero_iff`、`successCount_eq_pow_iff`：命中数达到 $0$ / $2^n$ 的判定；
  - `successProb_eq_zero_iff`、`successProb_eq_zero_iff_forall_false`、
    `successProb_eq_one_iff`：成功概率 $=0$ 当且仅当验证集为空，$=1$ 当且仅当恒真。

* **第 2 级（单调性）**
  - `successCount_mono`：验证集包含 $\Rightarrow$ 命中数不减；
  - `successProb_le_of_count_le`：命中数不减 $\Rightarrow$ 概率不减；
  - **`successProb_mono`**：验证集包含 $\Rightarrow$ 成功概率不减。

* **第 3 级（Shor 的类内最优性）**
  - `ShorGood n r`：验证集取 `Count.goodSet n r` 的一次选择模型；
  - **`shor_good_prob_exact`**：`Shor.successProb (ShorGood n r) = |goodSet n r| / 2^n`；
  - **`shor_minimal_in_one_choice`**：任何验证集含于 Shor 验证集的一次选择，
    其成功概率 $\le$ Shor 的成功概率——即 Shor 在其验证集上已达该类上限；
  - `shor_attains_class_bound`：上述两条合并成"上界 = Shor 的精确概率"。

* **第 4 级（类上确界）**
  - `ShorAll n`：恒真验证集；
  - `successProb_shorAll`、`exists_successProb_eq_one`：存在达 $1$ 的模型；
  - `max_successProb`：$\forall S,\ \mathrm{prob}(S)\le 1$，且存在 $S$ 达 $1$。

说明：`QC.ShorAssembly` 中已有其命名空间下的同名结论
（`ShorAssembly.successProb_nonneg`、`ShorAssembly.successProb_le_one`）。
本模块只 import `QC.ShorFinal`，为避免引入整个组装层，在此于本命名空间重述并重证。

全部定理机检通过，无占位证明、无自造公理；文末附 `#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorMinimal

open Quantum Shor Count ShorFinal

/-! ## 0. Shor 的验证集合模型 -/

/-- Shor 求阶的一次选择模型：验证集合为 `Count.goodSet n r`
    （即"余数与阶 `r` 互素"的测量结果，经典后处理可恢复出 `r`）。 -/
def ShorGood (n r : Nat) : ShorOneChoice n :=
  ⟨fun k => decide (k ∈ goodSet n r)⟩

/-- `ShorGood` 的验证集成员资格（`good k = true` 当且仅当 `k` 在 `goodSet` 中）。 -/
theorem ShorGood_good {n r : Nat} (k : Fin (2 ^ n)) :
    (ShorGood n r).good k = true ↔ k ∈ goodSet n r := by
  simp [ShorGood]

/-! ## 第 1 级：成功概率只由验证集大小决定 -/

/-- **成功概率的计数形式**：`Shor.successProb S = |good| / 2^n`。
    这正是 `Shor.successProb` 的定义，故由 `rfl` 给出。 -/
theorem successProb_eq_count {n : Nat} (S : ShorOneChoice n) :
    Shor.successProb S = (successCount n S.good : ℝ) / (2 : ℝ) ^ n :=
  rfl

/-- **成功概率只由验证集大小决定**：命中数相同则成功概率相同。 -/
theorem successProb_depends_only_on_count {n : Nat} {S T : ShorOneChoice n}
    (h : successCount n S.good = successCount n T.good) :
    Shor.successProb S = Shor.successProb T :=
  calc Shor.successProb S = (successCount n S.good : ℝ) / (2 : ℝ) ^ n :=
        successProb_eq_count S
    _ = (successCount n T.good : ℝ) / (2 : ℝ) ^ n := by rw [h]
    _ = Shor.successProb T := (successProb_eq_count T).symm

/-- 成功概率非负。 -/
theorem successProb_nonneg {n : Nat} (S : ShorOneChoice n) :
    0 ≤ Shor.successProb S := by
  rw [successProb_eq_count]
  positivity

/-- 命中数不超过候选总数 `2^n`。 -/
theorem successCount_le_pow {n : Nat} (g : Fin (2 ^ n) → Bool) :
    successCount n g ≤ 2 ^ n := by
  unfold Quantum.successCount
  have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin (2 ^ n))))
    (p := fun k => g k = true)
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-- 成功概率不超过 `1`。 -/
theorem successProb_le_one {n : Nat} (S : ShorOneChoice n) :
    Shor.successProb S ≤ 1 := by
  rw [successProb_eq_count, div_le_one (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
  have h := successCount_le_pow S.good
  have h' : ((successCount n S.good : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  simpa using h'

/-- 命中数为 `0` 当且仅当验证集为空（逐点 `false`）。 -/
theorem successCount_eq_zero_iff {n : Nat} (g : Fin (2 ^ n) → Bool) :
    successCount n g = 0 ↔ ∀ k, g k = false := by
  classical
  unfold Quantum.successCount
  constructor
  · intro h k
    by_contra hk
    have hg : g k = true := by
      cases h' : g k <;> simp_all
    have hmem : k ∈ Finset.univ.filter (fun j => g j = true) := by
      simp [hg]
    have hpos : 0 < (Finset.univ.filter (fun j => g j = true)).card :=
      Finset.card_pos.mpr ⟨k, hmem⟩
    omega
  · intro h
    rw [Finset.card_eq_zero]
    ext k
    simp [h k]

/-- 命中数为 `2^n` 当且仅当验证集恒真（逐点 `true`）。 -/
theorem successCount_eq_pow_iff {n : Nat} (g : Fin (2 ^ n) → Bool) :
    successCount n g = 2 ^ n ↔ ∀ k, g k = true := by
  classical
  unfold Quantum.successCount
  constructor
  · intro h
    have hsub : Finset.univ.filter (fun j => g j = true) ⊆ Finset.univ :=
      Finset.filter_subset _ _
    have heq : Finset.univ.filter (fun j => g j = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by simp [h])
    intro k
    have hmem : k ∈ Finset.univ.filter (fun j => g j = true) := by
      rw [heq]
      exact Finset.mem_univ k
    exact (Finset.mem_filter.mp hmem).2
  · intro h
    have heq : Finset.univ.filter (fun j => g j = true) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro k _
      exact h k
    rw [heq]
    simp

/-- **成功概率为 `0` 当且仅当验证集为空**（命中数为 `0`）。 -/
theorem successProb_eq_zero_iff {n : Nat} (S : ShorOneChoice n) :
    Shor.successProb S = 0 ↔ successCount n S.good = 0 := by
  have hden : ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n)
  rw [successProb_eq_count, div_eq_zero_iff, or_iff_left hden]
  exact Nat.cast_eq_zero

/-- **成功概率为 `0` 当且仅当验证集为空**（逐点形式：`good` 处处为 `false`）。 -/
theorem successProb_eq_zero_iff_forall_false {n : Nat} (S : ShorOneChoice n) :
    Shor.successProb S = 0 ↔ ∀ k, S.good k = false := by
  rw [successProb_eq_zero_iff, successCount_eq_zero_iff]

/-- **成功概率为 `1` 当且仅当验证集恒真**（`good` 处处为 `true`）。 -/
theorem successProb_eq_one_iff {n : Nat} (S : ShorOneChoice n) :
    Shor.successProb S = 1 ↔ ∀ k, S.good k = true := by
  have hden : ((2 : ℝ) ^ n) ≠ 0 := ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) n)
  have hpow : ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    norm_num
  rw [successProb_eq_count, div_eq_one_iff_eq hden, hpow, Nat.cast_inj]
  exact successCount_eq_pow_iff S.good

/-! ## 第 2 级：单调性 -/

/-- **命中数的单调性**：验证集包含则命中数不减（`Finset.card_le_card` + 过滤单调）。 -/
theorem successCount_mono {n : Nat} {g₁ g₂ : Fin (2 ^ n) → Bool}
    (H : ∀ k, g₁ k = true → g₂ k = true) :
    successCount n g₁ ≤ successCount n g₂ := by
  unfold Quantum.successCount
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact H k hk

/-- **命中数不减则成功概率不减**。 -/
theorem successProb_le_of_count_le {n : Nat} {S T : ShorOneChoice n}
    (h : successCount n S.good ≤ successCount n T.good) :
    Shor.successProb S ≤ Shor.successProb T := by
  rw [successProb_eq_count, successProb_eq_count]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- **成功概率的单调性**：验证集包含则成功概率不减。 -/
theorem successProb_mono {n : Nat} {S T : ShorOneChoice n}
    (H : ∀ k, S.good k = true → T.good k = true) :
    Shor.successProb S ≤ Shor.successProb T :=
  successProb_le_of_count_le (successCount_mono H)

/-! ## 第 3 级：Shor 的类内最优性 -/

/-- **Shor 的验证集概率精确值**：`Shor.successProb (ShorGood n r) = |goodSet n r| / 2^n`。 -/
theorem shor_good_prob_exact {n r : Nat} :
    Shor.successProb (ShorGood n r) = ((goodSet n r).card : ℝ) / (2 : ℝ) ^ n := by
  have h : successCount n (ShorGood n r).good = (goodSet n r).card :=
    ShorFinal.successCount_filter (goodSet n r)
  rw [successProb_eq_count, h]

/-- **Shor 的类内最优性**：任何验证集含于 Shor 验证集的一次选择模型 `S`，
    其成功概率不超过 `ShorGood n r` 的成功概率。 -/
theorem shor_minimal_in_one_choice {n r : Nat} (S : ShorOneChoice n)
    (h : ∀ k, S.good k = true → (ShorGood n r).good k = true) :
    Shor.successProb S ≤ Shor.successProb (ShorGood n r) :=
  successProb_mono h

/-- 以集合包含形式表述的类内最优性。 -/
theorem shor_minimal_in_one_choice_set {n r : Nat} (S : ShorOneChoice n)
    (h : ∀ k, S.good k = true → k ∈ goodSet n r) :
    Shor.successProb S ≤ Shor.successProb (ShorGood n r) :=
  shor_minimal_in_one_choice S (fun k hk => (ShorGood_good k).mpr (h k hk))

/-- **类内上限**：验证集含于 Shor 验证集的任何一次选择，成功概率不超过
    `|goodSet n r| / 2^n`——这正是 Shor 本身达到的概率。 -/
theorem shor_attains_class_bound {n r : Nat} (S : ShorOneChoice n)
    (h : ∀ k, S.good k = true → (ShorGood n r).good k = true) :
    Shor.successProb S ≤ ((goodSet n r).card : ℝ) / (2 : ℝ) ^ n :=
  calc Shor.successProb S ≤ Shor.successProb (ShorGood n r) :=
        shor_minimal_in_one_choice S h
    _ = ((goodSet n r).card : ℝ) / (2 : ℝ) ^ n := shor_good_prob_exact

/-- **一句话总结（第 3 级）**：在一类验证集含于 Shor 验证集的一次选择中，
    Shor 达到该类上限 `|goodSet n r| / 2^n`，且该上限只由验证集大小决定。 -/
theorem shor_optimal_within_class {n r : Nat} :
    (∀ S : ShorOneChoice n,
        (∀ k, S.good k = true → (ShorGood n r).good k = true) →
          Shor.successProb S ≤ Shor.successProb (ShorGood n r)) ∧
      (Shor.successProb (ShorGood n r) = ((goodSet n r).card : ℝ) / (2 : ℝ) ^ n) :=
  ⟨fun S h => shor_minimal_in_one_choice S h, shor_good_prob_exact⟩

/-! ## 第 4 级：类上确界是 `1` -/

/-- 恒真验证集：所有测量结果都判为成功。 -/
def ShorAll (n : Nat) : ShorOneChoice n :=
  ⟨fun _ => true⟩

/-- 恒真验证集模型处处 `good = true`。 -/
theorem ShorAll_good {n : Nat} (k : Fin (2 ^ n)) : (ShorAll n).good k = true :=
  rfl

/-- 恒真验证集的成功概率为 `1`。 -/
theorem successProb_shorAll {n : Nat} : Shor.successProb (ShorAll n) = 1 := by
  rw [successProb_eq_one_iff]
  exact ShorAll_good

/-- 一次选择类中存在成功概率达 `1` 的模型（恒真验证集）。 -/
theorem exists_successProb_eq_one (n : Nat) :
    ∃ S : ShorOneChoice n, Shor.successProb S = 1 :=
  ⟨ShorAll n, successProb_shorAll⟩

/-- **一次选择类的上确界是 `1`**：所有模型成功概率 $\le 1$，且存在模型达到 `1`。 -/
theorem max_successProb (n : Nat) :
    (∀ S : ShorOneChoice n, Shor.successProb S ≤ 1) ∧
      ∃ S : ShorOneChoice n, Shor.successProb S = 1 :=
  ⟨successProb_le_one, exists_successProb_eq_one n⟩

end ShorMinimal
end QC

/-! ## 公理审计：全部公开定理均只依赖标准公理 -/

#print axioms QC.ShorMinimal.ShorGood_good
#print axioms QC.ShorMinimal.successProb_eq_count
#print axioms QC.ShorMinimal.successProb_depends_only_on_count
#print axioms QC.ShorMinimal.successProb_nonneg
#print axioms QC.ShorMinimal.successCount_le_pow
#print axioms QC.ShorMinimal.successProb_le_one
#print axioms QC.ShorMinimal.successCount_eq_zero_iff
#print axioms QC.ShorMinimal.successCount_eq_pow_iff
#print axioms QC.ShorMinimal.successProb_eq_zero_iff
#print axioms QC.ShorMinimal.successProb_eq_zero_iff_forall_false
#print axioms QC.ShorMinimal.successProb_eq_one_iff
#print axioms QC.ShorMinimal.successCount_mono
#print axioms QC.ShorMinimal.successProb_le_of_count_le
#print axioms QC.ShorMinimal.successProb_mono
#print axioms QC.ShorMinimal.shor_good_prob_exact
#print axioms QC.ShorMinimal.shor_minimal_in_one_choice
#print axioms QC.ShorMinimal.shor_minimal_in_one_choice_set
#print axioms QC.ShorMinimal.shor_attains_class_bound
#print axioms QC.ShorMinimal.shor_optimal_within_class
#print axioms QC.ShorMinimal.ShorAll_good
#print axioms QC.ShorMinimal.successProb_shorAll
#print axioms QC.ShorMinimal.exists_successProb_eq_one
#print axioms QC.ShorMinimal.max_successProb
