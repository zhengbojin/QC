/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/

import Mathlib
import QC.ShorEnd

/-!
# QC.FactorArith：合数分解 ≡ 从素数集合中选一个素数（严格算术化）

本文件把「合数分解」归约为「从 `N` 的素数因子集合 `SelectionSet N` 中**选一个素数**」
这一纯算术命题，并做到端到端机检。它是 Shor 语言层（`QC.ShorOrder2.factor_from_even_order`、
`QC.ShorEnd.HasNontrivialFactor`）之下的一层**纯数论归约**，不涉及任何量子力学或计算复杂性
模型的定义。

## 分级内容

**第 0 级（语言层接口）**
* `HasNontrivialFactor N`：非平凡真因子谓词；它是 `QC.ShorEnd.HasNontrivialFactor` 的
  透明别名（同一命题），故本文件的算术结论可直接回填 Shor 语言层；
* `hasNontrivialFactor_iff_dvd`、`hasNontrivialFactor_iff_shorCombine`：与
  `QC.ShorEnd` / `QC.ShorCombine` 的同一性检查。

**第 1 级（最小素因子）**
* `smallestPrimeFactor N := Nat.minFac N`；
* `spf_prime`（`2 ≤ N` 时最小素因子是素数）、`spf_dvd`（整除 `N`）、
  `spf_min`（不超过任何素因子）、`spf_le_sqrt`（合数时 `spf(N)^2 ≤ N`）；
* 辅助：`spf_pos`、`spf_le_self`、`spf_lt_self`（合数时是`真`因子）。
  `spf_le_sqrt` 直接由 Mathlib 的 `Nat.minFac_sq_le_self` 得到；没有现成引理名的
  `Nat.Prime.eq_self_of_dvd` 在当前 Mathlib 中不存在，改用 `Nat.Prime.dvd_iff_eq`。

**第 2 级（半素数唯一性）**
* `semiprime_unique`：`p*q = p'*q'`（四个素因子）时 `(p,q) = (p',q')` 或 `(p,q) = (q',p')`；
* 辅助 `prime_eq_of_dvd_prime`。

**第 3 级（固定因子单射与族大小）**
* `mul_prime_injective`：固定素数 `p` 后 `q ↦ p*q` 单射；
* `semiprime_family_injective`：在素因子族 `{q // Nat.Prime q ∧ p ≤ q}` 上
  `q ↦ p*q` 单射 —— 即半素数族 `N = p*q`（`p ≤ q`）由 `q` 唯一参数化。

**第 4 级（归约定理）**
* `SelectionSet N := {p | Nat.Prime p ∧ p ∣ N}`：选择集合（`N` 的素因子全体）；
* `selectionSet_nonempty`、`spf_mem_selectionSet`：`2 ≤ N` 时选择集合非空，
  且最小素因子是其中一个规范元素；
* `factor_from_selected`：从选择集合选出一个**真**素因子（`p < N`）即得
  `HasNontrivialFactor N`；
* `factoring_iff_selection`：`(∃ d, 1<d<N ∧ d∣N) ↔ (∃ p, Prime p ∧ p∣N ∧ p<N)`；
* `selection_nonempty_iff`：**经修正的精确版**（见下「诚实边界」第 3 条）。

**第 5 级（归约的精确表述）**
* `minimal_selection_determines`：半素数 `N = p*q`（`p ≤ q` 素）时
  `smallestPrimeFactor N = p`；
* `selection_reduces_factoring`：若选出的恰是**最小**素因子，则半素数分解被唯一确定
  （`r = p` 且商恰为 `q`，`(p*q)/r = q`），选最小元的这一"选"之后没有任何剩余自由度；
* `selection_cost_open`：把「从 `SelectionSet N` 计算性地选出一个素因子的代价」写成
  与 `QC.TokenChoice.LowerBoundOpen` 同型的**文档性公开问题接口** ——
  本文件既不证明也不否定它。`not_selection_cost_open_universal` 检查该接口非空洞。

## 本归约推出什么、不推出什么（诚实边界）

1. **本文件是纯算术归约**：全部内容是「分解」与「从 `SelectionSet N` 选一个素数」之间的
   *数学等价* 与最小性/唯一性定理。这里「选」在数学上就是「取一个元素」，
   不含任何计算代价或算法内容。
2. **归约不推出 P 或 BQP 的任何结论**：不推出 `P = BQP`、不推出 `P ≠ BQP`、
   不推出整数分解不在 `P`/`BQP` 中。复杂度陈述需要固定计算模型并证明代价下界，
   本文件不涉及（第 5 级的 `selection_cost_open` 只是公开问题的显式接口）。
3. **`selection_nonempty_iff` 的规格形式是经修正的**：任务规格给出的 `(hN : 2 ≤ N)` 单独
   **不成立**——`N = 5` 时 `SelectionSet 5 = {5}` 非空，但不存在 `1 < d < 5` 的因子
   （`selection_nonempty_iff_needs_compositeness` 是机检反例）。因此正确版本加上合数性
   假设 `¬ Nat.Prime N`。归约真正需要的方向（合数 ⇒ 选择集合含真因子）由
   `factoring_iff_selection` 无条件给出，不受此修正影响。
4. **分层对应（选择层 `QC.PrimeAtom`）**：`QC.PrimeAtom.PrimeAtomModel` 把素性
   (`atom`) 与选择操作 (`sel`) 作为模型参数，`QC.PrimeAtom.SelectionProblem` 把语言定义为
   「存在一次选择使验证通过」。本文件的 `SelectionSet N` 正是该选择语言在「`N` 的素因子」
   上的**具体实例**：选择集合在合数时非空、最小素因子是唯一的最小元；「从集合中计算性地
   选」的代价才是开放的（`selection_cost_open`）。
5. **分层对应（验证层 / AKS）**：素性检验与因子验证属于**验证**层（多项式时间的 AKS 素性
   检验、以及给定 `p` 后验证 `p ∣ N` 的整除检验；仓库内具体化为
   `QC.PrimeAtom.Verifier` / `QC.PrimeAtom.factorVerifier`）。本文件只讨论**选择/生成**
   与算术关系，不包含素性检验或因子验证的算法实现——验证层是独立的一层。
6. 本文件只新增 `QC/FactorArith.lean`，不修改 `lakefile.toml`、`QC.lean`、`Main.lean`，
   不做 commit。

## 公理依赖

全文无 `sorry` / `admit` / 自造公理 / `native_decide`。文件末的 `#print axioms` 显示
下列定理只依赖 `propext`、`Classical.choice`、`Quot.sound`（或不依赖任何公理）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace FactorArith

/-! ## 第 0 级：语言层非平凡因子谓词（复用 `QC.ShorEnd`）

本文件不重复定义语言层的谓词，而是给出 `QC.ShorEnd.HasNontrivialFactor` 的透明别名，
使第 4 级归约定理可以直接回填 Shor 语言层。 -/

/-- `N` 存在非平凡真因子。这是 `QC.ShorEnd.HasNontrivialFactor` 的透明别名
（同一命题，展开后为 `∃ d, 1 < d ∧ d < N ∧ d ∣ N`）。 -/
abbrev HasNontrivialFactor (N : ℕ) : Prop := ShorEnd.HasNontrivialFactor N

/-- 别名展开后的算术形式：`HasNontrivialFactor N ↔ ∃ d, 1 < d ∧ d < N ∧ d ∣ N`。 -/
theorem hasNontrivialFactor_iff_dvd (N : ℕ) :
    HasNontrivialFactor N ↔ ∃ d, 1 < d ∧ d < N ∧ d ∣ N :=
  Iff.rfl

/-- 与 `QC.ShorCombine.HasNontrivialFactor` 是同一命题（经 `QC.ShorEnd` 的机检桥接引理）。 -/
theorem hasNontrivialFactor_iff_shorCombine (N : ℕ) :
    HasNontrivialFactor N ↔ ShorCombine.HasNontrivialFactor N :=
  ShorEnd.hasNontrivialFactor_iff_shorCombine N

/-! ## 第 1 级：最小素因子（`Nat.minFac` 的算术包装） -/

/-- `N` 的最小素因子，定义为 `Nat.minFac N`。
（`N ≤ 1` 时沿用 Mathlib 的约定值；本文件只使用 `2 ≤ N` 的情形。） -/
def smallestPrimeFactor (N : ℕ) : ℕ := Nat.minFac N

/-- 定义展开：`smallestPrimeFactor N = Nat.minFac N`。 -/
theorem smallestPrimeFactor_eq_minFac (N : ℕ) : smallestPrimeFactor N = Nat.minFac N := rfl

/-- **第 1 级**：`2 ≤ N` 时最小素因子是素数。 -/
theorem spf_prime {N : ℕ} (hN : 2 ≤ N) : Nat.Prime (smallestPrimeFactor N) := by
  simp only [smallestPrimeFactor]
  exact Nat.minFac_prime (by omega)

/-- **第 1 级**：最小素因子整除 `N`。 -/
theorem spf_dvd {N : ℕ} (hN : 2 ≤ N) : smallestPrimeFactor N ∣ N := by
  simpa only [smallestPrimeFactor] using Nat.minFac_dvd N

/-- **第 1 级**：最小素因子不超过任何素因子。 -/
theorem spf_min {N p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ N) (hN : 2 ≤ N) :
    smallestPrimeFactor N ≤ p := by
  simpa only [smallestPrimeFactor] using Nat.minFac_le_of_dvd hp.two_le hdvd

/-- **第 1 级**：合数的最小素因子平方不超过 `N`（即 `spf(N) ≤ √N` 的平方形式）。
由 Mathlib 的 `Nat.minFac_sq_le_self` 直接得到。 -/
theorem spf_le_sqrt {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    smallestPrimeFactor N * smallestPrimeFactor N ≤ N := by
  have h := Nat.minFac_sq_le_self (n := N) (by omega) hcomp
  simpa only [smallestPrimeFactor, pow_two] using h

/-- 最小素因子为正。 -/
theorem spf_pos (N : ℕ) : 0 < smallestPrimeFactor N := by
  simpa only [smallestPrimeFactor] using Nat.minFac_pos N

/-- 最小素因子不超过 `N`。 -/
theorem spf_le_self {N : ℕ} (hN : 2 ≤ N) : smallestPrimeFactor N ≤ N := by
  simpa only [smallestPrimeFactor] using Nat.minFac_le (by omega : 0 < N)

/-- 合数的最小素因子是 `N` 的**真**因子。 -/
theorem spf_lt_self {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    smallestPrimeFactor N < N := by
  have hle : smallestPrimeFactor N ≤ N := spf_le_self hN
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hcomp (heq ▸ spf_prime hN)

/-! ## 第 2 级：半素数唯一性 -/

/-- 素数整除素数则相等。 -/
theorem prime_eq_of_dvd_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : p ∣ q) :
    p = q := by
  have hq_eq : q = p := (Nat.Prime.dvd_iff_eq hq hp.ne_one).mp h
  exact hq_eq.symm

/-- **第 2 级（半素数唯一性）**：四个素数满足 `p * q = p' * q'` 时，
素因子对 `(p, q)` 要么等于 `(p', q')`，要么等于交换后的 `(q', p')`。

证明只用 `Nat.Prime.dvd_mul` 与 `Nat.Prime.dvd_iff_eq`
（任务规格提到的 `Nat.Prime.eq_self_of_dvd` 在当前 Mathlib 中不存在，用前者替代）。 -/
theorem semiprime_unique {p q p' q' : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hp' : Nat.Prime p') (hq' : Nat.Prime q')
    (h : p * q = p' * q') : (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have hdvd : p ∣ p' * q' := by
    rw [← h]
    exact dvd_mul_right p q
  rcases (hp.dvd_mul).mp hdvd with hpp' | hpq'
  · -- `p ∣ p'`：素数整除素数，得 `p = p'`，再消去 `p` 得 `q = q'`。
    have hp'_eq : p' = p := (Nat.Prime.dvd_iff_eq hp' hp.ne_one).mp hpp'
    have hq_eq : q = q' := by
      apply Nat.mul_left_cancel hp.pos
      calc p * q = p' * q' := h
        _ = p * q' := by rw [hp'_eq]
    exact Or.inl ⟨hp'_eq.symm, hq_eq⟩
  · -- `p ∣ q'`：得 `p = q'`，再消去 `p` 得 `q = p'`。
    have hq'_eq : q' = p := (Nat.Prime.dvd_iff_eq hq' hp.ne_one).mp hpq'
    have hq_eq : q = p' := by
      apply Nat.mul_left_cancel hp.pos
      calc p * q = p' * q' := h
        _ = p' * p := by rw [hq'_eq]
        _ = p * p' := by rw [mul_comm p' p]
    exact Or.inr ⟨hq'_eq.symm, hq_eq⟩

/-! ## 第 3 级：固定因子单射与族大小 -/

/-- **第 3 级**：固定素数 `p` 后，`q ↦ p * q` 在自然数上单射。 -/
theorem mul_prime_injective {p : ℕ} (hp : Nat.Prime p) : Function.Injective (fun q => p * q) := by
  intro q₁ q₂ hqq
  exact Nat.mul_left_cancel hp.pos hqq

/-- **第 3 级（半素数族大小）**：固定素数 `p` 后，`q ↦ p * q` 在素因子族
`{q // Nat.Prime q ∧ p ≤ q}` 上单射。这精确表述了「半素数族 `N = p * q`（`p ≤ q`）
由 `q` 唯一参数化、没有重数」。 -/
theorem semiprime_family_injective {p : ℕ} (hp : Nat.Prime p) :
    Function.Injective (fun q : {q : ℕ // Nat.Prime q ∧ p ≤ q} => p * q.1) := by
  intro q₁ q₂ hqq
  exact Subtype.ext (Nat.mul_left_cancel hp.pos hqq)

/-! ## 第 4 级：选择集合与归约定理

「分解」≡「从 `SelectionSet N` 中选一个素数（并确认为真因子）」。 -/

/-- **选择集合**：`N` 的素因子全体。合数分解问题即从 `SelectionSet N` 中选一个元素。 -/
def SelectionSet (N : ℕ) : Set ℕ := {p | Nat.Prime p ∧ p ∣ N}

/-- 选择集合的成员判定。 -/
@[simp] theorem mem_selectionSet_iff {N p : ℕ} :
    p ∈ SelectionSet N ↔ Nat.Prime p ∧ p ∣ N := Iff.rfl

/-- `2 ≤ N` 时选择集合非空：最小素因子是它的一个规范元素。 -/
theorem selectionSet_nonempty {N : ℕ} (hN : 2 ≤ N) : (SelectionSet N).Nonempty := by
  refine ⟨smallestPrimeFactor N, ?_⟩
  rw [mem_selectionSet_iff]
  exact ⟨spf_prime hN, spf_dvd hN⟩

/-- 最小素因子属于选择集合。 -/
theorem spf_mem_selectionSet {N : ℕ} (hN : 2 ≤ N) : smallestPrimeFactor N ∈ SelectionSet N := by
  rw [mem_selectionSet_iff]
  exact ⟨spf_prime hN, spf_dvd hN⟩

/-- **第 4 级（`selection_nonempty_iff`，修正版）**：合数 `N ≥ 2` 时，选择集合非空当且仅当
`N` 有非平凡真因子。

**如实说明**：任务规格给出的仅含 `(hN : 2 ≤ N)` 的版本**不成立**（`N = 5` 是素数，
`SelectionSet 5 = {5}` 非空但没有非平凡真因子；机检反例见
`selection_nonempty_iff_needs_compositeness`）。故这里补上本质的合数性假设
`hcomp : ¬ Nat.Prime N`。归约真正需要的方向（合数 ⇒ 选择集合含真因子）由无条件的
`factoring_iff_selection` 给出。 -/
theorem selection_nonempty_iff {N : ℕ} (hN : 2 ≤ N) (hcomp : ¬ Nat.Prime N) :
    (SelectionSet N).Nonempty ↔ ∃ d, 1 < d ∧ d < N ∧ d ∣ N := by
  constructor
  · rintro ⟨p, hp⟩
    rw [mem_selectionSet_iff] at hp
    obtain ⟨hpprime, hpdvd⟩ := hp
    have hpN : p < N := by
      have hle : p ≤ N := Nat.le_of_dvd (by omega : 0 < N) hpdvd
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ hpprime) hcomp
    exact ⟨p, hpprime.one_lt, hpN, hpdvd⟩
  · intro _
    exact selectionSet_nonempty hN

/-- **规格限制是本质的（机检反例）**：`N = 5` 时 `SelectionSet 5 = {5}` 非空，
但不存在 `1 < d < 5` 的因子，故 `(hN : 2 ≤ N)` 单独不能推出
`selection_nonempty_iff` 的等价式。 -/
theorem selection_nonempty_iff_needs_compositeness :
    ¬ ((SelectionSet 5).Nonempty ↔ ∃ d, 1 < d ∧ d < 5 ∧ d ∣ 5) := by
  intro h
  have hnon : (SelectionSet 5).Nonempty := by
    refine ⟨5, ?_⟩
    rw [mem_selectionSet_iff]
    exact ⟨by norm_num, dvd_refl 5⟩
  obtain ⟨d, hd1, hd5, hdvd⟩ := h.mp hnon
  interval_cases d <;> norm_num at hdvd

/-- **第 4 级（`factor_from_selected`）**：从选择集合中选出一个真素因子（`p < N`，
`p` 素，`p ∣ N`）即得 `HasNontrivialFactor N`（语言层谓词）。
这就是「选一个素数 ⇒ 非平凡因子」的算术内容。 -/
theorem factor_from_selected {N p : ℕ} (hN : 2 ≤ N) (hp : Nat.Prime p) (hdvd : p ∣ N)
    (hlt : p < N) : HasNontrivialFactor N := by
  rw [hasNontrivialFactor_iff_dvd]
  exact ⟨p, hp.one_lt, hlt, hdvd⟩

/-- **第 4 级（`factoring_iff_selection`）**：`N` 有非平凡真因子当且仅当 `N` 有素数真因子。
`(←)` 方向用 `Nat.exists_prime_and_dvd` 把任意非平凡真因子细化为素因子，无需 `N ≥ 2`。 -/
theorem factoring_iff_selection {N : ℕ} (hN : 2 ≤ N) :
    (∃ d, 1 < d ∧ d < N ∧ d ∣ N) ↔ ∃ p, Nat.Prime p ∧ p ∣ N ∧ p < N := by
  constructor
  · rintro ⟨d, hd1, hdN, hdvd⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hp_le_d : p ≤ d := Nat.le_of_dvd (by omega : 0 < d) hpd
    exact ⟨p, hp, dvd_trans hpd hdvd, lt_of_le_of_lt hp_le_d hdN⟩
  · rintro ⟨p, hp, hpd, hpN⟩
    exact ⟨p, hp.one_lt, hpN, hpd⟩

/-- **第 4 级（语言层形式）**：`HasNontrivialFactor N` 等价于「存在素数真因子」。 -/
theorem hasNontrivialFactor_iff_selection {N : ℕ} (hN : 2 ≤ N) :
    HasNontrivialFactor N ↔ ∃ p, Nat.Prime p ∧ p ∣ N ∧ p < N := by
  rw [hasNontrivialFactor_iff_dvd]
  exact factoring_iff_selection hN

/-! ## 第 5 级：归约的精确表述 -/

/-- 半素数 `p * q`（`p ≤ q` 素）的最小素因子恰为 `p`。 -/
theorem minFac_mul_prime_of_le {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≤ q) :
    Nat.minFac (p * q) = p := by
  have hN2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
  have hmin_prime : Nat.Prime (Nat.minFac (p * q)) := Nat.minFac_prime (by omega)
  have hmin_dvd : Nat.minFac (p * q) ∣ p * q := Nat.minFac_dvd (p * q)
  have hp_dvd : p ∣ p * q := dvd_mul_right p q
  have hle : Nat.minFac (p * q) ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_dvd
  rcases (Nat.Prime.dvd_mul hmin_prime).mp hmin_dvd with h | h
  · -- 最小素因子整除 `p`，两者都是素数，故相等。
    have hp_eq : p = Nat.minFac (p * q) := (Nat.Prime.dvd_iff_eq hp hmin_prime.ne_one).mp h
    exact hp_eq.symm
  · -- 最小素因子整除 `q`，故它 `= q`；又 `minFac ≤ p` 且 `p ≤ q`，故 `p = q`。
    have hq_eq : q = Nat.minFac (p * q) := (Nat.Prime.dvd_iff_eq hq hmin_prime.ne_one).mp h
    have hq_le_p : q ≤ p := hq_eq.trans_le hle
    have hpq_eq : p = q := le_antisymm hpq hq_le_p
    calc Nat.minFac (p * q) = q := hq_eq.symm
      _ = p := hpq_eq.symm

/-- **第 5 级（`minimal_selection_determines`）**：半素数 `N = p * q`（`p ≤ q` 素）时
`smallestPrimeFactor N = p`。即：一旦从选择集合里选的是**最小**素因子，选出的数就唯一
确定为较小素因子 `p`。 -/
theorem minimal_selection_determines {p q N : ℕ}
    (hN : p * q = N) (hpq : p ≤ q) (hp : Nat.Prime p) (hq : Nat.Prime q) :
    smallestPrimeFactor N = p := by
  rw [← hN]
  simpa only [smallestPrimeFactor] using minFac_mul_prime_of_le hp hq hpq

/-- **第 5 级（`selection_reduces_factoring`）**：设 `N = p * q` 为半素数（`p ≤ q` 素），
若从选择集合中选出的是**最小**素因子（`r = smallestPrimeFactor (p * q)`），则
分解被唯一确定：`r = p`，且商恰为 `q`（`(p * q) / r = q`）。

也就是说，「选最小素因子」这一步之后，半素数分解不再有任何剩余的选择自由度——
这正是「分解 ≡ 从素数集合中选一个素数（最小素因子）」归约的精确表述。 -/
theorem selection_reduces_factoring {p q r : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≤ q)
    (hmin : r = smallestPrimeFactor (p * q)) :
    r = p ∧ (p * q) / r = q := by
  have hspf : smallestPrimeFactor (p * q) = p :=
    minimal_selection_determines rfl hpq hp hq
  have hrp : r = p := by rw [hmin, hspf]
  refine ⟨hrp, ?_⟩
  rw [hrp]
  exact Nat.mul_div_cancel_left q hp.pos

/-! ### 第 5 级（续）：选择代价的公开问题接口

以下 `selection_cost_open` 是一个**文档性 `Prop` 接口**：它把「从 `SelectionSet N` 中计算性地
选出一个素因子所需的代价」写成一个与 `QC.TokenChoice.LowerBoundOpen` 同型的公开问题占位。
本文件**不证明也不否定**它。 -/

/-- **`selection_cost_open`：选择集合计算代价的公开问题接口**（与
`QC.TokenChoice.LowerBoundOpen` 同型）。

给定任意代价模型 `Cost : (ℕ → ℕ) → Prop`（实例化时 `Cost sel` 可解释为
「选取函数 `sel` 由多项式时间的图灵机/电路族实现」等），`selection_cost_open Cost` 断言：

> 不存在在 `Cost` 意义下可接受的选取函数 `sel`，使得对每个合数 `N ≥ 2`，
> `sel N` 都是 `SelectionSet N` 中的真因子（即从素因子集合中选出了非平凡因子）。

本文件不固定计算模型，也不证明/否定该命题：对合适的 `Cost` 它就是整数分解的困难性所在。
它只是归约留下的公开问题的显式形式化接口；`not_selection_cost_open_universal` 说明
该接口不是空洞真命题（是否成立取决于 `Cost`）。 -/
def selection_cost_open (Cost : (ℕ → ℕ) → Prop) : Prop :=
  ¬ ∃ sel : ℕ → ℕ, Cost sel ∧
      ∀ N, 2 ≤ N → ¬ Nat.Prime N → sel N ∈ SelectionSet N ∧ sel N < N

/-- **剩余缺口的显式假设接口**：任何声称「本归约给出合数分解算法」的结论都必须先提供
`hgap : selection_cost_open Cost`——这正是公开问题所在。与 `QC.TokenChoice.RemainingGap`
同型的包装；本文件只声明接口、不提供实例。 -/
structure SelectionCostGap (Cost : (ℕ → ℕ) → Prop) : Prop where
  /-- 未证明的公开问题：给定代价模型下不存在一致的选取函数。 -/
  hgap : selection_cost_open Cost

/-- `SelectionCostGap Cost` 与 `selection_cost_open Cost` 等价（接口只是包装）。 -/
theorem selectionCostGap_iff (Cost : (ℕ → ℕ) → Prop) :
    SelectionCostGap Cost ↔ selection_cost_open Cost :=
  ⟨fun h => h.hgap, fun h => ⟨h⟩⟩

/-- 接口消费演示：若已填上选择代价缺口，则不存在满足 `Cost` 的一致选取函数。 -/
theorem no_selection_of_gap {Cost : (ℕ → ℕ) → Prop} (h : SelectionCostGap Cost) :
    ¬ ∃ sel : ℕ → ℕ, Cost sel ∧
      ∀ N, 2 ≤ N → ¬ Nat.Prime N → sel N ∈ SelectionSet N ∧ sel N < N :=
  h.hgap

/-- **非平凡性检查**：对「无代价限制」的代价模型 `fun _ => True`，`selection_cost_open` 为假
（`smallestPrimeFactor` 就是一致选取函数：合数时它是选择集合中的真因子）。故该接口有真实
内容——是否成立取决于 `Cost`，不是自动成立。与 `QC.TokenChoice.not_lowerBoundOpen_univ`
的作用相同。 -/
theorem not_selection_cost_open_universal :
    ¬ selection_cost_open (fun _ => True) := by
  intro h
  apply h
  refine ⟨fun N => smallestPrimeFactor N, ?_⟩
  refine ⟨trivial, ?_⟩
  intro N hN hcomp
  exact ⟨spf_mem_selectionSet hN, spf_lt_self hN hcomp⟩

/-! ## 公理审计 -/

#print axioms spf_prime
#print axioms spf_dvd
#print axioms spf_min
#print axioms spf_le_sqrt
#print axioms semiprime_unique
#print axioms mul_prime_injective
#print axioms semiprime_family_injective
#print axioms selection_nonempty_iff
#print axioms factor_from_selected
#print axioms factoring_iff_selection
#print axioms hasNontrivialFactor_iff_selection
#print axioms minimal_selection_determines
#print axioms selection_reduces_factoring
#print axioms not_selection_cost_open_universal

end FactorArith
end QC
