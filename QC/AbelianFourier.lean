/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFT

/-!
# QC: 一般有限阿贝尔群的字符正交与 Fourier 反演 / Parseval

`QC/QFT.lean` 只对**循环群 `ℤ/2^n`** 证明了 QFT 矩阵的酉性（几何和 = 字符正交的循环特例）；
本文件把"字符正交性"提升到**任意有限阿贝尔群** `G`，并给出 Fourier 变换、反演公式与
Parseval 恒等式。

字符取 `G →* ℂˣ`（`ℂˣ` 是复数单位群）。关键是：`G` 有限时字符的取值都落在
**单位圆**上（`(χ g : ℂ)` 的模为 1，故 `star (χ g) = (χ g)⁻¹`）——这是 Parseval 的关键。

**分级内容**

* 第 0 级（字符群的基数与单位圆性质）：
  - `card_monoidHom_units : Fintype.card (G →* ℂˣ) = Fintype.card G`（Mathlib 的有限阿贝尔
    对偶，借 `CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` 得到）；
  - `norm_char_apply : ‖(χ g : ℂ)‖ = 1`、`star_char_apply_eq_inv : star (χ g) = (χ g)⁻¹`。
* 第 1 级（字符的基本恒等式）：
  - `char_ne_one_iff`：`χ ≠ 1 ↔ ∃ g, χ g ≠ 1`；
  - **`sum_char_eq_zero`**：`χ ≠ 1 → ∑ g, (χ g : ℂ) = 0`（取 `h` 使 `χ h ≠ 1`，
    重指标得 `χ h * S = S`，故 `(χ h − 1) * S = 0`）；
  - `sum_trivial_char`：`∑ g, ((1 : G →* ℂˣ) g : ℂ) = Fintype.card G`。
* 第 2 级（正交性）：
  - **`char_orthogonal`**：`∑ g, (χ g : ℂ) * ((ψ g : ℂ))⁻¹ = if χ = ψ then card G else 0`。
* 第 3 级（Fourier 变换与反演）：
  - `fourier`、`invFourier` 的定义；
  - `sum_char_dual_apply` / `sum_char_dual`：**对偶正交性**
    `∑ χ, (χ x : ℂ) = if x = 1 then card G else 0`
    （由 Mathlib 的 `CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`：字符分离点）；
  - **`fourier_inversion`**：`invFourier (fourier f) g = f g`。
* 第 4 级（Parseval + 循环群特例）：
  - `sum_mul_star_invFourier`：`invFourier` 是 `fourier` 的（`card G` 倍）伴随；
  - **`parseval`**：`∑ g, f g * star (f g) = (card G)⁻¹ * ∑ χ, fourier f χ * star (fourier f χ)`；
  - `parseval_normSq`：实数 `Complex.normSq` 版本；
  - 循环群 `G = Multiplicative (ZMod (2^n))`：`qftChar` 给出按 `k : ZMod (2^n)` 编号的字符，
    `qftChar_bijective`（`qftChar` 恰枚举所有字符），`fourier_qftMatrix`：
    `fourier f (qftChar n k) = (qftCoeff n)⁻¹ * (star (qftMatrix n) *ᵥ f) k`
    —— 即"循环群上 Fourier 变换 = 共轭 QFT 矩阵"。

**说明（与任务书设定的差异）**

* 任务书建议加假设 `[Fintype (G →* ℂˣ)]`；本文件**不需要**：`G` 有限时字符群有限
  由 Mathlib 的有限阿贝尔对偶直接给出（`instFintypeMonoidHomUnits`）。
* 任务书写 `∑ g, Complex.normSq (f g) = (Fintype.card G : ℂ)⁻¹ * ∑ χ, Complex.normSq (...)`：
  `Complex.normSq` 取值在 `ℝ`，故 `ℂ` 版本用 `f g * star (f g)`（`parseval`），
  `ℝ` 版本用 `normSq`（`parseval_normSq`），两者都机检。
* 任务书写"对 `G = ZMod (2^n)`"是加法群；这里用乘法版本
  `Multiplicative (ZMod (2^n))` 以套用乘法字符 `G →* ℂˣ`，与 QFT 矩阵的对应见第 4 级。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace AbelianFourier

open scoped BigOperators
open Finset

noncomputable section

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ## 第 0 级：字符群有限、字符值在单位圆上 -/

/-- 有限阿贝尔群 `G` 到 `ℂˣ` 的字符群是有限类型（Mathlib 的有限阿贝尔对偶）。 -/
instance instFintypeMonoidHomUnits : Fintype (G →* ℂˣ) := Fintype.ofFinite _

/-- **字符群的基数等于群的阶**（有限阿贝尔群自对偶的计数形式）。 -/
theorem card_monoidHom_units : Fintype.card (G →* ℂˣ) = Fintype.card G := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

/-- **字符取值在单位圆上**：有限群到 `ℂˣ` 的字符，每个值都是单位根，故模为 1。 -/
theorem norm_char_apply (χ : G →* ℂˣ) (g : G) : ‖((χ g : ℂ))‖ = 1 := by
  have hmem : χ g ∈ rootsOfUnity (Fintype.card G) ℂ := by
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]
  exact Complex.norm_eq_one_of_mem_rootsOfUnity hmem

/-- **字符值的共轭等于逆**：`star (χ g) = (χ g)⁻¹`（Parseval 的关键）。 -/
theorem star_char_apply_eq_inv (χ : G →* ℂˣ) (g : G) : star ((χ g : ℂ)) = ((χ g : ℂ))⁻¹ := by
  have hmul : (χ g : ℂ) * star ((χ g : ℂ)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_char_apply χ g,
      one_pow]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-! ## 第 1 级：字符的基本恒等式 -/

/-- 字符非平凡当且仅当某点取值非 `1`（`MonoidHom.ext`）。 -/
theorem char_ne_one_iff (χ : G →* ℂˣ) : χ ≠ 1 ↔ ∃ g : G, χ g ≠ 1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    exact h (MonoidHom.ext fun g => by simpa using hc g)
  · rintro ⟨g, hg⟩ h
    rw [h] at hg
    exact hg rfl

/-- 平凡字符的和：`∑ g, 1 = card G`。 -/
theorem sum_trivial_char : ∑ g : G, (((1 : G →* ℂˣ)) g : ℂ) = (Fintype.card G : ℂ) := by
  simp

/-- **非平凡字符的和为零**（经典重指标证明）。

取 `h` 使 `χ h ≠ 1`，由 `g ↦ h * g` 是 `G` 的重排得 `χ h * S = S`；
于是 `(χ h − 1) * S = 0`，而 `χ h − 1 ≠ 0`，故 `S = 0`。 -/
theorem sum_char_eq_zero (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ∑ g : G, (χ g : ℂ) = 0 := by
  obtain ⟨h, hh⟩ := (char_ne_one_iff χ).mp hχ
  have hreindex : (χ h : ℂ) * (∑ g : G, (χ g : ℂ)) = ∑ g : G, (χ g : ℂ) := by
    rw [Finset.mul_sum]
    calc ∑ g : G, (χ h : ℂ) * (χ g : ℂ)
        = ∑ g : G, (χ (h * g) : ℂ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [map_mul, Units.val_mul]
      _ = ∑ g : G, (χ g : ℂ) :=
          Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => (χ g : ℂ))
  have hzero : ((χ h : ℂ) - 1) * (∑ g : G, (χ g : ℂ)) = 0 := by
    rw [sub_mul, one_mul, hreindex, sub_self]
  have hne : ((χ h : ℂ) - 1) ≠ 0 := by
    intro h1
    exact hh (Units.ext (sub_eq_zero.mp h1))
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-! ## 第 2 级：字符正交性 -/

/-- **字符正交性**：`∑ g, χ(g) · ψ(g)⁻¹ = card G · [χ = ψ]`。 -/
theorem char_orthogonal (χ ψ : G →* ℂˣ) :
    ∑ g : G, (χ g : ℂ) * ((ψ g : ℂ))⁻¹ =
      if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  by_cases h : χ = ψ
  · rw [if_pos h, h]
    have hone : ∀ g : G, (ψ g : ℂ) * ((ψ g : ℂ))⁻¹ = 1 := fun g =>
      mul_inv_cancel₀ (Units.ne_zero (ψ g))
    calc ∑ g : G, (ψ g : ℂ) * ((ψ g : ℂ))⁻¹
        = ∑ _g : G, (1 : ℂ) := Finset.sum_congr rfl fun g _ => hone g
      _ = (Fintype.card G : ℂ) := by simp
  · rw [if_neg h]
    have hρ : χ * ψ⁻¹ ≠ 1 := by
      intro h1
      exact h (mul_inv_eq_one.mp h1)
    have hzero := sum_char_eq_zero (χ * ψ⁻¹) hρ
    rw [← hzero]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [Units.val_mul, Units.val_inv_eq_inv_val]

/-! ## 第 3 级：Fourier 变换与反演 -/

/-- Fourier 变换：`\hat f(χ) = ∑ g, f g · χ(g)⁻¹`。 -/
def fourier (f : G → ℂ) (χ : G →* ℂˣ) : ℂ := ∑ g : G, f g * ((χ g : ℂ))⁻¹

/-- Fourier 逆变换：`f(g) = (card G)⁻¹ ∑ χ, \hat f(χ) · χ(g)`。 -/
def invFourier (F : (G →* ℂˣ) → ℂ) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, F χ * (χ g : ℂ)

/-- **对偶正交性（非平凡点）**：`x ≠ 1` 时 `∑ χ, (χ x : ℂ) = 0`。

证明与 `sum_char_eq_zero` 对偶：由 Mathlib 的有限阿贝尔对偶（字符分离点）取 `χ₀`
使 `χ₀ x ≠ 1`，用 `χ ↦ χ₀ · χ` 重排对偶群。 -/
theorem sum_char_dual_apply {x : G} (hx : x ≠ 1) :
    ∑ χ : G →* ℂˣ, (χ x : ℂ) = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
  have hreindex : (χ₀ x : ℂ) * (∑ χ : G →* ℂˣ, (χ x : ℂ)) = ∑ χ : G →* ℂˣ, (χ x : ℂ) := by
    rw [Finset.mul_sum]
    calc ∑ χ : G →* ℂˣ, (χ₀ x : ℂ) * (χ x : ℂ)
        = ∑ χ : G →* ℂˣ, ((χ₀ * χ) x : ℂ) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          exact (Units.val_mul _ _).symm
      _ = ∑ χ : G →* ℂˣ, (χ x : ℂ) :=
          Equiv.sum_comp (Equiv.mulLeft χ₀) (fun χ : G →* ℂˣ => (χ x : ℂ))
  have hzero : ((χ₀ x : ℂ) - 1) * (∑ χ : G →* ℂˣ, (χ x : ℂ)) = 0 := by
    rw [sub_mul, one_mul, hreindex, sub_self]
  have hne : ((χ₀ x : ℂ) - 1) ≠ 0 := by
    intro h1
    exact hχ₀ (Units.ext (sub_eq_zero.mp h1))
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- **对偶正交性**：`∑ χ, (χ x : ℂ) = if x = 1 then card G else 0`。 -/
theorem sum_char_dual (x : G) :
    ∑ χ : G →* ℂˣ, (χ x : ℂ) = if x = 1 then (Fintype.card G : ℂ) else 0 := by
  by_cases hx : x = 1
  · subst hx
    rw [if_pos rfl]
    have hone : ∀ χ : G →* ℂˣ, (χ (1 : G) : ℂ) = 1 := by
      intro χ
      rw [map_one]
      rfl
    calc ∑ χ : G →* ℂˣ, (χ (1 : G) : ℂ) = ∑ _χ : G →* ℂˣ, (1 : ℂ) :=
          Finset.sum_congr rfl fun χ _ => hone χ
      _ = (Fintype.card (G →* ℂˣ) : ℂ) := by simp
      _ = (Fintype.card G : ℂ) := by rw [card_monoidHom_units]
  · rw [if_neg hx]
    exact sum_char_dual_apply hx

/-- 关键恒等式：`∑ χ, (χ h)⁻¹ · χ(g) = if h = g then card G else 0`
（对偶正交性作用在 `h⁻¹ · g` 上）。 -/
theorem sum_char_inv_mul (h g : G) :
    ∑ χ : G →* ℂˣ, ((χ h : ℂ))⁻¹ * (χ g : ℂ) =
      if h = g then (Fintype.card G : ℂ) else 0 := by
  have hterm : ∀ χ : G →* ℂˣ, ((χ h : ℂ))⁻¹ * (χ g : ℂ) = (χ (h⁻¹ * g) : ℂ) := by
    intro χ
    rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, ← map_inv, ← map_mul]
  calc ∑ χ : G →* ℂˣ, ((χ h : ℂ))⁻¹ * (χ g : ℂ)
      = ∑ χ : G →* ℂˣ, (χ (h⁻¹ * g) : ℂ) := Finset.sum_congr rfl fun χ _ => hterm χ
    _ = if h⁻¹ * g = 1 then (Fintype.card G : ℂ) else 0 := sum_char_dual (h⁻¹ * g)
    _ = if h = g then (Fintype.card G : ℂ) else 0 := by
        simp only [inv_mul_eq_one]

/-- **Fourier 反演**：`invFourier (fourier f) g = f g`。 -/
theorem fourier_inversion (f : G → ℂ) (g : G) : invFourier (fourier f) g = f g := by
  haveI : NeZero (Fintype.card G) := Fintype.instNeZeroNatCardOfNonempty
  have hN : ((Fintype.card G : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne (Fintype.card G))
  have hkey : ∑ χ : G →* ℂˣ, (∑ h : G, f h * ((χ h : ℂ))⁻¹) * (χ g : ℂ)
      = ∑ h : G, f h * (if h = g then ((Fintype.card G : ℕ) : ℂ) else 0) := by
    calc ∑ χ : G →* ℂˣ, (∑ h : G, f h * ((χ h : ℂ))⁻¹) * (χ g : ℂ)
        = ∑ χ : G →* ℂˣ, ∑ h : G, f h * ((χ h : ℂ))⁻¹ * (χ g : ℂ) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ h : G, ∑ χ : G →* ℂˣ, f h * ((χ h : ℂ))⁻¹ * (χ g : ℂ) :=
          Finset.sum_comm
      _ = ∑ h : G, f h * ∑ χ : G →* ℂˣ, ((χ h : ℂ))⁻¹ * (χ g : ℂ) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          ring
      _ = ∑ h : G, f h * (if h = g then ((Fintype.card G : ℕ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [sum_char_inv_mul]
  have hsum : ∑ h : G, f h * (if h = g then ((Fintype.card G : ℕ) : ℂ) else 0)
      = f g * ((Fintype.card G : ℕ) : ℂ) := by
    rw [Finset.sum_eq_single g]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb, mul_zero]
    · intro hg
      exact absurd (Finset.mem_univ g) hg
  simp only [invFourier, fourier]
  rw [hkey, hsum, mul_comm (f g) ((Fintype.card G : ℕ) : ℂ),
    ← mul_assoc, inv_mul_cancel₀ hN, one_mul]

/-! ## 第 4 级：Parseval 恒等式 -/

/-- **伴随性（Plancherel 核心）**：
`∑ g, f g · conj (invFourier F g) = (card G)⁻¹ · ∑ χ, fourier f χ · conj (F χ)`。 -/
theorem sum_mul_star_invFourier (f : G → ℂ) (F : (G →* ℂˣ) → ℂ) :
    ∑ g : G, f g * star (invFourier F g) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, fourier f χ * star (F χ) := by
  haveI : NeZero (Fintype.card G) := Fintype.instNeZeroNatCardOfNonempty
  have hN : ((Fintype.card G : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (NeZero.ne (Fintype.card G))
  have hNinv : star ((Fintype.card G : ℂ)⁻¹) = ((Fintype.card G : ℂ))⁻¹ := by
    have hcast : ((Fintype.card G : ℂ)) = ((Fintype.card G : ℝ) : ℂ) :=
      (Complex.ofReal_natCast (Fintype.card G)).symm
    rw [hcast, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hstar : ∀ g : G, star (invFourier F g)
      = (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, star (F χ) * ((χ g : ℂ))⁻¹ := by
    intro g
    calc star (invFourier F g)
        = star (∑ χ : G →* ℂˣ, F χ * (χ g : ℂ)) * ((Fintype.card G : ℂ))⁻¹ := by
          rw [invFourier, star_mul, hNinv]
      _ = (∑ χ : G →* ℂˣ, star (F χ * (χ g : ℂ))) * ((Fintype.card G : ℂ))⁻¹ := by
          rw [star_sum]
      _ = (∑ χ : G →* ℂˣ, star (F χ) * ((χ g : ℂ))⁻¹) * ((Fintype.card G : ℂ))⁻¹ := by
          congr 1
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [star_mul, star_char_apply_eq_inv]
          ring
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, star (F χ) * ((χ g : ℂ))⁻¹ := by
          ring
  calc ∑ g : G, f g * star (invFourier F g)
      = ∑ g : G, (Fintype.card G : ℂ)⁻¹ *
          (f g * ∑ χ : G →* ℂˣ, star (F χ) * ((χ g : ℂ))⁻¹) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [hstar g]
        ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g * ∑ χ : G →* ℂˣ,
          star (F χ) * ((χ g : ℂ))⁻¹ := by
        rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ∑ χ : G →* ℂˣ,
          f g * (star (F χ) * ((χ g : ℂ))⁻¹) := by
        congr 1
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, ∑ g : G,
          f g * (star (F χ) * ((χ g : ℂ))⁻¹) := by
        rw [Finset.sum_comm]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ,
          (∑ g : G, f g * ((χ g : ℂ))⁻¹) * star (F χ) := by
        congr 1
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, fourier f χ * star (F χ) := rfl

/-- **Parseval 恒等式（`ℂ` 上的 Hermite 内积版本）**：
`∑ g, f g · conj(f g) = (card G)⁻¹ · ∑ χ, \hat f(χ) · conj(\hat f(χ))`。 -/
theorem parseval (f : G → ℂ) :
    ∑ g : G, f g * star (f g) =
      (Fintype.card G : ℂ)⁻¹ * ∑ χ : G →* ℂˣ, fourier f χ * star (fourier f χ) := by
  have h1 : ∑ g : G, f g * star (f g) = ∑ g : G, f g * star (invFourier (fourier f) g) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [fourier_inversion]
  rw [h1, sum_mul_star_invFourier]

/-- **Parseval 恒等式（`ℝ` 上的 `normSq` 版本）**。 -/
theorem parseval_normSq (f : G → ℂ) :
    ∑ g : G, Complex.normSq (f g) =
      (Fintype.card G : ℝ)⁻¹ * ∑ χ : G →* ℂˣ, Complex.normSq (fourier f χ) := by
  have hterm : ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = z * star z := by
    intro z
    rw [Complex.star_def, Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  simp only [hterm]
  exact parseval f

/-! ## 第 4 级（续）：循环群特例 —— `fourier` 与 `qftMatrix` -/

section Cyclic

open scoped Matrix

/-- 索引等价 `Fin (2^n) ≃ Multiplicative (ZMod (2^n))`，`i ↦ ofAdd i`。 -/
noncomputable def zmodFinEquiv (n : ℕ) : Fin (2 ^ n) ≃ Multiplicative (ZMod (2 ^ n)) where
  toFun i := Multiplicative.ofAdd ((i.val : ℕ) : ZMod (2 ^ n))
  invFun g := ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩
  left_inv i := by
    apply Fin.ext
    change (((i.val : ℕ) : ZMod (2 ^ n)).val) = i.val
    rw [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt i.isLt
  right_inv g := by
    show Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod (2 ^ n)) = g
    rw [ZMod.natCast_zmod_val]
    rfl

@[simp]
theorem zmodFinEquiv_apply (n : ℕ) (i : Fin (2 ^ n)) :
    zmodFinEquiv n i = Multiplicative.ofAdd ((i.val : ℕ) : ZMod (2 ^ n)) := rfl

/-- 单位根 `ω = exp(2πi/2^n)` 在 `j : ZMod (2^n)` 处：`↑(ZMod.toCircle j) = ω^j`。 -/
theorem circle_toCircle_eq_omega_pow (n : ℕ) (j : ZMod (2 ^ n)) :
    ((ZMod.toCircle j : Circle) : ℂ) = (QFT.omega n) ^ j.val := by
  rw [ZMod.toCircle_apply, QFT.omega_eq, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- 循环群 `Multiplicative (ZMod (2^n))` 上按 `k` 编号的字符 `χ_k(j) = ω^{k·j}`。 -/
noncomputable def qftChar (n : ℕ) (k : ZMod (2 ^ n)) :
    Multiplicative (ZMod (2 ^ n)) →* ℂˣ :=
  haveI : NeZero (2 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  Circle.toUnits.comp ((k.val • ZMod.toCircle).toMonoidHom)

/-- `qftChar` 在 `j` 处的值：`χ_k(j) = ω^{k·j}`。 -/
theorem qftChar_apply (n : ℕ) (k j : ZMod (2 ^ n)) :
    ((qftChar n k (Multiplicative.ofAdd j) : ℂˣ) : ℂ) =
      (QFT.omega n) ^ (k.val * j.val) := by
  haveI : NeZero (2 ^ n) := ⟨pow_ne_zero n (by norm_num)⟩
  have h1 : ((qftChar n k (Multiplicative.ofAdd j) : ℂˣ) : ℂ) =
      ((ZMod.toCircle j : Circle) : ℂ) ^ k.val := by
    simp [qftChar, Circle.coe_pow]
  rw [h1, circle_toCircle_eq_omega_pow, ← pow_mul, Nat.mul_comm]

/-- `qftChar` 是单射：`ω` 是本原 `2^n` 次单位根。 -/
theorem qftChar_injective (n : ℕ) : Function.Injective (qftChar n) := by
  intro k l hkl
  have hval : k.val = l.val := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hk := ZMod.val_lt k
      have hl := ZMod.val_lt l
      simp only [pow_zero] at hk hl
      omega
    · have h1v : (1 : ZMod (2 ^ n)).val = 1 := by
        have h1 : (1 : ZMod (2 ^ n)) = ((1 : ℕ) : ZMod (2 ^ n)) := (Nat.cast_one).symm
        rw [h1, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      have hgen : ((qftChar n k (Multiplicative.ofAdd (1 : ZMod (2 ^ n))) : ℂˣ) : ℂ) =
          ((qftChar n l (Multiplicative.ofAdd (1 : ZMod (2 ^ n))) : ℂˣ) : ℂ) := by
        rw [hkl]
      rw [qftChar_apply, qftChar_apply, h1v, Nat.mul_one, Nat.mul_one] at hgen
      exact (QFT.omega_isPrimitiveRoot n).pow_inj (ZMod.val_lt k) (ZMod.val_lt l) hgen
  exact ZMod.val_injective (2 ^ n) hval

/-- `qftChar` 恰枚举所有字符：`ZMod (2^n)` 与对偶群 `(Multiplicative (ZMod (2^n)) →* ℂˣ)`
等势，故单射即双射。 -/
theorem qftChar_bijective (n : ℕ) : Function.Bijective (qftChar n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨qftChar_injective n, ?_⟩
  rw [card_monoidHom_units, Fintype.card_multiplicative, ZMod.card]

/-- **循环群上的 Fourier 变换 = 共轭 QFT 矩阵**。

对 `G = Multiplicative (ZMod (2^n))`，把 `f` 看成向量 `fun i : Fin (2^n) => f (i : ZMod (2^n))`，
则按 `k : ZMod (2^n)` 编号的字符分量满足
`fourier f (qftChar n k) = (qftCoeff n)⁻¹ · (star (qftMatrix n) *ᵥ f) k`。
即 `fourier` 在循环群上就是（共轭的）QFT 矩阵作用，这与 `QFT.lean` 中
`qft_unitary : star (qftMatrix n) * qftMatrix n = 1` 的酉性互相印证。 -/
theorem fourier_qftMatrix (n : ℕ) (f : Multiplicative (ZMod (2 ^ n)) → ℂ)
    (k : ZMod (2 ^ n)) :
    fourier f (qftChar n k) =
      (QFT.qftCoeff n)⁻¹ * (star (QFT.qftMatrix n) *ᵥ
        (fun i : Fin (2 ^ n) => f (Multiplicative.ofAdd ((i.val : ℕ) : ZMod (2 ^ n)))))
        ⟨k.val, ZMod.val_lt k⟩ := by
  have hq : QFT.qftCoeff n ≠ 0 := by
    have hpos : (0 : ℝ) < Real.sqrt (((2 ^ n : ℕ) : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hne : ((Real.sqrt (((2 ^ n : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hpos.ne'
    unfold QFT.qftCoeff
    exact inv_ne_zero hne
  have hL : fourier f (qftChar n k) =
      ∑ i : Fin (2 ^ n), f (Multiplicative.ofAdd ((i.val : ℕ) : ZMod (2 ^ n))) *
        ((QFT.omega n) ^ (k.val * i.val))⁻¹ := by
    rw [fourier, ← Equiv.sum_comp (zmodFinEquiv n)
      (fun g => f g * ((qftChar n k g : ℂ))⁻¹)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zmodFinEquiv_apply, qftChar_apply, ZMod.val_natCast,
      Nat.mod_eq_of_lt i.isLt]
  have hR : (star (QFT.qftMatrix n) *ᵥ
        (fun i : Fin (2 ^ n) => f (Multiplicative.ofAdd ((i.val : ℕ) : ZMod (2 ^ n)))))
        ⟨k.val, ZMod.val_lt k⟩ =
      ∑ i : Fin (2 ^ n),
        (QFT.qftCoeff n * ((QFT.omega n) ^ (k.val * i.val))⁻¹) *
          f (Multiplicative.ofAdd ((i.val : ℕ) : ZMod (2 ^ n))) := by
    rw [Matrix.mulVec_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.row, Matrix.star_apply, QFT.qftMatrix, star_mul, QFT.star_coeff,
      QFT.star_omega_pow, Nat.mul_comm i.val k.val]
    ring
  rw [hL, hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  ring

end Cyclic

end

end AbelianFourier
end QC

/-! ## 公理审计（`#print axioms`） -/

#print axioms QC.AbelianFourier.char_ne_one_iff
#print axioms QC.AbelianFourier.sum_char_eq_zero
#print axioms QC.AbelianFourier.sum_trivial_char
#print axioms QC.AbelianFourier.char_orthogonal
#print axioms QC.AbelianFourier.sum_char_dual
#print axioms QC.AbelianFourier.sum_char_inv_mul
#print axioms QC.AbelianFourier.fourier_inversion
#print axioms QC.AbelianFourier.sum_mul_star_invFourier
#print axioms QC.AbelianFourier.parseval
#print axioms QC.AbelianFourier.parseval_normSq
#print axioms QC.AbelianFourier.qftChar_apply
#print axioms QC.AbelianFourier.qftChar_bijective
#print axioms QC.AbelianFourier.fourier_qftMatrix

