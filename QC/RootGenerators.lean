/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mathlib

/-!
# QC.RootGen：以素数的 `r` 次根为生成元——不可约性、共轭性与代数盲性

## 背景

mp/IVM 的生成元取为素数的平方根：第 `i` 个生成元是 `√p_i`；"分号模式"下同一生成元
还有 `-√p_i` 一侧，即 `±√p` 两个符号分支。二元情形下起作用的一条代数事实是
**`±√p` 盲性**：`√p` 与 `-√p` 在 `ℚ` 上有相同的极小多项式 `X² - p`，因此
**任何以有理数为系数的多项式方程都不能区分这两个共轭**。
（mp 中 `Mp.PrimeSqrtLinearIndep.minpoly_sqrt_natCast_of_not_isSquare` 给出的正是
`minpoly ℚ (√d) = X² - C d`；`r = 2` 时本文件的结论覆盖该情形。）

本文件把这一二元的"盲性"推广到 **`r` 元**：取 `p` 为素数、`α` 为 `p` 的一个 `r` 次根
（`α^r = p`，例如 `α = p^{1/r} ∈ ℂ`），`ζ` 为一个本原 `r` 次单位根，则共轭
`α, ζα, ζ²α, …, ζ^{r-1}α` 在 `ℚ` 上的极小多项式都是 `X^r - C p`，并且
**任何在 `α` 处为零的有理系数多项式在所有共轭处都为零**（"代数方程不能区分共轭"）。

对照本仓库 `QC.SqrtTwo`：`sqrt_two_irrational` / `no_rational_sqrt_two` 是 `r = 2`、
`p = 2` 时"低次有理运算留在 `ℚ` 内"的无理性实例；本文件给出的是对所有素数与所有
`r ≥ 1` 一致的代数结构解释。

## 主结果（全部机检；无 `sorry`/`admit`/自造 `axiom`/`native_decide`）

**第 1 级（不可约性）**

* `irreducible_X_pow_sub_prime`：对素数 `p` 与任意 `r ≥ 1`，
  `Irreducible (X ^ r - C (p : ℚ))`（用 Eisenstein 判据）；
* `irreducible_X_sq_sub_prime`：特例 `r = 2`；
* 辅助 `isEisensteinAt_X_pow_sub_C_int`：整系数版本在理想 `(p) ⊂ ℤ` 处满足 Eisenstein 条件。

**第 2 级（共轭性）**

* `conj_pow`：若 `α ^ r = p`、`ζ` 为本原 `r` 次单位根，则 `(ζ * α) ^ r = p`；
* `conj_isRoot`：`ζ * α` 是 `X ^ r - C (p : ℚ)` 的根（`Polynomial.aeval` 意义）。

**第 3 级（代数盲性，主定理）**

* `minpoly_eq`：`α ^ r = p`、`p.Prime` 时 `minpoly ℚ α = X ^ r - C (p : ℚ)`；
* `blindness`（主定理）：`hα : α ^ r = p`、`hζ : IsPrimitiveRoot ζ r`、`P : ℚ[X]`、
  `hP : P(α) = 0` ⟹ `P(ζ * α) = 0`；
* `blindness_set`（推论）：共轭族 `{ζ^j * α | j : ℕ}` 中每个元素都是同一批有理多项式的根；
* 辅助 `blindness_of_pow_eq_one`（`ζ ^ r = 1` 即可，不必本原）与
  `blindness_neg`（`r = 2`、`ζ = -1` 的经典 `±√p` 情形）。

## 边界（重要）

1. **盲性不蕴含经典分离。** 本文件的结论是纯代数的不可能性（有理多项式无法区分共轭），
   它不涉及计算模型、时间界或语言分离，不能推出 `P ≠ NP` 之类的经典分离结论。
   代数上的"不可区分"只在"用手上有理多项式去分辨"这一层面成立，与图灵机能否分离无关。
2. **与 Boolean 层 `κ` 的塌缩无关。** `QC.BitKappa.kappaB_eq_zero` 说的是：不限制验证器
   可计算性时，Boolean 层的最小证书长度恒为 `0`（证书计数约定本身没有内容）。那是
   "计数/证书"层面的塌缩，与这里"代数方程不能区分共轭"是两件不同的事，
   不能把任一侧的结论借用为另一侧的结论。
3. **`r` 元分支需要重建二元 `trigger` 公理。** mp 中"读标记符号 → 恰 2 个后继"这一二元
   符号分支是由机器的公理 `NTM2.h_branch_rule`（读标记符号 → 转移结果集基数恰为 `2`，
   读数据符号 → 恰为 `1`）承载的，**不是**由代数盲性推出的。推广到 `r` 元时，
   "读标记符号 → 恰 `r` 个后继"的触发/分支规则需要作为新的显式公理（或参数）重新建立；
   本文件不提供这条公理，本文件只提供"分支之后各共轭在有理多项式下不可区分"这一侧的
   代数事实。换言之：盲性说明"无法用代数方程认出来的是哪一支"，但"有几支、如何触发"
   仍须由计算模型另行规定。

## 实现说明

* 依赖 `Mathlib`。不可约性走 Eisenstein 判据 `Polynomial.IsEisensteinAt.irreducible`：
  先在 `ℤ[X]` 中证明 `X^r - C p` 在素理想 `(p)` 处 Eisenstein
  （`coeff 0 = -p ∉ (p)^2` 由 `p^2 ∤ p` 得到），再用 Gauss 引理
  `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map` 过渡到 `ℚ[X]`。
  （本 Mathlib 版本没有 `Polynomial.Eisenstein` / `Polynomial.eisenstein_irreducible`
  这一组名字；对应的 API 是 `Polynomial.IsEisensteinAt` 与
  `Polynomial.IsEisensteinAt.irreducible`。）
* `minpoly_eq` 由 `minpoly.eq_of_irreducible_of_monic` 配合第 1 级的不可约性得到；
  其中 `r ≥ 1` 由 `hα` 与 `p` 为素数反证得出（`r = 0` 时 `1 = p` 与素数矛盾）。
* `blindness` 的证明只用极小多项式整除性：`aeval α P = 0 → minpoly ℚ α ∣ P`，
  而 `minpoly ℚ α = X^r - C p` 在共轭 `ζα` 处为零，故 `P` 在 `ζα` 处也为零。
* 公理审计见文件末尾 `#print axioms`；预期只出现 Lean 核心公理 `propext`、
  `Classical.choice`、`Quot.sound`（部分定理更少）。
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace QC
namespace RootGen

open Polynomial

/-! ## 第 1 级：不可约性 -/

/-- **第 1 级（辅助）**：`X ^ r - C p`（`p : ℤ`、`r ≥ 1`）在素理想
`(p) = Ideal.span {p}` 处满足 Eisenstein 条件。

证明：首项系数 `1` 不在 `(p)` 中；除首项外系数均属于 `(p)`（常数项为 `-p`，其余为 `0`）；
常数项 `-p ∉ (p)^2`，因为 `p^2 ∣ p` 会与 `p` 是素元矛盾。 -/
theorem isEisensteinAt_X_pow_sub_C_int {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (X ^ r - C (p : ℤ)).IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hPne : Ideal.span {(p : ℤ)} ≠ ⊤ := by
    intro htop
    exact hprime.not_unit (Ideal.span_singleton_eq_top.mp htop)
  have hr0 : r ≠ 0 := by omega
  have hnat : (X ^ r - C (p : ℤ)).natDegree = r := natDegree_X_pow_sub_C
  have hmonic : (X ^ r - C (p : ℤ)).Monic := monic_X_pow_sub_C (p : ℤ) hr0
  have hcoeff0 : (X ^ r - C (p : ℤ)).coeff 0 = -(p : ℤ) := by
    simp [coeff_X_pow, show (0 : ℕ) ≠ r by omega]
  refine hmonic.isEisensteinAt_of_mem_of_notMem hPne ?_ ?_
  · intro n hn
    rw [hnat] at hn
    by_cases hn0 : n = 0
    · subst hn0
      rw [hcoeff0, Ideal.mem_span_singleton]
      exact ⟨-1, by ring⟩
    · have hzero : (X ^ r - C (p : ℤ)).coeff n = 0 := by
        simp [coeff_X_pow, hn0, show n ≠ r by omega]
      rw [hzero]
      exact Ideal.zero_mem _
  · rw [hcoeff0]
    intro hmem
    rw [Ideal.span_singleton_pow (p : ℤ) 2, Ideal.mem_span_singleton] at hmem
    have hdvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := dvd_neg.mp hmem
    have hdvd_nat : p ^ 2 ∣ p := by
      apply Int.natCast_dvd_natCast.mp
      simpa using hdvd
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd_nat
    have hlt : p < p ^ 2 := by
      have h1 : 1 < p := hp.one_lt
      have := Nat.mul_lt_mul_of_pos_left h1 hp.pos
      simpa [pow_two, mul_one] using this
    exact (not_le.mpr hlt) hle

/-- **第 1 级（不可约性，主结果）**：对素数 `p` 与任意 `r ≥ 1`，
`X ^ r - C p` 在 `ℚ` 上不可约。

证明：`ℤ[X]` 中的 `X ^ r - C p` 在 `(p)` 处 Eisenstein，故在 `ℤ` 上不可约；它是首一多项式，
由 Gauss 引理 `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`，
其到 `ℚ[X]` 的像 `X ^ r - C p` 不可约。 -/
theorem irreducible_X_pow_sub_prime {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Irreducible (X ^ r - C (p : ℚ)) := by
  have hr0 : r ≠ 0 := by omega
  have hmonic : (X ^ r - C (p : ℤ)).Monic := monic_X_pow_sub_C (p : ℤ) hr0
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime := by
    refine (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr ?_
    exact Nat.prime_iff_prime_int.mp hp
  have h_int : Irreducible (X ^ r - C (p : ℤ)) :=
    (isEisensteinAt_X_pow_sub_C_int hp hr).irreducible hprime hmonic.isPrimitive (by
      rw [natDegree_X_pow_sub_C]
      omega)
  have hmap : (X ^ r - C (p : ℤ)).map (algebraMap ℤ ℚ) = X ^ r - C (p : ℚ) := by
    simp
  have hiff :=
    Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (R := ℤ) (K := ℚ) hmonic
  rw [hmap] at hiff
  exact hiff.mp h_int

/-- **第 1 级（特例 `r = 2`）**：`X ^ 2 - C p` 在 `ℚ` 上不可约（`±√p` 的极小多项式）。 -/
theorem irreducible_X_sq_sub_prime {p : ℕ} (hp : p.Prime) :
    Irreducible (X ^ 2 - C (p : ℚ)) :=
  irreducible_X_pow_sub_prime (r := 2) hp (by norm_num)

/-! ## 第 2 级：共轭性 -/

/-- **第 2 级（共轭性）**：若 `α ^ r = p` 且 `ζ` 为本原 `r` 次单位根，则
`(ζ * α) ^ r = p`——`ζ * α` 仍是 `p` 的 `r` 次根。 -/
theorem conj_pow {p r : ℕ} {α ζ : ℂ} (hα : α ^ r = (p : ℂ)) (hζ : IsPrimitiveRoot ζ r) :
    (ζ * α) ^ r = (p : ℂ) := by
  rw [mul_pow, hα, hζ.pow_eq_one, one_mul]

/-- **第 2 级（共轭性是根）**：`ζ * α` 是 `X ^ r - C (p : ℚ)` 的根
（在 `Polynomial.aeval` 意义下，即 `ℚ[X]` 经 `ℚ → ℂ` 在 `ζ * α` 处取值）。 -/
theorem conj_isRoot {p r : ℕ} {α ζ : ℂ} (hα : α ^ r = (p : ℂ))
    (hζ : IsPrimitiveRoot ζ r) :
    (Polynomial.aeval (ζ * α)) (X ^ r - C (p : ℚ)) = 0 := by
  have hpow : (ζ * α) ^ r = (p : ℂ) := conj_pow hα hζ
  simp [hpow]

/-! ## 第 3 级：代数盲性（主定理） -/

/-- **辅助**：若 `α ^ r = p` 且 `p` 为素数，则 `r ≥ 1`。（`r = 0` 时 `α ^ 0 = 1 = p`
与素数的定义矛盾。） -/
theorem one_le_of_pow_eq_prime {p r : ℕ} (hp : p.Prime) {α : ℂ}
    (hα : α ^ r = (p : ℂ)) : 1 ≤ r := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · exfalso
    rw [h0, pow_zero] at hα
    have hp1 : p = 1 := by
      have h : ((p : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by simpa using hα.symm
      exact Nat.cast_injective h
    exact hp.ne_one hp1
  · exact hpos

/-- **第 3 级（极小多项式）**：若 `α ^ r = p` 且 `p` 为素数，则
`minpoly ℚ α = X ^ r - C p`。 -/
theorem minpoly_eq {p r : ℕ} (hp : p.Prime) {α : ℂ} (hα : α ^ r = (p : ℂ)) :
    minpoly ℚ α = X ^ r - C (p : ℚ) := by
  have hr : 1 ≤ r := one_le_of_pow_eq_prime hp hα
  have hirr : Irreducible (X ^ r - C (p : ℚ)) := irreducible_X_pow_sub_prime hp hr
  have hroot : (Polynomial.aeval α) (X ^ r - C (p : ℚ)) = 0 := by
    simp [hα]
  have hmonic : (X ^ r - C (p : ℚ)).Monic := monic_X_pow_sub_C (p : ℚ) (by omega)
  exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm

/-- **第 3 级（核心引理，弱化形式）**：只要 `ζ ^ r = 1`（不必本原），共轭 `ζ * α`
就与 `α` 满足相同的有理多项式方程。

证明：`aeval α P = 0` 给出 `minpoly ℚ α ∣ P`（`minpoly.dvd`）；由 `minpoly_eq`，
`minpoly ℚ α = X^r - C p`；而 `(ζ * α)^r = ζ^r * α^r = p`，故 `X^r - C p` 在 `ζα`
处为零；整除性于是把 `P(ζα) = 0` 传过去。 -/
theorem blindness_of_pow_eq_one {p r : ℕ} (hp : p.Prime) {α ζ : ℂ}
    (hα : α ^ r = (p : ℂ)) (hζ : ζ ^ r = 1) (P : Polynomial ℚ)
    (hP : (Polynomial.aeval α) P = 0) :
    (Polynomial.aeval (ζ * α)) P = 0 := by
  have hmin : minpoly ℚ α = X ^ r - C (p : ℚ) := minpoly_eq hp hα
  have hdvd : minpoly ℚ α ∣ P := minpoly.dvd ℚ α hP
  have hroot : (Polynomial.aeval (ζ * α)) (minpoly ℚ α) = 0 := by
    rw [hmin]
    have hpow : (ζ * α) ^ r = (p : ℂ) := by
      rw [mul_pow, hα, hζ, one_mul]
    simp [hpow]
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, Polynomial.aeval_mul, hroot, zero_mul]

/-- **第 3 级（主定理：代数盲性）**：设 `p` 为素数、`α ^ r = p`、`ζ` 为本原 `r` 次单位根。
若有理系数多项式 `P` 在 `α` 处为零，则 `P` 在共轭 `ζ * α` 处也为零。

即：**有理多项式方程不能区分 `α` 与它的共轭 `ζα`**。 -/
theorem blindness {p r : ℕ} (hp : p.Prime) {α ζ : ℂ} (hα : α ^ r = (p : ℂ))
    (hζ : IsPrimitiveRoot ζ r) (P : Polynomial ℚ)
    (hP : (Polynomial.aeval α) P = 0) :
    (Polynomial.aeval (ζ * α)) P = 0 :=
  blindness_of_pow_eq_one hp hα hζ.pow_eq_one P hP

/-- **第 3 级（推论：共轭族整体盲）**：对每个 `j : ℕ`，`ζ ^ j * α` 都是
"在 `α` 处为零的有理多项式"的根。也就是说，整个共轭族
`{ζ ^ j * α | j : ℕ}` 落在同一批有理多项式的零点集里——"代数方程不能区分共轭"。

（`j` 遍历所有自然数；由于 `ζ` 的阶为 `r`，`ζ ^ j` 只取 `r` 个不同的值。） -/
theorem blindness_set {p r : ℕ} (hp : p.Prime) {α ζ : ℂ} (hα : α ^ r = (p : ℂ))
    (hζ : IsPrimitiveRoot ζ r) :
    ∀ j : ℕ, ∀ P : Polynomial ℚ, (Polynomial.aeval α) P = 0 →
      (Polynomial.aeval (ζ ^ j * α)) P = 0 := by
  intro j P hP
  apply blindness_of_pow_eq_one hp hα ?_ P hP
  rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

/-- **第 4 级（与二元情形的对照）**：`r = 2`、`ζ = -1` 时，盲性就是经典的 `±√p` 盲性：
`α` 与 `-α` 满足相同的有理多项式方程。

（取 `α = √p` 即得：`P(√p) = 0 → P(-√p) = 0`，这里 `P : ℚ[X]`。） -/
theorem blindness_neg {p : ℕ} (hp : p.Prime) {α : ℂ} (hα : α ^ 2 = (p : ℂ))
    (P : Polynomial ℚ) (hP : (Polynomial.aeval α) P = 0) :
    (Polynomial.aeval (-α)) P = 0 := by
  have hζ : ((-1 : ℂ)) ^ 2 = 1 := by norm_num
  have h := blindness_of_pow_eq_one (r := 2) hp hα hζ P hP
  simpa using h

/-! ## 公理审计 -/

#print axioms isEisensteinAt_X_pow_sub_C_int
#print axioms irreducible_X_pow_sub_prime
#print axioms irreducible_X_sq_sub_prime
#print axioms conj_pow
#print axioms conj_isRoot
#print axioms one_le_of_pow_eq_prime
#print axioms minpoly_eq
#print axioms blindness_of_pow_eq_one
#print axioms blindness
#print axioms blindness_set
#print axioms blindness_neg

end RootGen
end QC
