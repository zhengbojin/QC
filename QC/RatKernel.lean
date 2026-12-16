/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Basic

/-!
# QC, Part 8: 小型 ring 内核（有理数基础算术）

Lean 核心库的 `Rat` 运算（`add`、`mul`、`div`、`inv`）在内核中**不可归约**，
因此无 Mathlib 时 `2 + 2 = 4`、`1/2 + 1/2 = 1` 这类基础等式无法由 `rfl`/`decide` 证明。

本文件提供一个**小型 ring 内核**：把基础算术拆成一条固定的重写链

    `Rat.div_def` → `Rat.inv_def` → `Rat.mul_def` → `Rat.add_def` → `rfl`

即先把有理数运算经核心库的三条**桥接引理**改写到 `Rat.normalize`（分子/分母为
`Int`/`Nat`，内核可归约），再让内核完成整数算术并约分。

结果是一组 `[simp]` 引理，覆盖本工程需要的全部基础算术：
`1/2 + 1/2 = 1`、`1/2 + (-1/2) = 0`、`1/4 + 1/4 = 1/2`、`1/4 + (-1/4) = 0`、
`1 + 1 = 2`、`2 + 2 = 4`、`2 · 2 = 4`、`1 - 1 = 0`、`1/2 · 2 = 1`。

**依据**（全部为核心库已有内容，不引入任何自定义公理）：
* `Rat.div_def : a / b = a * b⁻¹`；
* `Rat.inv_def : a⁻¹ = Rat.divInt (↑a.den) a.num`；
* `Rat.mul_def : a * b = Rat.normalize (a.num * b.num) (a.den * b.den)`；
* `Rat.add_def : a + b = Rat.normalize (a.num * ↑b.den + b.num * ↑a.den) (a.den * b.den)`；
* `Rat.divInt`、`Rat.normalize`、`Rat.neg` 在核心库中是**透明定义**（内核可归约），
  且数字字面量满足 `(n : Rat) = Rat.ofInt n`。
-/

set_option autoImplicit false

namespace QC
namespace RatKernel

/-- `1/2 + 1/2 = 1`。 -/
@[simp] theorem half_add_half : (1/2 : Rat) + (1/2 : Rat) = 1 := by
  rw [Rat.div_def]
  rw [Rat.inv_def]
  rw [Rat.mul_def]
  rw [Rat.add_def]
  rfl

/-- `1/2 + (-1/2) = 0`。 -/
@[simp] theorem half_add_neg_half : (1/2 : Rat) + (-(1/2 : Rat)) = 0 := by
  rw [Rat.div_def]
  rw [Rat.inv_def]
  rw [Rat.mul_def]
  rw [Rat.add_def]
  rfl

/-- `1/4 + 1/4 = 1/2`。 -/
@[simp] theorem quarter_add_quarter : (1/4 : Rat) + (1/4 : Rat) = (1/2 : Rat) := by
  rw [Rat.div_def]
  rw [Rat.inv_def]
  rw [Rat.mul_def]
  rw [Rat.add_def]
  rw [Rat.div_def]
  rw [Rat.inv_def]
  rw [Rat.mul_def]
  rfl

/-- `1/4 + (-1/4) = 0`。 -/
@[simp] theorem quarter_add_neg_quarter : (1/4 : Rat) + (-(1/4 : Rat)) = 0 := by
  rw [Rat.div_def]
  rw [Rat.inv_def]
  rw [Rat.mul_def]
  rw [Rat.add_def]
  rfl

/-- `1/2 · 2 = 1`。 -/
@[simp] theorem half_mul_two : (1/2 : Rat) * 2 = 1 := by
  rw [Rat.div_def]
  rw [Rat.mul_assoc]
  rw [Rat.inv_mul_cancel 2 (by decide)]
  rw [Rat.mul_one]

/-- `1 + 1 = 2`。 -/
@[simp] theorem one_add_one : (1 : Rat) + 1 = 2 := by
  rw [Rat.add_def]
  rfl

/-- `2 + 2 = 4`。 -/
@[simp] theorem two_add_two : (2 : Rat) + 2 = 4 := by
  rw [Rat.add_def]
  rfl

/-- `2 · 2 = 4`。 -/
@[simp] theorem two_mul_two : (2 : Rat) * 2 = 4 := by
  rw [Rat.mul_def]
  rfl

/-- `1 - 1 = 0`。 -/
@[simp] theorem one_sub_one : (1 : Rat) - 1 = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_def]
  rfl

/-- 双重否定（显式 `Rat.neg` 版，供 `simp` 在显式 `Rat.neg` 上下文中使用）。 -/
@[simp] theorem neg_neg' (a : Rat) : Rat.neg (Rat.neg a) = a := Rat.neg_neg a

/-- `1 + (-1) = 0`。 -/
@[simp] theorem one_add_neg_one : (1 : Rat) + (-(1 : Rat)) = 0 := Rat.add_neg_cancel 1

/-- `(-1) + 1 = 0`。 -/
@[simp] theorem neg_one_add_one : (-(1 : Rat)) + 1 = 0 := Rat.neg_add_cancel 1

/-- `(-1/2) + 1/2 = 0`。 -/
@[simp] theorem neg_half_add_half : (-(1/2 : Rat)) + (1/2 : Rat) = 0 :=
  Rat.neg_add_cancel (1/2 : Rat)

/-- `(1/2) · (1/2) = 1/4`。 -/
@[simp] theorem half_mul_half : (1/2 : Rat) * (1/2 : Rat) = (1/4 : Rat) := by
  have hhalf : (1/2 : Rat) = Rat.normalize 1 2 (by decide) := by
    rw [Rat.div_def]
    rw [Rat.inv_def]
    rw [Rat.mul_def]
    rfl
  have hquarter : (1/4 : Rat) = Rat.normalize 1 4 (by decide) := by
    rw [Rat.div_def]
    rw [Rat.inv_def]
    rw [Rat.mul_def]
    rfl
  calc
    (1/2 : Rat) * (1/2 : Rat) = Rat.normalize 1 2 (by decide) * Rat.normalize 1 2 (by decide) := by
      exact congrArg (fun x : Rat => x * x) hhalf
    _ = Rat.normalize 1 4 (by decide) := by rw [Rat.mul_def]; rfl
    _ = (1/4 : Rat) := hquarter.symm

/-- `2 · (1/2) = 1`。 -/
@[simp] theorem two_mul_half : (2 : Rat) * (1/2 : Rat) = 1 := by
  rw [Rat.mul_comm]
  exact half_mul_two

/-- `2 · (1/4) = 1/2`。 -/
@[simp] theorem two_mul_quarter : (2 : Rat) * (1/4 : Rat) = (1/2 : Rat) := by
  have hquarter : (1/4 : Rat) = Rat.normalize 1 4 (by decide) := by
    rw [Rat.div_def]
    rw [Rat.inv_def]
    rw [Rat.mul_def]
    rfl
  have hhalf : (1/2 : Rat) = Rat.normalize 1 2 (by decide) := by
    rw [Rat.div_def]
    rw [Rat.inv_def]
    rw [Rat.mul_def]
    rfl
  calc
    (2 : Rat) * (1/4 : Rat) = (2 : Rat) * Rat.normalize 1 4 (by decide) := by
      exact congrArg (fun x : Rat => (2 : Rat) * x) hquarter
    _ = Rat.normalize 1 2 (by decide) := by rw [Rat.mul_def]; rfl
    _ = (1/2 : Rat) := hhalf.symm

/-- `2 + 1 = 3`。 -/
@[simp] theorem two_add_one : (2 : Rat) + 1 = 3 := by
  rw [Rat.add_def]
  rfl

/-- `3 + 1 = 4`。 -/
@[simp] theorem three_add_one : (3 : Rat) + 1 = 4 := by
  rw [Rat.add_def]
  rfl

end RatKernel
end QC
