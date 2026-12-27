/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
/-!
# QC, Part 0: 基础记号

本工程只依赖 Lean 核心库（无 Mathlib）。原文使用代数数域 `ℚ̄`，但全部论证只涉及
有理系数运算，故统一取实部/系数域为 `ℚ = Rat`。

* `Q`：有理数域。
-/

set_option autoImplicit false

namespace QC

/-- 系数域：有理数域。 -/
abbrev Q := Rat

/-- `a - 0 = a`（核心库未把 `Rat.sub_eq_add_neg` 注册为 simp 引理，这里补上）。 -/
@[simp] theorem sub_zero (a : Q) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

/-- `0 - a = -a`。 -/
@[simp] theorem zero_sub (a : Q) : 0 - a = -a := by
  rw [Rat.sub_eq_add_neg, Rat.zero_add]

/-! 核心库未把下列 `Rat` 引理注册为 `simp` 引理，这里补注册（只是别名，不引入新内容）。 -/

@[simp] theorem add_zero (a : Q) : a + 0 = a := Rat.add_zero a

@[simp] theorem zero_add (a : Q) : 0 + a = a := Rat.zero_add a

@[simp] theorem mul_zero (a : Q) : a * 0 = 0 := Rat.mul_zero a

@[simp] theorem zero_mul (a : Q) : 0 * a = 0 := Rat.zero_mul a

@[simp] theorem mul_one (a : Q) : a * 1 = a := Rat.mul_one a

@[simp] theorem one_mul (a : Q) : 1 * a = a := Rat.one_mul a

@[simp] theorem neg_zero_q : -(0 : Q) = 0 := Rat.neg_zero

@[simp] theorem neg_neg_q (a : Q) : - -a = a := Rat.neg_neg a

@[simp] theorem neg_add_q (a b : Q) : -(a + b) = -a + -b := Rat.neg_add

end QC
