/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Basic

/-!
# QC, Part 6: 轴 A —— 字符正交与几何和（QFT 折叠的代数核心）

本文件机检"折叠—资源双轴"中**轴 A** 的数学核心：QFT 之所以能把阿贝尔隐子群问题
一次性"折叠"，是因为**非平凡字符的几何和为零**。形式化分三层：

1. **`FieldLike` 公理接口**：自足的极小公理集（交换环 + 无零因子 + 加法逆），
   任何域都满足。这是**定理的前提**（类似 `Machine` 的公理化），不引入全局公理。
2. **几何和定理**（在任意 `FieldLike` 上，全部机检）：
   - 望远镜恒等式 `(x − 1)·Σ_{j<n} x^j = x^n − 1`；
   - **正交性（折叠）**：若 `x^n = 1` 且 `x^m ≠ 1`，则 `Σ_{j<n} x^{m·j} = 0`；
   - δ 情形：`Σ_{j<n} 1 = n·1`（平凡字符的和为群阶在域中的像）。
3. **具体实例 `RatField`**：把公理接口实例化到 ℚ（核心库 `Rat` 的域引理逐一满足），
   机检 **ℤ/2 的字符正交**：`geomSum RatField (−1) 2 = 0`，
   即 `1 + (−1) = 0`（Hadamard = ℤ/2 上的 QFT，其两行正交）。

**与阿贝尔 HSP / QFT 的对应**（数学内容，见文档）
取 `x = ζ_n = e^{2πi/n}`：字符 `χ_k(j) = ζ^{k·j}`。两个不同字符 `χ_k, χ_l` 的
"内积" `Σ_j χ_k(j)·χ_l(j)⁻¹ = Σ_j ζ^{(k−l)j}`，由上述定理（`m = (k−l) mod n`）为零；
同一字符则为 `n`。这正是 QFT 对角化群代数、把隐藏子群的信息集中到对偶子群
（`H^⊥`）上的代数机制——"可折叠性"的精确含义。

**边界（如实说明）**
* 实例只做到 ℚ 上的 `n = 2`（`x = −1`）；ℚ(ζ_n)、ℂ 上的实例需要构造分圆域/复数，
  本工程无 Mathlib，不做。抽象定理对**所有** `FieldLike` 成立。
* 本模块机检 HSP 算法的代数核心（正交性 = "可折叠"那一步），
  不机检完整算法（制备叠加态 → QFT → 采样 → 恢复 H）。
-/

set_option autoImplicit false

namespace QC

/-- 正交性论证所需的极小域公理集：交换环 + 无零因子。
    任何域（ℚ、ℚ(ζ_n)、ℂ）都满足；本工程用它作定理前提。 -/
structure FieldLike where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  mul : carrier → carrier → carrier
  neg : carrier → carrier
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

namespace FieldLike

variable (R : FieldLike)

/-- 减法：`a − b := a + (−b)`。 -/
def sub (a b : R.carrier) : R.carrier := R.add a (R.neg b)

/-- 幂。 -/
def pow (x : R.carrier) : Nat → R.carrier
  | 0 => R.one
  | n + 1 => R.mul (pow x n) x

/-- 几何和：`Σ_{j < n} x^j`。 -/
def geomSum (x : R.carrier) : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (geomSum x n) (pow R x n)

/-- `n` 个 `1` 之和（群阶在域中的像）。 -/
def natSum : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (natSum n) R.one

/-! ## 公理集的基本推论 -/

/-- `a + 0 = a`。 -/
theorem add_zero (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

/-- `-a + a = 0`。 -/
theorem neg_add_cancel (a : R.carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

/-- 加法逆唯一：`a + b = 0 ⇒ b = -a`。 -/
theorem unique_neg (a b : R.carrier) (h : R.add a b = R.zero) : b = R.neg a := by
  calc
    b = R.add R.zero b := by rw [R.zero_add]
    _ = R.add (R.add (R.neg a) a) b := by rw [neg_add_cancel R a]
    _ = R.add (R.neg a) (R.add a b) := by rw [R.add_assoc]
    _ = R.add (R.neg a) R.zero := by rw [h]
    _ = R.neg a := by rw [add_zero R]

/-- `-(-a) = a`。 -/
theorem neg_neg (a : R.carrier) : R.neg (R.neg a) = a :=
  (unique_neg R (R.neg a) a (neg_add_cancel R a)).symm

/-- `a − a = 0`。 -/
theorem sub_self (a : R.carrier) : sub R a a = R.zero := R.add_neg_cancel a

/-- `a · 0 = 0`。 -/
theorem mul_zero (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    calc
      R.mul a R.zero = R.mul a (R.add R.zero R.zero) := by rw [R.zero_add]
      _ = R.add (R.mul a R.zero) (R.mul a R.zero) := R.mul_add a R.zero R.zero
  have hz : R.zero = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) :=
    (R.add_neg_cancel (R.mul a R.zero)).symm
  calc
    R.mul a R.zero = R.add (R.mul a R.zero) R.zero := (add_zero R (R.mul a R.zero)).symm
    _ = R.add (R.mul a R.zero)
        (R.add (R.mul a R.zero) (R.neg (R.mul a R.zero))) := by
      apply congrArg (R.add (R.mul a R.zero))
      exact hz
    _ = R.add (R.add (R.mul a R.zero) (R.mul a R.zero)) (R.neg (R.mul a R.zero)) := by
      rw [R.add_assoc]
    _ = R.add (R.mul a R.zero) (R.neg (R.mul a R.zero)) := by rw [h.symm]
    _ = R.zero := R.add_neg_cancel (R.mul a R.zero)

/-- `0 · a = 0`。 -/
theorem zero_mul (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero R]

/-- `a · 1 = a`。 -/
theorem mul_one (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

/-- `a · (-b) = -(a · b)`。 -/
theorem mul_neg (a b : R.carrier) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply unique_neg R (R.mul a b) (R.mul a (R.neg b))
  calc
    R.add (R.mul a b) (R.mul a (R.neg b)) = R.mul a (R.add b (R.neg b)) := by
      rw [R.mul_add]
    _ = R.mul a R.zero := by rw [R.add_neg_cancel]
    _ = R.zero := mul_zero R a

/-- `(-a) · b = -(a · b)`。 -/
theorem neg_mul (a b : R.carrier) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg R b a, R.mul_comm]

/-- `a − 1 = 0 ⇒ a = 1`。 -/
theorem eq_one_of_sub_eq_zero (a : R.carrier) (h : sub R a R.one = R.zero) :
    a = R.one := by
  have hneg : R.neg R.one = R.neg a := unique_neg R a (R.neg R.one) h
  calc
    a = R.neg (R.neg a) := (neg_neg R a).symm
    _ = R.neg (R.neg R.one) := by rw [hneg]
    _ = R.one := neg_neg R R.one

/-! ## 幂与几何和 -/

/-- `x^0 = 1`。 -/
theorem pow_zero (x : R.carrier) : pow R x 0 = R.one := rfl

/-- `x^(n+1) = x^n · x`。 -/
theorem pow_succ (x : R.carrier) (n : Nat) :
    pow R x (n + 1) = R.mul (pow R x n) x := rfl

/-- `x^1 = x`。 -/
theorem pow_one (x : R.carrier) : pow R x 1 = x := by
  rw [pow_succ, pow_zero, R.one_mul]

/-- `x^(a+b) = x^a · x^b`。 -/
theorem pow_add (x : R.carrier) (a b : Nat) :
    pow R x (a + b) = R.mul (pow R x a) (pow R x b) := by
  induction b with
  | zero =>
      rw [Nat.add_zero, pow_zero, mul_one R]
  | succ b ih =>
      calc
        pow R x (a + (b + 1)) = pow R x ((a + b) + 1) := by rw [Nat.add_succ]
        _ = R.mul (pow R x (a + b)) x := pow_succ R x (a + b)
        _ = R.mul (R.mul (pow R x a) (pow R x b)) x := by rw [ih]
        _ = R.mul (pow R x a) (R.mul (pow R x b) x) := by rw [R.mul_assoc]
        _ = R.mul (pow R x a) (pow R x (b + 1)) := by rw [pow_succ]

/-- `(x^a)^b = x^(a·b)`。 -/
theorem pow_mul (x : R.carrier) (a b : Nat) :
    pow R (pow R x a) b = pow R x (a * b) := by
  induction b with
  | zero =>
      rw [pow_zero, Nat.mul_zero, pow_zero]
  | succ b ih =>
      calc
        pow R (pow R x a) (b + 1) = R.mul (pow R (pow R x a) b) (pow R x a) :=
          pow_succ R (pow R x a) b
        _ = R.mul (pow R x (a * b)) (pow R x a) := by rw [ih]
        _ = pow R x (a * b + a) := by rw [pow_add]
        _ = pow R x (a * (b + 1)) := by rw [Nat.mul_succ]

/-- `1^n = 1`。 -/
theorem one_pow (n : Nat) : pow R R.one n = R.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ, ih, R.one_mul]

/-- 中间项相消：`(p − 1) + (q − p) = q − 1`。 -/
theorem sub_one_add_sub_cancel (p q : R.carrier) :
    R.add (sub R p R.one) (sub R q p) = sub R q R.one := by
  change R.add (R.add p (R.neg R.one)) (R.add q (R.neg p)) = R.add q (R.neg R.one)
  calc
    R.add (R.add p (R.neg R.one)) (R.add q (R.neg p))
        = R.add (R.add (R.add p (R.neg R.one)) q) (R.neg p) := by
          rw [(R.add_assoc (R.add p (R.neg R.one)) q (R.neg p)).symm]
    _ = R.add (R.add q (R.add p (R.neg R.one))) (R.neg p) := by
          rw [R.add_comm (R.add p (R.neg R.one)) q]
    _ = R.add (R.add (R.add q p) (R.neg R.one)) (R.neg p) := by
          rw [(R.add_assoc q p (R.neg R.one)).symm]
    _ = R.add (R.add q p) (R.add (R.neg R.one) (R.neg p)) := by
          rw [R.add_assoc (R.add q p) (R.neg R.one) (R.neg p)]
    _ = R.add (R.add q p) (R.add (R.neg p) (R.neg R.one)) := by
          rw [R.add_comm (R.neg R.one) (R.neg p)]
    _ = R.add (R.add (R.add q p) (R.neg p)) (R.neg R.one) := by
          rw [(R.add_assoc (R.add q p) (R.neg p) (R.neg R.one)).symm]
    _ = R.add (R.add q (R.add p (R.neg p))) (R.neg R.one) := by
          rw [R.add_assoc q p (R.neg p)]
    _ = R.add (R.add q R.zero) (R.neg R.one) := by
          rw [R.add_neg_cancel]
    _ = R.add q (R.neg R.one) := by
          rw [add_zero R]

/-- 几何和的望远镜恒等式：`(x − 1)·Σ_{j<n} x^j = x^n − 1`。 -/
theorem geomSum_telescope (x : R.carrier) (n : Nat) :
    R.mul (sub R x R.one) (geomSum R x n) = sub R (pow R x n) R.one := by
  induction n with
  | zero =>
      rw [geomSum, pow_zero, mul_zero R, sub_self R]
  | succ n ih =>
      rw [geomSum, R.mul_add, ih]
      have hx : R.mul (sub R x R.one) (pow R x n) =
          sub R (pow R x (n + 1)) (pow R x n) := by
        have hdist : R.mul (R.add x (R.neg R.one)) (pow R x n) =
            R.add (R.mul x (pow R x n)) (R.mul (R.neg R.one) (pow R x n)) := by
          calc
            R.mul (R.add x (R.neg R.one)) (pow R x n)
                = R.mul (pow R x n) (R.add x (R.neg R.one)) :=
                  R.mul_comm (R.add x (R.neg R.one)) (pow R x n)
            _ = R.add (R.mul (pow R x n) x) (R.mul (pow R x n) (R.neg R.one)) :=
                  R.mul_add (pow R x n) x (R.neg R.one)
            _ = R.add (R.mul x (pow R x n)) (R.mul (R.neg R.one) (pow R x n)) := by
                  rw [R.mul_comm (pow R x n) x,
                    R.mul_comm (pow R x n) (R.neg R.one)]
        calc
          R.mul (sub R x R.one) (pow R x n)
              = R.add (R.mul x (pow R x n)) (R.mul (R.neg R.one) (pow R x n)) :=
                hdist
          _ = R.add (R.mul x (pow R x n)) (R.neg (R.mul R.one (pow R x n))) := by
            rw [neg_mul R R.one (pow R x n)]
          _ = R.add (R.mul x (pow R x n)) (R.neg (pow R x n)) := by
            rw [R.one_mul]
          _ = R.add (pow R x (n + 1)) (R.neg (pow R x n)) := by
            rw [R.mul_comm, pow_succ]
          _ = sub R (pow R x (n + 1)) (pow R x n) := rfl
      rw [hx]
      exact sub_one_add_sub_cancel R (pow R x n) (pow R x (n + 1))

/-- **正交性（折叠）**：`x^n = 1` 且 `x^m ≠ 1` 时，`Σ_{j<n} x^{m·j} = 0`。

取 `x = ζ_n` 即得有限循环群的字符正交：非平凡字符的几何和为零。 -/
theorem geomSum_zero_of_pow_ne_one (x : R.carrier) (n m : Nat)
    (hroot : pow R x n = R.one) (hne : pow R x m ≠ R.one) :
    geomSum R (pow R x m) n = R.zero := by
  have hyroot : pow R (pow R x m) n = R.one := by
    calc
      pow R (pow R x m) n = pow R x (m * n) := pow_mul R x m n
      _ = pow R x (n * m) := by rw [Nat.mul_comm]
      _ = pow R (pow R x n) m := (pow_mul R x n m).symm
      _ = pow R R.one m := by rw [hroot]
      _ = R.one := one_pow R m
  have htel := geomSum_telescope R (pow R x m) n
  have hprod : R.mul (sub R (pow R x m) R.one) (geomSum R (pow R x m) n) = R.zero := by
    rw [htel, hyroot, sub_self R]
  have hne' : sub R (pow R x m) R.one ≠ R.zero := by
    intro hsub
    exact hne (eq_one_of_sub_eq_zero R (pow R x m) hsub)
  rcases R.mul_eq_zero (sub R (pow R x m) R.one) (geomSum R (pow R x m) n) hprod with
    hL | hR
  · exact absurd hL hne'
  · exact hR

/-- δ 情形：平凡字符的几何和等于群阶的像，`Σ_{j<n} 1 = n·1`。 -/
theorem geomSum_one_eq_natSum (n : Nat) : geomSum R R.one n = natSum R n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [geomSum, ih, one_pow R n, natSum]

end FieldLike

/-! ## 具体实例：ℚ 上的 ℤ/2 字符正交 -/

/-- ℚ 作为 `FieldLike` 的实例（核心库 `Rat` 的域引理逐一满足）。
    用 `abbrev` 使 `RatField.carrier` 对类型类解析透明（等于 `Rat`）。 -/
abbrev RatField : FieldLike where
  carrier := Rat
  zero := 0
  one := 1
  add := fun a b => a + b
  mul := fun a b => a * b
  neg := fun a => -a
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_neg_cancel := Rat.add_neg_cancel
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  mul_eq_zero := fun _ _ h => Rat.mul_eq_zero.mp h

/-- **ℤ/2 的字符正交（Hadamard 行正交）**：
    `Σ_{j<2} (−1)^{1·j} = 1 + (−1) = 0`。

这是轴 A "可折叠性"的最小实例：QFT 作用在 ℤ/2 上就是 Hadamard，
其两行（两个字符）正交；非平凡字符的和为零。 -/
theorem geomSum_neg_one_two : FieldLike.geomSum RatField (-1) 2 = 0 := by
  have hroot : FieldLike.pow RatField (-1) 2 = RatField.one := by
    rw [FieldLike.pow_succ RatField (-1) 1,
      FieldLike.pow_succ RatField (-1) 0, FieldLike.pow_zero RatField (-1)]
    simp [Rat.mul_neg]
  have hne : FieldLike.pow RatField (-1) 1 ≠ RatField.one := by
    rw [FieldLike.pow_succ RatField (-1) 0, FieldLike.pow_zero RatField (-1)]
    simp
    intro h
    exact absurd h (by decide)
  have hp : FieldLike.pow RatField (-1) 1 = (-1 : Rat) := by
    rw [FieldLike.pow_succ RatField (-1) 0, FieldLike.pow_zero RatField (-1)]
    simp
  have hmain := FieldLike.geomSum_zero_of_pow_ne_one RatField (-1) 2 1 hroot hne
  rw [hp] at hmain
  exact hmain

end QC
