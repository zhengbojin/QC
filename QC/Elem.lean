/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Basic

/-!
# QC, Part 2: 相位域 ℚ(i, √m) 与虚部自同构

本文件构造论文第 3 章所用相位域的**具体模型**：`Elem m` 表示 `ℚ(i, √m)` 中的元素

  `a + b·i + c·r + d·i·r`，  其中 `i² = -1`，`r² = m`。

`m = 2` 时它就是 `ℚ(i, √2)`——论文定理 3.2 讨论的域（T 门注入的 `√2` 相位域）。

主要内容
--------
* `mul`：显式的四次代数乘法（由 `i² = -1`、`r² = m`、`ir = ri` 展开）。
* `flipI`（`σ₂`：`i ↦ -i`，`r ↦ r`）与 `flipR`（`σ₃`：`r ↦ -r`，`i ↦ i`）：
  论文定理 3.2 证明中使用的两个自同构候选。
* 证明它们是 `ℚ`-代数同态（保持加法与乘法），且互为可交换的对合。
* 给出 `σ₂`、`σ₃`、`σ₂∘σ₃` 的完整乘法表（6 条 simp 引理），供 `QC.Refutation` 使用。
-/

set_option autoImplicit false

namespace QC

/-- 相位域 `ℚ(i, √m)` 的元素 `a + b·i + c·r + d·i·r`。 -/
structure Elem (m : Q) where
  a : Q
  b : Q
  c : Q
  d : Q
  deriving DecidableEq, Repr

namespace Elem

variable {m : Q}

/-- 加法（逐分量）。 -/
def add (x y : Elem m) : Elem m :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- 加法逆元（逐分量）。 -/
def neg (x : Elem m) : Elem m :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

/-- 显式乘法：`(a + bi + cr + dir)(a' + b'i + c'r + d'ir)`，用 `i² = -1`、`r² = m`、
    `ir = ri` 展开。 -/
def mul (x y : Elem m) : Elem m :=
  ⟨ x.a * y.a - x.b * y.b + m * x.c * y.c - m * x.d * y.d,
    x.a * y.b + x.b * y.a + m * x.c * y.d + m * x.d * y.c,
    x.a * y.c + x.c * y.a - x.b * y.d - x.d * y.b,
    x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b ⟩

/-- 乘法单位元 `1`。 -/
def one : Elem m := ⟨1, 0, 0, 0⟩

/-- 虚数单位 `i`。 -/
def ii : Elem m := ⟨0, 1, 0, 0⟩

/-- 平方根 `r`（`r² = m`）。 -/
def rr : Elem m := ⟨0, 0, 1, 0⟩

/-- 乘积 `i·r`。 -/
def ir : Elem m := ⟨0, 0, 0, 1⟩

/-! ## 算术实例（供矩阵与门运算使用） -/

instance : Zero (Elem m) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Elem m) := ⟨⟨1, 0, 0, 0⟩⟩
instance : OfNat (Elem m) 0 := ⟨⟨0, 0, 0, 0⟩⟩
instance : OfNat (Elem m) 1 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Elem m) := ⟨add⟩
instance : Neg (Elem m) := ⟨neg⟩
instance : Mul (Elem m) := ⟨mul⟩

/-! ## 常量的分量（供矩阵与门运算的 `simp` 归约） -/

@[simp] theorem ofNat_one_eq : (1 : Elem m) = ⟨1, 0, 0, 0⟩ := rfl
@[simp] theorem ofNat_zero_eq : (0 : Elem m) = ⟨0, 0, 0, 0⟩ := rfl

@[simp] theorem zero_a : (0 : Elem m).a = 0 := rfl
@[simp] theorem zero_b : (0 : Elem m).b = 0 := rfl
@[simp] theorem zero_c : (0 : Elem m).c = 0 := rfl
@[simp] theorem zero_d : (0 : Elem m).d = 0 := rfl

@[simp] theorem one_a : (1 : Elem m).a = 1 := rfl
@[simp] theorem one_b : (1 : Elem m).b = 0 := rfl
@[simp] theorem one_c : (1 : Elem m).c = 0 := rfl
@[simp] theorem one_d : (1 : Elem m).d = 0 := rfl

@[simp] theorem ii_a : (ii : Elem m).a = 0 := rfl
@[simp] theorem ii_b : (ii : Elem m).b = 1 := rfl
@[simp] theorem ii_c : (ii : Elem m).c = 0 := rfl
@[simp] theorem ii_d : (ii : Elem m).d = 0 := rfl

@[simp] theorem neg_one_a : (Elem.neg (1 : Elem m)).a = -1 := rfl
@[simp] theorem neg_one_b : (Elem.neg (1 : Elem m)).b = 0 := rfl
@[simp] theorem neg_one_c : (Elem.neg (1 : Elem m)).c = 0 := rfl
@[simp] theorem neg_one_d : (Elem.neg (1 : Elem m)).d = 0 := rfl

@[simp] theorem neg_ii_a : (Elem.neg (ii : Elem m)).a = 0 := rfl
@[simp] theorem neg_ii_b : (Elem.neg (ii : Elem m)).b = -1 := rfl
@[simp] theorem neg_ii_c : (Elem.neg (ii : Elem m)).c = 0 := rfl
@[simp] theorem neg_ii_d : (Elem.neg (ii : Elem m)).d = 0 := rfl

/-- `σ₂`：`i ↦ -i`，`r ↦ r`（故 `ir ↦ -ir`）。 -/
def flipI (x : Elem m) : Elem m := ⟨x.a, -x.b, x.c, -x.d⟩

/-- `σ₃`：`r ↦ -r`，`i ↦ i`（故 `ir ↦ -ir`）。 -/
def flipR (x : Elem m) : Elem m := ⟨x.a, x.b, -x.c, -x.d⟩

/-- `σ₂ ∘ σ₃`：`i ↦ -i`，`r ↦ -r`（故 `ir ↦ ir`）。 -/
def flipIR (x : Elem m) : Elem m := flipI (flipR x)

/-! ## 生成元的基本关系 -/

/-- `i² = -1`。 -/
theorem ii_mul_ii (m : Q) :
    mul (ii (m := m)) (ii (m := m)) = neg (one (m := m)) := by
  simp [mul, ii, neg, one, Rat.sub_eq_add_neg]

/-- `r² = m·1`。 -/
theorem rr_mul_rr (m : Q) :
    mul (rr (m := m)) (rr (m := m)) = (⟨m, 0, 0, 0⟩ : Elem m) := by
  simp [mul, rr, Rat.sub_eq_add_neg]

/-- `(i·r)² = -m·1`。 -/
theorem ir_mul_ir (m : Q) :
    mul (ir (m := m)) (ir (m := m)) = (⟨-m, 0, 0, 0⟩ : Elem m) := by
  simp [mul, ir, Rat.sub_eq_add_neg]

/-- `1` 是乘法单位元（左）。 -/
theorem one_mul (x : Elem m) : mul one x = x := by
  cases x
  simp [mul, one, Rat.sub_eq_add_neg]

/-- `1` 是乘法单位元（右）。 -/
theorem mul_one (x : Elem m) : mul x one = x := by
  cases x
  simp [mul, one, Rat.sub_eq_add_neg]

/-! ## `σ₂`、`σ₃` 是 ℚ-代数同态 -/

/-- `σ₂` 保持加法。 -/
theorem flipI_add (x y : Elem m) : flipI (add x y) = add (flipI x) (flipI y) := by
  cases x; cases y
  simp [add, flipI]

/-- `σ₃` 保持加法。 -/
theorem flipR_add (x y : Elem m) : flipR (add x y) = add (flipR x) (flipR y) := by
  cases x; cases y
  simp [add, flipR]

/-- `σ₂` 保持乘法：`σ₂(xy) = σ₂(x)·σ₂(y)`。 -/
theorem flipI_mul (x y : Elem m) : flipI (mul x y) = mul (flipI x) (flipI y) := by
  cases x; cases y
  simp [mul, flipI, Rat.sub_eq_add_neg, Rat.neg_mul, Rat.mul_neg, Rat.mul_assoc]

/-- `σ₃` 保持乘法：`σ₃(xy) = σ₃(x)·σ₃(y)`。 -/
theorem flipR_mul (x y : Elem m) : flipR (mul x y) = mul (flipR x) (flipR y) := by
  cases x; cases y
  simp [mul, flipR, Rat.sub_eq_add_neg, Rat.neg_mul, Rat.mul_neg, Rat.mul_assoc]

/-- `σ₂ ∘ σ₃` 保持乘法（复合保持乘法）。 -/
theorem flipIR_mul (x y : Elem m) : flipIR (mul x y) = mul (flipIR x) (flipIR y) := by
  simp only [flipIR, flipR_mul, flipI_mul]

/-- `σ₂` 是对合：`σ₂² = id`。 -/
theorem flipI_involutive (x : Elem m) : flipI (flipI x) = x := by
  cases x
  simp [flipI]

/-- `σ₃` 是对合：`σ₃² = id`。 -/
theorem flipR_involutive (x : Elem m) : flipR (flipR x) = x := by
  cases x
  simp [flipR]

/-- `σ₂ ∘ σ₃` 是对合。 -/
theorem flipIR_involutive (x : Elem m) : flipIR (flipIR x) = x := by
  cases x
  simp [flipIR, flipI, flipR]

/-- **核心交换性**：`σ₂ ∘ σ₃ = σ₃ ∘ σ₂`（逐点相等）。

这正是论文定理 3.2 的证明所要否定的等式；下面一行机检它成立。 -/
theorem flipI_flipR_comm (x : Elem m) : flipI (flipR x) = flipR (flipI x) := rfl

/-! ## `σ₂`、`σ₃`、`σ₂∘σ₃` 的乘法表（作为 `simp` 引理） -/

/-- `σ₂ ∘ σ₃ = σ₂∘σ₃`。 -/
@[simp] theorem flipI_flipR_eq_flipIR (x : Elem m) : flipI (flipR x) = flipIR x := rfl

/-- `σ₃ ∘ σ₂ = σ₂∘σ₃`（交换性）。 -/
@[simp] theorem flipR_flipI_eq_flipIR (x : Elem m) : flipR (flipI x) = flipIR x := by
  rw [← flipI_flipR_comm x]
  rfl

/-- `σ₂ ∘ (σ₂∘σ₃) = σ₃`。 -/
@[simp] theorem flipI_flipIR (x : Elem m) : flipI (flipIR x) = flipR x := by
  simp only [flipIR, flipI_involutive]

/-- `σ₃ ∘ (σ₂∘σ₃) = σ₂`。 -/
@[simp] theorem flipR_flipIR (x : Elem m) : flipR (flipIR x) = flipI x := by
  simp only [flipIR, flipI_flipR_comm, flipR_involutive]

/-- `(σ₂∘σ₃) ∘ σ₂ = σ₃`。 -/
@[simp] theorem flipIR_flipI (x : Elem m) : flipIR (flipI x) = flipR x := by
  simp only [flipIR, flipI_flipR_comm, flipI_involutive]

/-- `(σ₂∘σ₃) ∘ σ₃ = σ₂`。 -/
@[simp] theorem flipIR_flipR (x : Elem m) : flipIR (flipR x) = flipI x := by
  simp only [flipIR, flipR_involutive]

end Elem

end QC
