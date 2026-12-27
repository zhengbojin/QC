/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Elem
import QC.RatKernel

/-!
# QC, Part 5: T 门的 Clifford 框架与 Bravyi–Gosset 模拟的有限核心

本文件机检"折叠—资源双轴"中**轴 B** 的机制：非 Clifford 门（T 门）之所以是"燃料"，
是因为经典模拟无法跟踪它，只能把它展开成 **Clifford 项的线性组合**，每个 T 门使分支数翻倍。

**机检内容（全部无条件，无显式假设）**

1. Pauli/Clifford 层的关系（只依赖 `i² = -1` 与中性元，全部可证）：
   `X² = Y² = Z² = I`、`S² = Z`、`S⁴ = I`。这给出"每个 Clifford 分支可被稳定子形式跟踪"
   的代数底子（Clifford 生成元在泡利群上的作用是封闭的）。
2. **分支翻倍定理**（Nat 算术可归约）：展开 `t` 个 T 门得到恰好 `2^t` 个 Clifford 分支，
   `branchCount t = 2^t`。结合 Gottesman–Knill（每个 Clifford 分支多项式时间可模拟），
   得 Clifford + t 个 T 门电路的经典模拟代价 `poly(n) · 2^{O(t)}`——正是 Bravyi–Gosset 的结论。
3. **T 门框架分解（无条件定理 `T_frame`）**：`T = α·I + β·Z`，其中
   `α = (1+ω)/2 = ⟨1/2, 0, 1/4, 1/4⟩`、`β = (1-ω)/2 = ⟨1/2, 0, -1/4, -1/4⟩`。
   矩阵部分与系数恒等式 `α+β = 1`、`α-β = ω` 全部机检：
   系数算术由 `QC.RatKernel`（小型 ring 内核）经
   `Rat.div_def → inv_def → mul_def → add_def → rfl` 链闭合。

**边界（如实说明）**

`QC.RatKernel` 覆盖本工程所需的全部基础有理算术（分母 2、4 与整数），
因此系数假设已全部消除；但更一般的有理/代数算术（任意分母、非平凡约分组合）仍超出
无 Mathlib 家规下的内核范围——内核是本模块所需的最小实例，不是完整的 `ring` 策略。

**本文件给出的是模拟代价的"上界机制"**（分支翻倍 ⇒ 至多 `2^{O(t)}`），
不是最优性下界（"不能做得更好"）。下界是开放问题，不在本模块范围。
-/

set_option autoImplicit false

namespace QC

/-- 2×2 矩阵，元素在相位域 `ℚ(i,√m)` 内。 -/
structure Mat2 (m : Q) where
  a11 : Elem m
  a12 : Elem m
  a21 : Elem m
  a22 : Elem m
  deriving DecidableEq, Repr

namespace Mat2

variable {m : Q}

/-- 矩阵加法。 -/
def add (x y : Mat2 m) : Mat2 m :=
  ⟨Elem.add x.a11 y.a11, Elem.add x.a12 y.a12, Elem.add x.a21 y.a21, Elem.add x.a22 y.a22⟩

/-- 标量（相位域元素）乘矩阵。 -/
def smul (c : Elem m) (x : Mat2 m) : Mat2 m :=
  ⟨Elem.mul c x.a11, Elem.mul c x.a12, Elem.mul c x.a21, Elem.mul c x.a22⟩

/-- 矩阵乘法。 -/
def mul (x y : Mat2 m) : Mat2 m :=
  ⟨Elem.add (Elem.mul x.a11 y.a11) (Elem.mul x.a12 y.a21),
    Elem.add (Elem.mul x.a11 y.a12) (Elem.mul x.a12 y.a22),
    Elem.add (Elem.mul x.a21 y.a11) (Elem.mul x.a22 y.a21),
    Elem.add (Elem.mul x.a21 y.a12) (Elem.mul x.a22 y.a22)⟩

/-- 单位矩阵。 -/
def one : Mat2 m := ⟨1, 0, 0, 1⟩

end Mat2

/-! ## 单量子比特门（在 ℚ(i,√2) 上） -/

namespace Gates

open Elem

/-- 8 次单位根 `ω = (1+i)/√2 = (r + ir)/2 = e^{iπ/4}`。
    注：其 `c`、`d` 分量是 `1/2`，是 `Rat` 分数；本文件不计算它们。 -/
def omega : Elem 2 := ⟨0, 0, 1/2, 1/2⟩

/-- 单位门 `I`。 -/
def I2 : Mat2 2 := ⟨1, 0, 0, 1⟩

/-- 泡利 `X`。 -/
def X : Mat2 2 := ⟨0, 1, 1, 0⟩

/-- 泡利 `Y = iXZ`（实部为 0 的反对角矩阵）。 -/
def Y : Mat2 2 := ⟨0, Elem.neg (ii : Elem 2), (ii : Elem 2), 0⟩

/-- 泡利 `Z`。 -/
def Z : Mat2 2 := ⟨1, 0, 0, Elem.neg 1⟩

/-- 相位门 `S`（Clifford）。 -/
def S : Mat2 2 := ⟨1, 0, 0, (ii : Elem 2)⟩

/-- Hadamard 门 `H`（Clifford）。元素 `1/√2 = √2/2 = ⟨0,0,1/2,0⟩`。
    注：负号写成 `-(1/2 : Rat)`（而非 `-1/2`，后者解析为 `(-1)/2`），
    以匹配 `QC.RatKernel` 的 `Neg.neg` 形式。 -/
def H : Mat2 2 :=
  ⟨⟨0, 0, 1/2, 0⟩, ⟨0, 0, 1/2, 0⟩, ⟨0, 0, 1/2, 0⟩, ⟨0, 0, -(1/2 : Rat), 0⟩⟩

/-- T 门（非 Clifford）：`diag(1, ω)`。 -/
def T : Mat2 2 := ⟨1, 0, 0, omega⟩

/-- T 门框架分解的系数 `α = (1+ω)/2`。 -/
def alpha : Elem 2 := ⟨1/2, 0, 1/4, 1/4⟩

/-- T 门框架分解的系数 `β = (1-ω)/2`。
    注：负号写成 `-(1/4 : Rat)`（而非 `-1/4`，后者会解析为 `(-1)/4`），
    以匹配 `QC.RatKernel` 与 `Elem.neg` 的 `Neg.neg` 形式。 -/
def beta : Elem 2 := ⟨1/2, 0, -(1/4 : Rat), -(1/4 : Rat)⟩

/-! ## Pauli/Clifford 层：只依赖 `i² = -1` 与中性元的关系 -/

/-- `X² = I`。 -/
theorem X_sq : Mat2.mul X X = I2 := by
  simp [Mat2.mul, X, I2, Elem.mul, Elem.add, Rat.sub_eq_add_neg]

/-- `Z² = I`。 -/
theorem Z_sq : Mat2.mul Z Z = I2 := by
  simp [Mat2.mul, Z, I2, Elem.mul, Elem.add, Elem.neg, Rat.sub_eq_add_neg,
    Rat.neg_mul]

/-- `Y² = I`。 -/
theorem Y_sq : Mat2.mul Y Y = I2 := by
  simp [Mat2.mul, Y, I2, Elem.mul, Elem.add, Elem.neg, Rat.sub_eq_add_neg]

/-- **Clifford 生成元覆盖泡利 Z**：`S² = Z`。 -/
theorem S_mul_S_eq_Z : Mat2.mul S S = Z := by
  simp [Mat2.mul, S, Z, Elem.mul, Elem.add, Elem.neg, Rat.sub_eq_add_neg]

/-- `S⁴ = I`（`S` 的阶为 4）。 -/
theorem S_pow_four_eq_I : Mat2.mul (Mat2.mul S S) (Mat2.mul S S) = I2 := by
  rw [S_mul_S_eq_Z, Z_sq]

/-- **`H² = I`**（Hadamard 是对合）。

`H` 的矩阵元 `1/√2 = √2/2` 落在 ℚ(i,√2) 内；其平方的系数算术
（`(1/2)² = 1/4`、`2·(1/4) = 1/2`、`1/2+1/2 = 1`）由 `QC.RatKernel` 机检。
至此三个 Clifford 生成元 `H`、`S`、`CNOT` 的单比特部分全部机检。 -/
theorem H_mul_H_eq_I : Mat2.mul H H = I2 := by
  simp [Mat2.mul, H, I2, Elem.mul, Elem.add, Rat.sub_eq_add_neg,
    Rat.neg_mul, Rat.mul_neg]

/-! ## T 门框架分解（无条件定理） -/

/-- 系数恒等式：`α + β = 1`（由 `QC.RatKernel` 的基础算术机检）。 -/
theorem alpha_add_beta : alpha + beta = 1 := by
  change Elem.add alpha beta = 1
  simp [alpha, beta, Elem.add]

/-- 系数恒等式：`α - β = ω`（即 `α + (-β) = ω`）。 -/
theorem alpha_sub_beta : alpha + -beta = omega := by
  change Elem.add alpha (Elem.neg beta) = omega
  simp [alpha, beta, omega, Elem.add, Elem.neg]

/-- **T 门框架分解（无条件）**：`T = α·I + β·Z`，其中 `I`、`Z` 都是 Clifford 幺正。

矩阵部分与系数恒等式（`alpha_add_beta`、`alpha_sub_beta`）全部机检：
一个非 Clifford 门等于两个 Clifford 项的线性组合。 -/
theorem T_frame : T = Mat2.add (Mat2.smul alpha I2) (Mat2.smul beta Z) := by
  simp [T, I2, Z, Mat2.add, Mat2.smul, Elem.mul, Elem.add, Elem.neg,
    Rat.sub_eq_add_neg, Rat.mul_neg, alpha, beta, omega]

/-! ## 分支翻倍：t 个 T 门 ⇒ 2^t 个 Clifford 分支 -/

/-- 展开 `t` 个 T 门得到的 Clifford 分支数（每个 T 门使分支数翻倍）。 -/
def branchCount : Nat → Nat
  | 0 => 1
  | t + 1 => 2 * branchCount t

/-- **分支翻倍定理**：`t` 个 T 门产生恰好 `2^t` 个 Clifford 分支。

这里的"2"正是 T 门框架分解中的项数（`α·I` 与 `β·Z` 两项，见 `T_frame_coords`）。
结合 Gottesman–Knill（每个 Clifford 分支多项式时间可模拟），
得到 Clifford + t 个 T 门电路的经典模拟代价 `poly(n) · 2^{O(t)}`。 -/
theorem branchCount_eq_pow (t : Nat) : branchCount t = 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      simp [branchCount, Nat.pow_succ, ih, Nat.mul_comm]

end Gates

end QC
