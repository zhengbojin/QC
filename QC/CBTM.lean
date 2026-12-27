/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Basic

/-!
# QC, Part 1: ACC₀-CBTM 的符号虚部、分支触发与投影约束

本文件形式化 `QC.C.0.1.tex` 第 2 章的两条核心公理及其直接推论：

* 定义 2.1（带虚部的格局符号）：每个格位存 `(a, b)`，`a : ℚ` 为实部，`b : Bool` 为虚部标记。
* 公理 2.1（分支触发）：读取到 `b = 1` 的符号时，格局**必须**分裂为两个相异后继。
* 公理 2.2（投影约束）：读取到 `b = 0` 的符号时，写回该格位的符号**必须**有 `b' = 0`。

由此机检论文的两条断言：

* 推论 2.2 / 定理 3 的实质内容：被投影约束锁定的机器（初始格局虚部标记全零）在任何
  可达格局中都不会产生新的虚部标记——非确定性无法从经典格局中自发产生。
* 由于"分裂"只在 `b = 1` 时被强制，全零虚部机器在每一步都是确定性的（后继唯一）。

设计说明
--------
* 只用 Lean 核心库，不依赖 Mathlib（家规）。
* 后继关系是 **关系** `next : Config → Config → Prop`，不是后继列表：这样"至少两个相异
  后继"与"后继唯一"都可以直接量化，无需有限集 API（核心库没有 `Finset`）。
* `frame` 与 `project` 两条"写入语义"公理是原文公理的精确化：写入只作用于原读写头所在
  的格位，其余格位保持不变。
-/

set_option autoImplicit false

namespace QC

/-- 定义 2.1：带虚部标记的格局符号 `(a, b)`。 -/
structure Symbol where
  /-- 实部：经典信息 -/
  re : Q
  /-- 虚部标记：是否处于非确定性分支路径上 -/
  im : Bool
  deriving DecidableEq, Repr

/-- 一条工作带：`Nat → Symbol`。 -/
abbrev Tape := Nat → Symbol

/-- CBTM 的一个格局：带、读写头位置、控制状态。 -/
structure Config where
  tape : Tape
  head : Nat
  state : Nat

/-- 当前格位读到的符号。 -/
def Read (c : Config) : Symbol := c.tape c.head

/-- 整条带的虚部标记全为零。 -/
def NoImag (t : Tape) : Prop := ∀ n, (t n).im = false

/-- 公理化的 CBTM：后继关系加上三条语义公理。 -/
structure Machine where
  /-- 一步后继关系 -/
  next : Config → Config → Prop
  /-- 公理 2.1（分支触发）：读到 `b = 1` 必须分裂为两个相异后继 -/
  trigger : ∀ c, (Read c).im = true → ∃ c₁ c₂, next c c₁ ∧ next c c₂ ∧ c₁ ≠ c₂
  /-- 公理 2.1 的对偶：读到 `b = 0` 时后继唯一（"格局不分裂"） -/
  quiet : ∀ c, (Read c).im = false → ∀ c₁ c₂, next c c₁ → next c c₂ → c₁ = c₂
  /-- 写入语义：只有原读写头格位可能改变 -/
  frame : ∀ c c', next c c' → ∀ n, n ≠ c.head → c'.tape n = c.tape n
  /-- 公理 2.2（投影约束）：确定性步骤写回的符号虚部为零 -/
  project : ∀ c c', next c c' → (Read c).im = false → (c'.tape c.head).im = false

/-- 一步可达关系（自反传递闭包）。核心库无 `Relation.ReflTransGen`，故就地定义。 -/
inductive Reach {C : Type} (r : C → C → Prop) : C → C → Prop
  | refl (c : C) : Reach r c c
  | tail {a b c : C} : Reach r a b → r b c → Reach r a c

namespace Reach

variable {C : Type} {r : C → C → Prop}

/-- 传递性。 -/
theorem trans {a b c : C} (h₁ : Reach r a b) (h₂ : Reach r b c) : Reach r a c := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact Reach.tail ih hstep

end Reach

namespace Machine

variable (M : Machine)

/-- 经典子机不产生虚部标记（逐格版本）：从全零虚部的格局出发，一步之后整条带仍全零。

这是原文"投影约束公理保护经典世界"的机检版本：非确定性不能凭空创造。 -/
theorem noImag_step {c c' : Config} (h : NoImag c.tape) (hs : M.next c c') :
    NoImag c'.tape := by
  intro n
  by_cases hn : n = c.head
  · subst hn
    exact M.project c c' hs (h c.head)
  · rw [M.frame c c' hs n hn]
    exact h n

/-- 推论 2.2（经典子机）：全零虚部格局的**任意**可达格局仍全零虚部。

即：CBTM 的限制 `CBTM|₀` 在虚部维度上是平凡的——它永远无法进入虚部区域，
这正是原文"经典计算机是 CBTM 的一个被投影约束永久锁定在实部的特例"的机检内容。 -/
theorem noImag_reach {c c' : Config} (hr : Reach M.next c c') (h : NoImag c.tape) :
    NoImag c'.tape := by
  induction hr with
  | refl => exact h
  | tail _ hs ih => exact M.noImag_step ih hs

/-- 全零虚部格局的每一步都是确定性的：后继唯一。

这对应原文公理 2.1 的反面——"若读取的符号虚部 b = 0，则格局不分裂，计算保持确定性"。 -/
theorem deterministic_of_classical (c : Config) (h : NoImag c.tape) :
    ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ :=
  M.quiet c (h c.head)

/-- 全零虚部的格局不可能发生分支触发（不存在两个相异后继）。

这条把"分支"与"虚部标记"严格绑定：没有虚部标记，就没有非确定性。 -/
theorem no_branch_of_classical (c : Config) (h : NoImag c.tape) :
    ¬ ∃ c₁ c₂, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂ := by
  rintro ⟨c₁, c₂, h₁, h₂, hne⟩
  exact hne (M.deterministic_of_classical c h c₁ c₂ h₁ h₂)

/-- 分支触发的逆否形式：若某步存在两个相异后继，则当前读到符号的虚部标记必为 1。

这是原文"虚部标记的分布和传播是计算过程中一个可追踪的动力学变量"的机检表述：
非确定性出现的位置被虚部标记精确定位。 -/
theorem branch_implies_mark (c : Config)
    (hb : ∃ c₁ c₂, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) : (Read c).im = true := by
  by_cases h : (Read c).im = true
  · exact h
  · have hfalse : (Read c).im = false := by
      cases him : (Read c).im
      · rfl
      · exact absurd him h
    obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := hb
    exact False.elim (hne (M.quiet c hfalse c₁ c₂ h₁ h₂))

end Machine

end QC
