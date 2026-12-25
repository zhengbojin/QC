/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaStructure

/-!
# QC：CBTM 的多项式时间界（P 刻画的第二个必要条件）

## 动机

时间界是 P 刻画的第二个必要条件：$\vec\kappa$ 相对为 0 只给确定性运行；加上多项式时间界
才得到 P 的类比。本文件只形式化**时间界**与确定性；与 $\vec\kappa$ 的正式合并见后续模块
（`QC.KappaRelative` 等）。

具体地说，本文件把"确定性 + 多项式时间"这一 P 的刻画在 ACC₀-CBTM 框架内写成可证谓词：

* 确定性：`DeterministicFrom M c₀`——从初始格局可达的每个格局至多一个后继。
  在 CBTM 四公理下这等价于"可达格局读到的符号虚部恒为 `0`"（`Machine.quiet` 给唯一性，
  `Machine.trigger` 排除 `b = 1`），因此正是 $\vec\kappa$ 相对为 0 的那一半内容；
* 多项式时间：`PolyTimeOnInput M c₀ n`——存在多项式 `p`，使从 `c₀` 出发的**每条** run
  的长度都不超过 `p n`；
* 两者合起来：`IsP_CBTM M c₀ n := PolyTimeOnInput M c₀ n ∧ DeterministicFrom M c₀`
  （别名 `P_CBTM`）。

## 内容与分级

**第 1 级（精确步数）**
`RunSteps M c k c'`：从 `c` 出发**恰好** `k` 步到达 `c'` 的计算。基本引理：
`runSteps_refl`、`runSteps_succ`（一步拆解）、`runSteps_trans`（步数相加）、
`runSteps_reach`（嵌入 `Reach`）。

**第 2 级（时间界）**
`TimeBoundedFrom M c₀ T`（从 `c₀` 出发每一条 run 长度 ≤ `T`）、
`IsPolynomial p`（存在 `d, C` 使 `p n ≤ C * (n+1)^d`）、
`PolyTimeOnInput M c₀ n`、`PolyTimeFrom M c₀`（无输入长度参数的版本，固定 `n = 0`）。
辅助引理：`timeBoundedFrom_mono`、`timeBoundedFrom_zero_iff_no_next`、
`timeBoundedFrom_succ`、`timeBoundedFrom_of_run`。

**第 3 级（P 的刻画）**
* 多项式类的基本封闭性：`isPolynomial_const`、`isPolynomial_add`、`isPolynomial_mul`、
  `isPolynomial_of_le`；
* 确定性：`DeterministicFrom`、`read_false_of_unique_succ`、
  `deterministicFrom_runsWith_zero`（确定性蕴含相对于初始格局的 κ ≤ 0，即 0 层 run）；
* `IsP_CBTM` / `P_CBTM`、`P_CBTM_iff`、`isP_CBTM_deterministic`、`isP_CBTM_polyTime`、
  `isP_CBTM_runsWith_zero`；
* `isP_CBTM_nonempty`：显式机器 `haltMachine`（读到虚部标记时按公理 2.1 分裂，
  读到实符号时立即停机——`quiet` 公理只要求后继唯一、不要求存在，故立即停机合法），
  它在 `haltCfg` 上零步停机，因此是多项式时间的确定性机器；
* `polyTime_closure`：**P 类对串联封闭**——P 类机器（确定性 + 多项式时间）与一台
  在安静格局（读到虚部 `0`）上有一致多项式时间界、且从安静格局出发确定的子程序机器
  串联后仍是 P 类机器（时间界 `p₁ n + p₂ n + 1` 仍是多项式）。
  假设的可满足性由 `polyTime_closure_nonvacuous`（`M₁ = M₂ = haltMachine` 的具体实例）
  机检保证，故闭包定理不是空洞的；建模限制见文件末节"串联"的说明。

## 设计说明

* 只用 Lean 核心库（无 Mathlib）。步数用 `Nat` 精确计数；`RunSteps` 与
  `Kappa.RunsWith` 相互独立——后者以**分支步数**为上界，前者是精确总步数。
* `TimeBoundedFrom` 取"所有 run 长度 ≤ T"的强形式（而非"存在一条 run 长度 ≤ T"）：
  这正是"机器在 T 步内停机"的正确机检内容。
* 输入长度 `n` 是**参数**：本文件不形式化"把输入编码成带"的工程（那属于编码层），
  `PolyTimeOnInput` 只谈给定初始格局 `c₀` 与输入长度参数 `n`；这样多项式界可以作为
  `p n` 直接出现，避免额外的输入长度函数。
-/

set_option autoImplicit false

namespace QC
namespace CBTMPoly

/-! ## 第 1 级：精确步数的 run -/

/-- `RunSteps M c k c'`：从格局 `c` 出发**恰好** `k` 步到达格局 `c'`。

与 `Kappa.RunsWith` 的区别：`RunsWith` 是"分支步数不超过 `k`"的上界语义（含任意长的
确定性步链），`RunSteps` 是**精确总步数**，用于表达"在 `T` 步内停机"的时间界。 -/
inductive RunSteps (M : Machine) : Config → Nat → Config → Prop
  | refl (c : Config) : RunSteps M c 0 c
  | step {c c' c'' : Config} {k : Nat} :
      M.next c c' → RunSteps M c' k c'' → RunSteps M c (k + 1) c''

/-- 零步 run：`c` 到 `c`。 -/
theorem runSteps_refl (M : Machine) (c : Config) : RunSteps M c 0 c :=
  RunSteps.refl c

/-- `k+1` 步 run 的一步拆解：存在中间格局 `d`，先走一步到 `d`，再从 `d` 走 `k` 步。 -/
theorem runSteps_succ {M : Machine} {c c' : Config} {k : Nat} :
    RunSteps M c (k + 1) c' ↔ ∃ d : Config, M.next c d ∧ RunSteps M d k c' := by
  constructor
  · intro h
    cases h with
    | step hnext hrest => exact ⟨_, hnext, hrest⟩
  · rintro ⟨d, hnext, hrest⟩
    exact RunSteps.step hnext hrest

/-- 步数相加：先 `k` 步、再 `l` 步，合起来是 `k + l` 步。 -/
theorem runSteps_trans {M : Machine} {c c₁ c₂ : Config} {k l : Nat}
    (h₁ : RunSteps M c k c₁) (h₂ : RunSteps M c₁ l c₂) :
    RunSteps M c (k + l) c₂ := by
  revert h₂
  induction h₁ with
  | refl => intro h₂; simpa using h₂
  | step hnext hrest ih =>
      intro h₂
      rw [Nat.add_right_comm]
      exact RunSteps.step hnext (ih h₂)

/-- 零步 run 的终点就是起点。 -/
theorem runSteps_zero_iff {M : Machine} {c c' : Config} :
    RunSteps M c 0 c' ↔ c' = c := by
  constructor
  · intro h
    cases h with
    | refl => rfl
  · intro h
    rw [h]
    exact RunSteps.refl c

/-- 精确步数 run 给出一步可达关系 `Reach`（忽略步数）。 -/
theorem runSteps_reach {M : Machine} {c c' : Config} {k : Nat}
    (h : RunSteps M c k c') : Reach M.next c c' := by
  induction h with
  | refl => exact Reach.refl _
  | step hnext hrest ih =>
      exact Reach.trans (Reach.tail (Reach.refl _) hnext) ih

/-- 格局的外延性：三个字段相等则格局相等。 -/
theorem config_ext {c d : Config} (ht : c.tape = d.tape) (hh : c.head = d.head)
    (hs : c.state = d.state) : c = d := by
  cases c
  cases d
  simp_all

/-! ## 第 2 级：时间界与多项式上界 -/

/-- `TimeBoundedFrom M c₀ T`：从 `c₀` 出发的**每一条** run 的长度都不超过 `T`。

即机器从 `c₀` 出发必在 `T` 步内停机（若某条计算可以无限进行，则对任何 `T` 都不成立）。 -/
def TimeBoundedFrom (M : Machine) (c₀ : Config) (T : Nat) : Prop :=
  ∀ c k, RunSteps M c₀ k c → k ≤ T

/-- `IsPolynomial p`：`p` 被某个多项式 `C * (n+1)^d` 逐点控制。 -/
def IsPolynomial (p : Nat → Nat) : Prop :=
  ∃ d C : Nat, ∀ n : Nat, p n ≤ C * (n + 1) ^ d

/-- `PolyTimeOnInput M c₀ n`：机器 `M` 从初始格局 `c₀` 出发在**多项式时间**内停机。

`n` 是输入长度参数；多项式 `p` 满足：从 `c₀` 出发的每条 run 长度 ≤ `p n`。 -/
def PolyTimeOnInput (M : Machine) (c₀ : Config) (n : Nat) : Prop :=
  ∃ p : Nat → Nat, IsPolynomial p ∧ TimeBoundedFrom M c₀ (p n)

/-- `PolyTimeFrom M c₀`：不带输入长度参数的版本（固定输入长度 `n = 0`）。

带输入长度的主定义是 `PolyTimeOnInput`；本定义用于只关心"存在多项式界"这一性质的场合。 -/
def PolyTimeFrom (M : Machine) (c₀ : Config) : Prop :=
  PolyTimeOnInput M c₀ 0

/-- 时间界的单调性：`T ≤ T'` 时 `T` 的时间界也是 `T'` 的时间界。 -/
theorem timeBoundedFrom_mono {M : Machine} {c₀ : Config} {T T' : Nat}
    (h : TimeBoundedFrom M c₀ T) (hT : T ≤ T') : TimeBoundedFrom M c₀ T' :=
  fun c k hr => Nat.le_trans (h c k hr) hT

/-- 零步时间界等价于"初始格局没有后继"：从 `c` 出发零步内停机当且仅当它一步都走不了。 -/
theorem timeBoundedFrom_zero_iff_no_next (M : Machine) (c : Config) :
    TimeBoundedFrom M c 0 ↔ ∀ c' : Config, ¬ M.next c c' := by
  constructor
  · intro h c' hnext
    have hr : RunSteps M c 1 c' := RunSteps.step hnext (RunSteps.refl c')
    have hle : 1 ≤ 0 := h c' 1 hr
    omega
  · intro h c k hr
    cases hr with
    | refl => exact Nat.zero_le 0
    | step hnext _ => exact absurd hnext (h _)

/-- 时间界沿一步后继传递：若从 `c` 出发 `T` 步内停机，则从 `c` 的任一后继 `c'` 出发
也在 `T` 步内停机。 -/
theorem timeBoundedFrom_succ {M : Machine} {c c' : Config} {T : Nat}
    (h : TimeBoundedFrom M c T) (hs : M.next c c') : TimeBoundedFrom M c' T := by
  intro d k hr
  have hr' : RunSteps M c (k + 1) d := RunSteps.step hs hr
  have hle : k + 1 ≤ T := h d (k + 1) hr'
  omega

/-- 时间界沿任意 run 传递：从 `c` 出发 `T` 步内停机，则从任一可达格局出发也 `T` 步内停机。 -/
theorem timeBoundedFrom_of_run {M : Machine} {c c' : Config} {k T : Nat}
    (h : TimeBoundedFrom M c T) (hr : RunSteps M c k c') : TimeBoundedFrom M c' T := by
  intro d m hd
  have h2 : RunSteps M c (k + m) d := runSteps_trans hr hd
  have hle : k + m ≤ T := h d (k + m) h2
  omega

/-! ## 第 3 级：P 的刻画 -/

/-! ### 多项式类的基本封闭性 -/

/-- 常函数是多项式的（`d = 0`，`C = 常数`）。 -/
theorem isPolynomial_const (C : Nat) : IsPolynomial (fun _ : Nat => C) := by
  refine ⟨0, C, ?_⟩
  intro n
  rw [Nat.pow_zero, Nat.mul_one]
  exact Nat.le_refl C

/-- 多项式的加法封闭性（取次数 `dp + dq`、系数 `Cp + Cq`）。 -/
theorem isPolynomial_add {p q : Nat → Nat} (hp : IsPolynomial p) (hq : IsPolynomial q) :
    IsPolynomial (fun n : Nat => p n + q n) := by
  obtain ⟨dp, Cp, hp⟩ := hp
  obtain ⟨dq, Cq, hq⟩ := hq
  refine ⟨dp + dq, Cp + Cq, ?_⟩
  intro n
  have hpos : 0 < n + 1 := Nat.succ_pos n
  have hp' : p n ≤ Cp * (n + 1) ^ (dp + dq) :=
    Nat.le_trans (hp n)
      (Nat.mul_le_mul_left Cp
        (Nat.pow_le_pow_right hpos (Nat.le_add_right dp dq)))
  have hq' : q n ≤ Cq * (n + 1) ^ (dp + dq) :=
    Nat.le_trans (hq n)
      (Nat.mul_le_mul_left Cq
        (Nat.pow_le_pow_right hpos (Nat.le_add_left dq dp)))
  have hsum : p n + q n ≤
      Cp * (n + 1) ^ (dp + dq) + Cq * (n + 1) ^ (dp + dq) :=
    Nat.add_le_add hp' hq'
  have heq : Cp * (n + 1) ^ (dp + dq) + Cq * (n + 1) ^ (dp + dq)
      = (Cp + Cq) * (n + 1) ^ (dp + dq) :=
    (Nat.add_mul Cp Cq ((n + 1) ^ (dp + dq))).symm
  rw [heq] at hsum
  exact hsum

/-- 多项式的乘法封闭性（取次数 `dp + dq`、系数 `Cp * Cq`）。 -/
theorem isPolynomial_mul {p q : Nat → Nat} (hp : IsPolynomial p) (hq : IsPolynomial q) :
    IsPolynomial (fun n : Nat => p n * q n) := by
  obtain ⟨dp, Cp, hp⟩ := hp
  obtain ⟨dq, Cq, hq⟩ := hq
  refine ⟨dp + dq, Cp * Cq, ?_⟩
  intro n
  have hstep : p n * q n ≤ (Cp * (n + 1) ^ dp) * (Cq * (n + 1) ^ dq) :=
    Nat.mul_le_mul (hp n) (hq n)
  have harr : (Cp * (n + 1) ^ dp) * (Cq * (n + 1) ^ dq)
      = (Cp * Cq) * ((n + 1) ^ dp * (n + 1) ^ dq) := by ac_rfl
  have hpow : (n + 1) ^ dp * (n + 1) ^ dq = (n + 1) ^ (dp + dq) :=
    (Nat.pow_add (n + 1) dp dq).symm
  rw [harr, hpow] at hstep
  exact hstep

/-- 多项式类对逐点下降封闭：被多项式控制的函数仍是多项式。 -/
theorem isPolynomial_of_le {p q : Nat → Nat} (hpq : ∀ n : Nat, p n ≤ q n)
    (hq : IsPolynomial q) : IsPolynomial p := by
  obtain ⟨d, C, hq⟩ := hq
  exact ⟨d, C, fun n => Nat.le_trans (hpq n) (hq n)⟩

/-! ### 确定性 -/

/-- `DeterministicFrom M c₀`：从 `c₀` 可达的每个格局至多一个后继（确定性运行）。

注意：量化限制在**可达格局**上。ACC₀-CBTM 的 `trigger` 公理是全局的（任何读到
虚部 `1` 的格局都强制两个相异后继），故全局形式"每个格局后继唯一"对任何机器都不成立
（见 `QC/KappaEncoding.lean` 的 `not_kappaLe_zero`）；P 刻画需要的正是相对于输入的确定性。 -/
def DeterministicFrom (M : Machine) (c₀ : Config) : Prop :=
  ∀ c : Config, Reach M.next c₀ c →
    ∀ c₁ c₂ : Config, M.next c c₁ → M.next c c₂ → c₁ = c₂

/-- 后继唯一（在某个格局处）蕴含该格局读到的符号虚部为 `0`：否则 `trigger` 公理
给出两个相异后继。 -/
theorem read_false_of_unique_succ {M : Machine} {c : Config}
    (h : ∀ c₁ c₂ : Config, M.next c c₁ → M.next c c₂ → c₁ = c₂) :
    (Read c).im = false := by
  cases him : (Read c).im with
  | false => rfl
  | true =>
      obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := M.trigger c him
      exact absurd (h c₁ c₂ h₁ h₂) hne

/-- 没有后继的格局读到的符号虚部为 `0`：否则 `trigger` 公理强制两个相异后继。 -/
theorem read_false_of_no_next {M : Machine} {c : Config}
    (h : ∀ c' : Config, ¬ M.next c c') : (Read c).im = false := by
  cases him : (Read c).im with
  | false => rfl
  | true =>
      obtain ⟨c₁, _, hn₁, _, _⟩ := M.trigger c him
      exact absurd hn₁ (h c₁)

/-- 确定性的机器相对于初始格局的 κ ≤ 0：从 `c₀` 可达的一切格局都由 0 层 run
（只含确定性步）到达。这是"确定性"与 `Kappa` 演算中"κ 相对为 0"的桥梁。 -/
theorem deterministicFrom_runsWith_zero {M : Machine} {c₀ : Config}
    (h : DeterministicFrom M c₀) :
    ∀ c' : Config, Reach M.next c₀ c' → Kappa.RunsWith M c₀ 0 c' := by
  intro c' hr
  induction hr with
  | refl => exact Kappa.RunsWith.refl c₀ 0
  | tail hreach hstep ih =>
      exact Kappa.runsWith_quiet_suffix ih
        ⟨hstep, read_false_of_unique_succ (h _ hreach)⟩

/-! ### P 的类比：确定性 + 多项式时间 -/

/-- `IsP_CBTM M c₀ n`：机器 `M` 从初始格局 `c₀` 出发在多项式时间 `p n` 内停机，
且运行是确定性的。这是 P 在 ACC₀-CBTM 框架内的类比。 -/
def IsP_CBTM (M : Machine) (c₀ : Config) (n : Nat) : Prop :=
  PolyTimeOnInput M c₀ n ∧ DeterministicFrom M c₀

/-- `P_CBTM` 是 `IsP_CBTM` 的别名（"确定性 + 多项式时间"这一 P 刻画的简称）。 -/
def P_CBTM (M : Machine) (c₀ : Config) (n : Nat) : Prop := IsP_CBTM M c₀ n

/-- P 的刻画（定义展开）：`P_CBTM M c₀ n` 当且仅当多项式时间且确定性。 -/
theorem P_CBTM_iff {M : Machine} {c₀ : Config} {n : Nat} :
    P_CBTM M c₀ n ↔ PolyTimeOnInput M c₀ n ∧ DeterministicFrom M c₀ :=
  Iff.rfl

/-- `IsP_CBTM` 蕴含确定性。 -/
theorem isP_CBTM_deterministic {M : Machine} {c₀ : Config} {n : Nat}
    (h : IsP_CBTM M c₀ n) : DeterministicFrom M c₀ :=
  h.2

/-- `IsP_CBTM` 蕴含多项式时间界。 -/
theorem isP_CBTM_polyTime {M : Machine} {c₀ : Config} {n : Nat}
    (h : IsP_CBTM M c₀ n) : PolyTimeOnInput M c₀ n :=
  h.1

/-- P 类机器相对于初始格局的 κ ≤ 0：`IsP_CBTM` 的确定性一半给出 0 层 run。 -/
theorem isP_CBTM_runsWith_zero {M : Machine} {c₀ : Config} {n : Nat}
    (h : IsP_CBTM M c₀ n) :
    ∀ c' : Config, Reach M.next c₀ c' → Kappa.RunsWith M c₀ 0 c' :=
  deterministicFrom_runsWith_zero h.2

/-! ### 非空性：显式的多项式时间确定性机器 -/

/-- 样例机器的后继：读写头与带都不动，控制状态加 `d`。 -/
def advance (c : Config) (d : Nat) : Config where
  tape := c.tape
  head := c.head
  state := c.state + d

/-- 样例机器的后继关系：读到虚部标记 `1` 时按公理 2.1 分裂为两个相异后继
（控制状态分别加 `1`、加 `2`），读到虚部 `0` 时**立即停机**（无后继）。

`quiet` 公理只要求"读到 `b = 0` 时后继唯一"，并不要求后继存在，因此立即停机合法；
`project` 公理在无后继时也平凡成立。 -/
def haltNext (c c' : Config) : Prop :=
  (Read c).im = true ∧ (c' = advance c 1 ∨ c' = advance c 2)

/-- `haltNext` 满足 `trigger` 公理：读到虚部 `1` 时有两个相异后继。 -/
theorem haltNext_trigger (c : Config) (h : (Read c).im = true) :
    ∃ c₁ c₂ : Config, haltNext c c₁ ∧ haltNext c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨advance c 1, advance c 2, ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩, ?_⟩
  intro heq
  have hstate : c.state + 1 = c.state + 2 := congrArg Config.state heq
  omega

/-- `haltNext` 满足 `quiet` 公理：读到虚部 `0` 时没有任何后继，故后继唯一。 -/
theorem haltNext_quiet (c : Config) (h : (Read c).im = false) :
    ∀ c₁ c₂ : Config, haltNext c c₁ → haltNext c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ _
  have hfalse : (Read c).im = true := h₁.1
  rw [h] at hfalse
  exact absurd hfalse (by decide)

/-- `haltNext` 满足 `frame` 公理：带完全不变。 -/
theorem haltNext_frame {c c' : Config} (h : haltNext c c') {n : Nat}
    (_hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rcases h with ⟨_, rfl | rfl⟩
  · rfl
  · rfl

/-- `haltNext` 满足 `project` 公理：读到虚部 `0` 的格局根本没有后继。 -/
theorem haltNext_project {c c' : Config} (h : haltNext c c')
    (him : (Read c).im = false) : (c'.tape c.head).im = false := by
  obtain ⟨ht, -⟩ := h
  rw [him] at ht
  exact absurd ht (by decide)

/-- 显式的 CBTM：读到虚部标记时按公理 2.1 分裂，读到实符号时立即停机。 -/
def haltMachine : Machine where
  next := haltNext
  trigger := haltNext_trigger
  quiet := haltNext_quiet
  frame := fun _ _ h _ hn => haltNext_frame h hn
  project := fun _ _ h him => haltNext_project h him

/-- 全零虚部的常带。 -/
def zeroTape : Tape := fun _ => ⟨0, false⟩

/-- `haltMachine` 的初始格局：读写头在 0 号格位，读到虚部 `0` 的符号。 -/
def haltCfg : Config := { tape := zeroTape, head := 0, state := 0 }

/-- 初始格局读到虚部 `0` 的符号。 -/
theorem haltCfg_read_im : (Read haltCfg).im = false := rfl

/-- `haltMachine` 从 `haltCfg` 出发没有后继（立即停机）。 -/
theorem haltMachine_no_next_from_haltCfg (c' : Config) :
    ¬ haltMachine.next haltCfg c' := by
  intro h
  have htrue : (Read haltCfg).im = true := h.1
  rw [haltCfg_read_im] at htrue
  exact absurd htrue (by decide)

/-- `haltMachine` 从 `haltCfg` 出发 0 步内停机。 -/
theorem haltMachine_timeBounded : TimeBoundedFrom haltMachine haltCfg 0 := by
  intro c k hr
  cases hr with
  | refl => exact Nat.zero_le 0
  | step hnext _ => exact absurd hnext (haltMachine_no_next_from_haltCfg _)

/-- 没有后继的格局，其一切可达格局就是它自身。 -/
theorem reach_eq_of_no_next {M : Machine} {c : Config}
    (h : ∀ d : Config, ¬ M.next c d) :
    ∀ c', Reach M.next c c' → c' = c := by
  intro c' hr
  induction hr with
  | refl => rfl
  | tail hreach hstep ih =>
      rw [ih] at hstep
      exact absurd hstep (h _)

/-- `haltMachine` 从 `haltCfg` 出发是确定性的。 -/
theorem haltMachine_deterministic : DeterministicFrom haltMachine haltCfg := by
  intro c hr c₁ c₂ h₁ _
  have hc : c = haltCfg := reach_eq_of_no_next haltMachine_no_next_from_haltCfg c hr
  rw [hc] at h₁
  exact absurd h₁ (haltMachine_no_next_from_haltCfg c₁)

/-- `haltMachine` 从 `haltCfg` 出发是多项式时间的（取常数多项式 `0`）。 -/
theorem haltMachine_polyTime (n : Nat) : PolyTimeOnInput haltMachine haltCfg n :=
  ⟨fun _ => 0, isPolynomial_const 0, haltMachine_timeBounded⟩

/-- **非空性**：对每个输入长度 `n`，都存在一台多项式时间确定性的 CBTM
（即 `IsP_CBTM` 可满足）。 -/
theorem isP_CBTM_haltMachine (n : Nat) : IsP_CBTM haltMachine haltCfg n :=
  ⟨haltMachine_polyTime n, haltMachine_deterministic⟩

/-- **非空性**：`∀ n, ∃ M c₀, IsP_CBTM M c₀ n`。 -/
theorem isP_CBTM_nonempty (n : Nat) : ∃ (M : Machine) (c₀ : Config), IsP_CBTM M c₀ n :=
  ⟨haltMachine, haltCfg, isP_CBTM_haltMachine n⟩

/-- **非空性**（存在形式）：存在机器、初始格局与输入长度使 `IsP_CBTM` 成立。 -/
theorem isP_CBTM_nonempty_exists :
    ∃ (M : Machine) (c₀ : Config) (n : Nat), IsP_CBTM M c₀ n :=
  ⟨haltMachine, haltCfg, 0, isP_CBTM_haltMachine 0⟩

/-! ## 第 3 级（续）：串联封闭性（确定性 + 多项式时间）

### 建模说明：为什么"串联"需要相位标签

`Machine.next` 是**单个**后继关系，没有"先运行 `M₁`、再运行 `M₂`"的语法结构。
本节的串联构造把两台机器的状态空间放进同一台机器的控制状态里：用相位标签

* `tag1 c`：相位 1，控制状态 `2 * c.state`（偶数）；
* `tag2 c`：相位 2，控制状态 `2 * c.state + 1`（奇数）；

把"当前运行的是哪台机器"编码为控制状态的**奇偶性**（故无需额外状态位）。`seqNext`：

* 相位 1（偶）：执行 `M₁` 的一步；若 `M₁` 已停机（无后继），则切换到相位 2，
  把 `M₁` 停机时的格局（带、读写头、控制状态）交给 `M₂`；
* 相位 2（奇）：执行 `M₂` 的一步。

这样串联机器 `seqMachine M₁ M₂` 满足 `Machine` 的四条公理（四段证明分别对应
`seqNext_trigger`、`seqNext_quiet`、`seqNext_frame`、`seqNext_project`）。
奇偶性在 `Nat` 上可判定，因此这些证明是**构造性**的（不依赖 `Classical.choice`）。

### 建模限制与假设的可满足性（诚实说明）

CBTM 没有"复制输入 / 重置带"的操作，因此串联机器**不能**把初始输入重新交给 `M₂`：
`M₂` 只能从 `M₁` 的停机格局继续。由于 `M₁` 停机（无后继）的格局读到虚部 `0`
（`read_false_of_no_next`），而 `M₂` 后续运行中作为"当前格局"出现的格局也都从该处可达，
封闭性定理对 `M₂` 取的假设是**安静格局相对**的（`PolyTimeUniformOnQuiet`、
`∀ a, (Read a).im = false → DeterministicFrom M₂ a`），而不是（不可满足的）"任意格局"。
这些假设是可同时满足的：`polyTime_closure_nonvacuous` 用 `haltMachine` 同时充当
`M₁` 与 `M₂` 给出一个具体实例，说明串联闭包**不是空洞**的。

在此假设下得到**最强可证陈述**：串联仍是 P 类机器（`polyTime_closure`），其中时间界为
`p₁ n + p₂ n + 1`（`isPolynomial_add` 保证仍是多项式）。给 `M₂` 加"输入复制"或
"子程序调用协议"层可去掉上述相对假设，但那需要扩展 CBTM 的接口，超出本文件范围。
-/

/-- 相位标签 1：控制状态编码为偶数 `2 * s`。 -/
def tag1 (c : Config) : Config where
  tape := c.tape
  head := c.head
  state := 2 * c.state

/-- 相位标签 2：控制状态编码为奇数 `2 * s + 1`。 -/
def tag2 (c : Config) : Config where
  tape := c.tape
  head := c.head
  state := 2 * c.state + 1

/-- 相位标签的逆（只恢复控制状态，带与读写头不变）。 -/
def untag (c : Config) : Config where
  tape := c.tape
  head := c.head
  state := c.state / 2

/-! ### 奇偶性的基本算术（核心库 `Nat` 引理） -/

/-- `(2*s) % 2 = 0`。 -/
theorem two_mul_mod_two (s : Nat) : (2 * s) % 2 = 0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have h : 2 * (s + 1) = 2 * s + 2 := by omega
      rw [h, Nat.add_mod, ih]

/-- `(2*s+1) % 2 = 1`。 -/
theorem two_mul_add_one_mod_two (s : Nat) : (2 * s + 1) % 2 = 1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      have h : 2 * (s + 1) + 1 = (2 * s + 1) + 2 := by omega
      rw [h, Nat.add_mod, ih]

/-- `2*s/2 = s`。 -/
theorem two_mul_div_two (s : Nat) : 2 * s / 2 = s := by
  have h := Nat.div_add_mod (2 * s) 2
  rw [two_mul_mod_two s, Nat.add_zero] at h
  exact Nat.mul_left_cancel (by decide : 0 < 2) h

/-- `(2*s+1)/2 = s`。 -/
theorem two_mul_add_one_div_two (s : Nat) : (2 * s + 1) / 2 = s := by
  have h := Nat.div_add_mod (2 * s + 1) 2
  rw [two_mul_add_one_mod_two s] at h
  have h' : 2 * ((2 * s + 1) / 2) = 2 * s := by omega
  exact Nat.mul_left_cancel (by decide : 0 < 2) h'

/-! ### 相位标签的性质 -/

/-- 相位标签 1 是单射。 -/
theorem tag1_inj {a b : Config} (h : tag1 a = tag1 b) : a = b := by
  have ht : a.tape = b.tape := by
    have := congrArg Config.tape h
    simpa [tag1] using this
  have hh : a.head = b.head := by
    have := congrArg Config.head h
    simpa [tag1] using this
  have hs : a.state = b.state := by
    have := congrArg Config.state h
    simp only [tag1] at this
    omega
  exact config_ext ht hh hs

/-- 相位标签 2 是单射。 -/
theorem tag2_inj {a b : Config} (h : tag2 a = tag2 b) : a = b := by
  have ht : a.tape = b.tape := by
    have := congrArg Config.tape h
    simpa [tag2] using this
  have hh : a.head = b.head := by
    have := congrArg Config.head h
    simpa [tag2] using this
  have hs : a.state = b.state := by
    have := congrArg Config.state h
    simp only [tag2] at this
    omega
  exact config_ext ht hh hs

/-- 两种相位标签的像不相交（偶数 vs 奇数）。 -/
theorem tag1_ne_tag2 (a b : Config) : tag1 a ≠ tag2 b := by
  intro h
  have := congrArg Config.state h
  simp only [tag1, tag2] at this
  omega

/-- 两种相位标签的像不相交（反向）。 -/
theorem tag2_ne_tag1 (a b : Config) : tag2 a ≠ tag1 b :=
  fun h => tag1_ne_tag2 b a h.symm

/-- `untag` 恢复 `tag1` 的相位。 -/
theorem untag_tag1 (a : Config) : untag (tag1 a) = a := by
  apply config_ext
  · rfl
  · rfl
  · show 2 * a.state / 2 = a.state
    exact two_mul_div_two a.state

/-- `untag` 恢复 `tag2` 的相位。 -/
theorem untag_tag2 (a : Config) : untag (tag2 a) = a := by
  apply config_ext
  · rfl
  · rfl
  · show (2 * a.state + 1) / 2 = a.state
    exact two_mul_add_one_div_two a.state

/-- 相位 1 格局的控制状态是偶数。 -/
theorem tag1_mod (a : Config) : (tag1 a).state % 2 = 0 :=
  two_mul_mod_two a.state

/-- 相位 2 格局的控制状态是奇数。 -/
theorem tag2_mod (a : Config) : (tag2 a).state % 2 = 1 :=
  two_mul_add_one_mod_two a.state

/-! ### 串联机器的后继关系 -/

/-- 串联机器的后继关系。相位由控制状态的奇偶性决定（奇偶性在 `Nat` 上可判定）：

* 相位 1（偶）：执行 `M₁` 的一步（`tag1 b`）；若 `M₁` 已停机则切换到相位 2；
* 相位 2（奇）：执行 `M₂` 的一步（`tag2 b`）。

每个格局都恰好属于一个相位，故无需兜底分支。 -/
def seqNext (M₁ M₂ : Machine) (c c' : Config) : Prop :=
  if c.state % 2 = 0 then
    ((∃ b : Config, M₁.next (untag c) b ∧ c' = tag1 b) ∨
     ((∀ b : Config, ¬ M₁.next (untag c) b) ∧ c' = tag2 (untag c)))
  else
    (∃ b : Config, M₂.next (untag c) b ∧ c' = tag2 b)

/-! ### `seqMachine` 的四条公理 -/

/-- 串联关系满足 `trigger` 公理。 -/
theorem seqNext_trigger (M₁ M₂ : Machine) (c : Config) (h : (Read c).im = true) :
    ∃ c₁ c₂ : Config, seqNext M₁ M₂ c c₁ ∧ seqNext M₁ M₂ c c₂ ∧ c₁ ≠ c₂ := by
  by_cases hpar : c.state % 2 = 0
  · obtain ⟨b₁, b₂, hn₁, hn₂, hne⟩ := M₁.trigger (untag c) h
    refine ⟨tag1 b₁, tag1 b₂, ?_, ?_, fun heq => hne (tag1_inj heq)⟩
    · show seqNext M₁ M₂ c (tag1 b₁)
      unfold seqNext
      rw [if_pos hpar]
      exact Or.inl ⟨b₁, hn₁, rfl⟩
    · show seqNext M₁ M₂ c (tag1 b₂)
      unfold seqNext
      rw [if_pos hpar]
      exact Or.inl ⟨b₂, hn₂, rfl⟩
  · obtain ⟨b₁, b₂, hn₁, hn₂, hne⟩ := M₂.trigger (untag c) h
    refine ⟨tag2 b₁, tag2 b₂, ?_, ?_, fun heq => hne (tag2_inj heq)⟩
    · show seqNext M₁ M₂ c (tag2 b₁)
      unfold seqNext
      rw [if_neg hpar]
      exact ⟨b₁, hn₁, rfl⟩
    · show seqNext M₁ M₂ c (tag2 b₂)
      unfold seqNext
      rw [if_neg hpar]
      exact ⟨b₂, hn₂, rfl⟩

/-- 串联关系满足 `quiet` 公理。 -/
theorem seqNext_quiet (M₁ M₂ : Machine) (c : Config) (h : (Read c).im = false) :
    ∀ c₁ c₂ : Config, seqNext M₁ M₂ c c₁ → seqNext M₁ M₂ c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  by_cases hpar : c.state % 2 = 0
  · unfold seqNext at h₁ h₂
    rw [if_pos hpar] at h₁ h₂
    rcases h₁ with ⟨b₁, hn₁, rfl⟩ | ⟨hnone₁, rfl⟩
    · rcases h₂ with ⟨b₂, hn₂, rfl⟩ | ⟨hnone₂, rfl⟩
      · rw [M₁.quiet (untag c) h b₁ b₂ hn₁ hn₂]
      · exact absurd hn₁ (hnone₂ b₁)
    · rcases h₂ with ⟨b₂, hn₂, rfl⟩ | ⟨_, rfl⟩
      · exact absurd hn₂ (hnone₁ b₂)
      · rfl
  · unfold seqNext at h₁ h₂
    rw [if_neg hpar] at h₁ h₂
    obtain ⟨b₁, hn₁, rfl⟩ := h₁
    obtain ⟨b₂, hn₂, rfl⟩ := h₂
    rw [M₂.quiet (untag c) h b₁ b₂ hn₁ hn₂]

/-- 串联关系满足 `frame` 公理。 -/
theorem seqNext_frame {M₁ M₂ : Machine} {c c' : Config} (h : seqNext M₁ M₂ c c')
    {n : Nat} (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  by_cases hpar : c.state % 2 = 0
  · unfold seqNext at h
    rw [if_pos hpar] at h
    rcases h with ⟨b, hnext, rfl⟩ | ⟨_, rfl⟩
    · exact M₁.frame (untag c) b hnext n hn
    · rfl
  · unfold seqNext at h
    rw [if_neg hpar] at h
    obtain ⟨b, hnext, rfl⟩ := h
    exact M₂.frame (untag c) b hnext n hn

/-- 串联关系满足 `project` 公理。 -/
theorem seqNext_project {M₁ M₂ : Machine} {c c' : Config} (h : seqNext M₁ M₂ c c')
    (him : (Read c).im = false) : (c'.tape c.head).im = false := by
  by_cases hpar : c.state % 2 = 0
  · unfold seqNext at h
    rw [if_pos hpar] at h
    rcases h with ⟨b, hnext, rfl⟩ | ⟨_, rfl⟩
    · exact M₁.project (untag c) b hnext him
    · exact him
  · unfold seqNext at h
    rw [if_neg hpar] at h
    obtain ⟨b, hnext, rfl⟩ := h
    exact M₂.project (untag c) b hnext him

/-- 两台 CBTM 的**串联机器**：先运行 `M₁` 直到它停机，再从 `M₁` 的停机格局出发运行 `M₂`。

相位用控制状态的奇偶性编码（`tag1`/`tag2`），因此串联仍是合法的 `Machine`
（四条公理见 `seqNext_trigger`、`seqNext_quiet`、`seqNext_frame`、`seqNext_project`）。 -/
def seqMachine (M₁ M₂ : Machine) : Machine where
  next := seqNext M₁ M₂
  trigger := seqNext_trigger M₁ M₂
  quiet := seqNext_quiet M₁ M₂
  frame := fun _ _ h _ hn => seqNext_frame h hn
  project := fun _ _ h him => seqNext_project h him

/-! ### 相位 1 与相位 2 的后继分类 -/

/-- 相位 1 格局 `tag1 a` 的后继只有两种：`M₁` 的一步，或（`M₁` 停机时）切换到相位 2。 -/
theorem seqNext_tag1_cases {M₁ M₂ : Machine} {a c' : Config}
    (h : seqNext M₁ M₂ (tag1 a) c') :
    (∃ b : Config, M₁.next a b ∧ c' = tag1 b) ∨
      ((∀ b : Config, ¬ M₁.next a b) ∧ c' = tag2 a) := by
  unfold seqNext at h
  rw [tag1_mod a] at h
  rw [if_pos rfl] at h
  rw [untag_tag1] at h
  exact h

/-- 相位 2 格局 `tag2 a` 的后继只能是 `M₂` 的一步。 -/
theorem seqNext_tag2_cases {M₁ M₂ : Machine} {a c' : Config}
    (h : seqNext M₁ M₂ (tag2 a) c') :
    ∃ b : Config, M₂.next a b ∧ c' = tag2 b := by
  unfold seqNext at h
  rw [tag2_mod a] at h
  rw [if_neg (by decide : ¬ (1 = 0))] at h
  rw [untag_tag2] at h
  exact h

/-! ### 串联机器上的 run 分解 -/

/-- 相位 2 的 run 就是 `M₂` 的 run（长度相同）。 -/
theorem runSteps_seq_tag2 {M₁ M₂ : Machine} :
    ∀ (a : Config) (k : Nat) (c' : Config),
      RunSteps (seqMachine M₁ M₂) (tag2 a) k c' →
        ∃ a' : Config, c' = tag2 a' ∧ RunSteps M₂ a k a' := by
  intro a k
  induction k generalizing a with
  | zero =>
      intro c' hr
      rw [runSteps_zero_iff] at hr
      exact ⟨a, hr, RunSteps.refl a⟩
  | succ k ih =>
      intro c' hr
      obtain ⟨d, hnext, hrest⟩ := runSteps_succ.mp hr
      obtain ⟨b, hn, rfl⟩ := seqNext_tag2_cases hnext
      obtain ⟨a', hc', hr'⟩ := ih b c' hrest
      exact ⟨a', hc', RunSteps.step hn hr'⟩

/-- 相位 1 的 run 分解：要么全程是 `M₁` 的 run（长度相同），要么在某个 `M₁` 停机格局
处切换到相位 2，再由 `M₂` 跑完剩下的步数。 -/
theorem runSteps_seq_tag1_decomp {M₁ M₂ : Machine} :
    ∀ (a : Config) (k : Nat) (c' : Config),
      RunSteps (seqMachine M₁ M₂) (tag1 a) k c' →
        (∃ a' : Config, c' = tag1 a' ∧ RunSteps M₁ a k a') ∨
        (∃ (a₀ a' : Config) (m l : Nat),
          RunSteps M₁ a m a₀ ∧ (∀ b : Config, ¬ M₁.next a₀ b) ∧
            k = m + 1 + l ∧ RunSteps M₂ a₀ l a' ∧ c' = tag2 a') := by
  intro a k
  induction k generalizing a with
  | zero =>
      intro c' hr
      rw [runSteps_zero_iff] at hr
      exact Or.inl ⟨a, hr, RunSteps.refl a⟩
  | succ k ih =>
      intro c' hr
      obtain ⟨d, hnext, hrest⟩ := runSteps_succ.mp hr
      rcases seqNext_tag1_cases hnext with ⟨b, hn, rfl⟩ | ⟨hnone, rfl⟩
      · rcases ih b c' hrest with
          ⟨a', hc', hr'⟩ | ⟨a₀, a', m, l, hrM, hterm, hk, hrM₂, hc'⟩
        · exact Or.inl ⟨a', hc', RunSteps.step hn hr'⟩
        · refine Or.inr ⟨a₀, a', m + 1, l, RunSteps.step hn hrM, hterm, ?_, hrM₂, hc'⟩
          omega
      · obtain ⟨a', hc', hrM₂⟩ := runSteps_seq_tag2 a k c' hrest
        refine Or.inr ⟨a, a', 0, k, RunSteps.refl a, hnone, ?_, hrM₂, hc'⟩
        omega

/-! ### 时间界：串联的时间是两段时间之和加一步切换 -/

/-- 若 `M₁` 从 `c₀` 出发 `T₁` 步内停机，且 `M₂` 从**任一读到虚部 `0` 的格局**出发
`T₂` 步内停机，则串联机器从 `tag1 c₀` 出发 `T₁ + 1 + T₂` 步内停机。

（切换处的格局 `a₀` 是 `M₁` 的停机格局，故 `read_false_of_no_next` 给出它读到虚部 `0`；
这正是"安静格局相对"假设在此够用的原因。） -/
theorem seqMachine_timeBounded {M₁ M₂ : Machine} {c₀ : Config} {T₁ T₂ : Nat}
    (h₁ : TimeBoundedFrom M₁ c₀ T₁)
    (h₂ : ∀ a : Config, (Read a).im = false → TimeBoundedFrom M₂ a T₂) :
    TimeBoundedFrom (seqMachine M₁ M₂) (tag1 c₀) (T₁ + 1 + T₂) := by
  intro c' k hr
  rcases runSteps_seq_tag1_decomp c₀ k c' hr with
    ⟨a', _, hrM⟩ | ⟨a₀, a', m, l, hrM, hterm, hk, hrM₂, _⟩
  · have hm : k ≤ T₁ := h₁ a' k hrM
    omega
  · have hm : m ≤ T₁ := h₁ a₀ m hrM
    have hl : l ≤ T₂ := h₂ a₀ (read_false_of_no_next hterm) a' l hrM₂
    omega

/-! ### 多项式时间的串联封闭性 -/

/-- 机器 `M` 从**任一读到虚部 `0` 的格局**出发都有一致的多项式时间界。

这是把 `M` 当作子程序调用时的条件：串联机器没有"复制输入/重置带"的操作，
`M₂` 的起始格局由 `M₁` 的停机格局决定（该格局读到虚部 `0`），因此只需在安静格局上
有一致的时间界。 -/
def PolyTimeUniformOnQuiet (M : Machine) (n : Nat) : Prop :=
  ∃ p : Nat → Nat, IsPolynomial p ∧
    ∀ a : Config, (Read a).im = false → TimeBoundedFrom M a (p n)

/-- **多项式时间的串联封闭性**（时间部分）：两段多项式时间相加再加一步切换仍是多项式。 -/
theorem polyTimeOnInput_seq {M₁ M₂ : Machine} {c₀ : Config} {n : Nat}
    (h₁ : PolyTimeOnInput M₁ c₀ n) (h₂ : PolyTimeUniformOnQuiet M₂ n) :
    PolyTimeOnInput (seqMachine M₁ M₂) (tag1 c₀) n := by
  obtain ⟨p₁, hp₁, hb₁⟩ := h₁
  obtain ⟨p₂, hp₂, hb₂⟩ := h₂
  refine ⟨fun m => p₁ m + p₂ m + 1, ?_, ?_⟩
  · exact isPolynomial_add (isPolynomial_add hp₁ hp₂) (isPolynomial_const 1)
  · show TimeBoundedFrom (seqMachine M₁ M₂) (tag1 c₀) (p₁ n + p₂ n + 1)
    exact timeBoundedFrom_mono
      (seqMachine_timeBounded (M₁ := M₁) (M₂ := M₂)
        (c₀ := c₀) (T₁ := p₁ n) (T₂ := p₂ n) hb₁ hb₂) (by omega)

/-! ### 确定性的保持与 P 类的串联封闭 -/

/-- 可达关系与精确步数 run 的等价。 -/
theorem reach_iff_exists_runSteps {M : Machine} {c c' : Config} :
    Reach M.next c c' ↔ ∃ k : Nat, RunSteps M c k c' := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨0, RunSteps.refl c⟩
    | tail hreach hstep ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, runSteps_trans hk (RunSteps.step hstep (RunSteps.refl _))⟩
  · rintro ⟨k, hk⟩
    exact runSteps_reach hk

/-- 串联机器保持确定性：`M₁` 从 `c₀` 出发确定，且 `M₂` 从**任一读到虚部 `0` 的格局**
出发确定，则串联机器从 `tag1 c₀` 出发确定。 -/
theorem seqMachine_deterministic {M₁ M₂ : Machine} {c₀ : Config}
    (h₁ : DeterministicFrom M₁ c₀)
    (h₂ : ∀ a : Config, (Read a).im = false → DeterministicFrom M₂ a) :
    DeterministicFrom (seqMachine M₁ M₂) (tag1 c₀) := by
  intro c hreach c₁ c₂ hs₁ hs₂
  obtain ⟨j, hrun⟩ := reach_iff_exists_runSteps.mp hreach
  rcases runSteps_seq_tag1_decomp c₀ j c hrun with
    ⟨a', hc, hrM⟩ | ⟨a₀, a', m, l, hrM, hterm, _, hrM₂, hc⟩
  · subst hc
    have huniq : ∀ x y : Config, M₁.next a' x → M₁.next a' y → x = y :=
      h₁ a' (runSteps_reach hrM)
    have hfalse : (Read a').im = false := read_false_of_unique_succ huniq
    rcases seqNext_tag1_cases hs₁ with ⟨b₁, hn₁, rfl⟩ | ⟨hterm₁, rfl⟩
    · rcases seqNext_tag1_cases hs₂ with ⟨b₂, hn₂, rfl⟩ | ⟨hterm₂, rfl⟩
      · rw [M₁.quiet a' hfalse b₁ b₂ hn₁ hn₂]
      · exact absurd hn₁ (hterm₂ b₁)
    · rcases seqNext_tag1_cases hs₂ with ⟨b₂, hn₂, rfl⟩ | ⟨_, rfl⟩
      · exact absurd hn₂ (hterm₁ b₂)
      · rfl
  · subst hc
    have huniq : ∀ x y : Config, M₂.next a' x → M₂.next a' y → x = y :=
      h₂ a₀ (read_false_of_no_next hterm) a' (runSteps_reach hrM₂)
    have hfalse : (Read a').im = false := read_false_of_unique_succ huniq
    rcases seqNext_tag2_cases hs₁ with ⟨b₁, hn₁, rfl⟩
    rcases seqNext_tag2_cases hs₂ with ⟨b₂, hn₂, rfl⟩
    rw [M₂.quiet a' hfalse b₁ b₂ hn₁ hn₂]

/-- **`polyTime_closure`（P 类对串联封闭）**：若 `M₁` 从 `c₀` 出发是 P 类机器
（确定性 + 多项式时间），且 `M₂` 作为子程序在安静格局（读到虚部 `0` 的格局）上
有一致的多项式时间界且确定，则串联机器 `seqMachine M₁ M₂` 从 `tag1 c₀` 出发仍是
P 类机器。

时间部分即 `polyTimeOnInput_seq`（多项式 + 多项式 + 1 仍是多项式），
确定性部分由 `seqMachine_deterministic` 给出；假设的可满足性见
`polyTime_closure_nonvacuous`。 -/
theorem polyTime_closure {M₁ M₂ : Machine} {c₀ : Config} {n : Nat}
    (h₁ : IsP_CBTM M₁ c₀ n) (h₂poly : PolyTimeUniformOnQuiet M₂ n)
    (h₂det : ∀ a : Config, (Read a).im = false → DeterministicFrom M₂ a) :
    IsP_CBTM (seqMachine M₁ M₂) (tag1 c₀) n :=
  ⟨polyTimeOnInput_seq h₁.1 h₂poly, seqMachine_deterministic h₁.2 h₂det⟩

/-! ### 非空性：串联闭包的具体实例 -/

/-- `haltMachine` 从读到虚部 `0` 的格局出发 0 步内停机。 -/
theorem haltMachine_timeBounded_of_read_false {a : Config} (h : (Read a).im = false) :
    TimeBoundedFrom haltMachine a 0 := by
  apply (timeBoundedFrom_zero_iff_no_next haltMachine a).mpr
  intro c' hc'
  have htrue : (Read a).im = true := hc'.1
  rw [h] at htrue
  exact absurd htrue (by decide)

/-- `haltMachine` 在安静格局上有一致的多项式时间界（常数多项式 `0`）。 -/
theorem haltMachine_polyTimeUniformOnQuiet (n : Nat) :
    PolyTimeUniformOnQuiet haltMachine n :=
  ⟨fun _ => 0, isPolynomial_const 0, fun _ h => haltMachine_timeBounded_of_read_false h⟩

/-- `haltMachine` 从任一读到虚部 `0` 的格局出发都是确定性的（该格局没有后继）。 -/
theorem haltMachine_deterministicOnQuiet :
    ∀ a : Config, (Read a).im = false → DeterministicFrom haltMachine a := by
  intro a hread c hr c₁ c₂ h₁ _
  have hno : ∀ d : Config, ¬ haltMachine.next a d := fun d hd => by
    have htrue : (Read a).im = true := hd.1
    rw [hread] at htrue
    exact absurd htrue (by decide)
  have hc : c = a := reach_eq_of_no_next hno c hr
  rw [hc] at h₁
  exact absurd h₁ (hno c₁)

/-- **非空性（非平凡性）**：`polyTime_closure` 的假设可以同时满足——取 `M₁` 与 `M₂`
都是 `haltMachine` 即得具体实例。因此 P 类的串联闭包**不是空洞的**。 -/
theorem polyTime_closure_nonvacuous (n : Nat) :
    ∃ (M₁ M₂ : Machine) (c₀ : Config),
      IsP_CBTM M₁ c₀ n ∧ PolyTimeUniformOnQuiet M₂ n ∧
        (∀ a : Config, (Read a).im = false → DeterministicFrom M₂ a) ∧
          IsP_CBTM (seqMachine M₁ M₂) (tag1 c₀) n :=
  ⟨haltMachine, haltMachine, haltCfg, isP_CBTM_haltMachine n,
    haltMachine_polyTimeUniformOnQuiet n, haltMachine_deterministicOnQuiet,
    polyTime_closure (isP_CBTM_haltMachine n)
      (haltMachine_polyTimeUniformOnQuiet n) haltMachine_deterministicOnQuiet⟩

/-! ## 公理审计 -/

#print axioms runSteps_refl
#print axioms runSteps_succ
#print axioms runSteps_trans
#print axioms runSteps_zero_iff
#print axioms runSteps_reach
#print axioms config_ext
#print axioms timeBoundedFrom_mono
#print axioms timeBoundedFrom_zero_iff_no_next
#print axioms timeBoundedFrom_succ
#print axioms timeBoundedFrom_of_run
#print axioms isPolynomial_const
#print axioms isPolynomial_add
#print axioms isPolynomial_mul
#print axioms isPolynomial_of_le
#print axioms read_false_of_unique_succ
#print axioms read_false_of_no_next
#print axioms deterministicFrom_runsWith_zero
#print axioms P_CBTM_iff
#print axioms isP_CBTM_deterministic
#print axioms isP_CBTM_polyTime
#print axioms isP_CBTM_runsWith_zero
#print axioms haltNext_trigger
#print axioms haltNext_quiet
#print axioms haltNext_frame
#print axioms haltNext_project
#print axioms haltMachine_timeBounded
#print axioms haltMachine_deterministic
#print axioms haltMachine_polyTime
#print axioms isP_CBTM_haltMachine
#print axioms isP_CBTM_nonempty
#print axioms isP_CBTM_nonempty_exists

/-! ## 公理审计（串联部分） -/

#print axioms two_mul_mod_two
#print axioms two_mul_add_one_mod_two
#print axioms two_mul_div_two
#print axioms two_mul_add_one_div_two
#print axioms tag1_inj
#print axioms tag2_inj
#print axioms tag1_ne_tag2
#print axioms untag_tag1
#print axioms untag_tag2
#print axioms seqNext_tag1_cases
#print axioms seqNext_tag2_cases
#print axioms seqNext_trigger
#print axioms seqNext_quiet
#print axioms seqNext_frame
#print axioms seqNext_project
#print axioms runSteps_seq_tag2
#print axioms runSteps_seq_tag1_decomp
#print axioms seqMachine_timeBounded
#print axioms polyTimeOnInput_seq
#print axioms reach_iff_exists_runSteps
#print axioms seqMachine_deterministic
#print axioms polyTime_closure
#print axioms haltMachine_timeBounded_of_read_false
#print axioms haltMachine_polyTimeUniformOnQuiet
#print axioms haltMachine_deterministicOnQuiet
#print axioms polyTime_closure_nonvacuous

end CBTMPoly
end QC
