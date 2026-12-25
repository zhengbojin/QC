/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.LocalMachine
import Mathlib.Data.Rat.Cast.CharZero

/-!
# QC：真正有限的经典图灵机与局部 CBTM 的模拟等价

本文件为"框架内 `P = 经典 P`"补齐**反向方向**：定义一台**真正有限**的经典确定性
图灵机（有限字母表、有限状态、部分转移函数），机检它与 `QC.Local` 的局部 CBTM
之间的**双向模拟**。

## 背景

`QC/LocalMachine.lean` 已经给出：

* `QC.Local.LocalMachine`：把 CBTM 的后继关系具体化为**有限转移表**
  `delta : Nat → Symbol → Finset Rule`，并满足 `trig` / `quiet` / `proj`；
* `QC.Local.classicalTM_simulation`（经典 → 框架）：任意满足投影约束的
  **确定性转移表** `f : Nat → Symbol → Rule` 都可实现为一台局部机器，且在经典
  格局上后继恰为 `f` 给出的规则、单值、从修复后输入出发的运行为确定性。

已有机检结论覆盖的是"**表**的层面"，但没有回答两个问题：

1. 表本身能不能来自一台**真正有限**的经典图灵机（有限字母表 + 有限状态 + 部分转移）？
2. 反过来，一台**有限的局部 CBTM**在经典输入上的动力学，是否就是某台有限经典
   图灵机的动力学？

本文件把这两点都机检（`namespace QC.FiniteTM`）。

## 分级内容

**第 1 级：真正有限的经典图灵机**

```
structure ClassicalTM where
  k : ℕ                    -- 字母表大小（≥ 1）
  m : ℕ                    -- 状态数（≥ 1）
  hk : 0 < k
  hm : 0 < m
  delta : Fin m → Fin k → Option (Fin k × Dir × Fin m)
  q0 : Fin m
```

`Config' T = (ℕ → Fin T.k) × ℕ × Fin T.m` 是格局（带、读写头、状态）；
`step T c c'` 是**部分**一步关系（`delta` 取 `none` 表示停机）；
`step_functional` 机检 `step` 是部分函数。`Halting`、`halting_iff_no_step` 说明
"无后继"恰为 `delta = none`。

**第 2 级：嵌入局部 CBTM**

* `symOf / embTape / embCfg`：把有限字母表嵌入 CBTM 的符号域（实部取 `i.val`，
  虚部恒 `false`），把经典格局嵌入 CBTM 格局；
* `localOf T : QC.Local.LocalMachine`：构造局部转移表——经典且落在字母表内的符号
  用 `T.delta` 的规则；字母表外的经典符号用一条"写回原符号、左移、状态不变"的
  兜底规则；token 符号（虚部 `true`）用两条 dummy 规则以满足 `trig`；
* 机检四条约束/构造：`localOf_trig`、`localOf_quiet`、`localOf_proj`，以及
  `localOf_machine : QC.Machine`。

**第 3 级：模拟等价**

* `localOf_step_iff`：局部机器在嵌入格局上的后继，恰为嵌入的经典后继——但这里的
  经典一步用的是**全化**（totalization）`stepTotal`：`T.delta` 有定义时就是 `step`；
  `delta = none` 时是"写回原符号、左移、状态不变"的停机型 stutter；
* `localOf_step_iff_step`：在**未停机**的经典格局上，把 `stepTotal` 换回 `step`，
  形式与任务规范要求的一致；
* `localOf_reach_iff`：`stepTotal` 的经典 run 与局部 run **一一对应**（无条件）；
* `localOf_reach_iff_step`：若经典 run 上处处不停机（`NeverHalts`），则同一对应
  对**部分**一步关系 `step` 也成立；
* `localOf_start`：对 `w : List (Fin T.k)`，输入编码 `encodeWord'`（定义见文件）
  给出的初始格局恰是 `embCfg (start' T w)`；
* `localOf_deterministicFrom_start`：局部机器从嵌入的输入格局出发的运行为确定性。

**第 4 级：反向——有限局部 CBTM 即经典图灵机**

* `structure FiniteLocal`：局部机器 + 有限字母表界 `write.re ∈ Fin K` +
  有限状态界 `nextState < N`（只对经典行，即状态 `< N`、符号在 `Fin K` 内的转移行
  提出要求；token 行在经典输入上不可达，故不作要求）；
* `finiteLocal_to_classical : FiniteLocal → ClassicalTM`：转移表即有限表。
  把 `Finset Rule` 转成 `Option` 只用了 `quiet`：经典符号上恰有一条规则，
  故 `detRule` 就是唯一的表项；
* `finiteLocal_step_iff`：**反向模拟等价**——局部机器在嵌入经典格局上的后继，
  恰为嵌入的经典图灵机后继；
* `finiteLocal_reach_iff`：run 层面的双向对应（无条件，因为提取出的经典图灵机
  转移函数是全的）。

**第 5 级：诚实标注（见文件末尾"边界与诚实标注"一节）**

* `LocalMachine` **不能停机**：`quiet` 要求经典符号上恰有一条规则，`trig` 要求
  token 符号上至少两条，故每个 `(state, symbol)` 的转移表都非空，`next` 在
  经典格局上总是有后继（`localMachine_never_halted`）。因此"局部机器精确模拟
  会停机的经典 TM"在**停机**这一点上不可能；本文件用 `stepTotal`（全化）作为
  标准修复，并机检它与 `step` 在**未停机**格局上完全一致；
* `FiniteLocal` 的有限性约束是**充分条件**（对所有状态 `< N`、字母表内符号的
  转移行提出界），不是从"可达状态有限"推出的必要条件；从任意有限可达的局部
  机器构造 `FiniteLocal` 需要额外的可达性/封闭性假设，本文件未做（见末尾）；
* 与 `InP_CBTM`（`QC.Decision`）的复杂度类等式**没有**在本文件中机检：还需要
  （i）输入编码的兼容性（`Word = List Bool` 与本文件 `List (Fin k)` 的转换），
  （ii）停机的统一约定，（iii）与 `IsP_CBTM` 的时间界/确定性接口的对接。本文件
  机检的是**结构层面**的双向模拟等价，这正是"框架内 P = 经典 P"的必要构件。

## 实现说明

* 依赖 `QC.LocalMachine`（从而 `QC.Decision`、`QC.CBTMPoly`、Mathlib 的 `Finset`）。
  此外 import `Mathlib.Data.Rat.Cast.CharZero`，只为拿到 `Nat.cast_inj`：从有理数
  实部 `(i.val : Q)` 恢复有限字母表下标 `i : Fin k` 需要 `ℕ ↪ ℚ` 的单射性，
  否则 `symOf` 的单射性无法机检。该模块只用到已有的 Mathlib `Rat` 类型论，
  不引入新公理。
* 不使用 `sorry` / `admit` / 自造公理 / `native_decide`；`Classical.choose`
  只出现在非计算的**见证提取**（`symIndex`、`detRule`、`indexAt`）中，
  与 `QC/LocalMachine.lean` 的用法一致。
* 文件末尾给出 `#print axioms` 审计。

## 记号

* "经典符号"指虚部 `im = false` 的符号（与 `QC/LocalMachine.lean` 一致）；
* "token 符号"指虚部 `im = true` 的符号；
* `Dir = Bool`（`false` 左移，`true` 右移），`moveHead` 为截断减法。
-/

set_option autoImplicit false

namespace QC
namespace FiniteTM

/-! ## 第 1 级：真正有限的经典图灵机 -/

/-- 真正有限的经典确定性图灵机：

* 字母表 `Fin k`（`k ≥ 1`），状态集 `Fin m`（`m ≥ 1`）；
* `delta q i = some (j, d, q')` 表示读 `i` 时写 `j`、按 `d` 移动、转入 `q'`；
  `delta q i = none` 表示停机（无转移）；
* `q0` 为初始状态。

与 `QC.Local.LocalMachine` 不同，这是**经典**（无虚部）的机器，`delta` 是**部分**
函数（`Option`），可以真正停机。 -/
structure ClassicalTM where
  /-- 字母表大小 -/
  k : ℕ
  /-- 状态数 -/
  m : ℕ
  /-- 字母表非空 -/
  hk : 0 < k
  /-- 状态集非空 -/
  hm : 0 < m
  /-- 有限转移函数（`none` = 停机） -/
  delta : Fin m → Fin k → Option (Fin k × Local.Dir × Fin m)
  /-- 初始状态 -/
  q0 : Fin m

/-- 经典格局：带（`ℕ → Fin k`）、读写头位置、状态。 -/
def Config' (T : ClassicalTM) := (ℕ → Fin T.k) × ℕ × Fin T.m

/-- 一条经典转移规则作用于格局上得到的候选后继。 -/
def stepTarget (T : ClassicalTM) (c : Config' T)
    (r : Fin T.k × Local.Dir × Fin T.m) : Config' T :=
  (Function.update c.1 c.2.1 r.1, Local.moveHead c.2.1 r.2.1, r.2.2)

/-- 经典图灵机的**部分**一步后继关系：`T.delta` 有定义时取对应后继，否则无后继。 -/
def step (T : ClassicalTM) (c c' : Config' T) : Prop :=
  ∃ r, T.delta c.2.2 (c.1 c.2.1) = some r ∧
    c' = (Function.update c.1 c.2.1 r.1, Local.moveHead c.2.1 r.2.1, r.2.2)

/-- `step` 的 `stepTarget` 形式（与定义等价）。 -/
theorem step_iff_stepTarget (T : ClassicalTM) (c c' : Config' T) :
    step T c c' ↔ ∃ r, T.delta c.2.2 (c.1 c.2.1) = some r ∧
      c' = stepTarget T c r := by
  constructor
  · rintro ⟨r, hr, hc⟩
    exact ⟨r, hr, hc⟩
  · rintro ⟨r, hr, hc⟩
    exact ⟨r, hr, hc⟩

/-- **`step` 是部分函数**：同一格局至多一个后继。 -/
theorem step_functional (T : ClassicalTM) {c c₁ c₂ : Config' T}
    (h₁ : step T c c₁) (h₂ : step T c c₂) : c₁ = c₂ := by
  obtain ⟨r₁, hr₁, hc₁⟩ := h₁
  obtain ⟨r₂, hr₂, hc₂⟩ := h₂
  rw [hr₁] at hr₂
  cases hr₂
  exact hc₁.trans hc₂.symm

/-- 一个经典格局已经停机：转移函数在此处无定义。 -/
def Halting (T : ClassicalTM) (c : Config' T) : Prop :=
  T.delta c.2.2 (c.1 c.2.1) = none

/-- **停机 ⇔ 无后继**。 -/
theorem halting_iff_no_step (T : ClassicalTM) (c : Config' T) :
    Halting T c ↔ ∀ c' : Config' T, ¬ step T c c' := by
  constructor
  · intro h c' hs
    obtain ⟨r, hr, _⟩ := hs
    rw [h] at hr
    cases hr
  · intro h
    obtain ⟨o, ho⟩ : ∃ o, T.delta c.2.2 (c.1 c.2.1) = o := ⟨_, rfl⟩
    cases o with
    | none => exact ho
    | some r =>
      exfalso
      exact (h (stepTarget T c r)) ((step_iff_stepTarget T c (stepTarget T c r)).mpr
        ⟨r, ho, rfl⟩)

/-- 在 `delta` 有定义的格局上，`step` 由该规则单值确定。 -/
theorem step_iff_of_delta_some (T : ClassicalTM) {c : Config' T}
    {r : Fin T.k × Local.Dir × Fin T.m}
    (h : T.delta c.2.2 (c.1 c.2.1) = some r) (c' : Config' T) :
    step T c c' ↔ c' = stepTarget T c r := by
  constructor
  · rintro ⟨r', hr', hc⟩
    rw [h] at hr'
    cases hr'
    exact hc
  · intro hc
    exact ⟨r, h, hc⟩

/-- 在停机的格局上，`step` 无后继。 -/
theorem not_step_of_halting (T : ClassicalTM) {c : Config' T}
    (h : Halting T c) (c' : Config' T) : ¬ step T c c' :=
  (halting_iff_no_step T c).mp h c'

/-! ## 第 2 级：符号嵌入与下标恢复 -/

/-- 有限字母表下标到 CBTM 符号的嵌入：实部取 `i.val`，虚部为 `false`（经典符号）。 -/
def symOf (T : ClassicalTM) (i : Fin T.k) : QC.Symbol :=
  ⟨(i.val : QC.Q), false⟩

/-- 与 `symOf` 相同的符号构造，但只依赖 `Fin k`（供 `FiniteLocal` 使用，那时还没有 `T`）。 -/
def classSym {k : ℕ} (i : Fin k) : QC.Symbol :=
  ⟨(i.val : QC.Q), false⟩

/-- `symOf` 与 `classSym` 是同一个构造。 -/
theorem symOf_eq_classSym (T : ClassicalTM) (i : Fin T.k) :
    symOf T i = classSym i := rfl

/-- `symOf` 的虚部为 `false`。 -/
theorem symOf_im (T : ClassicalTM) (i : Fin T.k) : (symOf T i).im = false := rfl

/-- `symOf` 的实部为字母表下标。 -/
theorem symOf_re (T : ClassicalTM) (i : Fin T.k) : (symOf T i).re = (i.val : QC.Q) := rfl

/-- `classSym` 的虚部为 `false`。 -/
theorem classSym_im {k : ℕ} (i : Fin k) : (classSym i).im = false := rfl

/-- **`symOf` 单射**：有限字母表下标由符号的实部唯一确定。

这里用到 `ℕ → ℚ` 的强制转换单射性（`Nat.cast_inj`，见文件头的 import 说明）。 -/
theorem symOf_injective (T : ClassicalTM) : Function.Injective (symOf T) := by
  intro i j h
  have hre : (i.val : QC.Q) = (j.val : QC.Q) := congrArg QC.Symbol.re h
  exact Fin.ext (Nat.cast_inj.mp hre)

/-- 从符号的实部恢复有限字母表下标（不在字母表内则 `none`）。 -/
noncomputable def symIndex (T : ClassicalTM) (sym : QC.Symbol) : Option (Fin T.k) :=
  if h : ∃ i : Fin T.k, (i.val : QC.Q) = sym.re then some (Classical.choose h) else none

/-- 字母表内符号的下标恢复正确。 -/
theorem symIndex_symOf (T : ClassicalTM) (i : Fin T.k) :
    symIndex T (symOf T i) = some i := by
  unfold symIndex
  rw [dif_pos (show ∃ j : Fin T.k, (j.val : QC.Q) = (symOf T i).re from ⟨i, rfl⟩)]
  congr 1
  apply Fin.ext
  exact Nat.cast_inj.mp (Classical.choose_spec
    (show ∃ j : Fin T.k, (j.val : QC.Q) = (symOf T i).re from ⟨i, rfl⟩))

/-- 下标恢复给出符号的实部。 -/
theorem symIndex_eq_some_re (T : ClassicalTM) {sym : QC.Symbol} {i : Fin T.k}
    (h : symIndex T sym = some i) : (i.val : QC.Q) = sym.re := by
  unfold symIndex at h
  split at h
  · next hh =>
    rw [Option.some.injEq] at h
    subst h
    exact Classical.choose_spec hh
  · exact absurd h (by simp)

/-- 由"实部是字母表下标、虚部经典"恢复符号为 `classSym`。 -/
theorem symbol_eq_classSym {k : ℕ} {sym : QC.Symbol} {i : Fin k}
    (him : sym.im = false) (hre : sym.re = (i.val : QC.Q)) : sym = classSym i := by
  obtain ⟨re, im⟩ := sym
  rw [classSym, QC.Symbol.mk.injEq]
  exact ⟨hre, him⟩

/-! ## 第 2 级：格局嵌入与局部转移表 -/

/-- 有限字母表上的带嵌入到 CBTM 的带。 -/
def embTape (T : ClassicalTM) (t : ℕ → Fin T.k) : QC.Tape :=
  fun n => symOf T (t n)

/-- 经典格局嵌入到 CBTM 格局。 -/
def embCfg (T : ClassicalTM) (c : Config' T) : QC.Config :=
  ⟨embTape T c.1, c.2.1, c.2.2.val⟩

/-- 嵌入格局的带就是 `embTape`。 -/
theorem embCfg_tape (T : ClassicalTM) (c : Config' T) :
    (embCfg T c).tape = embTape T c.1 := rfl

/-- 嵌入格局的读写头位置不变。 -/
theorem embCfg_head (T : ClassicalTM) (c : Config' T) :
    (embCfg T c).head = c.2.1 := rfl

/-- 嵌入格局的控制状态是经典状态的值。 -/
theorem embCfg_state (T : ClassicalTM) (c : Config' T) :
    (embCfg T c).state = c.2.2.val := rfl

/-- 在嵌入格局上读到的符号是嵌入的字母表符号。 -/
theorem embCfg_read (T : ClassicalTM) (c : Config' T) :
    QC.Read (embCfg T c) = symOf T (c.1 c.2.1) := rfl

/-- `embCfg` 是单射。 -/
theorem embCfg_injective (T : ClassicalTM) : Function.Injective (embCfg T) := by
  intro c d h
  have ht : embTape T c.1 = embTape T d.1 := congrArg QC.Config.tape h
  have hhead : c.2.1 = d.2.1 := congrArg QC.Config.head h
  have hstate : c.2.2.val = d.2.2.val := congrArg QC.Config.state h
  have ht' : c.1 = d.1 := funext fun n => symOf_injective T (congrFun ht n)
  exact Prod.ext ht' (Prod.ext hhead (Fin.ext hstate))

/-- 带更新与嵌入交换。 -/
theorem embTape_update (T : ClassicalTM) (t : ℕ → Fin T.k) (n : ℕ) (i : Fin T.k) :
    embTape T (Function.update t n i) = Function.update (embTape T t) n (symOf T i) := by
  funext m
  simp only [embTape, Function.update_apply]
  by_cases h : m = n
  · subst h
    simp
  · simp [h]

/-- 在读写头处写回原符号不改变带。 -/
theorem embTape_update_self (T : ClassicalTM) (t : ℕ → Fin T.k) (n : ℕ) :
    Function.update (embTape T t) n (embTape T t n) = embTape T t :=
  Function.update_eq_self n (embTape T t)

/-- 在限定状态范围内（`s < m`）把自然数状态变成 `Fin m`；范围外兜底到 `0`。 -/
def stateOf (T : ClassicalTM) (s : ℕ) : Fin T.m :=
  if h : s < T.m then ⟨s, h⟩ else ⟨0, T.hm⟩

/-- 对 `Fin m` 中的状态，`stateOf` 还原它自身。 -/
theorem stateOf_val (T : ClassicalTM) (q : Fin T.m) : stateOf T q.val = q := by
  unfold stateOf
  rw [dif_pos q.isLt]

/-- 停机兜底规则：写回原符号、左移、状态不变。 -/
def haltRule (s : ℕ) (sym : QC.Symbol) : Local.Rule :=
  ⟨sym, false, s⟩

/-- 把一条经典规则转成局部规则。 -/
def ruleOf (T : ClassicalTM) (r : Fin T.k × Local.Dir × Fin T.m) : Local.Rule :=
  ⟨symOf T r.1, r.2.1, r.2.2.val⟩

/-- **局部转移表**：

* token 符号（`im = true`）：两条 dummy 规则（满足 `trig`）；
* 经典符号：先由 `symIndex` 判断是否落在字母表内；
  * 字母表内：用 `T.delta` 的规则；`T.delta = none`（停机）时用 `haltRule`；
  * 字母表外：用 `haltRule` 兜底（从经典输入不可达，见第 4 级）。
-/
noncomputable def localDelta (T : ClassicalTM) (s : ℕ) (sym : QC.Symbol) :
    Finset Local.Rule :=
  if _h : sym.im = true then {Local.dummyRight, Local.dummyLeft}
  else
    match symIndex T sym with
    | some i =>
      match T.delta (stateOf T s) i with
      | some r => {ruleOf T r}
      | none => {haltRule s sym}
    | none => {haltRule s sym}

/-- 在经典符号上展开 `localDelta`。 -/
theorem localDelta_of_classical (T : ClassicalTM) (s : ℕ) (sym : QC.Symbol)
    (h : sym.im = false) :
    localDelta T s sym =
      (match symIndex T sym with
        | some i =>
          match T.delta (stateOf T s) i with
          | some r => {ruleOf T r}
          | none => {haltRule s sym}
        | none => {haltRule s sym}) := by
  unfold localDelta
  rw [dif_neg (by rw [h]; simp)]

/-- `localDelta` 在字母表内符号上的展开（消去 `symIndex`）。 -/
theorem localDelta_of_symOf (T : ClassicalTM) (s : ℕ) (i : Fin T.k) :
    localDelta T s (symOf T i) =
      (match T.delta (stateOf T s) i with
        | some r => {ruleOf T r}
        | none => {haltRule s (symOf T i)}) := by
  rw [localDelta_of_classical T s (symOf T i) (symOf_im T i)]
  simp only [symIndex_symOf T i]

/-- 在 `delta` 有定义处，局部转移表恰为一条规则。 -/
theorem localDelta_of_some (T : ClassicalTM) (s : ℕ) (i : Fin T.k)
    (r : Fin T.k × Local.Dir × Fin T.m)
    (h : T.delta (stateOf T s) i = some r) :
    localDelta T s (symOf T i) = {ruleOf T r} := by
  rw [localDelta_of_classical T s (symOf T i) (symOf_im T i)]
  simp only [symIndex_symOf T i, h]

/-- 在停机处，局部转移表恰为一条兜底规则。 -/
theorem localDelta_of_none (T : ClassicalTM) (s : ℕ) (i : Fin T.k)
    (h : T.delta (stateOf T s) i = none) :
    localDelta T s (symOf T i) = {haltRule s (symOf T i)} := by
  rw [localDelta_of_classical T s (symOf T i) (symOf_im T i)]
  simp only [symIndex_symOf T i, h]

/-- **分支触发约束（`trig`）**：token 符号上有两条相异规则。 -/
theorem localOf_trig (T : ClassicalTM) :
    ∀ (s : ℕ) (sym : QC.Symbol), sym.im = true →
      2 ≤ (localDelta T s sym).card := by
  intro s sym h
  have hd : localDelta T s sym = {Local.dummyRight, Local.dummyLeft} := by
    unfold localDelta
    rw [dif_pos h]
  rw [hd]
  have hc : ({Local.dummyRight, Local.dummyLeft} : Finset Local.Rule).card = 2 :=
    Finset.card_pair Local.dummyRight_ne_dummyLeft
  omega

/-- **确定性约束（`quiet`）**：经典符号上恰有一条规则。 -/
theorem localOf_quiet (T : ClassicalTM) :
    ∀ (s : ℕ) (sym : QC.Symbol), sym.im = false →
      (localDelta T s sym).card = 1 := by
  intro s sym h
  rw [localDelta_of_classical T s sym h]
  split
  · split <;> rw [Finset.card_singleton]
  · rw [Finset.card_singleton]

/-- **投影约束（`proj`）**：经典符号上的规则写回经典符号。 -/
theorem localOf_proj (T : ClassicalTM) :
    ∀ (s : ℕ) (sym : QC.Symbol) (r : Local.Rule), r ∈ localDelta T s sym →
      sym.im = false → r.write.im = false := by
  intro s sym r hr h
  rw [localDelta_of_classical T s sym h] at hr
  split at hr
  · split at hr
    · rw [Finset.mem_singleton] at hr
      subst hr
      rfl
    · rw [Finset.mem_singleton] at hr
      subst hr
      exact h
  · rw [Finset.mem_singleton] at hr
    subst hr
    exact h

/-- **由有限经典图灵机诱导的局部机器**（第 2 级的核心构造）。 -/
noncomputable def localOf (T : ClassicalTM) : Local.LocalMachine where
  delta := localDelta T
  trig := localOf_trig T
  quiet := localOf_quiet T
  proj := localOf_proj T

/-- 局部机器的转移表就是 `localDelta`。 -/
@[simp] theorem localOf_delta (T : ClassicalTM) :
    (localOf T).delta = localDelta T := rfl

/-- **局部机器即 CBTM**：`localOf T` 满足 `QC.Machine` 的四条公理。 -/
noncomputable def localOf_machine (T : ClassicalTM) : QC.Machine :=
  Local.LocalMachine.toMachine (localOf T)

/-- `localOf_machine` 的后继关系就是 `Local.next`。 -/
theorem localOf_machine_next (T : ClassicalTM) :
    (localOf_machine T).next = Local.next (localOf T) := rfl

/-- `localDelta` 在经典符号上的单值性（语义版 `quiet`）。 -/
theorem localOf_quiet_semantic (T : ClassicalTM) (s : ℕ) {sym : QC.Symbol}
    (h : sym.im = false) {r₁ r₂ : Local.Rule}
    (h₁ : r₁ ∈ localDelta T s sym) (h₂ : r₂ ∈ localDelta T s sym) : r₁ = r₂ :=
  Finset.card_le_one.mp (by
    have := localOf_quiet T s sym h
    omega) r₁ h₁ r₂ h₂

/-! ## 第 3 级：经典运行与局部运行的一一对应 -/

/-- 停机格局上的"停机目标"：写回原符号、左移、状态不变。 -/
def haltTarget (T : ClassicalTM) (c : Config' T) : Config' T :=
  (c.1, Local.moveHead c.2.1 false, c.2.2)

/-- **经典一步的全化**：`T.delta` 有定义时与 `step` 相同；停机时给出 `haltTarget`。

`stepTotal` 是 `localOf` 在嵌入格局上实际执行的那一步（见 `localOf_step_iff`）。 -/
def stepTotal (T : ClassicalTM) (c c' : Config' T) : Prop :=
  match T.delta c.2.2 (c.1 c.2.1) with
  | some r => c' = stepTarget T c r
  | none => c' = haltTarget T c

/-- `delta` 有定义时，`stepTotal` 的展开。 -/
theorem stepTotal_of_delta_some (T : ClassicalTM) {c : Config' T}
    {r : Fin T.k × Local.Dir × Fin T.m}
    (h : T.delta c.2.2 (c.1 c.2.1) = some r) (c' : Config' T) :
    stepTotal T c c' ↔ c' = stepTarget T c r := by
  unfold stepTotal
  rw [h]

/-- 停机时，`stepTotal` 的展开。 -/
theorem stepTotal_of_delta_none (T : ClassicalTM) {c : Config' T}
    (h : T.delta c.2.2 (c.1 c.2.1) = none) (c' : Config' T) :
    stepTotal T c c' ↔ c' = haltTarget T c := by
  unfold stepTotal
  rw [h]

/-- `stepTotal` 是部分函数（全化之后依然单值）。 -/
theorem stepTotal_functional (T : ClassicalTM) {c c₁ c₂ : Config' T}
    (h₁ : stepTotal T c c₁) (h₂ : stepTotal T c c₂) : c₁ = c₂ := by
  obtain ⟨o, ho⟩ : ∃ o, T.delta c.2.2 (c.1 c.2.1) = o := ⟨_, rfl⟩
  cases o with
  | none =>
    rw [stepTotal_of_delta_none T ho] at h₁ h₂
    rw [h₁, h₂]
  | some r =>
    rw [stepTotal_of_delta_some T ho] at h₁ h₂
    rw [h₁, h₂]

/-- `step` 蕴含 `stepTotal`。 -/
theorem stepTotal_of_step (T : ClassicalTM) {c c' : Config' T} (h : step T c c') :
    stepTotal T c c' := by
  obtain ⟨r, hr, hc⟩ := h
  exact (stepTotal_of_delta_some T hr c').mpr hc

/-- **未停机时 `step` 与 `stepTotal` 一致**。 -/
theorem step_iff_stepTotal_of_not_halting (T : ClassicalTM) (c : Config' T)
    (h : ¬ Halting T c) (c' : Config' T) :
    step T c c' ↔ stepTotal T c c' := by
  constructor
  · exact stepTotal_of_step T
  · intro hs
    obtain ⟨o, ho⟩ : ∃ o, T.delta c.2.2 (c.1 c.2.1) = o := ⟨_, rfl⟩
    cases o with
    | none => exact absurd ho h
    | some r =>
      rw [stepTotal_of_delta_some T ho c'] at hs
      exact ⟨r, ho, hs⟩

/-- 嵌入的经典后继就是局部的 `stepConfig`。 -/
theorem embCfg_stepConfig (T : ClassicalTM) (c : Config' T)
    (r : Fin T.k × Local.Dir × Fin T.m) :
    Local.stepConfig (embCfg T c) (ruleOf T r) = embCfg T (stepTarget T c r) := by
  rw [QC.Config.mk.injEq]
  exact ⟨(embTape_update T c.1 c.2.1 r.1).symm, rfl, rfl⟩

/-- **`delta` 有定义时的局部后继 ⇔ 经典后继**。 -/
theorem localOf_step_iff_some (T : ClassicalTM) (c : Config' T)
    (r : Fin T.k × Local.Dir × Fin T.m)
    (h : T.delta c.2.2 (c.1 c.2.1) = some r) (c' : QC.Config) :
    Local.next (localOf T) (embCfg T c) c' ↔ c' = embCfg T (stepTarget T c r) := by
  have h' : T.delta (stateOf T c.2.2.val) (c.1 c.2.1) = some r := by
    rw [stateOf_val]
    exact h
  have hdelta : (localOf T).delta (embCfg T c).state (QC.Read (embCfg T c)) =
      {ruleOf T r} :=
    localDelta_of_some T c.2.2.val (c.1 c.2.1) r h'
  have hL : Local.next (localOf T) (embCfg T c) c' ↔
      c' = Local.stepConfig (embCfg T c) (ruleOf T r) := by
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ' : ρ = ruleOf T r := by
        rw [hdelta] at hρ
        exact Finset.mem_singleton.mp hρ
      rw [hρ']
    · intro hc'
      refine ⟨ruleOf T r, ?_, ?_⟩
      · rw [hdelta]
        exact Finset.mem_singleton.mpr rfl
      · exact hc'
  rw [hL, embCfg_stepConfig]

/-- **停机时的局部后继**：局部机器不停机，而是执行 `haltTarget` 的嵌入。 -/
theorem localOf_step_iff_none (T : ClassicalTM) (c : Config' T)
    (h : T.delta c.2.2 (c.1 c.2.1) = none) (c' : QC.Config) :
    Local.next (localOf T) (embCfg T c) c' ↔ c' = embCfg T (haltTarget T c) := by
  have h' : T.delta (stateOf T c.2.2.val) (c.1 c.2.1) = none := by
    rw [stateOf_val]
    exact h
  have hdelta : (localOf T).delta (embCfg T c).state (QC.Read (embCfg T c)) =
      {haltRule (embCfg T c).state (QC.Read (embCfg T c))} :=
    localDelta_of_none T c.2.2.val (c.1 c.2.1) h'
  have hstep : Local.stepConfig (embCfg T c)
        (haltRule (embCfg T c).state (QC.Read (embCfg T c))) =
      embCfg T (haltTarget T c) := by
    rw [QC.Config.mk.injEq]
    exact ⟨embTape_update_self T c.1 c.2.1, rfl, rfl⟩
  have hL : Local.next (localOf T) (embCfg T c) c' ↔ c' = embCfg T (haltTarget T c) := by
    constructor
    · rintro ⟨ρ, hρ, rfl⟩
      have hρ' : ρ = haltRule (embCfg T c).state (QC.Read (embCfg T c)) := by
        rw [hdelta] at hρ
        exact Finset.mem_singleton.mp hρ
      rw [hρ']
      exact hstep
    · intro hc'
      refine ⟨haltRule (embCfg T c).state (QC.Read (embCfg T c)), ?_, ?_⟩
      · rw [hdelta]
        exact Finset.mem_singleton.mpr rfl
      · rw [hstep]
        exact hc'
  exact hL

/-- **局部后继 ⇔ 嵌入的经典后继（`stepTotal` 版本）**。

经典格局 `c` 在局部机器里的后继，恰是 `stepTotal` 后继的嵌入。 -/
theorem localOf_step_iff (T : ClassicalTM) (c : Config' T) (c' : QC.Config) :
    Local.next (localOf T) (embCfg T c) c' ↔
      ∃ c'' : Config' T, stepTotal T c c'' ∧ c' = embCfg T c'' := by
  obtain ⟨o, ho⟩ : ∃ o, T.delta c.2.2 (c.1 c.2.1) = o := ⟨_, rfl⟩
  cases o with
  | none =>
    rw [localOf_step_iff_none T c ho]
    constructor
    · intro hc'
      exact ⟨haltTarget T c, (stepTotal_of_delta_none T ho _).mpr rfl, hc'⟩
    · rintro ⟨c'', hc'', hc'⟩
      have hc'' : c'' = haltTarget T c := (stepTotal_of_delta_none T ho c'').mp hc''
      rw [hc''] at hc'
      exact hc'
  | some r =>
    rw [localOf_step_iff_some T c r ho]
    constructor
    · intro hc'
      exact ⟨stepTarget T c r, (stepTotal_of_delta_some T ho _).mpr rfl, hc'⟩
    · rintro ⟨c'', hc'', hc'⟩
      have hc'' : c'' = stepTarget T c r := (stepTotal_of_delta_some T ho c'').mp hc''
      rw [hc''] at hc'
      exact hc'

/-- **任务规范形式的模拟等价**：在未停机的经典格局上，局部后继恰为嵌入的经典后继。 -/
theorem localOf_step_iff_step (T : ClassicalTM) (c : Config' T)
    (h : ∃ r, T.delta c.2.2 (c.1 c.2.1) = some r) (c' : QC.Config) :
    Local.next (localOf T) (embCfg T c) c' ↔
      ∃ c'' : Config' T, step T c c'' ∧ c' = embCfg T c'' := by
  obtain ⟨r, hr⟩ := h
  rw [localOf_step_iff_some T c r hr]
  have hstep : ∀ c'' : Config' T, step T c c'' ↔ c'' = stepTarget T c r := by
    intro c''
    exact step_iff_of_delta_some T hr c''
  constructor
  · intro hc'
    exact ⟨stepTarget T c r, (hstep _).mpr rfl, hc'⟩
  · rintro ⟨c'', hc'', hc'⟩
    rw [(hstep c'').mp hc''] at hc'
    exact hc'

/-- 经典一步 ⇒ 局部一步（嵌入保持步骤）。 -/
theorem localOf_step_of_step (T : ClassicalTM) {c d : Config' T} (h : step T c d) :
    Local.next (localOf T) (embCfg T c) (embCfg T d) := by
  obtain ⟨r, hr, hd⟩ := h
  rw [hd]
  exact (localOf_step_iff_some T c r hr (embCfg T (stepTarget T c r))).mpr rfl

/-- `stepTotal` 的经典 run ⇒ 局部 run（嵌入保持 run）。 -/
theorem localOf_reach_of_stepTotal (T : ClassicalTM) {c d : Config' T}
    (h : Reach (stepTotal T) c d) :
    Reach (Local.next (localOf T)) (embCfg T c) (embCfg T d) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih =>
    exact Reach.tail ih ((localOf_step_iff T _ _).mpr ⟨_, hs, rfl⟩)

/-- 局部 run ⇒ 经典 run（从嵌入格局出发的局部可达格局都是嵌入的）。 -/
theorem localOf_reach_to_emb (T : ClassicalTM) {c : Config' T} {c' : QC.Config}
    (h : Reach (Local.next (localOf T)) (embCfg T c) c') :
    ∃ d : Config' T, c' = embCfg T d ∧ Reach (stepTotal T) c d := by
  induction h with
  | refl => exact ⟨c, rfl, Reach.refl _⟩
  | tail _ hs ih =>
    obtain ⟨d, hb, hrd⟩ := ih
    rw [hb] at hs
    obtain ⟨d', hsd', hc'⟩ := (localOf_step_iff T d _).mp hs
    exact ⟨d', hc', Reach.tail hrd hsd'⟩

/-- **run 层面的一一对应（`stepTotal` 版本）**：经典 run 与局部 run 完全对应。 -/
theorem localOf_reach_iff (T : ClassicalTM) (c d : Config' T) :
    Reach (Local.next (localOf T)) (embCfg T c) (embCfg T d) ↔
      Reach (stepTotal T) c d := by
  constructor
  · intro h
    obtain ⟨e, he, hre⟩ := localOf_reach_to_emb T h
    have hde : d = e := embCfg_injective T he
    rw [hde]
    exact hre
  · exact localOf_reach_of_stepTotal T

/-- 经典运行**处处不停机**：从 `c` 出发的一切可达格局都不是停机格局。 -/
def NeverHalts (T : ClassicalTM) (c : Config' T) : Prop :=
  ∀ d : Config' T, Reach (step T) c d → ¬ Halting T d

/-- 在处处不停机的 run 上，`step` 与 `stepTotal` 的传递闭包一致。 -/
theorem reach_step_iff_stepTotal (T : ClassicalTM) {c : Config' T}
    (h : NeverHalts T c) (d : Config' T) :
    Reach (step T) c d ↔ Reach (stepTotal T) c d := by
  constructor
  · intro hr
    induction hr with
    | refl => exact Reach.refl _
    | tail _ hs ih =>
      exact Reach.tail ih (stepTotal_of_step T hs)
  · intro hr
    induction hr with
    | refl => exact Reach.refl _
    | tail _ hs ih =>
      exact Reach.tail ih
        ((step_iff_stepTotal_of_not_halting T _ (h _ ih) _).mpr hs)

/-- **run 层面的模拟等价（部分 `step` 版本）**：只要经典运行不停机。 -/
theorem localOf_reach_iff_step (T : ClassicalTM) {c : Config' T}
    (h : NeverHalts T c) (d : Config' T) :
    Reach (Local.next (localOf T)) (embCfg T c) (embCfg T d) ↔ Reach (step T) c d :=
  (localOf_reach_iff T c d).trans (reach_step_iff_stepTotal T h d).symm

/-! ## 第 3 级：输入编码与初始格局 -/

/-- 字母表中的空白符号（下标 `0`）。 -/
def blankIdx (T : ClassicalTM) : Fin T.k := ⟨0, T.hk⟩

/-- 输入字的经典带：前 `w.length` 格是输入字母，其后全是空白。 -/
def encodeTape' (T : ClassicalTM) (w : List (Fin T.k)) (n : ℕ) : Fin T.k :=
  if h : n < w.length then w.get ⟨n, h⟩ else blankIdx T

/-- 输入字嵌入 CBTM 带。 -/
def encodeWord' (T : ClassicalTM) (w : List (Fin T.k)) : QC.Tape :=
  embTape T (encodeTape' T w)

/-- 经典初始格局：输入带、读写头在 `0`、状态 `q0`。 -/
def start' (T : ClassicalTM) (w : List (Fin T.k)) : Config' T :=
  (encodeTape' T w, 0, T.q0)

/-- 输入长度以内，编码就是对应的字母。 -/
theorem encodeWord'_get (T : ClassicalTM) (w : List (Fin T.k)) {n : ℕ}
    (h : n < w.length) : encodeWord' T w n = symOf T (w.get ⟨n, h⟩) := by
  unfold encodeWord' embTape encodeTape'
  rw [dif_pos h]

/-- 输入长度之后，编码是空白符号。 -/
theorem encodeWord'_pad (T : ClassicalTM) (w : List (Fin T.k)) {n : ℕ}
    (h : w.length ≤ n) : encodeWord' T w n = symOf T (blankIdx T) := by
  unfold encodeWord' embTape encodeTape'
  rw [dif_neg (Nat.not_lt.mpr h)]

/-- 输入带全经典。 -/
theorem encodeWord'_im_false (T : ClassicalTM) (w : List (Fin T.k)) (n : ℕ) :
    (encodeWord' T w n).im = false := rfl

/-- **`localOf_start`**：经典初始格局的嵌入恰为编码后的 CBTM 初始格局。 -/
theorem localOf_start (T : ClassicalTM) (w : List (Fin T.k)) :
    embCfg T (start' T w) = (⟨encodeWord' T w, 0, T.q0.val⟩ : QC.Config) := rfl

/-- 初始格局的带。 -/
theorem start'_tape (T : ClassicalTM) (w : List (Fin T.k)) :
    (embCfg T (start' T w)).tape = encodeWord' T w := rfl

/-- 初始格局的读写头。 -/
theorem start'_head (T : ClassicalTM) (w : List (Fin T.k)) :
    (embCfg T (start' T w)).head = 0 := rfl

/-- 初始格局的状态。 -/
theorem start'_state (T : ClassicalTM) (w : List (Fin T.k)) :
    (embCfg T (start' T w)).state = T.q0.val := rfl

/-- 初始格局读到经典符号。 -/
theorem start'_read_im_false (T : ClassicalTM) (w : List (Fin T.k)) :
    (QC.Read (embCfg T (start' T w))).im = false := rfl

/-- 初始格局的带全经典。 -/
theorem start'_noImag (T : ClassicalTM) (w : List (Fin T.k)) :
    QC.NoImag (embCfg T (start' T w)).tape := fun _ => rfl

/-- **嵌入输入的运行为确定性**。 -/
theorem localOf_deterministicFrom_start (T : ClassicalTM) (w : List (Fin T.k)) :
    CBTMPoly.DeterministicFrom (localOf_machine T) (embCfg T (start' T w)) := by
  intro c hrc c₁ c₂ h₁ h₂
  exact QC.Machine.deterministic_of_classical (localOf_machine T) c
    (QC.Machine.noImag_reach (localOf_machine T) hrc (start'_noImag T w)) c₁ c₂ h₁ h₂

/-! ### 结构事实：局部机器从不停机 -/

/-- **局部机器在每个格局都有后继**：`trig` 给 ≥ 2 条规则、`quiet` 给 1 条规则，
故转移表非空。（推论：局部机器永远无法停机。） -/
theorem localMachine_exists_next (L : Local.LocalMachine) (c : QC.Config) :
    ∃ c' : QC.Config, Local.next L c c' := by
  have hpos : 0 < (L.delta c.state (QC.Read c)).card := by
    by_cases h : (QC.Read c).im = true
    · have := L.trig c.state (QC.Read c) h
      omega
    · have hf : (QC.Read c).im = false := by
        cases him : (QC.Read c).im
        · rfl
        · exact absurd him h
      have := L.quiet c.state (QC.Read c) hf
      omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
  exact ⟨Local.stepConfig c r, ⟨r, hr, rfl⟩⟩

/-- **局部机器从不停机**（`Halted` 永不成立）。 -/
theorem localMachine_never_halted (L : Local.LocalMachine) (c : QC.Config) :
    ¬ Decision.Halted (Local.LocalMachine.toMachine L) c := by
  intro hh
  obtain ⟨c', hc'⟩ := localMachine_exists_next L c
  exact hh c' hc'

/-- 特别地，`localOf T` 从不停机。 -/
theorem localOf_never_halted (T : ClassicalTM) (c : QC.Config) :
    ¬ Decision.Halted (localOf_machine T) c :=
  localMachine_never_halted (localOf T) c

/-! ## 第 4 级：反向——有限局部机器即经典图灵机 -/

/-- **有限局部机器**：`QC.Local.LocalMachine` 加上显式的有限性界。

有限性约束只对**经典行**（状态 `< N`、读字母表内符号 `classSym i`）提出：

* `write_re`：写回符号必须落在有限字母表 `Fin K` 内；
* `write_im`：写回符号必须是经典符号；
* `nextState_lt`：下一状态必须落在有限状态集 `Fin N` 内。

token 符号（虚部 `true`）上的规则在经典输入上不可达（初始带全经典，且
`write_im` 保证经典行不产生 token），故不作约束。 -/
structure FiniteLocal where
  /-- 底层的局部 CBTM -/
  L : Local.LocalMachine
  /-- 字母表大小 -/
  K : ℕ
  /-- 状态数 -/
  N : ℕ
  /-- 字母表非空 -/
  hK : 0 < K
  /-- 状态集非空 -/
  hN : 0 < N
  /-- 经典行上的写回符号在有限字母表内 -/
  write_re : ∀ (q : Fin N) (i : Fin K) (r : Local.Rule),
    r ∈ L.delta q.val (classSym i) → ∃ j : Fin K, (j.val : QC.Q) = r.write.re
  /-- 经典行上的写回符号是经典符号 -/
  write_im : ∀ (q : Fin N) (i : Fin K) (r : Local.Rule),
    r ∈ L.delta q.val (classSym i) → r.write.im = false
  /-- 经典行上的下一状态在有限状态集内 -/
  nextState_lt : ∀ (q : Fin N) (i : Fin K) (r : Local.Rule),
    r ∈ L.delta q.val (classSym i) → r.nextState < N

/-- `FiniteLocal` 在行 `(q.val, classSym i)` 上由 `quiet` 唯一确定的规则。 -/
noncomputable abbrev FiniteLocal.ruleAt (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    Local.Rule :=
  Local.detRule F.L q.val (classSym i) (classSym_im i)

/-- `ruleAt` 确实是转移表中的规则。 -/
theorem FiniteLocal.ruleAt_mem (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    F.ruleAt q i ∈ F.L.delta q.val (classSym i) :=
  Local.detRule_mem F.L q.val (classSym i) (classSym_im i)

/-- `ruleAt` 的写回符号落在有限字母表内（下标）。 -/
noncomputable abbrev FiniteLocal.indexAt (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    Fin F.K :=
  Classical.choose (F.write_re q i (F.ruleAt q i) (F.ruleAt_mem q i))

/-- `indexAt` 给出写回符号的实部。 -/
theorem FiniteLocal.indexAt_spec (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    ((F.indexAt q i).val : QC.Q) = (F.ruleAt q i).write.re :=
  Classical.choose_spec (F.write_re q i (F.ruleAt q i) (F.ruleAt_mem q i))

/-- **写回符号就是有限字母表里的 `classSym`**。 -/
theorem FiniteLocal.ruleAt_write_eq (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    (F.ruleAt q i).write = classSym (F.indexAt q i) :=
  symbol_eq_classSym (F.write_im q i (F.ruleAt q i) (F.ruleAt_mem q i))
    (F.indexAt_spec q i).symm

/-- `ruleAt` 的下一状态（作为 `Fin N`）。 -/
noncomputable abbrev FiniteLocal.nextFin (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    Fin F.N :=
  ⟨(F.ruleAt q i).nextState,
    F.nextState_lt q i (F.ruleAt q i) (F.ruleAt_mem q i)⟩

/-- 行 `(q, i)` 上经典转移表的三元组。 -/
noncomputable abbrev FiniteLocal.deltaAt (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    Fin F.K × Local.Dir × Fin F.N :=
  (F.indexAt q i, (F.ruleAt q i).dir, F.nextFin q i)

/-- **有限局部机器 → 经典图灵机**（第 4 级核心构造）。

转移表直接取 `ruleAt`（`quiet` 保证经典行上唯一）；`indexAt` 给出写回字母，
`nextFin` 给出下一状态。token 行不参与构造。 -/
noncomputable abbrev FiniteLocal.toClassicalTM (F : FiniteLocal) : ClassicalTM where
  k := F.K
  m := F.N
  hk := F.hK
  hm := F.hN
  delta := fun q i => some (F.deltaAt q i)
  q0 := ⟨0, F.hN⟩

/-- **`finiteLocal_to_classical`**：`FiniteLocal → ClassicalTM` 的公开名字。 -/
noncomputable abbrev finiteLocal_to_classical (F : FiniteLocal) : ClassicalTM :=
  F.toClassicalTM

/-- 提取出的转移表：每行返回 `deltaAt` 的三元组（永远 `some`，即全的）。 -/
theorem toClassicalTM_delta_apply (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    F.toClassicalTM.delta q i = some (F.deltaAt q i) := rfl

/-- 提取出的转移表在 `finiteLocal_to_classical` 名字下同样成立。 -/
theorem finiteLocal_to_classical_delta (F : FiniteLocal) (q : Fin F.N) (i : Fin F.K) :
    (finiteLocal_to_classical F).delta q i = some (F.deltaAt q i) := rfl

/-- 提取出的初始状态。 -/
theorem finiteLocal_to_classical_q0 (F : FiniteLocal) :
    (finiteLocal_to_classical F).q0 = ⟨0, F.hN⟩ := rfl

/-- `detRule` 的证明参数无关（`Prop` 证明不可区分）。 -/
theorem detRule_congr (L : Local.LocalMachine) (s s' : ℕ) (sym sym' : QC.Symbol)
    (hs : s = s') (hsym : sym = sym') (h : sym.im = false) (h' : sym'.im = false) :
    Local.detRule L s sym h = Local.detRule L s' sym' h' := by
  subst hs
  subst hsym
  exact congrArg (Local.detRule L s sym) (Subsingleton.elim h h')

/-- **局部后继 ⇔ 提取出的经典图灵机的后继**（反向模拟等价）。 -/
theorem finiteLocal_step_iff (F : FiniteLocal)
    (c : Config' (finiteLocal_to_classical F)) (c' : QC.Config) :
    Local.next F.L (embCfg (finiteLocal_to_classical F) c) c' ↔
      ∃ c'' : Config' (finiteLocal_to_classical F),
        step (finiteLocal_to_classical F) c c'' ∧
          c' = embCfg (finiteLocal_to_classical F) c'' := by
  let q : Fin F.N := c.2.2
  let i : Fin F.K := c.1 c.2.1
  let r : Local.Rule := F.ruleAt q i
  have hread : (QC.Read (embCfg (finiteLocal_to_classical F) c)).im = false := rfl
  have hstate_eq : (embCfg (finiteLocal_to_classical F) c).state = q.val := by
    rw [embCfg_state]
  have hsym_eq : QC.Read (embCfg (finiteLocal_to_classical F) c) = classSym i := by
    rw [embCfg_read]
    exact symOf_eq_classSym (finiteLocal_to_classical F) i
  have hdet : Local.detRule F.L (embCfg (finiteLocal_to_classical F) c).state
        (QC.Read (embCfg (finiteLocal_to_classical F) c)) hread = r :=
    detRule_congr F.L (s := (embCfg (finiteLocal_to_classical F) c).state)
      (s' := q.val) (sym := QC.Read (embCfg (finiteLocal_to_classical F) c))
      (sym' := classSym i) hstate_eq hsym_eq hread (classSym_im i)
  have hnext : Local.next F.L (embCfg (finiteLocal_to_classical F) c) c' ↔
      c' = Local.stepConfig (embCfg (finiteLocal_to_classical F) c) r := by
    rw [Local.next_iff_detRule F.L (embCfg (finiteLocal_to_classical F) c) hread c', hdet]
  have hTdelta : (finiteLocal_to_classical F).delta c.2.2 (c.1 c.2.1) =
      some (F.deltaAt q i) := rfl
  have hstepEq : Local.stepConfig (embCfg (finiteLocal_to_classical F) c) r =
      embCfg (finiteLocal_to_classical F)
        (stepTarget (finiteLocal_to_classical F) c (F.deltaAt q i)) := by
    rw [QC.Config.mk.injEq]
    refine ⟨?_, rfl, ?_⟩
    · show Function.update (embTape (finiteLocal_to_classical F) c.1) c.2.1 r.write =
        embTape (finiteLocal_to_classical F)
          (Function.update c.1 c.2.1 (F.deltaAt q i).1)
      rw [show r.write = classSym (F.indexAt q i) from F.ruleAt_write_eq q i]
      exact (embTape_update (finiteLocal_to_classical F) c.1 c.2.1 (F.indexAt q i)).symm
    · rfl
  have hR : (∃ c'' : Config' (finiteLocal_to_classical F),
        step (finiteLocal_to_classical F) c c'' ∧
          c' = embCfg (finiteLocal_to_classical F) c'') ↔
      c' = embCfg (finiteLocal_to_classical F)
        (stepTarget (finiteLocal_to_classical F) c (F.deltaAt q i)) := by
    constructor
    · rintro ⟨c'', hc'', hc'⟩
      have hc'' : c'' = stepTarget (finiteLocal_to_classical F) c (F.deltaAt q i) :=
        (step_iff_of_delta_some (finiteLocal_to_classical F) hTdelta c'').mp hc''
      rw [hc''] at hc'
      exact hc'
    · intro hc'
      exact ⟨stepTarget (finiteLocal_to_classical F) c (F.deltaAt q i),
        (step_iff_of_delta_some (finiteLocal_to_classical F) hTdelta _).mpr rfl, hc'⟩
  rw [hnext, hstepEq]
  exact hR.symm

/-- 反向模拟的"步骤保持"形式。 -/
theorem finiteLocal_step_of_step (F : FiniteLocal)
    {c d : Config' (finiteLocal_to_classical F)} (h : step (finiteLocal_to_classical F) c d) :
    Local.next F.L (embCfg (finiteLocal_to_classical F) c) (embCfg (finiteLocal_to_classical F) d) :=
  (finiteLocal_step_iff F c (embCfg (finiteLocal_to_classical F) d)).mpr ⟨d, h, rfl⟩

/-- 提取出的经典图灵机是**全的**：每个 `(state, letter)` 都有转移。 -/
theorem finiteLocal_delta_some (F : FiniteLocal)
    (q : Fin (finiteLocal_to_classical F).m) (i : Fin (finiteLocal_to_classical F).k) :
    ∃ r, (finiteLocal_to_classical F).delta q i = some r :=
  ⟨_, finiteLocal_to_classical_delta F q i⟩

/-- 提取出的经典图灵机**永不停机**（转移函数全）。 -/
theorem finiteLocal_not_halting (F : FiniteLocal)
    (c : Config' (finiteLocal_to_classical F)) :
    ¬ Halting (finiteLocal_to_classical F) c := by
  obtain ⟨r, hr⟩ := finiteLocal_delta_some F c.2.2 (c.1 c.2.1)
  unfold Halting
  rw [hr]
  intro h
  cases h

/-- 经典 run ⇒ 局部 run（反向嵌入保持 run）。 -/
theorem finiteLocal_reach_of_reach (F : FiniteLocal)
    {c d : Config' (finiteLocal_to_classical F)}
    (h : Reach (step (finiteLocal_to_classical F)) c d) :
    Reach (Local.next F.L) (embCfg (finiteLocal_to_classical F) c)
      (embCfg (finiteLocal_to_classical F) d) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih (finiteLocal_step_of_step F hs)

/-- 局部 run ⇒ 经典 run（局部后继都是嵌入的）。 -/
theorem finiteLocal_reach_to_emb (F : FiniteLocal)
    {c : Config' (finiteLocal_to_classical F)} {c' : QC.Config}
    (h : Reach (Local.next F.L) (embCfg (finiteLocal_to_classical F) c) c') :
    ∃ d : Config' (finiteLocal_to_classical F),
      c' = embCfg (finiteLocal_to_classical F) d ∧
        Reach (step (finiteLocal_to_classical F)) c d := by
  induction h with
  | refl => exact ⟨c, rfl, Reach.refl _⟩
  | tail _ hs ih =>
    obtain ⟨d, hb, hrd⟩ := ih
    rw [hb] at hs
    obtain ⟨d', hsd', hc'⟩ := (finiteLocal_step_iff F d _).mp hs
    exact ⟨d', hc', Reach.tail hrd hsd'⟩

/-- **反向 run 一一对应**：有限局部机器的经典 run 与提取出的经典图灵机的 run 一致。 -/
theorem finiteLocal_reach_iff (F : FiniteLocal)
    (c d : Config' (finiteLocal_to_classical F)) :
    Reach (Local.next F.L) (embCfg (finiteLocal_to_classical F) c)
        (embCfg (finiteLocal_to_classical F) d) ↔
      Reach (step (finiteLocal_to_classical F)) c d := by
  constructor
  · intro h
    obtain ⟨e, he, hre⟩ := finiteLocal_reach_to_emb F h
    have hde : d = e := embCfg_injective (finiteLocal_to_classical F) he
    rw [hde]
    exact hre
  · exact finiteLocal_reach_of_reach F

/-- **反向方向的输入编码一致性**：经典输入格局的嵌入恰为提取出的机器上的编码输入。 -/
theorem finiteLocal_start (F : FiniteLocal) (w : List (Fin F.K)) :
    embCfg (finiteLocal_to_classical F) (start' (finiteLocal_to_classical F) w) =
      (⟨encodeWord' (finiteLocal_to_classical F) w, 0,
        (⟨0, F.hN⟩ : Fin F.N).val⟩ : QC.Config) :=
  rfl

/-- 有限局部机器在嵌入的输入格局上的运行为确定性（全的，故更强）。 -/
theorem finiteLocal_deterministic (F : FiniteLocal)
    (c : Config' (finiteLocal_to_classical F)) :
    ∀ c₁ c₂ : QC.Config,
      Local.next F.L (embCfg (finiteLocal_to_classical F) c) c₁ →
      Local.next F.L (embCfg (finiteLocal_to_classical F) c) c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  obtain ⟨d₁, hd₁, h₁'⟩ := (finiteLocal_step_iff F c c₁).mp h₁
  obtain ⟨d₂, hd₂, h₂'⟩ := (finiteLocal_step_iff F c c₂).mp h₂
  have hsame : d₁ = d₂ := step_functional (finiteLocal_to_classical F) hd₁ hd₂
  rw [h₁', h₂', hsame]

/-! ## 第 4 级（续）：经典图灵机 → 有限局部机器（往返） -/

/-- **经典图灵机 → 有限局部机器**：`localOf T` 的经典行满足 `FiniteLocal` 的
有限性界（状态 `< m`、字母表 `Fin k`）。

这条构造与 `finiteLocal_to_classical` 一起给出双向对应：经典图灵机先嵌入局部
CBTM、再被提取回经典图灵机，得到的是原图灵机在停机处的**全化**（见
`step_ofClassicalTM_iff`）。 -/
noncomputable abbrev ofClassicalTM (T : ClassicalTM) : FiniteLocal where
  L := localOf T
  K := T.k
  N := T.m
  hK := T.hk
  hN := T.hm
  write_re := by
    intro q i r hr
    have hr' : r ∈ localDelta T q.val (symOf T i) := by
      simpa only [localOf_delta, symOf_eq_classSym] using hr
    rw [localDelta_of_symOf T q.val i] at hr'
    simp only [stateOf_val T q] at hr'
    obtain ⟨o, ho⟩ : ∃ o, T.delta q i = o := ⟨_, rfl⟩
    rw [ho] at hr'
    cases o with
    | none =>
      rw [Finset.mem_singleton] at hr'
      subst hr'
      exact ⟨i, rfl⟩
    | some rr =>
      rw [Finset.mem_singleton] at hr'
      subst hr'
      exact ⟨rr.1, rfl⟩
  write_im := by
    intro q i r hr
    have hr' : r ∈ localDelta T q.val (symOf T i) := by
      simpa only [localOf_delta, symOf_eq_classSym] using hr
    rw [localDelta_of_symOf T q.val i] at hr'
    simp only [stateOf_val T q] at hr'
    obtain ⟨o, ho⟩ : ∃ o, T.delta q i = o := ⟨_, rfl⟩
    rw [ho] at hr'
    cases o with
    | none =>
      rw [Finset.mem_singleton] at hr'
      subst hr'
      rfl
    | some rr =>
      rw [Finset.mem_singleton] at hr'
      subst hr'
      rfl
  nextState_lt := by
    intro q i r hr
    have hr' : r ∈ localDelta T q.val (symOf T i) := by
      simpa only [localOf_delta, symOf_eq_classSym] using hr
    rw [localDelta_of_symOf T q.val i] at hr'
    simp only [stateOf_val T q] at hr'
    obtain ⟨o, ho⟩ : ∃ o, T.delta q i = o := ⟨_, rfl⟩
    rw [ho] at hr'
    cases o with
    | none =>
      rw [Finset.mem_singleton] at hr'
      subst hr'
      exact q.isLt
    | some rr =>
      rw [Finset.mem_singleton] at hr'
      subst hr'
      exact rr.2.2.isLt

/-- 表中唯一的规则等于给定单元素表的元素。 -/
theorem detRule_eq_of_singleton (L : Local.LocalMachine) {s : ℕ} {sym : QC.Symbol}
    (h : sym.im = false) {r : Local.Rule} (hd : L.delta s sym = {r}) :
    Local.detRule L s sym h = r := by
  have hr : r ∈ L.delta s sym := by
    rw [hd]
    exact Finset.mem_singleton.mpr rfl
  exact (Local.detRule_unique L s sym h hr).symm

/-- `ofClassicalTM T` 在 `delta` 有定义处的行就是 `ruleOf`。 -/
theorem ofClassicalTM_ruleAt_some (T : ClassicalTM) (q : Fin T.m) (i : Fin T.k)
    (rr : Fin T.k × Local.Dir × Fin T.m) (h : T.delta q i = some rr) :
    (ofClassicalTM T).ruleAt q i = ruleOf T rr := by
  have hd : (localOf T).delta q.val (classSym i) = {ruleOf T rr} := by
    rw [localOf_delta]
    have hsym : classSym i = symOf T i := (symOf_eq_classSym T i).symm
    rw [hsym]
    exact localDelta_of_some T q.val i rr (by rw [stateOf_val]; exact h)
  exact detRule_eq_of_singleton (localOf T) (classSym_im i) hd

/-- `ofClassicalTM T` 在停机处的行就是 `haltRule`。 -/
theorem ofClassicalTM_ruleAt_none (T : ClassicalTM) (q : Fin T.m) (i : Fin T.k)
    (h : T.delta q i = none) :
    (ofClassicalTM T).ruleAt q i = haltRule q.val (classSym i) := by
  have hd : (localOf T).delta q.val (classSym i) =
      {haltRule q.val (classSym i)} := by
    rw [localOf_delta]
    have hsym : classSym i = symOf T i := (symOf_eq_classSym T i).symm
    rw [hsym]
    exact localDelta_of_none T q.val i (by rw [stateOf_val]; exact h)
  exact detRule_eq_of_singleton (localOf T) (classSym_im i) hd

/-- `ofClassicalTM T` 的写回字母下标在 `delta` 有定义处。 -/
theorem ofClassicalTM_indexAt_some (T : ClassicalTM) (q : Fin T.m) (i : Fin T.k)
    (rr : Fin T.k × Local.Dir × Fin T.m) (h : T.delta q i = some rr) :
    (ofClassicalTM T).indexAt q i = rr.1 := by
  apply Fin.ext
  have h1 := (ofClassicalTM T).indexAt_spec q i
  rw [ofClassicalTM_ruleAt_some T q i rr h] at h1
  exact Nat.cast_inj.mp h1

/-- `ofClassicalTM T` 的写回字母下标在停机处。 -/
theorem ofClassicalTM_indexAt_none (T : ClassicalTM) (q : Fin T.m) (i : Fin T.k)
    (h : T.delta q i = none) : (ofClassicalTM T).indexAt q i = i := by
  apply Fin.ext
  have h1 := (ofClassicalTM T).indexAt_spec q i
  rw [ofClassicalTM_ruleAt_none T q i h] at h1
  exact Nat.cast_inj.mp h1

/-- `ofClassicalTM T` 的下一状态在 `delta` 有定义处。 -/
theorem ofClassicalTM_nextFin_some (T : ClassicalTM) (q : Fin T.m) (i : Fin T.k)
    (rr : Fin T.k × Local.Dir × Fin T.m) (h : T.delta q i = some rr) :
    (ofClassicalTM T).nextFin q i = rr.2.2 := by
  apply Fin.ext
  show ((ofClassicalTM T).ruleAt q i).nextState = rr.2.2.val
  rw [ofClassicalTM_ruleAt_some T q i rr h]
  rfl

/-- `ofClassicalTM T` 的下一状态在停机处。 -/
theorem ofClassicalTM_nextFin_none (T : ClassicalTM) (q : Fin T.m) (i : Fin T.k)
    (h : T.delta q i = none) : (ofClassicalTM T).nextFin q i = q := by
  apply Fin.ext
  show ((ofClassicalTM T).ruleAt q i).nextState = q.val
  rw [ofClassicalTM_ruleAt_none T q i h]
  rfl

/-- **往返定理（转移表层面）**：`finiteLocal_to_classical (ofClassicalTM T)` 的
转移表就是 `T` 的**全化**：`delta` 有定义处保持不变，停机处补上
`(i, false, q)`（写回原字母、左移、状态不变）。 -/
theorem ofClassicalTM_delta (T : ClassicalTM) (q : Fin T.m) (i : Fin T.k) :
    (finiteLocal_to_classical (ofClassicalTM T)).delta q i =
      (match T.delta q i with
        | some r => some r
        | none => some (i, false, q)) := by
  obtain ⟨o, ho⟩ : ∃ o, T.delta q i = o := ⟨_, rfl⟩
  cases o with
  | none =>
    have hd : (ofClassicalTM T).deltaAt q i = (i, false, q) := by
      apply Prod.ext
      · exact ofClassicalTM_indexAt_none T q i ho
      · apply Prod.ext
        · show ((ofClassicalTM T).ruleAt q i).dir = false
          rw [ofClassicalTM_ruleAt_none T q i ho]
          rfl
        · exact ofClassicalTM_nextFin_none T q i ho
    rw [show (finiteLocal_to_classical (ofClassicalTM T)).delta q i =
        some ((ofClassicalTM T).deltaAt q i) from rfl, hd, ho]
  | some rr =>
    have hd : (ofClassicalTM T).deltaAt q i = rr := by
      apply Prod.ext
      · exact ofClassicalTM_indexAt_some T q i rr ho
      · apply Prod.ext
        · show ((ofClassicalTM T).ruleAt q i).dir = rr.2.1
          rw [ofClassicalTM_ruleAt_some T q i rr ho]
          rfl
        · exact ofClassicalTM_nextFin_some T q i rr ho
    rw [show (finiteLocal_to_classical (ofClassicalTM T)).delta q i =
        some ((ofClassicalTM T).deltaAt q i) from rfl, hd, ho]

/-- **往返定理（一步层面）**：经典图灵机经 `ofClassicalTM` 嵌入、再经
`finiteLocal_to_classical` 提取，其一步关系恰为原机器的全化 `stepTotal`。 -/
theorem step_ofClassicalTM_iff (T : ClassicalTM) (c c' : Config' T) :
    step (finiteLocal_to_classical (ofClassicalTM T)) c c' ↔ stepTotal T c c' := by
  obtain ⟨o, ho⟩ : ∃ o, T.delta c.2.2 (c.1 c.2.1) = o := ⟨_, rfl⟩
  cases o with
  | none =>
    have hT : (finiteLocal_to_classical (ofClassicalTM T)).delta c.2.2 (c.1 c.2.1) =
        some (c.1 c.2.1, false, c.2.2) := by
      rw [ofClassicalTM_delta T c.2.2 (c.1 c.2.1), ho]
    have htarget : stepTarget (finiteLocal_to_classical (ofClassicalTM T)) c
          (c.1 c.2.1, false, c.2.2) = haltTarget T c := by
      apply Prod.ext
      · exact Function.update_eq_self c.2.1 c.1
      · rfl
    rw [step_iff_of_delta_some (finiteLocal_to_classical (ofClassicalTM T)) hT c',
      stepTotal_of_delta_none T ho, htarget]
    exact Iff.rfl
  | some rr =>
    have hT : (finiteLocal_to_classical (ofClassicalTM T)).delta c.2.2 (c.1 c.2.1) =
        some rr := by
      rw [ofClassicalTM_delta T c.2.2 (c.1 c.2.1), ho]
    rw [step_iff_of_delta_some (finiteLocal_to_classical (ofClassicalTM T)) hT c',
      stepTotal_of_delta_some T ho]
    exact Iff.rfl

/-! ## 第 5 级：边界与诚实标注 -/

/-!
### 已机检的结论（摘要）

* 第 1 级：`step_functional`、`halting_iff_no_step`、`step_iff_of_delta_some`。
* 第 2 级：`localOf_trig`、`localOf_quiet`、`localOf_proj`、`localOf_machine`。
* 第 3 级：
  * `localOf_step_iff`（`stepTotal` 版本，无条件）；
  * `localOf_step_iff_step`（`step` 版本，条件：`delta` 有定义）；
  * `localOf_reach_iff`（`stepTotal` 版本，无条件）；
  * `localOf_reach_iff_step`（`step` 版本，条件 `NeverHalts`）；
  * `localOf_start`（输入编码与嵌入一致）、`localOf_deterministicFrom_start`；
  * `localMachine_never_halted`（局部机器从不停机）。
* 第 4 级：
  * `finiteLocal_to_classical`、`finiteLocal_step_iff`、`finiteLocal_reach_iff`；
  * `finiteLocal_start`、`finiteLocal_deterministic`；
  * 往返方向：`ofClassicalTM`、`ofClassicalTM_delta`、`step_ofClassicalTM_iff`
    （经典图灵机 → 局部 CBTM → 经典图灵机 = 原机器的全化 `stepTotal`）。

### 为什么第 3 级需要全化 `stepTotal`

`QC.Local.LocalMachine` 的 `quiet` 公理要求**经典符号上恰有一条规则**，`trig`
要求 token 符号上至少两条；因此对任意 `(state, symbol)`，`delta` 都非空，
局部机器的 `next` 在**每个**格局上都有后继（`localMachine_exists_next`），
即局部机器**根本无法停机**（`localMachine_never_halted`）。

而真正的经典图灵机允许 `delta = none`（停机）。所以"局部机器的后继恰为嵌入的
经典后继"不可能对 `step` 无条件成立：在经典停机处，局部机器必然还要走一步。
本文件的处理是给出**唯一自然修复** `stepTotal`：

* `delta` 有定义时 `stepTotal = step`；
* 停机时 `stepTotal` 走 `haltTarget`（写回原符号、左移、状态不变）——这正是
  `localOf` 在经典停机处的实际行为（`localOf_step_iff_none`）。

于是 `localOf_step_iff` / `localOf_reach_iff` 是**无条件**的、精确的等价；
`localOf_step_iff_step` / `localOf_reach_iff_step` 则在经典运行不停机
（`NeverHalts`）时把 `stepTotal` 换回 `step`。这不是证明的缺陷，而是
`LocalMachine` 的一条**结构事实**：局部 CBTM 模型的是"永不停机的确定性转移系统"，
停机必须由框架层面的 `Halted`/`AcceptsFrom` 约定额外编码。

### 未形式化的部分（诚实标注）

1. **`FiniteLocal` 的充分性而非必要性**：本文件要求*所有*经典行
   （状态 `< N`、字母表内符号）都有界，这比"从初始格局可达的状态/符号有限"
   更强。从"可达状态/符号有限"推出 `FiniteLocal` 需要可达集的不变式论证
   （写回符号是可达的、下一状态是可达的），本文件未做。已机检的是两件事：
   （a）每台 `localOf T` 都可登记为 `FiniteLocal`（`ofClassicalTM`，界为
   `K = k`、`N = m`）；（b）`finiteLocal_to_classical (ofClassicalTM T)` 的
   一步关系恰为 `T` 的全化 `stepTotal`（`step_ofClassicalTM_iff`）。因此
   "经典 → 局部 → 经典"的往返在**全化层面**是恒等的；"局部 → 经典 → 局部"
   的往返（`finiteLocal_to_classical` 之后 `ofClassicalTM` 再 `localOf`）
   尚未机检。
2. **与 `InP_CBTM` 的复杂度类对接**：本文件机检的是**结构层面**的双向模拟。
   要得到 `QC.Decision.InP_CBTM = 经典 P` 的字面等式还需要：
   （i）`Word = List Bool` 与 `List (Fin k)` 的编码/解码兼容性（本文件的
   `encodeWord'` 用空白补齐，而 `QC.Local.encode'` 用结束标记 `endSym`，
   两者在"首格读符号"上一致但整条带不同）；
   （ii）停机约定：`LocalMachine` 不停机，故必须用 `stepTotal` 的 stutter 或
   `Halted` 的框架层约定来定义"接受/拒绝"；
   （iii）`DecidesLang`/`IsP_CBTM` 的时间界与确定性接口的对接（本文件给出了
   `localOf_deterministicFrom_start` 作为确定性一侧的接口）。
3. **图灵机等价性的标准细节**：本文件没有机检"多带 = 单带"、"任意字母表 =
   二进制字母表"、"单向/双向带"等等价性；`ClassicalTM` 采用单向无限带
   （`ℕ → Fin k`）、读写头左移在 `0` 处截断（`moveHead` 的 `Nat` 减法）。
4. **`natCast` 单射性的依赖**：`symOf_injective` 依赖
   `Nat.cast_inj : (m : ℚ) = (n : ℚ) ↔ m = n`（`Mathlib.Data.Rat.Cast.CharZero`）。
   这是 Mathlib 对该版本的 `Rat` 已有结论，不是新公理；但它是本文件唯一
   额外 import 的内容。
-/

/-! ## 公理审计 -/

#print axioms QC.FiniteTM.step_functional
#print axioms QC.FiniteTM.step_iff_of_delta_some
#print axioms QC.FiniteTM.halting_iff_no_step
#print axioms QC.FiniteTM.symOf_injective
#print axioms QC.FiniteTM.embCfg_injective
#print axioms QC.FiniteTM.localOf_trig
#print axioms QC.FiniteTM.localOf_quiet
#print axioms QC.FiniteTM.localOf_proj
#print axioms QC.FiniteTM.localOf_step_iff
#print axioms QC.FiniteTM.localOf_step_iff_step
#print axioms QC.FiniteTM.localOf_reach_iff
#print axioms QC.FiniteTM.localOf_reach_iff_step
#print axioms QC.FiniteTM.localOf_start
#print axioms QC.FiniteTM.localOf_deterministicFrom_start
#print axioms QC.FiniteTM.localMachine_never_halted
#print axioms QC.FiniteTM.finiteLocal_step_iff
#print axioms QC.FiniteTM.finiteLocal_reach_iff
#print axioms QC.FiniteTM.finiteLocal_start
#print axioms QC.FiniteTM.finiteLocal_deterministic
#print axioms QC.FiniteTM.ofClassicalTM_delta
#print axioms QC.FiniteTM.step_ofClassicalTM_iff

end FiniteTM
end QC
