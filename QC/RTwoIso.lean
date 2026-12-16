/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.RTrigger
import QC.KappaRelative

/-!
# QC：`r = 2` 的 `r` 元机器与二元 CBTM 的同构桥

本文件补上 `QC.RTrigger` 报告中标为"未形式化"的边界第 3 条：**`RMachine 2` 与
`QC.Machine` 的完整格局编码桥**。`RTrigger` 只机检了 `arityFactor_two`（`r = 2` 时
`⌈log₂ r⌉ = 1`）与粗化语义（`coarsen_trigger` / `coarsen_quiet`），把"`RConfig 2 ≅ Config`
的显式双射与公理搬运"如实标为边界。本文件把这条边界补成机检定理。

## 为什么 `r = 2` 时是**严格退化**而不是"带 `log` 因子的模拟"

* `RSymbol 2 = { re : ℚ, lab : ZMod 2 }`；`ZMod 2` 恰有两个元素 `0`, `1`，且
  `1 ≠ 0`。于是"标签是否非零"就是一个 `Bool`：`s.lab = 1` ↔ `s.lab ≠ 0`。
* 二元 `QC.Symbol = { re : ℚ, im : Bool }`。编码
  `encSym : RSymbol 2 → Symbol := ⟨re, lab = 1⟩`（第二分量自动经 `decide` 化为 `Bool`）
  与解码 `decSym : Symbol → RSymbol 2 := ⟨re, if im then 1 else 0⟩` 是**互逆双射**
  （`encSym_decSym`、`decSym_encSym`），从而格局层有互逆双射
  `RConfig 2 ≅ Config`（`encCfg_decCfg`、`decCfg_encCfg`）。
* 四条公理逐条搬运：`r` 元 `trigger`（恰有 2 个互异后继）↔ 二元 `trigger`（至少 2 个），
  `quiet`、`frame`、`project` 同理（`toMachine` 的四条公理）。
* `κ⃗` 层数**恰好保持**（不是一个方向的不等式）：`RLeFrom M c₀ k ↔
  KappaLeFrom (toMachine M) (encCfg c₀) k`（`kappa_preserved`）。证明方式是逐转移搬运
  精确计数 run：二元 runs 与 `r` 元 runs 的分支步数一一对应。
* 于是 `RTrigger.r_zero_iff_two_zero_enc` 中"存在逐转移无损的二元编码 `BinaryEncoding`"
  这一假设在 `r = 2` 时**自动满足**：`binaryEncoding M` 就是那个实例，主定理
  `r_zero_iff_two_zero_enc_unconditional` **无条件**成立。

## 与一般 `r ≥ 3` 的对比（诚实边界）

`r ≥ 3` 时 `ZMod r` 有 `r` 个标签，而 `Bool` 只有 2 个值，`Q × ZMod r → Q × Bool` 的逐格
映射不可能单射；同时 `QC.Machine.frame` 要求每个二元步只写一个格位、`project` 要求写回
标记为 0，因此逐转移无损编码必须"时间膨胀"（一个 `r` 元步拆成多个二元步）。这正是
`RTrigger` 把 `r ≥ 3` 的完整模拟标为边界、只给条件形式 `r_zero_iff_two_zero_enc` 的原因。
本文件的结果说明：**边界恰在 `r = 2` 处消失**——`r = 2` 不需要任何 `log₂` 因子、不需要
时间膨胀、也不需要任何额外假设。

## 反向搬运 `toRMachine`（及一处必须说明的边角）

`toRMachine : QC.Machine → RMachine 2` 不能取"整关系搬运"：`QC.Machine.trigger` 只保证
读到标记时**至少**两个后继，而 `RMachine 2.trigger` 要求**恰有**两个（存在覆盖全部后继的
单射枚举）。因此对任意 `QC.Machine`，`fun c c' => M.next (encCfg c) (encCfg c')` 一般不满足
`RMachine.trigger`（读到标记的格局可以有 3 个后继）。本文件的处理：

* `toRMachine` 用经典选择挑出一对互异后继作为标记处的后继关系（`quiet` 处保持整关系），
  四条公理在结构构造中全部机检；它在**安静处是忠实的**
  （`toRMachine_next_iff_of_quiet`）；
* 对真正的"恰两后继"机器（`TriggerExact`），忠实关系版本 `toRMachineExact` 亦可构造，
  且 `toMachine ∘ toRMachineExact = id`（`toMachine_toRMachineExact_next_iff`）；
* "整关系搬运一般不可能"不是推测而是**机检反例**：`threeSuccMachine` 是一台在标记处有
  3 个互异后继的二元 CBTM，`no_faithful_rmachine_of_threeSucc` 证明不存在 `RMachine 2`
  其后继关系等于该机器的整关系搬运。因此 `toRMachine` 的经典选择不是偷懒，而是必需的
  （`RMachine 2.trigger` 的"恰两个"要求是 `QC.Machine.trigger` 所没有的约束）；
* 关键的反向同构在 `r` 元一侧成立：对 `M : RMachine 2`，
  `toRMachine (toMachine M)` 的后继关系**逐点等价**于 `M.next`
  （`toRMachine_toMachine_next_iff`）。即 `r = 2` 时两个模型在关系层面真正同构，
  而不只是单向翻译。

## 机检清单

* 第 1 级：`encSym` / `decSym` / `encTape` / `decTape` / `encCfg` / `decCfg`；双射
  `encSym_decSym`、`decSym_encSym`、`encTape_decTape`、`decTape_encTape`、
  `encCfg_decCfg`、`decCfg_encCfg`；单射 `encSym_injective`、`decSym_injective`、
  `encCfg_injective`、`decCfg_injective`；读语义
  `encSym_lab_zero_iff`、`encSym_lab_one_iff`、`Read_encCfg`、`RRead_decCfg`。
* 第 2 级：`toMachine`（四公理 + `toMachine_next_iff`）；`toRMachine`（四公理）；
  `toRMachine_next_iff`、`toRMachine_next_iff_of_quiet`、`toRMachine_toMachine_next_iff`；
  `TriggerExact`、`toRMachineExact`（忠实关系版本）、`toMachine_toRMachineExact_next_iff`；
  反例 `threeSuccMachine`、`no_two_enum_of_three`、`no_faithful_rmachine_of_threeSucc`
  （整关系搬运一般不可能）。
* 第 3 级：`runsExact_of_runsExact_binary` / `runsExact_binary_of_runsExact`（逐转移搬运），
  `kappa_preserved`（`κ⃗` 双向严格保持），`r2_zero_iff_binary_zero`。
* 第 4 级：`binaryEncoding`（`RTrigger.BinaryEncoding` 的具体实例）、
  `r_zero_iff_two_zero_enc_unconditional`（无条件形式）。
* 第 5 级：本文件头。

## 诚实边界

* `toRMachine` 在标记处使用经典选择（`Classical.choice`），因此不是可计算的搬运；这只是
  为了满足 `RMachine.trigger` 的"恰有 2 个"要求，且已机检这一选择是必需的
  （`no_faithful_rmachine_of_threeSucc`：整关系搬运一般不存在）。对 `r = 2` 的 `RMachine`
  输入，反向复合 `toRMachine ∘ toMachine` 仍是逐点忠实的
  （`toRMachine_toMachine_next_iff`）。
* 本文件不声称 `r ≥ 3` 时的无损编码存在或不存在；只把 `RTrigger` 的条件形式在 `r = 2`
  时无条件化。
* 没有 `sorry` / `admit` / 自造 `axiom` / `native_decide`；主定理的公理审计见文件末尾。
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC
namespace RTwo

/-! ## 第 1 级：符号、带、格局的编码与解码 -/

/-- `ZMod 2` 只有两个元素：`0` 与 `1`。 -/
theorem zmod2_eq_zero_or_eq_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- `(1 : ZMod 2) ≠ 0`。 -/
theorem one_ne_zero_zmod2 : (1 : ZMod 2) ≠ 0 := by
  decide

/-- `(0 : ZMod 2) ≠ 1`。 -/
theorem zero_ne_one_zmod2 : (0 : ZMod 2) ≠ 1 := by
  decide

/-- `ZMod 2` 中"非零"等价于"等于 1"。 -/
theorem zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  constructor
  · intro h
    rcases zmod2_eq_zero_or_eq_one a with h0 | h1
    · exact absurd h0 h
    · exact h1
  · intro h ha
    rw [h] at ha
    exact one_ne_zero_zmod2 ha

/-- 第 1 级：`r = 2` 时 `r` 元符号到二元符号的编码。标签 `1` ↔ 虚部 `true`（标记），
标签 `0` ↔ 虚部 `false`（经典）。第二分量 `s.lab = 1` 自动经 `decide` 降为 `Bool`。 -/
def encSym (s : RTrigger.RSymbol 2) : Symbol where
  re := s.re
  im := s.lab = 1

/-- 第 1 级：二元符号到 `r = 2` 元符号的解码。虚部 `true` ↔ 标签 `1`，
虚部 `false` ↔ 标签 `0`。 -/
def decSym (s : Symbol) : RTrigger.RSymbol 2 where
  re := s.re
  lab := if s.im then 1 else 0

/-- 第 1 级：带逐格编码。 -/
def encTape (t : RTrigger.RTape 2) : Tape := fun n => encSym (t n)

/-- 第 1 级：带逐格解码。 -/
def decTape (t : Tape) : RTrigger.RTape 2 := fun n => decSym (t n)

/-- 第 1 级：格局编码（带、读写头、状态）。读写头与状态原样保留。 -/
def encCfg (c : RTrigger.RConfig 2) : Config :=
  ⟨encTape c.tape, c.head, c.state⟩

/-- 第 1 级：格局解码（带、读写头、状态）。读写头与状态原样保留。 -/
def decCfg (c : Config) : RTrigger.RConfig 2 :=
  ⟨decTape c.tape, c.head, c.state⟩

@[simp] theorem encSym_re (s : RTrigger.RSymbol 2) : (encSym s).re = s.re := rfl

@[simp] theorem encSym_im (s : RTrigger.RSymbol 2) : (encSym s).im = decide (s.lab = 1) := rfl

@[simp] theorem decSym_re (s : Symbol) : (decSym s).re = s.re := rfl

@[simp] theorem decSym_lab (s : Symbol) : (decSym s).lab = if s.im then 1 else 0 := rfl

/-- 第 1 级：解码是编码的左逆。 -/
theorem encSym_decSym (s : RTrigger.RSymbol 2) : decSym (encSym s) = s := by
  obtain ⟨re, lab⟩ := s
  rcases zmod2_eq_zero_or_eq_one lab with h | h
  · simp [decSym, encSym, h]
  · simp [decSym, encSym, h]

/-- 第 1 级：编码是解码的左逆。 -/
theorem decSym_encSym (s : Symbol) : encSym (decSym s) = s := by
  obtain ⟨re, im⟩ := s
  cases im with
  | false => simp [decSym, encSym]
  | true => simp [decSym, encSym]

/-- 第 1 级：`encSym` 是单射。 -/
theorem encSym_injective : Function.Injective encSym := by
  intro a b h
  have := congrArg decSym h
  rwa [encSym_decSym, encSym_decSym] at this

/-- 第 1 级：`decSym` 是单射。 -/
theorem decSym_injective : Function.Injective decSym := by
  intro a b h
  have := congrArg encSym h
  rwa [decSym_encSym, decSym_encSym] at this

/-- 第 1 级：带的编码-解码互逆。 -/
theorem encTape_decTape (t : RTrigger.RTape 2) : decTape (encTape t) = t := by
  funext n
  exact encSym_decSym (t n)

/-- 第 1 级：带的解码-编码互逆。 -/
theorem decTape_encTape (t : Tape) : encTape (decTape t) = t := by
  funext n
  exact decSym_encSym (t n)

/-- 第 1 级：格局的编码-解码互逆。 -/
theorem encCfg_decCfg (c : RTrigger.RConfig 2) : decCfg (encCfg c) = c := by
  obtain ⟨tape, head, state⟩ := c
  have h : decTape (encTape tape) = tape := encTape_decTape tape
  simp only [decCfg, encCfg, h]

/-- 第 1 级：格局的解码-编码互逆。 -/
theorem decCfg_encCfg (c : Config) : encCfg (decCfg c) = c := by
  obtain ⟨tape, head, state⟩ := c
  have h : encTape (decTape tape) = tape := decTape_encTape tape
  simp only [encCfg, decCfg, h]

/-- 第 1 级：`encCfg` 是单射。 -/
theorem encCfg_injective : Function.Injective encCfg := by
  intro a b h
  have := congrArg decCfg h
  rwa [encCfg_decCfg, encCfg_decCfg] at this

/-- 第 1 级：`decCfg` 是单射。 -/
theorem decCfg_injective : Function.Injective decCfg := by
  intro a b h
  have := congrArg encCfg h
  rwa [decCfg_encCfg, decCfg_encCfg] at this

/-- 第 1 级：`encSym` 保持"虚部为假 ⟺ 标签为零"。 -/
theorem encSym_lab_zero_iff (s : RTrigger.RSymbol 2) : (encSym s).im = false ↔ s.lab = 0 := by
  show decide (s.lab = 1) = false ↔ s.lab = 0
  rw [decide_eq_false_iff_not]
  constructor
  · intro h
    rcases zmod2_eq_zero_or_eq_one s.lab with h0 | h1
    · exact h0
    · exact absurd h1 h
  · intro h h1
    rw [h] at h1
    exact zero_ne_one_zmod2 h1

/-- 第 1 级：`encSym` 的虚部为真当且仅当标签为 1。 -/
theorem encSym_lab_one_iff (s : RTrigger.RSymbol 2) : (encSym s).im = true ↔ s.lab = 1 := by
  show decide (s.lab = 1) = true ↔ s.lab = 1
  rw [decide_eq_true_iff]

/-- 第 1 级：`encSym` 的虚部为真当且仅当标签非零（即"标记"）。 -/
theorem encSym_im_true_iff (s : RTrigger.RSymbol 2) : (encSym s).im = true ↔ s.lab ≠ 0 := by
  rw [encSym_lab_one_iff, zmod2_ne_zero_iff_eq_one]

/-- 第 1 级：二元解码保持"虚部为假 ⟺ 标签为零"。 -/
theorem decSym_lab_eq_zero_iff (s : Symbol) : (decSym s).lab = 0 ↔ s.im = false := by
  cases im : s.im <;> simp [decSym, im]

/-- 第 1 级：二元解码保持"虚部为真 ⟺ 标签非零"。 -/
theorem decSym_lab_ne_zero_iff (s : Symbol) : (decSym s).lab ≠ 0 ↔ s.im = true := by
  cases im : s.im <;> simp [decSym, im]

/-- 第 1 级：编码格局的读数是编码后的读数。 -/
theorem Read_encCfg (c : RTrigger.RConfig 2) : Read (encCfg c) = encSym (RTrigger.RRead c) := rfl

/-- 第 1 级：解码格局的 `r` 元读数是解码后的二元读数。 -/
theorem RRead_decCfg (c : Config) : RTrigger.RRead (decCfg c) = decSym (Read c) := rfl

/-- 第 1 级：带编码在每一点上的值。 -/
theorem encTape_apply (t : RTrigger.RTape 2) (n : ℕ) : encTape t n = encSym (t n) := rfl

/-! ### 第 1 级：读数的零/非零对应

编码把"二元虚部"与"`r` 元标签的零/非零"严格对应，且对**任意**二元格局的解码成立
（不需要格局在编码像内）。这是后面逐转移搬运 run 的关键。 -/

/-- 编码后的读数虚部为假 ⟺ `r` 元读数的标签为零。 -/
theorem read_encCfg_im_false_iff (c : RTrigger.RConfig 2) :
    (Read (encCfg c)).im = false ↔ (RTrigger.RRead c).lab = 0 := by
  rw [Read_encCfg]
  exact encSym_lab_zero_iff _

/-- 编码后的读数虚部为真 ⟺ `r` 元读数的标签非零。 -/
theorem read_encCfg_im_true_iff (c : RTrigger.RConfig 2) :
    (Read (encCfg c)).im = true ↔ (RTrigger.RRead c).lab ≠ 0 := by
  rw [Read_encCfg]
  exact encSym_im_true_iff _

/-- 解码后的 `r` 元读数标签为零 ⟺ 二元读数虚部为假（对任意二元格局成立）。 -/
theorem rRead_decCfg_lab_zero_iff (c : Config) :
    (RTrigger.RRead (decCfg c)).lab = 0 ↔ (Read c).im = false := by
  rw [RRead_decCfg]
  exact decSym_lab_eq_zero_iff _

/-- 解码后的 `r` 元读数标签非零 ⟺ 二元读数虚部为真（对任意二元格局成立）。 -/
theorem rRead_decCfg_lab_ne_zero_iff (c : Config) :
    (RTrigger.RRead (decCfg c)).lab ≠ 0 ↔ (Read c).im = true := by
  rw [RRead_decCfg]
  exact decSym_lab_ne_zero_iff _

/-! ## 第 2 级：机器搬运（`RMachine 2 → QC.Machine`） -/

/-- 第 2 级：把 `r = 2` 的 `r` 元机器搬运成二元 CBTM：后继关系经过解码定义，
即 `c → c'` 当 `decCfg c → decCfg c'`。 -/
def toMachine (M : RTrigger.RMachine 2) : Machine where
  next := fun c c' => M.next (decCfg c) (decCfg c')
  trigger := by
    intro c him
    have hread : (RTrigger.RRead (decCfg c)).lab ≠ 0 := by
      rw [rRead_decCfg_lab_ne_zero_iff]
      exact him
    obtain ⟨f, hf, hinj, -⟩ := M.trigger (decCfg c) hread
    refine ⟨encCfg (f 0), encCfg (f 1), ?_, ?_, ?_⟩
    · show M.next (decCfg c) (decCfg (encCfg (f 0)))
      rw [encCfg_decCfg]
      exact hf 0
    · show M.next (decCfg c) (decCfg (encCfg (f 1)))
      rw [encCfg_decCfg]
      exact hf 1
    · intro h
      have h' : f 0 = f 1 := encCfg_injective h
      exact (by decide : (0 : Fin 2) ≠ 1) (hinj h')
  quiet := by
    intro c him c₁ c₂ h₁ h₂
    have hread : (RTrigger.RRead (decCfg c)).lab = 0 := by
      rw [rRead_decCfg_lab_zero_iff]
      exact him
    exact decCfg_injective (M.quiet (decCfg c) hread (decCfg c₁) (decCfg c₂) h₁ h₂)
  frame := by
    intro c c' hs n hn
    have h := M.frame (decCfg c) (decCfg c') hs n hn
    exact decSym_injective h
  project := by
    intro c c' hs him
    have hread : (RTrigger.RRead (decCfg c)).lab = 0 := by
      rw [rRead_decCfg_lab_zero_iff]
      exact him
    exact (decSym_lab_eq_zero_iff (c'.tape c.head)).mp
      (M.project (decCfg c) (decCfg c') hs hread)

/-- 第 2 级：`toMachine` 的后继关系逐点刻画（按构造）。 -/
theorem toMachine_next_iff (M : RTrigger.RMachine 2) (c c' : Config) :
    (toMachine M).next c c' ↔ M.next (decCfg c) (decCfg c') :=
  Iff.rfl

/-- 第 2 级：`toMachine` 保持"读数的零/非零"与二元虚部的对应（任意二元格局）。 -/
theorem toMachine_read_zero_iff (M : RTrigger.RMachine 2) (c : Config) :
    (Read c).im = false ↔ (RTrigger.RRead (decCfg c)).lab = 0 :=
  (rRead_decCfg_lab_zero_iff c).symm

/-- 第 2 级：`toMachine` 在标记处的分支语义：可达的二元标记恰好对应 `r` 元标记。 -/
theorem toMachine_read_true_iff (M : RTrigger.RMachine 2) (c : Config) :
    (Read c).im = true ↔ (RTrigger.RRead (decCfg c)).lab ≠ 0 :=
  (rRead_decCfg_lab_ne_zero_iff c).symm

/-! ### 第 2 级：反向搬运 `QC.Machine → RMachine 2`

`QC.Machine.trigger` 只保证标记处**至少**两个后继，而 `RMachine 2.trigger` 要求**恰有**
两个（覆盖全部后继的单射枚举）。因此不能直接搬运整关系；`toRMachine` 在标记处经典地选出
一对互异后继作为后继关系，在安静处保持整关系。 -/

/-- 二元机器在格局 `c` 处有至少两个互异后继。 -/
def HasPair (M : Machine) (c : Config) : Prop :=
  ∃ c₁ c₂, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂

/-- 有两个互异后继的格局必定读到虚部 `true`（`Machine.branch_implies_mark`）。 -/
theorem hasPair_im_true {M : Machine} {c : Config} (h : HasPair M c) : (Read c).im = true :=
  Machine.branch_implies_mark M c h

attribute [local instance] Classical.propDecidable

/-- 经典地选出一对互异后继。 -/
noncomputable def pick (M : Machine) (c : Config) : Config × Config :=
  if h : HasPair M c then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (c, c)

/-- 选定对确实是两个互异后继。 -/
theorem pick_spec (M : Machine) (c : Config) (h : HasPair M c) :
    M.next c (pick M c).1 ∧ M.next c (pick M c).2 ∧ (pick M c).1 ≠ (pick M c).2 := by
  unfold pick
  rw [dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- 选定对的第一个分量是后继。 -/
theorem pick_fst {M : Machine} {c : Config} (h : HasPair M c) : M.next c (pick M c).1 :=
  (pick_spec M c h).1

/-- 选定对的第二个分量是后继。 -/
theorem pick_snd {M : Machine} {c : Config} (h : HasPair M c) : M.next c (pick M c).2 :=
  (pick_spec M c h).2.1

/-- 选定对的两个分量互异。 -/
theorem pick_ne {M : Machine} {c : Config} (h : HasPair M c) : (pick M c).1 ≠ (pick M c).2 :=
  (pick_spec M c h).2.2

/-- 反向搬运的后继关系：标记处取选定对，安静处保持整关系。 -/
noncomputable def toRNext (M : Machine) (c c' : RTrigger.RConfig 2) : Prop :=
  if HasPair M (encCfg c) then
    c' = decCfg (pick M (encCfg c)).1 ∨ c' = decCfg (pick M (encCfg c)).2
  else
    M.next (encCfg c) (encCfg c')

/-- 标记处（有两个互异后继）的后继关系就是选定对。 -/
theorem toRNext_of_hasPair (M : Machine) (c c' : RTrigger.RConfig 2)
    (h : HasPair M (encCfg c)) :
    toRNext M c c' ↔
      c' = decCfg (pick M (encCfg c)).1 ∨ c' = decCfg (pick M (encCfg c)).2 := by
  unfold toRNext
  rw [if_pos h]

/-- 安静处（没有两个互异后继）的后继关系就是整关系。 -/
theorem toRNext_of_not_hasPair (M : Machine) (c c' : RTrigger.RConfig 2)
    (h : ¬ HasPair M (encCfg c)) :
    toRNext M c c' ↔ M.next (encCfg c) (encCfg c') := by
  unfold toRNext
  rw [if_neg h]

/-- `Fin 2` 上的二元选择函数：两个互异值为 `a`、`b` 时是单射。 -/
theorem fin2_ite_injective {α : Type*} (a b : α) (hne : a ≠ b) :
    Function.Injective (fun i : Fin 2 => if i = 0 then a else b) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact absurd hij hne
  · exact absurd hij.symm hne

/-- 第 2 级：把二元 CBTM 搬运成 `r = 2` 的 `r` 元机器。

标记处经典地取一对互异后继（恰两个）；安静处的后继关系原样搬运。 -/
noncomputable def toRMachine (M : Machine) : RTrigger.RMachine 2 where
  hr := by decide
  next := toRNext M
  trigger := by
    intro c hlab
    have him : (Read (encCfg c)).im = true := by
      rw [Read_encCfg, encSym_im_true_iff]
      exact hlab
    have hp : HasPair M (encCfg c) := M.trigger (encCfg c) him
    refine ⟨fun i : Fin 2 =>
      if i = 0 then decCfg (pick M (encCfg c)).1 else decCfg (pick M (encCfg c)).2,
      ?_, ?_, ?_⟩
    · intro i
      rw [toRNext_of_hasPair M c _ hp]
      fin_cases i <;> simp
    · exact fin2_ite_injective _ _ (fun h => pick_ne hp (decCfg_injective h))
    · intro c' hc'
      rw [toRNext_of_hasPair M c c' hp] at hc'
      rcases hc' with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
  quiet := by
    intro c hlab c₁ c₂ h₁ h₂
    have him : (Read (encCfg c)).im = false := by
      rw [Read_encCfg, encSym_lab_zero_iff]
      exact hlab
    have hnp : ¬ HasPair M (encCfg c) := by
      intro hp
      have htrue : (Read (encCfg c)).im = true := hasPair_im_true hp
      rw [him] at htrue
      cases htrue
    rw [toRNext_of_not_hasPair M c c₁ hnp] at h₁
    rw [toRNext_of_not_hasPair M c c₂ hnp] at h₂
    exact encCfg_injective (M.quiet (encCfg c) him (encCfg c₁) (encCfg c₂) h₁ h₂)
  frame := by
    intro c c' hs n hn
    by_cases hp : HasPair M (encCfg c)
    · rw [toRNext_of_hasPair M c c' hp] at hs
      rcases hs with h | h
      · subst h
        show decSym ((pick M (encCfg c)).1.tape n) = c.tape n
        rw [M.frame (encCfg c) (pick M (encCfg c)).1 (pick_fst hp) n hn]
        exact encSym_decSym (c.tape n)
      · subst h
        show decSym ((pick M (encCfg c)).2.tape n) = c.tape n
        rw [M.frame (encCfg c) (pick M (encCfg c)).2 (pick_snd hp) n hn]
        exact encSym_decSym (c.tape n)
    · rw [toRNext_of_not_hasPair M c c' hp] at hs
      exact encSym_injective (M.frame (encCfg c) (encCfg c') hs n hn)
  project := by
    intro c c' hs hlab
    have him : (Read (encCfg c)).im = false := by
      rw [Read_encCfg, encSym_lab_zero_iff]
      exact hlab
    have hnp : ¬ HasPair M (encCfg c) := by
      intro hp
      have htrue : (Read (encCfg c)).im = true := hasPair_im_true hp
      rw [him] at htrue
      cases htrue
    rw [toRNext_of_not_hasPair M c c' hnp] at hs
    exact (encSym_lab_zero_iff (c'.tape c.head)).mp
      (M.project (encCfg c) (encCfg c') hs him)

/-- 第 2 级：`toRMachine` 的后继关系逐点刻画：标记处是选定对，安静处是整关系。 -/
theorem toRMachine_next_iff (M : Machine) (c c' : RTrigger.RConfig 2) :
    (toRMachine M).next c c' ↔
      (HasPair M (encCfg c) ∧
        (c' = decCfg (pick M (encCfg c)).1 ∨ c' = decCfg (pick M (encCfg c)).2)) ∨
      (¬ HasPair M (encCfg c) ∧ M.next (encCfg c) (encCfg c')) := by
  change toRNext M c c' ↔ _
  by_cases hp : HasPair M (encCfg c)
  · rw [toRNext_of_hasPair M c c' hp]
    simp [hp]
  · rw [toRNext_of_not_hasPair M c c' hp]
    simp [hp]

/-- 第 2 级：安静处的反向搬运是忠实的。 -/
theorem toRMachine_next_iff_of_quiet (M : Machine) (c c' : RTrigger.RConfig 2)
    (hlab : (RTrigger.RRead c).lab = 0) :
    (toRMachine M).next c c' ↔ M.next (encCfg c) (encCfg c') := by
  have him : (Read (encCfg c)).im = false := by
    rw [Read_encCfg, encSym_lab_zero_iff]
    exact hlab
  have hnp : ¬ HasPair M (encCfg c) := by
    intro hp
    have htrue : (Read (encCfg c)).im = true := hasPair_im_true hp
    rw [him] at htrue
    cases htrue
  exact toRNext_of_not_hasPair M c c' hnp

/-- 第 2 级：二元机器满足"标记处**恰有**两个后继"（`RMachine.trigger` 所需的精确性；
一般 `QC.Machine` 只保证"至少两个"）。 -/
def TriggerExact (M : Machine) : Prop :=
  ∀ c : Config, (Read c).im = true →
    ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂ ∧
      ∀ c' : Config, M.next c c' → c' = c₁ ∨ c' = c₂

/-- 第 2 级：对"恰两后继"的机器，忠实关系搬运成 `r = 2` 的 `r` 元机器。
与 `toRMachine` 不同，这里的后继关系就是整关系（不经典选择）。 -/
def toRMachineExact (M : Machine) (hM : TriggerExact M) : RTrigger.RMachine 2 where
  hr := by decide
  next := fun c c' => M.next (encCfg c) (encCfg c')
  trigger := by
    intro c hlab
    have him : (Read (encCfg c)).im = true := by
      rw [Read_encCfg, encSym_im_true_iff]
      exact hlab
    obtain ⟨c₁, c₂, h₁, h₂, hne, hcov⟩ := hM (encCfg c) him
    refine ⟨fun i : Fin 2 => decCfg (if i = 0 then c₁ else c₂), ?_, ?_, ?_⟩
    · intro i
      show M.next (encCfg c) (encCfg (decCfg (if i = 0 then c₁ else c₂)))
      rw [decCfg_encCfg]
      fin_cases i
      · simpa using h₁
      · simpa using h₂
    · exact fun i j hij => fin2_ite_injective c₁ c₂ hne (decCfg_injective hij)
    · intro c' hc'
      have hc'' : M.next (encCfg c) (encCfg c') := hc'
      rcases hcov (encCfg c') hc'' with h | h
      · exact ⟨0, by show decCfg c₁ = c'; rw [← h, encCfg_decCfg]⟩
      · exact ⟨1, by show decCfg c₂ = c'; rw [← h, encCfg_decCfg]⟩
  quiet := by
    intro c hlab c₁ c₂ h₁ h₂
    have him : (Read (encCfg c)).im = false := by
      rw [Read_encCfg, encSym_lab_zero_iff]
      exact hlab
    exact encCfg_injective (M.quiet (encCfg c) him (encCfg c₁) (encCfg c₂) h₁ h₂)
  frame := by
    intro c c' hs n hn
    exact encSym_injective (M.frame (encCfg c) (encCfg c') hs n hn)
  project := by
    intro c c' hs hlab
    have him : (Read (encCfg c)).im = false := by
      rw [Read_encCfg, encSym_lab_zero_iff]
      exact hlab
    exact (encSym_lab_zero_iff (c'.tape c.head)).mp
      (M.project (encCfg c) (encCfg c') hs him)

/-- 第 2 级：`toRMachineExact` 的后继关系按构造就是整关系。 -/
theorem toRMachineExact_next_iff (M : Machine) (hM : TriggerExact M)
    (c c' : RTrigger.RConfig 2) :
    (toRMachineExact M hM).next c c' ↔ M.next (encCfg c) (encCfg c') :=
  Iff.rfl

/-- 第 2 级（忠实关系搬运是左逆）：`toMachine ∘ toRMachineExact = id`（逐点）。 -/
theorem toMachine_toRMachineExact_next_iff (M : Machine) (hM : TriggerExact M)
    (a b : Config) :
    (toMachine (toRMachineExact M hM)).next a b ↔ M.next a b := by
  rw [toMachine_next_iff]
  show M.next (encCfg (decCfg a)) (encCfg (decCfg b)) ↔ M.next a b
  rw [decCfg_encCfg, decCfg_encCfg]

/-- `Fin 2` 中，不等于同一元素的两个元素必相等（`Fin 2` 只有两个元素）。 -/
theorem fin2_eq_of_ne {i j k : Fin 2} (hij : i ≠ j) (hik : i ≠ k) : j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- **第 2 级（关键反向同构）**：对 `M : RMachine 2`，先搬到二元再搬回来，后继关系
逐点不变：`toRMachine (toMachine M)` 与 `M` 在关系层面同构。

证明要点：安静处两边都是整关系；标记处 `RMachine 2.trigger` 保证恰有两个后继，经典选出
的一对必覆盖这两个后继。 -/
theorem toRMachine_toMachine_next_iff (M : RTrigger.RMachine 2)
    (c c' : RTrigger.RConfig 2) :
    (toRMachine (toMachine M)).next c c' ↔ M.next c c' := by
  by_cases hlab : (RTrigger.RRead c).lab = 0
  · have him : (Read (encCfg c)).im = false := (read_encCfg_im_false_iff c).mpr hlab
    have hnp : ¬ HasPair (toMachine M) (encCfg c) := by
      intro hp
      have htrue : (Read (encCfg c)).im = true := hasPair_im_true hp
      rw [him] at htrue
      cases htrue
    change toRNext (toMachine M) c c' ↔ M.next c c'
    rw [toRNext_of_not_hasPair (toMachine M) c c' hnp]
    show M.next (decCfg (encCfg c)) (decCfg (encCfg c')) ↔ M.next c c'
    rw [encCfg_decCfg, encCfg_decCfg]
  · have hp : HasPair (toMachine M) (encCfg c) := by
      obtain ⟨f, hf, hinj, -⟩ := M.trigger c hlab
      exact ⟨encCfg (f 0), encCfg (f 1),
        by simpa only [toMachine, encCfg_decCfg] using hf 0,
        by simpa only [toMachine, encCfg_decCfg] using hf 1,
        fun h => (by decide : (0 : Fin 2) ≠ 1) (hinj (encCfg_injective h))⟩
    change toRNext (toMachine M) c c' ↔ M.next c c'
    rw [toRNext_of_hasPair (toMachine M) c c' hp]
    constructor
    · rintro (h | h)
      · rw [h]
        simpa only [toMachine, encCfg_decCfg] using pick_fst hp
      · rw [h]
        simpa only [toMachine, encCfg_decCfg] using pick_snd hp
    · intro hn
      obtain ⟨f, hf, hinj, hcov⟩ := M.trigger c hlab
      have hD1 : ∃ i : Fin 2, f i = decCfg (pick (toMachine M) (encCfg c)).1 :=
        hcov _ (by simpa only [toMachine, encCfg_decCfg] using pick_fst hp)
      have hD2 : ∃ i : Fin 2, f i = decCfg (pick (toMachine M) (encCfg c)).2 :=
        hcov _ (by simpa only [toMachine, encCfg_decCfg] using pick_snd hp)
      obtain ⟨i0, hi0⟩ := hcov c' hn
      obtain ⟨i1, hi1⟩ := hD1
      obtain ⟨i2, hi2⟩ := hD2
      have hDne : decCfg (pick (toMachine M) (encCfg c)).1 ≠
          decCfg (pick (toMachine M) (encCfg c)).2 :=
        fun h => pick_ne hp (decCfg_injective h)
      have hi12 : i1 ≠ i2 := by
        intro h
        exact hDne (by rw [← hi1, ← hi2, h])
      have h0 : i0 = i1 ∨ i0 = i2 := by
        by_contra h
        push Not at h
        exact hi12 (fin2_eq_of_ne h.1 h.2)
      rcases h0 with h | h
      · left
        rw [← hi0, ← hi1]
        exact congrArg f h
      · right
        rw [← hi0, ← hi2]
        exact congrArg f h

/-! ### 第 2 级（反向边界的机检说明）：整关系搬运一般不可能

上节的 `toRMachine` 必须在标记处经典选择。本节机检这种选择**不是**技术偷懒：存在二元
CBTM，它在标记处有三个互异后继，而 `RMachine 2.trigger` 的"恰两个（覆盖全部后继的单射
枚举）"要求使其整关系搬运不可能满足公理。 -/

/-- 两个元素的类型中，三个索引必有两个相等。 -/
theorem fin2_three (i j k : Fin 2) : i = j ∨ i = k ∨ j = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- 若某格局在关系 `R` 下有三个互异后继，则不存在覆盖全部后继的两元素单射枚举。
这正是 `RMachine 2.trigger` 在 `r = 2` 时的精确要求（"恰两个后继"）。 -/
theorem no_two_enum_of_three {α : Type*} {R : α → α → Prop} {q : α}
    {a b d : α} (ha : R q a) (hb : R q b) (hd : R q d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ¬ ∃ f : Fin 2 → α, (∀ i, R q (f i)) ∧ Function.Injective f ∧
      (∀ c', R q c' → ∃ i, f i = c') := by
  rintro ⟨f, -, hinj, hcov⟩
  obtain ⟨i, hi⟩ := hcov a ha
  obtain ⟨j, hj⟩ := hcov b hb
  obtain ⟨k, hk⟩ := hcov d hd
  rcases fin2_three i j k with h | h | h
  · exact hab (by rw [← hi, ← hj, h])
  · exact had (by rw [← hi, ← hk, h])
  · exact hbd (by rw [← hj, ← hk, h])

/-- 后继模式：读到标记时把状态加一/二/三，带与读写头不动（三路分支）。 -/
def threeNext (c c' : Config) : Prop :=
  (Read c).im = true ∧ c'.tape = c.tape ∧ c'.head = c.head ∧
    (c'.state = c.state + 1 ∨ c'.state = c.state + 2 ∨ c'.state = c.state + 3)

/-- 一台在标记处有**三个**互异后继的二元 CBTM。 -/
def threeSuccMachine : Machine where
  next := threeNext
  trigger := by
    intro c him
    refine ⟨⟨c.tape, c.head, c.state + 1⟩, ⟨c.tape, c.head, c.state + 2⟩, ?_, ?_, ?_⟩
    · exact ⟨him, rfl, rfl, Or.inl rfl⟩
    · exact ⟨him, rfl, rfl, Or.inr (Or.inl rfl)⟩
    · intro h
      have hs : c.state + 1 = c.state + 2 := congrArg Config.state h
      omega
  quiet := by
    intro c him c₁ c₂ h₁ h₂
    unfold threeNext at h₁
    rw [him] at h₁
    cases h₁.1
  frame := by
    intro c c' hs n hn
    unfold threeNext at hs
    rw [hs.2.1]
  project := by
    intro c c' hs hlab
    unfold threeNext at hs
    rw [hlab] at hs
    cases hs.1

/-- 起点格局：读到虚部 `true`。 -/
def markedCfg : Config := ⟨fun _ => { re := 0, im := true }, 0, 0⟩

/-- `markedCfg` 的第 `n` 个后继格局（状态分别加一/二/三）。 -/
def markedSucc (n : ℕ) : Config := ⟨markedCfg.tape, markedCfg.head, markedCfg.state + n⟩

/-- `markedCfg` 读到虚部 `true`。 -/
theorem markedCfg_read : (Read markedCfg).im = true := rfl

/-- 三个后继格局都是 `threeNext` 的后继。 -/
theorem markedSucc_next : threeNext markedCfg (markedSucc 1) ∧
    threeNext markedCfg (markedSucc 2) ∧ threeNext markedCfg (markedSucc 3) := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, rfl, ?_⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- 三个后继格局互异。 -/
theorem markedSucc_distinct : markedSucc 1 ≠ markedSucc 2 ∧ markedSucc 1 ≠ markedSucc 3 ∧
    markedSucc 2 ≠ markedSucc 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    intro h <;>
    have hs := congrArg Config.state h <;>
    simp [markedSucc, markedCfg] at hs

/-- **不可能性（反向边界的机检说明）**：不存在一台 `r = 2` 元机器，其忠实搬运（整关系
`fun c c' => M.next (encCfg c) (encCfg c')`）恰好就是这台三路分支机器的关系。

这是"`toRMachine` 必须在标记处经典选择而不是整关系搬运"的机器检查理由。 -/
theorem no_faithful_rmachine_of_threeSucc :
    ¬ ∃ R : RTrigger.RMachine 2,
      ∀ c c', R.next c c' ↔ threeSuccMachine.next (encCfg c) (encCfg c') := by
  rintro ⟨R, hR⟩
  let q : RTrigger.RConfig 2 := decCfg markedCfg
  have hq : (RTrigger.RRead q).lab ≠ 0 := by
    show (RTrigger.RRead (decCfg markedCfg)).lab ≠ 0
    rw [rRead_decCfg_lab_ne_zero_iff]
    exact markedCfg_read
  obtain ⟨f, hf, hinj, hcov⟩ := R.trigger q hq
  have hd1 : threeSuccMachine.next (encCfg q) (encCfg (decCfg (markedSucc 1))) := by
    dsimp [q]
    rw [decCfg_encCfg, decCfg_encCfg]
    exact markedSucc_next.1
  have hd2 : threeSuccMachine.next (encCfg q) (encCfg (decCfg (markedSucc 2))) := by
    dsimp [q]
    rw [decCfg_encCfg, decCfg_encCfg]
    exact markedSucc_next.2.1
  have hd3 : threeSuccMachine.next (encCfg q) (encCfg (decCfg (markedSucc 3))) := by
    dsimp [q]
    rw [decCfg_encCfg, decCfg_encCfg]
    exact markedSucc_next.2.2
  have hF : ∀ i, threeSuccMachine.next (encCfg q) (encCfg (f i)) := by
    intro i
    exact (hR q (f i)).mp (hf i)
  have hcovF : ∀ c' : Config, threeSuccMachine.next (encCfg q) c' →
      ∃ i, encCfg (f i) = c' := by
    intro c' hc'
    rw [← decCfg_encCfg c'] at hc'
    obtain ⟨i, hi⟩ := hcov (decCfg c') ((hR q (decCfg c')).mpr hc')
    exact ⟨i, by rw [hi, decCfg_encCfg]⟩
  have hd12 : encCfg (decCfg (markedSucc 1)) ≠ encCfg (decCfg (markedSucc 2)) := by
    rw [decCfg_encCfg, decCfg_encCfg]
    exact markedSucc_distinct.1
  have hd13 : encCfg (decCfg (markedSucc 1)) ≠ encCfg (decCfg (markedSucc 3)) := by
    rw [decCfg_encCfg, decCfg_encCfg]
    exact markedSucc_distinct.2.1
  have hd23 : encCfg (decCfg (markedSucc 2)) ≠ encCfg (decCfg (markedSucc 3)) := by
    rw [decCfg_encCfg, decCfg_encCfg]
    exact markedSucc_distinct.2.2
  have hne := no_two_enum_of_three (R := threeSuccMachine.next) (q := encCfg q)
    hd1 hd2 hd3 hd12 hd13 hd23
  exact hne ⟨fun i => encCfg (f i), hF, fun i j h => hinj (encCfg_injective h), hcovF⟩

/-! ## 第 3 级：`κ⃗` 保持（精确计数 run 的逐转移搬运） -/

/-- 第 3 级：`r` 元精确计数 run 搬运为二元精确计数 run（分支步数不变）。 -/
theorem runsExact_binary_of_runsExact (M : RTrigger.RMachine 2) :
    ∀ {c : RTrigger.RConfig 2} {n : ℕ} {c' : RTrigger.RConfig 2},
      RTrigger.RRunsExact M c n c' →
      KappaRelative.RunsExact (toMachine M) (encCfg c) n (encCfg c') := by
  intro c n c' h
  induction h with
  | refl c => exact KappaRelative.RunsExact.refl (encCfg c)
  | quiet hstep _ ih =>
      refine KappaRelative.RunsExact.quiet ?_ ih
      refine ⟨?_, ?_⟩
      · simpa only [toMachine, encCfg_decCfg] using hstep.1
      · exact (read_encCfg_im_false_iff _).mpr hstep.2
  | branch hstep _ ih =>
      refine KappaRelative.RunsExact.branch ?_ ih
      refine ⟨?_, ?_⟩
      · simpa only [toMachine, encCfg_decCfg] using hstep.1
      · exact (read_encCfg_im_true_iff _).mpr hstep.2

/-- 第 3 级：二元精确计数 run 搬运为 `r` 元精确计数 run（分支步数不变）。

对**任意**二元格局 `a` 成立：终点解码为 `decCfg a'`。 -/
theorem rrunsExact_of_runsExact_binary (M : RTrigger.RMachine 2) :
    ∀ {a : Config} {n : ℕ} {a' : Config},
      KappaRelative.RunsExact (toMachine M) a n a' →
      RTrigger.RRunsExact M (decCfg a) n (decCfg a') := by
  intro a n a' h
  induction h with
  | refl a => exact RTrigger.RRunsExact.refl (decCfg a)
  | quiet hstep _ ih =>
      refine RTrigger.RRunsExact.quiet ?_ ih
      refine ⟨?_, ?_⟩
      · exact hstep.1
      · exact (rRead_decCfg_lab_zero_iff _).mpr hstep.2
  | branch hstep _ ih =>
      refine RTrigger.RRunsExact.branch ?_ ih
      refine ⟨?_, ?_⟩
      · exact hstep.1
      · exact (rRead_decCfg_lab_ne_zero_iff _).mpr hstep.2

/-- 第 3 级：从编码起点出发的二元精确计数 run 搬运回 `r` 元 run。 -/
theorem runsExact_of_runsExact_binary (M : RTrigger.RMachine 2)
    {c₀ : RTrigger.RConfig 2} {c : Config} {n : ℕ}
    (h : KappaRelative.RunsExact (toMachine M) (encCfg c₀) n c) :
    RTrigger.RRunsExact M c₀ n (decCfg c) := by
  have h' := rrunsExact_of_runsExact_binary M h
  rwa [encCfg_decCfg] at h'

/-- **第 3 级（`κ⃗` 严格保持）**：`r = 2` 时 `r` 元机器与二元 CBTM 的相对 κ 完全一致：
`RLeFrom M c₀ k ↔ KappaRelative.KappaLeFrom (toMachine M) (encCfg c₀) k`。

证明是双向的逐转移搬运：`r` 元精确计数 run 与二元精确计数 run 一一对应，且分支步数
（层数）**完全不变**（`r = 2` 恰好消去 `⌈log₂ r⌉ = 1` 因子）。 -/
theorem kappa_preserved (M : RTrigger.RMachine 2) (c₀ : RTrigger.RConfig 2) (k : ℕ) :
    RTrigger.RLeFrom M c₀ k ↔
      KappaRelative.KappaLeFrom (toMachine M) (encCfg c₀) k := by
  constructor
  · intro h c n hr
    exact h (decCfg c) n (runsExact_of_runsExact_binary M hr)
  · intro h c n hr
    exact h (encCfg c) n (runsExact_binary_of_runsExact M hr)

/-- **第 3 级（0 层判定的无条件化）**：`r = 2` 时"是否有选择"在两个模型中完全相同。 -/
theorem r2_zero_iff_binary_zero (M : RTrigger.RMachine 2) (c₀ : RTrigger.RConfig 2) :
    RTrigger.RLeFrom M c₀ 0 ↔
      KappaRelative.KappaLeFrom (toMachine M) (encCfg c₀) 0 :=
  kappa_preserved M c₀ 0

/-! ## 第 4 级：`BinaryEncoding` 的具体实例与主定理的无条件形式 -/

/-- 第 4 级：`r = 2` 时 `RTrigger.BinaryEncoding` 的具体实例：机器为 `toMachine M`，
编码为 `encCfg`。这正是 `RTrigger` 条件形式中"存在逐转移无损二元编码"的假设。 -/
def binaryEncoding (M : RTrigger.RMachine 2) : RTrigger.BinaryEncoding M where
  machine := toMachine M
  enc := encCfg
  enc_injective := encCfg_injective
  enc_head := fun _ => rfl
  enc_read := fun c => read_encCfg_im_true_iff c
  next_iff := by
    intro a b
    constructor
    · intro h
      exact ⟨decCfg a, decCfg b, decCfg_encCfg a, decCfg_encCfg b, h⟩
    · rintro ⟨c, c', rfl, rfl, hnext⟩
      show M.next (decCfg (encCfg c)) (decCfg (encCfg c'))
      rwa [encCfg_decCfg, encCfg_decCfg]

@[simp] theorem binaryEncoding_machine (M : RTrigger.RMachine 2) :
    (binaryEncoding M).machine = toMachine M := rfl

@[simp] theorem binaryEncoding_enc (M : RTrigger.RMachine 2) :
    (binaryEncoding M).enc = encCfg := rfl

/-- **第 4 级（主定理的无条件形式）**：`r = 2` 时 `RTrigger.r_zero_iff_two_zero_enc`
的假设 `BinaryEncoding M` **自动满足**（由 `binaryEncoding M` 提供），因此 0 层判定的
桥在 `r = 2` 时是无条件的： -/
theorem r_zero_iff_two_zero_enc_unconditional (M : RTrigger.RMachine 2)
    (c₀ : RTrigger.RConfig 2) :
    RTrigger.RLeFrom M c₀ 0 ↔
      KappaRelative.KappaLeFrom (binaryEncoding M).machine ((binaryEncoding M).enc c₀) 0 :=
  RTrigger.r_zero_iff_two_zero_enc (binaryEncoding M)

/-- 第 4 级（无条件形式的干净版）：直接以 `toMachine M` 与 `encCfg` 陈述。 -/
theorem r_zero_iff_two_zero_enc_unconditional' (M : RTrigger.RMachine 2)
    (c₀ : RTrigger.RConfig 2) :
    RTrigger.RLeFrom M c₀ 0 ↔
      KappaRelative.KappaLeFrom (toMachine M) (encCfg c₀) 0 :=
  kappa_preserved M c₀ 0

end RTwo
end QC

/-! ## 公理审计：全部主定理只用 Lean 核心公理

`r = 2` 的退化桥不引入任何新公理；`toRMachine` / `pick` 处的经典选择只使用 Lean 核心的
`Classical.choice`。`#print axioms` 输出见下方（`propext`、`Quot.sound`、`Classical.choice`）。 -/

#print axioms QC.RTwo.encSym_decSym
#print axioms QC.RTwo.decSym_encSym
#print axioms QC.RTwo.encTape_decTape
#print axioms QC.RTwo.decTape_encTape
#print axioms QC.RTwo.encCfg_decCfg
#print axioms QC.RTwo.decCfg_encCfg
#print axioms QC.RTwo.encCfg_injective
#print axioms QC.RTwo.decCfg_injective
#print axioms QC.RTwo.encSym_lab_zero_iff
#print axioms QC.RTwo.encSym_lab_one_iff
#print axioms QC.RTwo.toMachine
#print axioms QC.RTwo.toMachine_next_iff
#print axioms QC.RTwo.toRMachine
#print axioms QC.RTwo.toRMachine_next_iff
#print axioms QC.RTwo.toRMachine_next_iff_of_quiet
#print axioms QC.RTwo.toRMachineExact
#print axioms QC.RTwo.toMachine_toRMachineExact_next_iff
#print axioms QC.RTwo.toRMachine_toMachine_next_iff
#print axioms QC.RTwo.no_two_enum_of_three
#print axioms QC.RTwo.threeSuccMachine
#print axioms QC.RTwo.no_faithful_rmachine_of_threeSucc
#print axioms QC.RTwo.runsExact_binary_of_runsExact
#print axioms QC.RTwo.rrunsExact_of_runsExact_binary
#print axioms QC.RTwo.runsExact_of_runsExact_binary
#print axioms QC.RTwo.kappa_preserved
#print axioms QC.RTwo.r2_zero_iff_binary_zero
#print axioms QC.RTwo.binaryEncoding
#print axioms QC.RTwo.r_zero_iff_two_zero_enc_unconditional
#print axioms QC.RTwo.r_zero_iff_two_zero_enc_unconditional'
