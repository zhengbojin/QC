/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.PTime
import QC.LocalMachine
import QC.FiniteTM

/-!
# QC.PTrivial：任意后继关系下框架 P 类的退化（A：现有编码；B：修复编码）

本文件把 `QC.CanonicalSelection.any_function_computable_in_one_step` 所暴露的**模型弱点**
从"函数层"提升到"语言类"层，并给出两条**分开命名、互不混淆**的结论。

## 文件头第一结论（请先读这两条）

**(A) 现有 `Decision.start`（有损编码）下：框架 P 类 = 对 `start` 纤维常值的语言。**
`Decision.encode` 把 `[]` 与 `[false]` 编成同一条带（`Decision.encode_nil_eq_encode_false`），
故 `Decision.start` 不是单射。机检的精确刻画是

```
PTime.InPUniform L            ↔ StartInvariant L
Decision.InP_CBTM L           ↔ StartInvariant L
Decision.InP_CBTMUniform L    ↔ StartInvariant L
```

其中 `StartInvariant L := ∀ w w', Decision.start w = Decision.start w' → (L w ↔ L w')`。
因此现有 P 类：

* **包含不可判定语言**——因为 `Machine.next` 是任意关系，定义机器时可以直接对 `L` 的
  真值做经典分支，不需要 `DecidablePred L`；`all_startInvariant_inPUniform` 没有可判定性
  假设，`getDTrueLang_inPUniform` 给出任意谓词 `A : ℕ → Prop`（可不可判定都行）的拉回
  语言属于 `InPUniform`，而 `exists_undecidable_inPUniform_of_undecidable` 进一步机检：
  **只要存在不可判定语言 `A`，`InPUniform` 类中就存在不可判定语言**（"不可判定语言存在"
  是标准事实，本文件不重新证明停机问题，故该定理以 `¬ Nonempty (DecidablePred A)` 为假设）；
* **不含全部可判定语言**——`{[]}` 可判定但对 `start` 纤维不常值，故不在 `InPUniform`
  （`exists_decidable_not_inPUniform`；它只是已有定理 `Decision.not_InP_CBTM_singleton_nil`
  与 `PTime.inPUniform_to_inP` 的直接推论）。

所以"next 任意 ⇒ P 包含全部可判定语言"在现有编码下**不成立**；准确说法是：
**现有 P 类完全由编码的纤维决定，与复杂度无关**。

**(B) 修复输入编码后（单射 `Local.encode'` / `Local.start'`）：P 类退化为全体语言。**
用现有 `QC.Local` 的单射编码 `Local.encode'`（`Local.encode'_injective`）作为输入层，定义
`InPUniformOn Local.start'`，则对**任意**语言 `L : Word → Prop`（连 `DecidablePred` 都不
需要），都有一台 CBTM 在**一步**内判定 `L`：

```
PTrivialOfInjectiveStart : ∀ L : Word → Prop, InPUniformOn Local.start' L
```

`next` 是关系、可用 `L` 的值直接定义，所以 `next` 的任意性把时间界压到常数 `1`，把语言类
压到 top。修复编码只是**暴露**缺陷；根源是 `Machine.next` 既无局部性也无可计算性约束。

## 完整的诚实边界

1. **原因是 `Machine.next` 无局部性/可计算性约束。** `QC.CBTM.Machine` 的四条公理只约束
   "读到 token 必分支、读到经典符号唯一、只改读写头格位、经典写回经典"，对 `next` 本身
   不作任何可计算性或有限局部性要求。判定机器在 `start w` 一步跳到接受/拒绝格局，正是
   利用了这一自由。
2. **`any_function_computable_in_one_step` 是同一事实的函数版。** `QC.CanonicalSelection`
   已机检：任意 `f : ℕ → ℕ` 都在一步内被某台 CBTM "算出"；本文件的 `decideMachine` /
   `decideMachine'` 是它在语言类层的版本：现有有损编码下 `decideMachine` 只能判定
   `StartInvariant` 语言，修复编码后 `decideMachine'` 一步判定任意语言。
3. **修复方向：限制 `next` 为局部（`QC.Local.LocalMachine`：只依赖有限状态 + 读写头当前
   符号的有限转移表）或可计算（存在编码程序/图灵机）。** 局部机器满足 `Machine` 四公理
   （`Local.LocalMachine.toMachine`），且 `Local.classicalTM_simulation` 机检了"确定性转移
   表 ⇒ 局部机器"；`FiniteTM` 进一步给出局部 CBTM 与真正有限经典图灵机的双向模拟。
4. **局部性单独不够：`LocalMachine` 结构上不能停机。** `LocalMachine.quiet` 要求经典符号上
   **恰有一条**规则，`trig` 要求 token 符号上至少两条规则，故每个 `(状态, 符号)` 的转移表
   非空；在 `QC.FiniteTM` 中机检为 `localMachine_exists_next` 与 `localMachine_never_halted`
   （`Halted` 恒假），`QC.PEquality.localMachine_no_halted` 给出其 `↔ False` 形式。因此修复
   必须**同时**补停机机制：显式停机态/接受态，或部分转移函数（`FiniteTM.ClassicalTM` 的
   `delta : ... → Option ...`，`FiniteTM.halting_iff_no_step` 机检 `停机 ↔ 无后继`）。
   （任务原文说"`LocalMachine.lean` 已机检不能停机"；实际定理位于本工程后续文件
   `QC/FiniteTM.lean`，它建立在本文件的 `QC/LocalMachine.lean` 之上；本文件直接引用
   `FiniteTM.localMachine_never_halted`。）
5. **本文件不否定 mp 的 `P_F ≠ BQP_F`。** `QC.Choice` 的 `bqp_ne_P_F` / `framework_p_neq_bqp`
   是**受限字母表域**（`List F4`、符号对齐串）上的分离；本文件只说明 `PTime.InPUniform` /
   `Decision.InP_CBTM` 在允许任意 `next` 时过宽，不涉及 `P_F` / `BQP_F` 的定义。
6. 本文件只新增 `QC/PTrivial.lean`；**不修改** `lakefile.toml` / `QC.lean` / `Main.lean`，
   不 commit。全文无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；文件末
   `#print axioms` 给出审计。

## 关于任务字面目标的说明（已在文件中机检反驳）

任务原第 3 级要求 `all_decidable_in_PUniform : ∀ L, DecidablePred L → InPUniform L`，
并要求 `¬ ∃ L, DecidablePred L ∧ ¬ InPUniform L`。两者在现有 `Decision.start` 下都**为假**：

* `{[]}` 可判定但不在 `PTime.InPUniform`（`exists_decidable_not_inPUniform`）；
* 因此 `¬ (∀ L, DecidablePred L → PTime.InPUniform L)`（`not_all_decidable_inPUniform`）、
  `¬ (∀ L, DecidablePred L → Decision.InP_CBTM L)`（`not_all_decidable_inP_CBTM`）；
* 任务要求的 `¬∃` 被 `P_degeneracy_warning_fails` 反驳。
* 此外 `∃ L, DecidablePred L ∧ ...` 在 Lean 中是 ill-typed 的（`DecidablePred L : Type` 不是
  `Prop`）；本文件用 `∃ L, Nonempty (DecidablePred L) ∧ ...` 与
  `∃ (L) (_ : DecidablePred L), ...` 两种可写形式给出见证。

最强真版本见 `all_startInvariant_inPUniform`（无 Decidable 假设）、
`all_decidable_startInvariant_inPUniform` 以及精确刻画 `startInvariant_iff_InPUniform` 等。

## 文件结构

* 第 0 节：`StartInvariant`、`start` 纤维的刻画、`{[]}` 的反例、`StartInvariant` 的拉回语言；
* 第 1 节（A）：`acceptSym`/`rejectSym`、`acceptCfg`/`rejectCfg`、`acceptPred`、
  `decideMachine` 及其四公理；`decideMachine_next_raw`（无条件下一步公式）、
  `decideMachine_next`（`StartInvariant` 下任务要求的 iff）、
  `decideMachine_next_iff_iff`（该条件恰为必要）；
* 第 2 节（A）：`decideMachine_time_one`、`one_is_polynomial`、`decideMachine_uniformTime`；
* 第 3 节（A）：`all_startInvariant_inPUniform`、三个精确刻画
  `startInvariant_iff_InPUniform` / `startInvariant_iff_InP_CBTM` /
  `startInvariant_iff_InP_CBTMUniform`、`framework_P_characterization`、
  `PUniform_eq_startInvariant`；`getDTrueLang_inPUniform` 与
  `exists_undecidable_inPUniform_of_undecidable`（含不可判定语言）；
  以及字面目标的机检反驳：`not_all_decidable_inPUniform`、`not_all_decidable_inP_CBTM`、
  `exists_decidable_not_inPUniform`、`P_degeneracy_warning_fails`、`PUniform_not_top`、
  `PUniform_top_iff`、`typeclass_nontrivial`；
* 第 4 节（B）：`UniformTimeOn` / `IsPOnOn` / `DecidesLangOn` / `InPUniformOn`、
  `inPUniformOn_decision_start_iff`、`decideMachine'`、`decideMachine'_next`、
  `all_languages_inPUniformOn_start'`、`PTrivialOfInjectiveStart`、
  `all_decidable_inPUniformOn_start'`、`PUniform_top_on_start'`、`typeclass_trivial_on_start'`、
  `InP_CBTMOn`、`all_languages_inP_CBTMOn_start'`；
* 第 5 节：修复方向（`localMachine_always_has_next` / `localMachine_cannot_halt` /
  `classicalTM_halted_iff_no_step`）与 `framework_P_degenerate` 总结；
* 末尾：`#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace PTrivial

open QC.Decision
open QC.PTime

/-! ## 第 0 节：`start` 纤维与 `StartInvariant` -/

/-- `StartInvariant L`：语言 `L` 在初始格局 `Decision.start` 的每个纤维上常值。

即：若两个输入词编码出同一个初始格局（等价地同一条输入带），则它们对 `L` 的真值相同。
本文件将机检：在现有（有损）编码下，`PTime.InPUniform` / `Decision.InP_CBTM` /
`Decision.InP_CBTMUniform` 恰好就是这些语言。 -/
def StartInvariant (L : Word → Prop) : Prop :=
  ∀ w w' : Word, Decision.start w = Decision.start w' → (L w ↔ L w')

/-- `start w = start w'` 当且仅当输入带编码相等（读写头位置与控制状态都是常数）。 -/
theorem start_eq_iff_encode (w w' : Word) :
    Decision.start w = Decision.start w' ↔ Decision.encode w = Decision.encode w' := by
  constructor
  · intro h
    exact congrArg Config.tape h
  · intro h
    exact CBTMPoly.config_ext h rfl rfl

/-- `StartInvariant` 的带编码版本：只依赖 `Decision.encode` 的纤维。 -/
theorem startInvariant_iff_encode (L : Word → Prop) :
    StartInvariant L ↔
      ∀ w w' : Word, Decision.encode w = Decision.encode w' → (L w ↔ L w') := by
  constructor
  · intro h w w' he
    exact h w w' ((start_eq_iff_encode w w').mpr he)
  · intro h w w' hs
    exact h w w' ((start_eq_iff_encode w w').mp hs)

/-- 常值语言是 `StartInvariant`（最简单的正例）。 -/
theorem startInvariant_const (P : Prop) : StartInvariant (fun _ : Word => P) :=
  fun _ _ _ => Iff.rfl

/-- **`{[]}` 不是 `StartInvariant`**：`start [] = start [false]`，但 `[] = []` 而
`[false] ≠ []`。这是"现有 P 类不含全部可判定语言"的根源。 -/
theorem not_startInvariant_singleton_nil :
    ¬ StartInvariant (fun w : Word => w = []) := by
  intro h
  have hs : Decision.start ([] : Word) = Decision.start ([false] : Word) :=
    Decision.start_nil_eq_start_false
  have hiff := h [] [false] hs
  have hfalse : ([false] : Word) = [] := hiff.mp rfl
  exact absurd hfalse (by simp)

/-- `getD` 在界内就是 `List.get`。 -/
theorem getD_eq_getElem_of_lt {l : Word} {n : Nat} (h : n < l.length) :
    l.getD n false = l.get ⟨n, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- **`Decision.encode` 的逐位公式**：第 `n` 位就是 `bitSym (w.getD n false)`。 -/
theorem encode_eq_bitSym_getD (w : Word) (n : Nat) :
    Decision.encode w n = Decision.bitSym (w.getD n false) := by
  by_cases h : n < w.length
  · rw [Decision.encode_repr h, getD_eq_getElem_of_lt h]
  · have hge : w.length ≤ n := Nat.le_of_not_lt h
    rw [Decision.encode_blank_after w n hge]
    have hget : w.getD n false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl
    rw [hget]
    rfl

/-- **编码相等 ⇒ 逐位 `getD` 相等**：`Decision.encode` 的纤维恰是"尾部 `false` 填充"
等价类。这是 `StartInvariant` 的逐位刻画。 -/
theorem getD_eq_of_encode_eq {w w' : Word} (h : Decision.encode w = Decision.encode w')
    (n : Nat) : w.getD n false = w'.getD n false := by
  have h1 := congrFun h n
  rw [encode_eq_bitSym_getD w n, encode_eq_bitSym_getD w' n] at h1
  exact Local.bitSym_injective h1

/-- **拉回语言都属于 `StartInvariant`**：对任意 `A : ℕ → Prop`，
`w ↦ ∃ n, A n ∧ w.getD n false = true` 只依赖每个格位上的 `getD` 值，故对 `start` 纤维常值。
这给出大量（可能不可判定的）`StartInvariant` 语言。 -/
theorem getDTrueLang_startInvariant (A : Nat → Prop) :
    StartInvariant (fun w : Word => ∃ n : Nat, A n ∧ w.getD n false = true) := by
  intro w w' hs
  have he : Decision.encode w = Decision.encode w' := (start_eq_iff_encode w w').mp hs
  have hd : ∀ n : Nat, w.getD n false = w'.getD n false :=
    getD_eq_of_encode_eq he
  constructor
  · rintro ⟨n, hAn, htrue⟩
    exact ⟨n, hAn, (hd n).symm.trans htrue⟩
  · rintro ⟨n, hAn, htrue⟩
    exact ⟨n, hAn, (hd n).trans htrue⟩

/-! ## 第 1 节（A）：现有 `Decision.start` 上的一步判定机器 -/

/-- 接受格局在读写头格位写回的符号：实部 `2`、虚部 `false`（投影约束允许）。 -/
def acceptSym : Symbol := ⟨2, false⟩

/-- 拒绝格局在读写头格位写回的符号：实部 `3`、虚部 `false`。 -/
def rejectSym : Symbol := ⟨3, false⟩

theorem acceptSym_im : acceptSym.im = false := rfl

theorem rejectSym_im : rejectSym.im = false := rfl

/-- 接受格局：从 `start w` 一步把读写头格位写成 `acceptSym`、控制状态置为 `1`。 -/
noncomputable def acceptCfg (w : Word) : Config :=
  { tape := Function.update (Decision.encode w) 0 acceptSym, head := 0, state := 1 }

/-- 拒绝格局：从 `start w` 一步把读写头格位写成 `rejectSym`、控制状态置为 `2`。 -/
noncomputable def rejectCfg (w : Word) : Config :=
  { tape := Function.update (Decision.encode w) 0 rejectSym, head := 0, state := 2 }

/-- 接受谓词 `F`：控制状态为 `1`（即到达了接受格局）。 -/
def acceptPred : Config → Prop := fun c => c.state = 1

theorem acceptCfg_state (w : Word) : (acceptCfg w).state = 1 := rfl

theorem rejectCfg_state (w : Word) : (rejectCfg w).state = 2 := rfl

/-- 接受格局与拒绝格局相异（控制状态不同）。 -/
theorem acceptCfg_ne_rejectCfg (w : Word) : acceptCfg w ≠ rejectCfg w := by
  intro h
  have hs : (1 : Nat) = 2 := congrArg Config.state h
  omega

/-- 接受格局读到的符号虚部为 `false`。 -/
theorem acceptCfg_read_im (w : Word) : (Read (acceptCfg w)).im = false := by
  show (Function.update (Decision.encode w) 0 acceptSym 0).im = false
  rw [Function.update_self]
  rfl

/-- 拒绝格局读到的符号虚部为 `false`。 -/
theorem rejectCfg_read_im (w : Word) : (Read (rejectCfg w)).im = false := by
  show (Function.update (Decision.encode w) 0 rejectSym 0).im = false
  rw [Function.update_self]
  rfl

theorem acceptPred_acceptCfg (w : Word) : acceptPred (acceptCfg w) := rfl

theorem not_acceptPred_rejectCfg (w : Word) : ¬ acceptPred (rejectCfg w) := by
  intro h
  have h12 : (2 : Nat) = 1 := h
  omega

/-- **"从带中选一个原像词"**：若当前带是某个输入词的编码，则经典地取一个这样的词；
否则返回 `false`。这是 `next` 可以依赖任意语言 `L` 的入口（`next` 是关系，无需可计算）。 -/
noncomputable def decideWord (L : Word → Prop) [DecidablePred L] (c : Config) : Bool := by
  classical
  exact if h : ∃ w : Word, Decision.encode w = c.tape then
    (if L (Classical.choose h) then true else false)
  else
    false

/-- **一步判定步**：读到虚部 `0` 的格局把读写头格位改写为接受/拒绝符号，控制状态置为
`1`/`2`，读写头不动；其余格位不变（`frame` 自动成立）。 -/
noncomputable def decideStep (L : Word → Prop) [DecidablePred L] (c : Config) : Config :=
  if decideWord L c = true then
    { tape := Function.update c.tape c.head acceptSym, head := c.head, state := 1 }
  else
    { tape := Function.update c.tape c.head rejectSym, head := c.head, state := 2 }

theorem decideStep_tape_of_ne (L : Word → Prop) [DecidablePred L] (c : Config) {n : Nat}
    (hn : n ≠ c.head) : (decideStep L c).tape n = c.tape n := by
  unfold decideStep
  split_ifs with hd
  · exact Function.update_of_ne hn acceptSym c.tape
  · exact Function.update_of_ne hn rejectSym c.tape

theorem decideStep_tape_head_im (L : Word → Prop) [DecidablePred L] (c : Config) :
    ((decideStep L c).tape c.head).im = false := by
  unfold decideStep
  split_ifs with hd
  · show (Function.update c.tape c.head acceptSym c.head).im = false
    rw [Function.update_self]
    rfl
  · show (Function.update c.tape c.head rejectSym c.head).im = false
    rw [Function.update_self]
    rfl

theorem decideStep_state_ne_zero (L : Word → Prop) [DecidablePred L] (c : Config) :
    (decideStep L c).state ≠ 0 := by
  unfold decideStep
  by_cases hd : decideWord L c = true
  · rw [if_pos hd]
    show (1 : Nat) ≠ 0
    decide
  · rw [if_neg hd]
    show (2 : Nat) ≠ 0
    decide

/-- **一步后继关系**：token（虚部 `1`）按 `trigger` 公理分裂为两个相异后继；经典格局
（虚部 `0`、读写头在 `0`、控制状态为 `0`）唯一走到 `decideStep`；其余格局停机。 -/
noncomputable def decideNext (L : Word → Prop) [DecidablePred L] (c c' : Config) : Prop :=
  ((Read c).im = true ∧ (c' = CBTMPoly.advance c 1 ∨ c' = CBTMPoly.advance c 2)) ∨
    ((Read c).im = false ∧ c.head = 0 ∧ c.state = 0 ∧ c' = decideStep L c)

/-- `decideNext` 满足 `trigger` 公理：token 格局的两个后继控制状态分别为 `+1`、`+2`。 -/
theorem decideNext_trigger (L : Word → Prop) [DecidablePred L] (c : Config)
    (h : (Read c).im = true) :
    ∃ c₁ c₂ : Config, decideNext L c c₁ ∧ decideNext L c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨CBTMPoly.advance c 1, CBTMPoly.advance c 2, Or.inl ⟨h, Or.inl rfl⟩,
    Or.inl ⟨h, Or.inr rfl⟩, ?_⟩
  intro heq
  have hstate : c.state + 1 = c.state + 2 := congrArg Config.state heq
  omega

/-- `decideNext` 满足 `quiet` 公理：经典格局至多一个后继（token 分支不可能；经典分支唯一）。 -/
theorem decideNext_quiet (L : Word → Prop) [DecidablePred L] (c : Config)
    (h : (Read c).im = false) :
    ∀ c₁ c₂ : Config, decideNext L c c₁ → decideNext L c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  rcases h₁ with ⟨ht, _⟩ | ⟨_, _, _, hc₁⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  rcases h₂ with ⟨ht, _⟩ | ⟨_, _, _, hc₂⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  exact hc₁.trans hc₂.symm

/-- `decideNext` 满足 `frame` 公理：只有读写头格位可能改变。 -/
theorem decideNext_frame (L : Word → Prop) [DecidablePred L] {c c' : Config}
    (h : decideNext L c c') {n : Nat} (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨_, _, _, rfl⟩
  · rfl
  · rfl
  · exact decideStep_tape_of_ne L c hn

/-- `decideNext` 满足 `project` 公理：经典格局上写回的符号虚部为零。 -/
theorem decideNext_project (L : Word → Prop) [DecidablePred L] {c c' : Config}
    (h : decideNext L c c') (him : (Read c).im = false) :
    (c'.tape c.head).im = false := by
  rcases h with ⟨ht, _⟩ | ⟨_, _, _, rfl⟩
  · rw [him] at ht
    exact absurd ht (by decide)
  · exact decideStep_tape_head_im L c

/-- 经典且控制状态非零的格局必停机：token 分支要求读到虚部 `true`，经典分支要求
控制状态为 `0`。接受/拒绝格局（状态 `1`/`2`）因此都是停机格局。 -/
theorem decideNext_halted_of {L : Word → Prop} [DecidablePred L] {c : Config}
    (him : (Read c).im = false) (hs : c.state ≠ 0) :
    ∀ c' : Config, ¬ decideNext L c c' := by
  intro c' h
  rcases h with ⟨ht, _⟩ | ⟨_, _, hs0, _⟩
  · rw [him] at ht
    exact absurd ht (by decide)
  · exact hs hs0

/-- **第 1 级主构造（A）**：给定可判定语言 `L`，构造一台 CBTM：从 `start w` 一步跳到
接受/拒绝格局。四公理全部由上面的引理给出。 -/
noncomputable def decideMachine (L : Word → Prop) [DecidablePred L] : Machine where
  next := decideNext L
  trigger := decideNext_trigger L
  quiet := decideNext_quiet L
  frame := fun _ _ h _ hn => decideNext_frame L h hn
  project := fun _ _ h him => decideNext_project L h him

/-- `decideMachine` 的后继关系就是 `decideNext`（定义展开）。 -/
theorem decideMachine_next_eq (L : Word → Prop) [DecidablePred L] :
    (decideMachine L).next = decideNext L := rfl

/-- **`decideWord` 在 `start w` 上的真值**（`L` 为 `StartInvariant` 时）：
`decideWord L (start w) = true ↔ L w`。虽然 `next` 选的是纤维里某个原像词，
`StartInvariant` 保证它与 `w` 对 `L` 真值相同。 -/
theorem decideWord_start_iff {L : Word → Prop} [DecidablePred L] {w : Word}
    (hL : StartInvariant L) :
    decideWord L (Decision.start w) = true ↔ L w := by
  have hex : ∃ w' : Word, Decision.encode w' = (Decision.start w).tape := ⟨w, rfl⟩
  have hdef : decideWord L (Decision.start w) =
      (if L (Classical.choose hex) then true else false) := by
    unfold decideWord
    rw [dif_pos hex]
  rw [hdef]
  have hchoose : Decision.encode (Classical.choose hex) = Decision.encode w :=
    Classical.choose_spec hex
  have hstart : Decision.start (Classical.choose hex) = Decision.start w :=
    (start_eq_iff_encode _ _).mpr hchoose
  have hiff : L (Classical.choose hex) ↔ L w := hL _ _ hstart
  by_cases hw : L w
  · have hc : L (Classical.choose hex) := hiff.mpr hw
    rw [if_pos hc]
    simp [hw]
  · have hc : ¬ L (Classical.choose hex) := fun h => hw (hiff.mp h)
    rw [if_neg hc]
    simp [hw]

/-- `decideStep` 在 `start w` 上正是"按 `decideWord` 选接受或拒绝格局"。 -/
theorem decideStep_start_eq_ite (L : Word → Prop) [DecidablePred L] (w : Word) :
    decideStep L (Decision.start w) =
      (if decideWord L (Decision.start w) = true then acceptCfg w else rejectCfg w) := by
  unfold decideStep
  by_cases hd : decideWord L (Decision.start w) = true
  · rw [if_pos hd, if_pos hd]
    rfl
  · rw [if_neg hd, if_neg hd]
    rfl

/-- **无条件下一步公式**：从 `start w` 出发，唯一后继是"按 `decideWord L (start w)` 选出的
接受/拒绝格局"。这里 `decideWord` 是纤维中经典选出的原像词上的 `L` 值。 -/
theorem decideMachine_next_raw (L : Word → Prop) [DecidablePred L] (w : Word) (c : Config) :
    (decideMachine L).next (Decision.start w) c ↔
      c = (if decideWord L (Decision.start w) = true then acceptCfg w else rejectCfg w) := by
  change decideNext L (Decision.start w) c ↔ _
  constructor
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨_, _, _, hc⟩
    · rw [Decision.start_read_im_false w] at ht
      exact absurd ht (by decide)
    · rw [decideStep_start_eq_ite] at hc
      exact hc
  · intro h
    refine Or.inr ⟨Decision.start_read_im_false w, rfl, rfl, ?_⟩
    rw [decideStep_start_eq_ite]
    exact h

/-- **无 `if` 的一步公式**：从 `start w` 一步到达的唯一格局由 `decideWord` 的真值直接给出
（`next` 是关系，可按 `L` 的值定义；公式右端不含 `Decidable` 实例）。 -/
theorem decideMachine_next_or (L : Word → Prop) [DecidablePred L] (w : Word) (c : Config) :
    (decideMachine L).next (Decision.start w) c ↔
      (decideWord L (Decision.start w) = true ∧ c = acceptCfg w) ∨
        (decideWord L (Decision.start w) = false ∧ c = rejectCfg w) := by
  rw [decideMachine_next_raw]
  by_cases hd : decideWord L (Decision.start w) = true
  · rw [if_pos hd]
    simp [hd]
  · rw [if_neg hd]
    simp [hd]

/-- **第 1 级（任务要求的 `decideMachine_next`，在 `StartInvariant L` 下）**：
`(decideMachine L).next (start w) c ↔ c = if L w then acceptCfg w else rejectCfg w`。 -/
theorem decideMachine_next (L : Word → Prop) [DecidablePred L] {w : Word}
    (hL : StartInvariant L) (c : Config) :
    (decideMachine L).next (Decision.start w) c ↔
      c = (if L w then acceptCfg w else rejectCfg w) := by
  rw [decideMachine_next_raw]
  have hiff : decideWord L (Decision.start w) = true ↔ L w := decideWord_start_iff hL
  by_cases hw : L w
  · have hd : decideWord L (Decision.start w) = true := hiff.mpr hw
    rw [if_pos hd, if_pos hw]
  · have hd : ¬ decideWord L (Decision.start w) = true := fun h => hw (hiff.mp h)
    rw [if_neg hd, if_neg hw]

/-- 一般引理：两个 if 表达式（分支值相异）相等当且仅当条件等价。 -/
theorem if_eq_iff_of_ne {α : Type} {a b : α} (hne : a ≠ b) {P Q : Prop}
    [Decidable P] [Decidable Q] :
    (if P then a else b) = (if Q then a else b) ↔ (P ↔ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, hne, Ne.symm hne]

/-- **`decideMachine_next` 的 `StartInvariant` 条件恰为必要**（逐词版本）：
任务要求的 iff 对 `w` 成立，当且仅当 `L w ↔ decideWord L (start w) = true`
（即 `L` 在 `start w` 的纤维上取常值）。 -/
theorem decideMachine_next_iff_iff (L : Word → Prop) [DecidablePred L] (w : Word) :
    (∀ c : Config, (decideMachine L).next (Decision.start w) c ↔
        c = (if L w then acceptCfg w else rejectCfg w)) ↔
      (L w ↔ decideWord L (Decision.start w) = true) := by
  constructor
  · intro h
    have hpoint : ∀ c : Config,
        (c = (if L w then acceptCfg w else rejectCfg w)) ↔
          (c = (if decideWord L (Decision.start w) = true then acceptCfg w else rejectCfg w)) := by
      intro c
      rw [← h c, decideMachine_next_raw]
    have heq : (if L w then acceptCfg w else rejectCfg w) =
        (if decideWord L (Decision.start w) = true then acceptCfg w else rejectCfg w) :=
      (hpoint (if L w then acceptCfg w else rejectCfg w)).mp rfl
    exact (if_eq_iff_of_ne (P := L w) (Q := decideWord L (Decision.start w) = true)
      (acceptCfg_ne_rejectCfg w)).mp heq
  · intro hiff c
    rw [decideMachine_next_raw]
    have heq : (if decideWord L (Decision.start w) = true then acceptCfg w else rejectCfg w) =
        (if L w then acceptCfg w else rejectCfg w) :=
      (if_eq_iff_of_ne (P := decideWord L (Decision.start w) = true) (Q := L w)
        (acceptCfg_ne_rejectCfg w)).mpr hiff.symm
    rw [heq]

/-- `StartInvariant L` 等价于"每个 `w` 上任务要求的 iff 成立"（把上面逐词版本合起来）。 -/
theorem decideMachine_next_iff_startInvariant (L : Word → Prop) [DecidablePred L] :
    (∀ w : Word, ∀ c : Config, (decideMachine L).next (Decision.start w) c ↔
        c = (if L w then acceptCfg w else rejectCfg w)) ↔ StartInvariant L := by
  constructor
  · intro h w w' hs
    have hw := (decideMachine_next_iff_iff L w).mp (h w)
    have hw' := (decideMachine_next_iff_iff L w').mp (h w')
    have hstart : decideWord L (Decision.start w) = decideWord L (Decision.start w') := by
      rw [hs]
    have hiff : (decideWord L (Decision.start w) = true) ↔
        (decideWord L (Decision.start w') = true) := by
      rw [hstart]
    exact hw.trans (hiff.trans hw'.symm)
  · intro hL w c
    exact decideMachine_next L hL c

/-- 接受格局是停机格局（控制状态 `1 ≠ 0`，读到经典符号）。 -/
theorem decideMachine_halted_acceptCfg (L : Word → Prop) [DecidablePred L] (w : Word) :
    Decision.Halted (decideMachine L) (acceptCfg w) :=
  decideNext_halted_of (L := L) (c := acceptCfg w) (acceptCfg_read_im w)
    (by show (1 : Nat) ≠ 0; decide)

/-- 拒绝格局是停机格局（控制状态 `2 ≠ 0`，读到经典符号）。 -/
theorem decideMachine_halted_rejectCfg (L : Word → Prop) [DecidablePred L] (w : Word) :
    Decision.Halted (decideMachine L) (rejectCfg w) :=
  decideNext_halted_of (L := L) (c := rejectCfg w) (rejectCfg_read_im w)
    (by show (2 : Nat) ≠ 0; decide)

/-- **接受成立**（`StartInvariant L` 且 `L w`）：从 `start w` 一步到达停机接受格局。 -/
theorem decideMachine_acceptsFrom (L : Word → Prop) [DecidablePred L] {w : Word}
    (hL : StartInvariant L) (hw : L w) :
    Decision.AcceptsFrom (decideMachine L) acceptPred (Decision.start w) := by
  refine ⟨acceptCfg w, ?_, ?_, ?_⟩
  · exact Reach.tail (Reach.refl (Decision.start w))
      ((decideMachine_next L hL (acceptCfg w)).mpr (by rw [if_pos hw]))
  · exact decideMachine_halted_acceptCfg L w
  · exact acceptPred_acceptCfg w

/-- **拒绝成立**（`StartInvariant L` 且 `¬ L w`）：从 `start w` 一步到达停机拒绝格局。 -/
theorem decideMachine_rejectsFrom (L : Word → Prop) [DecidablePred L] {w : Word}
    (hL : StartInvariant L) (hw : ¬ L w) :
    Decision.RejectsFrom (decideMachine L) acceptPred (Decision.start w) := by
  refine ⟨rejectCfg w, ?_, ?_, ?_⟩
  · exact Reach.tail (Reach.refl (Decision.start w))
      ((decideMachine_next L hL (rejectCfg w)).mpr (by rw [if_neg hw]))
  · exact decideMachine_halted_rejectCfg L w
  · exact not_acceptPred_rejectCfg w

/-- `decideMachine` 判定所有 `StartInvariant` 语言：接受 `L`、拒绝补。 -/
theorem decideMachine_decidesLang (L : Word → Prop) [DecidablePred L]
    (hL : StartInvariant L) :
    Decision.DecidesLang (decideMachine L) acceptPred L :=
  ⟨fun w hw => decideMachine_acceptsFrom L hL hw,
    fun w hw => decideMachine_rejectsFrom L hL hw⟩

/-! ## 第 2 节（A）：时间界 = 1 与多项式性 -/

/-- **第 2 级（`decideMachine_time_one`）**：从每个 `start w` 出发，所有 run 长度 ≤ 1。 -/
theorem decideMachine_time_one (L : Word → Prop) [DecidablePred L] (w : Word) :
    CBTMPoly.TimeBoundedFrom (decideMachine L) (Decision.start w) 1 := by
  intro c k hr
  cases hr with
  | refl => exact Nat.zero_le 1
  | step hnext hrest =>
      rcases hnext with ⟨ht, _⟩ | ⟨_, _, _, hc₁⟩
      · rw [Decision.start_read_im_false w] at ht
        exact absurd ht (by decide)
      · rw [decideStep_start_eq_ite] at hc₁
        rw [hc₁] at hrest
        by_cases hd : decideWord L (Decision.start w) = true
        · rw [if_pos hd] at hrest
          cases hrest with
          | refl => omega
          | step hnext2 _ => exact absurd hnext2 (decideMachine_halted_acceptCfg L w _)
        · rw [if_neg hd] at hrest
          cases hrest with
          | refl => omega
          | step hnext2 _ => exact absurd hnext2 (decideMachine_halted_rejectCfg L w _)

/-- **第 2 级（`one_is_polynomial`）**：常函数 `1` 是多项式（`d = 0`, `C = 1`）。 -/
theorem one_is_polynomial : CBTMPoly.IsPolynomial (fun _ : Nat => 1) :=
  CBTMPoly.isPolynomial_const 1

/-- **第 2 级（`decideMachine_uniformTime`）**：`decideMachine L` 有统一时间界 `1`。 -/
theorem decideMachine_uniformTime (L : Word → Prop) [DecidablePred L] :
    PTime.UniformTime (decideMachine L) (fun _ : Nat => 1) :=
  fun w => decideMachine_time_one L w

theorem decideMachine_polyTimeOnInput (L : Word → Prop) [DecidablePred L] (w : Word) :
    CBTMPoly.PolyTimeOnInput (decideMachine L) (Decision.start w) w.length :=
  ⟨fun _ => 1, one_is_polynomial, decideMachine_time_one L w⟩

/-! ## 第 3 节（A）：精确刻画——现有 P 类 = `StartInvariant` 语言 -/

/-- **必要性（机器无关）**：任何判定 `L` 的机器（任意接受谓词 `F`）都迫使 `L` 在 `start`
纤维上常值。因为纤维上同一初始格局是确定性的，接受与拒绝不能同时成立
（`Decision.accepts_rejects_not_both_start`）。 -/
theorem startInvariant_of_decidesLang {M : Machine} {F : Config → Prop} {L : Word → Prop}
    (h : Decision.DecidesLang M F L) : StartInvariant L := by
  intro w w' hs
  constructor
  · intro hw
    by_contra hnw
    have hacc : Decision.AcceptsFrom M F (Decision.start w) := h.1 w hw
    have hrej : Decision.RejectsFrom M F (Decision.start w') := h.2 w' hnw
    rw [hs] at hacc
    exact Decision.accepts_rejects_not_both_start M F w' ⟨hacc, hrej⟩
  · intro hw
    by_contra hnw
    have hacc : Decision.AcceptsFrom M F (Decision.start w') := h.1 w' hw
    have hrej : Decision.RejectsFrom M F (Decision.start w) := h.2 w hnw
    rw [hs] at hrej
    exact Decision.accepts_rejects_not_both_start M F w' ⟨hacc, hrej⟩

theorem startInvariant_of_inPUniform {L : Word → Prop} (h : PTime.InPUniform L) :
    StartInvariant L := by
  obtain ⟨M, F, p, _hp, _hU, _hP, hdec⟩ := h
  exact startInvariant_of_decidesLang hdec

theorem startInvariant_of_inP_CBTM {L : Word → Prop} (h : Decision.InP_CBTM L) :
    StartInvariant L := by
  obtain ⟨M, F, _hp, hdec⟩ := h
  exact startInvariant_of_decidesLang hdec

theorem startInvariant_of_inP_CBTMUniform {L : Word → Prop}
    (h : Decision.InP_CBTMUniform L) : StartInvariant L := by
  obtain ⟨M, F, _hp, hdec⟩ := h
  exact startInvariant_of_decidesLang hdec

/-- **充分性（`all_startInvariant_inPUniform`，无 `DecidablePred` 假设）**：每个
`StartInvariant` 语言都在 `PTime.InPUniform` 中。构造是 `decideMachine` + 常数时间界 `1`；
因为 `next` 是任意关系，定义机器时用经典逻辑对 `L` 的真值分支即可，**不需要 `L` 可判定**。 -/
theorem all_startInvariant_inPUniform (L : Word → Prop) (hL : StartInvariant L) :
    PTime.InPUniform L := by
  classical
  refine ⟨decideMachine L, acceptPred, fun _ : Nat => 1, one_is_polynomial,
    fun w => decideMachine_time_one L w, fun w => ?_, decideMachine_decidesLang L hL⟩
  exact ⟨⟨fun _ => 1, one_is_polynomial, decideMachine_time_one L w⟩,
    Decision.deterministicFrom_start (decideMachine L) w⟩

/-! ### 现有 P 类包含不可判定语言（无条件 + 条件形式） -/

/-- 只在第 `u` 位为 `true` 的输入词：`[false, …, false, true]`（长度为 `u + 1`）。 -/
def singleTrueWord (u : Nat) : Word := List.replicate u false ++ [true]

/-- `singleTrueWord u` 的第 `n` 位为 `true` 当且仅当 `n = u`。 -/
theorem getD_singleTrueWord (u n : Nat) :
    (singleTrueWord u).getD n false = true ↔ n = u := by
  unfold singleTrueWord
  by_cases hlt : n < u
  · have hlen : n < (List.replicate u false ++ [true]).length := by
      simp
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    have hget : (List.replicate u false ++ [true])[n] = false := by
      rw [List.getElem_append_left (by simpa using hlt)]
      simp
    rw [hget]
    simp [Nat.ne_of_lt hlt]
  · by_cases heq : n = u
    · subst n
      have hlen : u < (List.replicate u false ++ [true]).length := by simp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
      have hget : (List.replicate u false ++ [true])[u] = true := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hget]
      simp
    · have hgt : u < n := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
      have hnone : (List.replicate u false ++ [true]).length ≤ n := by
        simp
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hnone]
      simp [heq]

/-- 任意谓词 `A : ℕ → Prop` 的 `getD`-拉回语言都在现有 `InPUniform` 中：**不需要 `A`
可判定**（机器 `next` 可直接用 `A` 的真值定义）。 -/
theorem getDTrueLang_inPUniform (A : Nat → Prop) :
    PTime.InPUniform (fun w : Word => ∃ n : Nat, A n ∧ w.getD n false = true) :=
  all_startInvariant_inPUniform _ (getDTrueLang_startInvariant A)

/-- `getD`-拉回语言在 `singleTrueWord u` 上的真值恰是 `A u`，故若 `A` 不可判定，该拉回
语言也不可判定。 -/
theorem getDTrueLang_singleTrueWord (A : Nat → Prop) (u : Nat) :
    (∃ n : Nat, A n ∧ (singleTrueWord u).getD n false = true) ↔ A u := by
  constructor
  · rintro ⟨n, hAn, htrue⟩
    rw [getD_singleTrueWord u n] at htrue
    subst htrue
    exact hAn
  · intro hAu
    exact ⟨u, hAu, (getD_singleTrueWord u u).mpr rfl⟩

/-- **若存在不可判定语言，则现有 `PTime.InPUniform` 类中存在不可判定语言**：这正面机检了
"`next` 任意 ⇒ P 类包含不可判定语言"（与 `all_startInvariant_inPUniform` 的无条件形式
一致，这里把"不可判定"显式写出）。该定理不依赖 `A` 的可判定性，也不依赖于编码有损性。 -/
theorem exists_undecidable_inPUniform_of_undecidable (A : Nat → Prop)
    (hA : ¬ Nonempty (DecidablePred A)) :
    ∃ L : Word → Prop, PTime.InPUniform L ∧ ¬ Nonempty (DecidablePred L) := by
  refine ⟨fun w : Word => ∃ n : Nat, A n ∧ w.getD n false = true,
    getDTrueLang_inPUniform A, ?_⟩
  intro hL
  apply hA
  obtain ⟨hdec⟩ := hL
  refine ⟨fun u => ?_⟩
  have hiff := getDTrueLang_singleTrueWord A u
  exact @decidable_of_iff (A u)
    (∃ n : Nat, A n ∧ (singleTrueWord u).getD n false = true) hiff (hdec (singleTrueWord u))

/-- **`StartInvariant` 语言都在旧类 `Decision.InP_CBTM` 中**（无 `DecidablePred` 假设）。 -/
theorem all_startInvariant_inP_CBTM (L : Word → Prop) (hL : StartInvariant L) :
    Decision.InP_CBTM L := by
  classical
  refine ⟨decideMachine L, acceptPred, ?_, decideMachine_decidesLang L hL⟩
  intro n
  refine ⟨⟨fun _ : Nat => 1, one_is_polynomial, ?_⟩,
    Decision.deterministicFrom_start (decideMachine L) _⟩
  exact decideMachine_time_one L (List.replicate n false)

/-- **`StartInvariant` 语言都在 `Decision.InP_CBTMUniform` 中**（无 `DecidablePred` 假设）。 -/
theorem all_startInvariant_inP_CBTMUniform (L : Word → Prop) (hL : StartInvariant L) :
    Decision.InP_CBTMUniform L := by
  classical
  refine ⟨decideMachine L, acceptPred, ?_, decideMachine_decidesLang L hL⟩
  intro w
  exact ⟨⟨fun _ : Nat => 1, one_is_polynomial, decideMachine_time_one L w⟩,
    Decision.deterministicFrom_start (decideMachine L) w⟩

/-- **第 3 级（精确刻画，主定理之一）**：`PTime.InPUniform L ↔ StartInvariant L`。 -/
theorem startInvariant_iff_InPUniform (L : Word → Prop) :
    PTime.InPUniform L ↔ StartInvariant L :=
  ⟨startInvariant_of_inPUniform, all_startInvariant_inPUniform L⟩

/-- **A 版 `InP_CBTM` 精确刻画**：`Decision.InP_CBTM L ↔ StartInvariant L`。 -/
theorem startInvariant_iff_InP_CBTM (L : Word → Prop) :
    Decision.InP_CBTM L ↔ StartInvariant L :=
  ⟨startInvariant_of_inP_CBTM, all_startInvariant_inP_CBTM L⟩

/-- **A 版 `InP_CBTMUniform` 精确刻画**：`Decision.InP_CBTMUniform L ↔ StartInvariant L`。 -/
theorem startInvariant_iff_InP_CBTMUniform (L : Word → Prop) :
    Decision.InP_CBTMUniform L ↔ StartInvariant L :=
  ⟨startInvariant_of_inP_CBTMUniform, all_startInvariant_inP_CBTMUniform L⟩

/-- **A 总结（`framework_P_characterization`）**：现有编码下三个 P 类定义全都恰好等于
`StartInvariant` 语言类。 -/
theorem framework_P_characterization :
    (∀ L : Word → Prop, PTime.InPUniform L ↔ StartInvariant L) ∧
      (∀ L : Word → Prop, Decision.InP_CBTM L ↔ StartInvariant L) ∧
        (∀ L : Word → Prop, Decision.InP_CBTMUniform L ↔ StartInvariant L) :=
  ⟨startInvariant_iff_InPUniform, startInvariant_iff_InP_CBTM,
    startInvariant_iff_InP_CBTMUniform⟩

/-- 语言类层面的等式：`PTime.InPUniform` 作为谓词**就是** `StartInvariant`。 -/
theorem PUniform_eq_startInvariant :
    PTime.InPUniform = (fun L : Word → Prop => StartInvariant L) := by
  funext L
  exact propext (startInvariant_iff_InPUniform L)

/-- "全部可判定语言都在 P" 的**最强真版本**：可判定且 `StartInvariant` 的语言都在 P。 -/
theorem all_decidable_startInvariant_inPUniform (L : Word → Prop) [DecidablePred L]
    (hL : StartInvariant L) : PTime.InPUniform L :=
  all_startInvariant_inPUniform L hL

/-! ### 字面目标的机检反驳 -/

/-- **`{[]}` 是 `StartInvariant` 的反例，从而不在现有 P 类中**（直接引用已有反例
`Decision.not_InP_CBTM_singleton_nil` 与 `PTime.inPUniform_to_inP`）。 -/
theorem not_inPUniform_singleton_nil :
    ¬ PTime.InPUniform (fun w : Word => w = []) := by
  intro h
  exact Decision.not_InP_CBTM_singleton_nil (PTime.inPUniform_to_inP h)

/-- **任务字面陈述 `all_decidable_in_PUniform` 为假**：
`¬ (∀ L, DecidablePred L → PTime.InPUniform L)`，见证 `{[]}`。 -/
theorem not_all_decidable_inPUniform :
    ¬ (∀ L : Word → Prop, DecidablePred L → PTime.InPUniform L) := by
  intro hall
  classical
  exact not_inPUniform_singleton_nil (hall (fun w : Word => w = []) inferInstance)

/-- **任务字面陈述 `all_decidable_in_P_CBTM` 为假**：
`¬ (∀ L, DecidablePred L → Decision.InP_CBTM L)`，见证 `{[]}`。 -/
theorem not_all_decidable_inP_CBTM :
    ¬ (∀ L : Word → Prop, DecidablePred L → Decision.InP_CBTM L) := by
  intro hall
  classical
  exact Decision.not_InP_CBTM_singleton_nil (hall (fun w : Word => w = []) inferInstance)

/-- **"存在可判定但不在 P 的语言"**（`Nonempty` 形式）：见证 `{[]}`。 -/
theorem exists_decidable_not_inPUniform :
    ∃ L : Word → Prop, Nonempty (DecidablePred L) ∧ ¬ PTime.InPUniform L := by
  refine ⟨fun w : Word => w = [], ?_, ?_⟩
  · classical
    exact ⟨inferInstance⟩
  · exact not_inPUniform_singleton_nil

/-- **"存在可判定但不在 P 的语言"**（`∃ (_ : DecidablePred L)` 形式）：见证 `{[]}`。
（题面字面的 `∃ L, DecidablePred L ∧ ...` 在 Lean 中 ill-typed：`DecidablePred L : Type`。） -/
theorem exists_decidable_not_inPUniform_ex :
    ∃ (L : Word → Prop) (_ : DecidablePred L), ¬ PTime.InPUniform L := by
  classical
  refine ⟨fun w : Word => w = [], inferInstance, ?_⟩
  exact not_inPUniform_singleton_nil

/-- **任务原要求的 `P_degeneracy_warning`（"不存在可判定但不在 P 的语言"）被反驳**。
其否定是 `∃ L, Nonempty (DecidablePred L) ∧ ¬ InPUniform L`，见证 `{[]}`。 -/
theorem P_degeneracy_warning_fails :
    ¬ (¬ ∃ L : Word → Prop, Nonempty (DecidablePred L) ∧ ¬ PTime.InPUniform L) := by
  intro h
  exact h exists_decidable_not_inPUniform

/-- 任务原要求的"`InPUniform` 的补集为空 / 类型类平凡"为假。 -/
theorem typeclass_trivial_fails :
    ¬ (∀ L : Word → Prop, DecidablePred L → PTime.InPUniform L) :=
  not_all_decidable_inPUniform

/-- 现有 P 类不是 top（`Set.univ`）：`{[]}` 不在其中。 -/
theorem PUniform_not_top : ¬ (∀ L : Word → Prop, PTime.InPUniform L) := by
  intro h
  exact not_inPUniform_singleton_nil (h (fun w : Word => w = []))

/-- 现有 P 类是 top（全体语言）当且仅当所有语言都 `StartInvariant`；后者为假
（`PUniform_not_top`）。这把任务原目标的 `PUniform_top` 精确化为一个**假的**条件句。 -/
theorem PUniform_top_iff :
    (∀ L : Word → Prop, PTime.InPUniform L) ↔
      (∀ L : Word → Prop, StartInvariant L) := by
  constructor
  · intro h L
    exact (startInvariant_iff_InPUniform L).mp (h L)
  · intro h L
    exact (startInvariant_iff_InPUniform L).mpr (h L)

/-- 现有 `InPUniform` 的补集非空（"类型类不平凡"的正面形式）：`{[]}` 可判定但不在 P。 -/
theorem typeclass_nontrivial :
    ∃ L : Word → Prop, Nonempty (DecidablePred L) ∧ ¬ PTime.InPUniform L :=
  exists_decidable_not_inPUniform

/-- 在 `StartInvariant` 语言类上的"全部可判定"最强版本（`InP_CBTM` 形式）。 -/
theorem all_decidable_startInvariant_inP_CBTM (L : Word → Prop) [DecidablePred L]
    (hL : StartInvariant L) : Decision.InP_CBTM L :=
  all_startInvariant_inP_CBTM L hL

/-! ## 第 4 节（B）：修复编码——`Local.start'` 上的一步判定与 P 退化为全体语言 -/

/-- 修复编码版接受格局。 -/
noncomputable def acceptCfg' (w : Word) : Config :=
  { tape := Function.update (Local.encode' w) 0 acceptSym, head := 0, state := 1 }

/-- 修复编码版拒绝格局。 -/
noncomputable def rejectCfg' (w : Word) : Config :=
  { tape := Function.update (Local.encode' w) 0 rejectSym, head := 0, state := 2 }

/-- `Local.start'` 是单射：它由单射编码 `Local.encode'` 与常数的读写头/控制状态组成。 -/
theorem start'_injective : Function.Injective (fun w : Word => Local.start' w) := by
  intro w w' h
  have ht : Local.encode' w = Local.encode' w' := congrArg Config.tape h
  exact Local.encode'_injective ht

theorem start'_eq_iff (w w' : Word) : Local.start' w = Local.start' w' ↔ w = w' :=
  ⟨fun h => start'_injective h, fun h => by rw [h]⟩

/-- 修复编码的初始格局读到经典符号。 -/
theorem start'_read_im_false (w : Word) : (Read (Local.start' w)).im = false :=
  Local.encode'_im_false w 0

/-- 修复编码的初始带全经典。 -/
theorem start'_noImag (w : Word) : NoImag (Local.start' w).tape :=
  fun n => Local.encode'_im_false w n

/-- **修复编码上任何机器自动确定**：初始带全经典，投影约束沿运行保持。 -/
theorem deterministicFrom_start' (M : Machine) (w : Word) :
    CBTMPoly.DeterministicFrom M (Local.start' w) := by
  intro c hrc c₁ c₂ h₁ h₂
  exact M.quiet c (M.noImag_reach hrc (start'_noImag w) c.head) c₁ c₂ h₁ h₂

theorem acceptCfg'_read_im (w : Word) : (Read (acceptCfg' w)).im = false := by
  show (Function.update (Local.encode' w) 0 acceptSym 0).im = false
  rw [Function.update_self]
  rfl

theorem rejectCfg'_read_im (w : Word) : (Read (rejectCfg' w)).im = false := by
  show (Function.update (Local.encode' w) 0 rejectSym 0).im = false
  rw [Function.update_self]
  rfl

theorem acceptCfg'_state (w : Word) : (acceptCfg' w).state = 1 := rfl

theorem rejectCfg'_state (w : Word) : (rejectCfg' w).state = 2 := rfl

theorem acceptCfg'_ne_rejectCfg' (w : Word) : acceptCfg' w ≠ rejectCfg' w := by
  intro h
  have hs : (1 : Nat) = 2 := congrArg Config.state h
  omega

theorem acceptPred_acceptCfg' (w : Word) : acceptPred (acceptCfg' w) := rfl

theorem not_acceptPred_rejectCfg' (w : Word) : ¬ acceptPred (rejectCfg' w) := by
  intro h
  have h12 : (2 : Nat) = 1 := h
  omega

/-- 修复编码版的一步后继关系：token 格局分裂为两个后继；若 `c = Local.start' w`，
则唯一跳到按 `L w` 选出的接受/拒绝格局；其余格局停机。

与 A 版不同，这里**不需要**从带中选原像词——`Local.start'` 本身是单射，`w` 由 `c` 唯一确定。 -/
noncomputable def decideNext' (L : Word → Prop) [DecidablePred L] (c c' : Config) : Prop :=
  ((Read c).im = true ∧ (c' = CBTMPoly.advance c 1 ∨ c' = CBTMPoly.advance c 2)) ∨
    (∃ w : Word, c = Local.start' w ∧
      c' = (if L w then acceptCfg' w else rejectCfg' w))

theorem decideNext'_trigger (L : Word → Prop) [DecidablePred L] (c : Config)
    (h : (Read c).im = true) :
    ∃ c₁ c₂ : Config, decideNext' L c c₁ ∧ decideNext' L c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨CBTMPoly.advance c 1, CBTMPoly.advance c 2, Or.inl ⟨h, Or.inl rfl⟩,
    Or.inl ⟨h, Or.inr rfl⟩, ?_⟩
  intro heq
  have hstate : c.state + 1 = c.state + 2 := congrArg Config.state heq
  omega

theorem decideNext'_quiet (L : Word → Prop) [DecidablePred L] (c : Config)
    (h : (Read c).im = false) :
    ∀ c₁ c₂ : Config, decideNext' L c c₁ → decideNext' L c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  rcases h₁ with ⟨ht, _⟩ | ⟨w₁, hc₁, hstep₁⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  rcases h₂ with ⟨ht, _⟩ | ⟨w₂, hc₂, hstep₂⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  have hw : w₁ = w₂ := start'_injective (hc₁.symm.trans hc₂)
  subst hw
  exact hstep₁.trans hstep₂.symm

theorem decideNext'_frame (L : Word → Prop) [DecidablePred L] {c c' : Config}
    (h : decideNext' L c c') {n : Nat} (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨w, rfl, hstep⟩
  · rfl
  · rfl
  · rw [hstep]
    by_cases hw : L w
    · rw [if_pos hw]
      show (Function.update (Local.encode' w) 0 acceptSym) n = (Local.encode' w) n
      exact Function.update_of_ne hn acceptSym (Local.encode' w)
    · rw [if_neg hw]
      show (Function.update (Local.encode' w) 0 rejectSym) n = (Local.encode' w) n
      exact Function.update_of_ne hn rejectSym (Local.encode' w)

theorem decideNext'_project (L : Word → Prop) [DecidablePred L] {c c' : Config}
    (h : decideNext' L c c') (him : (Read c).im = false) :
    (c'.tape c.head).im = false := by
  rcases h with ⟨ht, _⟩ | ⟨w, rfl, hstep⟩
  · rw [him] at ht
    exact absurd ht (by decide)
  · rw [hstep]
    by_cases hw : L w
    · rw [if_pos hw]
      change (Function.update (Local.encode' w) 0 acceptSym 0).im = false
      rw [Function.update_self]
      rfl
    · rw [if_neg hw]
      change (Function.update (Local.encode' w) 0 rejectSym 0).im = false
      rw [Function.update_self]
      rfl

/-- 修复编码版且控制状态非零的经典格局必停机。 -/
theorem decideNext'_halted_of {L : Word → Prop} [DecidablePred L] {c : Config}
    (him : (Read c).im = false) (hs : c.state ≠ 0) :
    ∀ c' : Config, ¬ decideNext' L c c' := by
  intro c' h
  rcases h with ⟨ht, _⟩ | ⟨w, hc, _⟩
  · rw [him] at ht
    exact absurd ht (by decide)
  · have hstate : c.state = 0 := by
      rw [hc]
      rfl
    exact hs hstate

/-- **第 4 级（B 的主构造 `decideMachine'`）**：修复编码上一步判定**任意**语言的 CBTM。 -/
noncomputable def decideMachine' (L : Word → Prop) [DecidablePred L] : Machine where
  next := decideNext' L
  trigger := decideNext'_trigger L
  quiet := decideNext'_quiet L
  frame := fun _ _ h _ hn => decideNext'_frame L h hn
  project := fun _ _ h him => decideNext'_project L h him

theorem decideMachine'_next_eq (L : Word → Prop) [DecidablePred L] :
    (decideMachine' L).next = decideNext' L := rfl

/-- **第 4 级（B 的一步公式，无条件）**：对任意 `L`（只需可判定性以写 if；经典逻辑下任意
`L` 均可），从 `Local.start' w` 一步到按 `L w` 选出的接受/拒绝格局，且是唯一后继。 -/
theorem decideMachine'_next (L : Word → Prop) [DecidablePred L] (w : Word) (c : Config) :
    (decideMachine' L).next (Local.start' w) c ↔
      c = (if L w then acceptCfg' w else rejectCfg' w) := by
  change decideNext' L (Local.start' w) c ↔ _
  constructor
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨w', hcw, hstep⟩
    · rw [start'_read_im_false w] at ht
      exact absurd ht (by decide)
    · have hw : w = w' := start'_injective hcw
      subst hw
      exact hstep
  · intro h
    exact Or.inr ⟨w, rfl, h⟩

/-- **B 版无 `if` 的一步公式**：后继关系直接按 `L w` 的真值给出，不需要 `Decidable`——
这正面说明 `next` 作为关系的任意性。 -/
theorem decideMachine'_next_or (L : Word → Prop) [DecidablePred L] (w : Word) (c : Config) :
    (decideMachine' L).next (Local.start' w) c ↔
      (L w ∧ c = acceptCfg' w) ∨ (¬ L w ∧ c = rejectCfg' w) := by
  rw [decideMachine'_next]
  by_cases hw : L w <;> simp [hw]

theorem decideMachine'_halted_acceptCfg' (L : Word → Prop) [DecidablePred L] (w : Word) :
    Decision.Halted (decideMachine' L) (acceptCfg' w) :=
  decideNext'_halted_of (L := L) (c := acceptCfg' w) (acceptCfg'_read_im w)
    (by show (1 : Nat) ≠ 0; decide)

theorem decideMachine'_halted_rejectCfg' (L : Word → Prop) [DecidablePred L] (w : Word) :
    Decision.Halted (decideMachine' L) (rejectCfg' w) :=
  decideNext'_halted_of (L := L) (c := rejectCfg' w) (rejectCfg'_read_im w)
    (by show (2 : Nat) ≠ 0; decide)

/-- **第 4 级（B 的时间界 = 1）**：修复编码上的一步机器从每个 `Local.start' w` 出发
所有 run 长度 ≤ 1。 -/
theorem decideMachine'_time_one (L : Word → Prop) [DecidablePred L] (w : Word) :
    CBTMPoly.TimeBoundedFrom (decideMachine' L) (Local.start' w) 1 := by
  intro c k hr
  cases hr with
  | refl => exact Nat.zero_le 1
  | step hnext hrest =>
      rcases hnext with ⟨ht, _⟩ | ⟨w₁, hcw, hstep⟩
      · rw [start'_read_im_false w] at ht
        exact absurd ht (by decide)
      · have hw : w = w₁ := start'_injective hcw
        subst hw
        rw [hstep] at hrest
        by_cases hLw : L w
        · rw [if_pos hLw] at hrest
          cases hrest with
          | refl => omega
          | step hnext2 _ => exact absurd hnext2 (decideMachine'_halted_acceptCfg' L w _)
        · rw [if_neg hLw] at hrest
          cases hrest with
          | refl => omega
          | step hnext2 _ => exact absurd hnext2 (decideMachine'_halted_rejectCfg' L w _)

/-! ### 修复编码的语言类（参数化初始格局映射） -/

/-- 参数化统一时间界：`s : Word → Config` 是初始格局映射。 -/
def UniformTimeOn (s : Word → Config) (M : Machine) (p : Nat → Nat) : Prop :=
  ∀ w : Word, CBTMPoly.TimeBoundedFrom M (s w) (p w.length)

/-- 参数化逐字 P 谓词（`Decision.start` 版本就是 `PTime.IsPOn`）。 -/
def IsPOnOn (s : Word → Config) (M : Machine) (w : Word) : Prop :=
  CBTMPoly.PolyTimeOnInput M (s w) w.length ∧
    CBTMPoly.DeterministicFrom M (s w)

/-- 参数化判定：`M` 与 `F` 在初始格局映射 `s` 上接受 `L`、拒绝补。 -/
def DecidesLangOn (s : Word → Config) (M : Machine) (F : Config → Prop)
    (L : Word → Prop) : Prop :=
  (∀ w : Word, L w → Decision.AcceptsFrom M F (s w)) ∧
    (∀ w : Word, ¬ L w → Decision.RejectsFrom M F (s w))

/-- 参数化 P 类：`s` 上的统一多项式时间判定类。`InPUniformOn Decision.start` 就是
`PTime.InPUniform`；`InPUniformOn Local.start'` 是修复编码后的版本。 -/
def InPUniformOn (s : Word → Config) (L : Word → Prop) : Prop :=
  ∃ (M : Machine) (F : Config → Prop) (p : Nat → Nat),
    CBTMPoly.IsPolynomial p ∧ UniformTimeOn s M p ∧
      (∀ w : Word, IsPOnOn s M w) ∧ DecidesLangOn s M F L

/-- 参数化类在 `Decision.start` 上与已有 `PTime.InPUniform` 完全一致（定义展开）。 -/
theorem inPUniformOn_decision_start_iff (L : Word → Prop) :
    InPUniformOn Decision.start L ↔ PTime.InPUniform L := Iff.rfl

/-- B 版统一时间界（定义在修复编码的 `start'` 上）。 -/
theorem decideMachine'_uniformTime (L : Word → Prop) [DecidablePred L] :
    UniformTimeOn Local.start' (decideMachine' L) (fun _ : Nat => 1) :=
  fun w => decideMachine'_time_one L w

/-- B 版接受成立。 -/
theorem decideMachine'_acceptsFrom (L : Word → Prop) [DecidablePred L] {w : Word} (hw : L w) :
    Decision.AcceptsFrom (decideMachine' L) acceptPred (Local.start' w) := by
  refine ⟨acceptCfg' w, ?_, ?_, ?_⟩
  · exact Reach.tail (Reach.refl (Local.start' w))
      ((decideMachine'_next L w (acceptCfg' w)).mpr (by rw [if_pos hw]))
  · exact decideMachine'_halted_acceptCfg' L w
  · exact acceptPred_acceptCfg' w

/-- B 版拒绝成立。 -/
theorem decideMachine'_rejectsFrom (L : Word → Prop) [DecidablePred L] {w : Word} (hw : ¬ L w) :
    Decision.RejectsFrom (decideMachine' L) acceptPred (Local.start' w) := by
  refine ⟨rejectCfg' w, ?_, ?_, ?_⟩
  · exact Reach.tail (Reach.refl (Local.start' w))
      ((decideMachine'_next L w (rejectCfg' w)).mpr (by rw [if_neg hw]))
  · exact decideMachine'_halted_rejectCfg' L w
  · exact not_acceptPred_rejectCfg' w

/-- B 版：`decideMachine' L` 判定**任意** `L`（不需要 `StartInvariant`）。 -/
theorem decideMachine'_decidesLang (L : Word → Prop) [DecidablePred L] :
    DecidesLangOn Local.start' (decideMachine' L) acceptPred L :=
  ⟨fun _ hw => decideMachine'_acceptsFrom L hw,
    fun _ hw => decideMachine'_rejectsFrom L hw⟩

/-- B 版逐字多项式时间确定性：`decideMachine' L` 在 `Local.start' w` 上一步停机且确定。 -/
theorem decideMachine'_isPOnOn (L : Word → Prop) [DecidablePred L] (w : Word) :
    IsPOnOn Local.start' (decideMachine' L) w :=
  ⟨⟨fun _ : Nat => 1, one_is_polynomial, decideMachine'_time_one L w⟩,
    deterministicFrom_start' (decideMachine' L) w⟩

/-- **第 4 级（B 的类级主定理，无任何可判定性假设）**：对**任意**语言 `L`，
`L` 都在修复编码的 P 类 `InPUniformOn Local.start'` 中。证明用经典逻辑取 `DecidablePred L`，
`next` 是关系，故直接按 `L` 的真值定义后继。 -/
theorem all_languages_inPUniformOn_start' (L : Word → Prop) :
    InPUniformOn Local.start' L := by
  classical
  refine ⟨decideMachine' L, acceptPred, fun _ : Nat => 1, one_is_polynomial,
    fun w => decideMachine'_time_one L w, fun w => decideMachine'_isPOnOn L w,
    decideMachine'_decidesLang L⟩

/-- **第 4 级（B 的主定理 `PTrivialOfInjectiveStart`）**：
`next` 任意 + 单射输入编码 ⇒ 框架 P 类退化为**全体语言**（不只是全部可判定语言）。 -/
theorem PTrivialOfInjectiveStart : ∀ L : Word → Prop, InPUniformOn Local.start' L :=
  all_languages_inPUniformOn_start'

/-- `PTrivialOfInjectiveStart` 的可判定推论（任务原目标"全部可判定语言"的修复编码版本）。 -/
theorem all_decidable_inPUniformOn_start' (L : Word → Prop) [DecidablePred L] :
    InPUniformOn Local.start' L :=
  all_languages_inPUniformOn_start' L

/-- 在修复编码下，`InPUniformOn Local.start'` 的补集为空（类型类在修复编码上确实平凡）。 -/
theorem typeclass_trivial_on_start' :
    ∀ L : Word → Prop, InPUniformOn Local.start' L :=
  PTrivialOfInjectiveStart

/-- 修复编码下的 `PUniform_top`：修复编码 P 类是 top（全体语言）。 -/
theorem PUniform_top_on_start' :
    ∀ L : Word → Prop, InPUniformOn Local.start' L :=
  PTrivialOfInjectiveStart

/-- 修复编码版的 `InP_CBTM` 类比：对一切 `n` 在全零输入（`start' (replicate n false)`）上
多项式时间确定 + 判定一切输入。 -/
def InP_CBTMOn (s : Word → Config) (L : Word → Prop) : Prop :=
  ∃ (M : Machine) (F : Config → Prop),
    (∀ n : Nat, CBTMPoly.IsP_CBTM M (s (List.replicate n false)) n) ∧ DecidesLangOn s M F L

/-- 修复编码版的旧类同样退化到全体语言：`decideMachine' L` 一步判定 `L`，时间界 1 对
一切输入成立，特别地对全零输入成立。 -/
theorem all_languages_inP_CBTMOn_start' (L : Word → Prop) :
    InP_CBTMOn Local.start' L := by
  classical
  refine ⟨decideMachine' L, acceptPred, ?_, decideMachine'_decidesLang L⟩
  intro n
  refine ⟨⟨fun _ : Nat => 1, one_is_polynomial, ?_⟩, deterministicFrom_start' (decideMachine' L) _⟩
  exact decideMachine'_time_one L (List.replicate n false)

/-! ## 第 5 节：修复方向——局部性、可计算性与停机机制 -/

/-- **局部机器总有后继**（引用 `FiniteTM.localMachine_exists_next`）。 -/
theorem localMachine_always_has_next (L : Local.LocalMachine) (c : Config) :
    ∃ c' : Config, Local.next L c c' :=
  FiniteTM.localMachine_exists_next L c

/-- **局部机器结构上不能停机**：`LocalMachine.quiet` 要求经典符号上恰有一条规则，故每个
格局都有后继，`Decision.Halted` 恒假（引用 `FiniteTM.localMachine_never_halted`）。这是修复
方向必须**同时**补停机机制的原因。 -/
theorem localMachine_cannot_halt (L : Local.LocalMachine) (c : Config) :
    ¬ Decision.Halted (Local.LocalMachine.toMachine L) c :=
  FiniteTM.localMachine_never_halted L c

/-- 局部机器的 `Halted` 恒假（`↔ False` 形式）。 -/
theorem localMachine_halted_iff_false (L : Local.LocalMachine) (c : Config) :
    Decision.Halted (Local.LocalMachine.toMachine L) c ↔ False :=
  ⟨fun h => localMachine_cannot_halt L c h, False.elim⟩

/-- **可停机的局部/有限经典图灵机存在**（引用 `FiniteTM.ClassicalTM`）：其转移函数是部分的
（`Option`），`FiniteTM.halting_iff_no_step` 机检"停机 ⇔ 无后继"。这给出了"显式停机机制"
的现成模型：局部性 + 部分转移函数（或以停机态显式标记）。 -/
theorem classicalTM_halted_iff_no_step (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T) :
    FiniteTM.Halting T c ↔ ∀ c' : FiniteTM.Config' T, ¬ FiniteTM.step T c c' :=
  FiniteTM.halting_iff_no_step T c

/-- **第 5 节（诚实总结 `framework_P_degenerate`）**：
(A) 现有有损编码下，P 类 = 对 `start` 纤维常值的语言（与复杂度无关；含不可判定语言、
不含全部可判定语言）；
(B) 修复为单射编码后，P 类 = 全体语言（`next` 任意 + 编码单射 ⇒ 退化到 top）；
(C) 因此"next 任意"是缺陷根源；真正的修复须限制 `next`（局部 / 可计算）并补停机机制。 -/
theorem framework_P_degenerate :
    (∀ L : Word → Prop, PTime.InPUniform L ↔ StartInvariant L) ∧
      (∀ L : Word → Prop, InPUniformOn Local.start' L) ∧
        ¬ (∀ L : Word → Prop, DecidablePred L → PTime.InPUniform L) :=
  ⟨startInvariant_iff_InPUniform, PTrivialOfInjectiveStart, not_all_decidable_inPUniform⟩

/-! ## 公理审计 -/

#print axioms start_eq_iff_encode
#print axioms getD_eq_of_encode_eq
#print axioms getDTrueLang_startInvariant
#print axioms decideNext_trigger
#print axioms decideNext_quiet
#print axioms decideNext_frame
#print axioms decideNext_project
#print axioms decideWord_start_iff
#print axioms decideMachine_next_raw
#print axioms decideMachine_next_or
#print axioms decideMachine_next
#print axioms decideMachine_next_iff_iff
#print axioms decideMachine_next_iff_startInvariant
#print axioms decideMachine_acceptsFrom
#print axioms decideMachine_rejectsFrom
#print axioms decideMachine_decidesLang
#print axioms decideMachine_time_one
#print axioms one_is_polynomial
#print axioms decideMachine_uniformTime
#print axioms all_startInvariant_inPUniform
#print axioms getDTrueLang_inPUniform
#print axioms exists_undecidable_inPUniform_of_undecidable
#print axioms all_startInvariant_inP_CBTM
#print axioms all_startInvariant_inP_CBTMUniform
#print axioms startInvariant_iff_InPUniform
#print axioms startInvariant_iff_InP_CBTM
#print axioms startInvariant_iff_InP_CBTMUniform
#print axioms framework_P_characterization
#print axioms PUniform_eq_startInvariant
#print axioms not_inPUniform_singleton_nil
#print axioms not_all_decidable_inPUniform
#print axioms not_all_decidable_inP_CBTM
#print axioms exists_decidable_not_inPUniform
#print axioms exists_decidable_not_inPUniform_ex
#print axioms P_degeneracy_warning_fails
#print axioms PUniform_not_top
#print axioms PUniform_top_iff
#print axioms typeclass_nontrivial
#print axioms start'_injective
#print axioms decideNext'_trigger
#print axioms decideNext'_quiet
#print axioms decideNext'_frame
#print axioms decideNext'_project
#print axioms decideMachine'_next
#print axioms decideMachine'_next_or
#print axioms decideMachine'_time_one
#print axioms decideMachine'_decidesLang
#print axioms inPUniformOn_decision_start_iff
#print axioms all_languages_inPUniformOn_start'
#print axioms PTrivialOfInjectiveStart
#print axioms PUniform_top_on_start'
#print axioms all_languages_inP_CBTMOn_start'
#print axioms localMachine_always_has_next
#print axioms localMachine_cannot_halt
#print axioms classicalTM_halted_iff_no_step
#print axioms framework_P_degenerate

end PTrivial
end QC
