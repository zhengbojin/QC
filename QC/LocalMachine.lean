/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Decision
import Mathlib.Data.Finset.Card

/-!
# QC：局部 CBTM（转移表）与单射输入编码

本文件在 `QC.CBTM` 公理化的 CBTM 之上补两层结构：

* **局部性**（第 1、2 级）：把抽象的后继关系具体化为一张**有限转移表**
  `delta : Nat → Symbol → Finset Rule`。`LocalMachine` 满足三条局部约束
  `trig` / `quiet` / `proj`，它们恰好保证 `QC.Machine` 的四条公理
  `trigger` / `quiet` / `frame` / `project` 成立，因此每台局部机器都是一台
  CBTM（`LocalMachine.toMachine`）。
* **输入编码修复**（第 3 级）：`QC.Decision.encode` 把 `[]` 与 `[false]` 编码成
  同一条带（`QC.Decision.encode_nil_eq_encode_false`），因此 `InP_CBTM` 甚至
  无法判定 `{[]}`（`QC.Decision.not_InP_CBTM_singleton_nil`）。本文件在输入
  末尾放置**结束标记** `endSym`（实部 `2`，虚部 `false`），得到编码 `encode'`，
  并机检它**单射**（`encode'_injective`），以及显式恢复函数 `decode'` 和
  左逆定理 `decode'_encode'`。
* **经典模拟**（第 4 级）：在经典（虚部恒 `false`）符号上恰有一条规则的局部
  机器，其运行与确定性转移函数一致（`detLocal_to_machine`）；反之任意满足
  投影约束的确定性转移表都可实现为一台局部机器（`classicalTM_simulation`），
  为"框架内 P = 经典 P"的模拟定理铺路。

设计说明
--------
* 本工程其余文件只依赖 Lean 核心库；但本 Lean 版本（v4.32.2）的 `Finset` 位于
  Mathlib 而**不在核心库**，故本文件 import `Mathlib.Data.Finset.Card`。
* 术语：`sym.im = true` 的符号称为 **token** 符号（分支符号），`sym.im = false`
  的符号称为**经典**符号。`trig` 只对 token 符号提出要求，`quiet` / `proj`
  只对经典符号提出要求，这正好对应原文公理只在虚部标记处强制分支。
* 后继关系是关系 `Config → Config → Prop`（与 `QC.CBTM` 一致），
  `LocalMachine.toMachine` 把转移表诱导的关系包装成 `QC.Machine`。
* `Dir := Bool` 用 `abbrev` 而非 `def` 声明，以便 `Bool` 的 `if` / 可判定性实例
  直接作用在 `Dir` 上（两者定义上完全相同）。
-/

set_option autoImplicit false

open QC.Decision

namespace QC
namespace Local

/-! ## 第 1 级：局部机器（有限转移表） -/

/-- 读写头移动方向：`true` 表示右移，`false` 表示左移。 -/
abbrev Dir := Bool

/-- 局部转移表的一行（一条规则）：写回符号、移动方向、下一控制状态。 -/
structure Rule where
  /-- 写回读写头格位的符号 -/
  write : Symbol
  /-- 读写头移动方向 -/
  dir : Dir
  /-- 下一控制状态 -/
  nextState : Nat
  deriving DecidableEq, Repr

/-- 局部性 CBTM：转移表 `delta` 把 `(控制状态, 读到的符号)` 映射到**有限**条规则。

三条约束对应 `QC.Machine` 的语义公理：

* `trig`：读到虚部 `1` 的符号时至少有两条规则（分支必须存在）；
* `quiet`：读到虚部 `0` 的符号时恰有一条规则（确定性）；
* `proj`：经典符号上的确定性步骤写回经典符号（投影约束）。
-/
structure LocalMachine where
  /-- 有限转移表：给定状态与读到的符号，给出所有可能的规则 -/
  delta : Nat → Symbol → Finset Rule
  /-- 公理 2.1（分支触发）：token 符号上至少两条规则 -/
  trig : ∀ s sym, sym.im = true → 2 ≤ (delta s sym).card
  /-- 公理 2.1 的对偶：经典符号上恰一条规则 -/
  quiet : ∀ s sym, sym.im = false → (delta s sym).card = 1
  /-- 公理 2.2（投影约束）：经典符号上的规则写回经典符号 -/
  proj : ∀ s sym r, r ∈ delta s sym → sym.im = false → r.write.im = false

/-- 一步移动后的读写头位置：右移 `h + 1`；左移 `h - 1`。

`Nat` 的减法为截断减法，故在 `0` 处左移保持不动。 -/
def moveHead (h : Nat) (d : Dir) : Nat := if d then h + 1 else h - 1

/-- `moveHead` 左移的计算规则。 -/
theorem moveHead_false (h : Nat) : moveHead h false = h - 1 := rfl

/-- `moveHead` 右移的计算规则。 -/
theorem moveHead_true (h : Nat) : moveHead h true = h + 1 := rfl

/-- 右移与左移后的读写头位置必不相同（`Nat` 加法与截断减法的关键差别）。 -/
theorem moveHead_false_ne_true (h : Nat) : moveHead h false ≠ moveHead h true := by
  rw [moveHead_false, moveHead_true]
  omega

/-- 一步写入后的带：只改读写头所在的格位（`Function.update`）。 -/
def stepTape (c : Config) (r : Rule) : Tape :=
  Function.update c.tape c.head r.write

/-- 规则 `r` 作用于格局 `c` 上得到的唯一候选后继格局。 -/
def stepConfig (c : Config) (r : Rule) : Config :=
  ⟨stepTape c r, moveHead c.head r.dir, r.nextState⟩

/-- 局部机器的**一步后继关系**：存在一条规则把当前格局变成 `c'`。

（展开后即 `∃ r ∈ L.delta c.state (Read c), c' = ⟨stepTape c r, moveHead c.head r.dir, r.nextState⟩`。） -/
def next (L : LocalMachine) (c c' : Config) : Prop :=
  ∃ r ∈ L.delta c.state (Read c), c' = stepConfig c r

/-- 后继关系的展开形式。 -/
theorem next_iff (L : LocalMachine) (c c' : Config) :
    next L c c' ↔ ∃ r ∈ L.delta c.state (Read c), c' = stepConfig c r :=
  Iff.rfl

/-- `stepConfig` 的带就是 `stepTape`。 -/
theorem stepConfig_tape (c : Config) (r : Rule) :
    (stepConfig c r).tape = stepTape c r := rfl

/-- `stepConfig` 的读写头位置由 `moveHead` 给出。 -/
theorem stepConfig_head (c : Config) (r : Rule) :
    (stepConfig c r).head = moveHead c.head r.dir := rfl

/-- `stepConfig` 的控制状态就是规则的 `nextState`。 -/
theorem stepConfig_state (c : Config) (r : Rule) :
    (stepConfig c r).state = r.nextState := rfl

/-- **写入的局部性**：`stepTape` 只改变读写头所在的格位。 -/
theorem stepTape_of_ne (c : Config) (r : Rule) {n : Nat} (h : n ≠ c.head) :
    stepTape c r n = c.tape n := by
  show Function.update c.tape c.head r.write n = c.tape n
  exact Function.update_of_ne h r.write c.tape

/-- 在读写头格位上，`stepTape` 写入规则的 `write`。 -/
theorem stepTape_self (c : Config) (r : Rule) : stepTape c r c.head = r.write := by
  show Function.update c.tape c.head r.write c.head = r.write
  exact Function.update_self c.head r.write c.tape

/-! ## 第 2 级：局部机器满足 CBTM 的四条公理 -/

/-- **两条相异规则给出相异的候选后继格局**。

这是 `trigger` 公理的核心：`stepConfig c ·` 在规则上单射。证明仔细分情形：
两条规则若 `nextState` 不同则格局状态不同；若方向不同则（由 `Nat` 加法/截断减法）
读写头位置不同；若写回符号不同则读写头格位的内容不同。 -/
theorem rule_eq_of_stepConfig_eq (c : Config) {r₁ r₂ : Rule}
    (h : stepConfig c r₁ = stepConfig c r₂) : r₁ = r₂ := by
  have hstate : r₁.nextState = r₂.nextState := by
    have := congrArg Config.state h
    simpa [stepConfig] using this
  have hhead : moveHead c.head r₁.dir = moveHead c.head r₂.dir := by
    have := congrArg Config.head h
    simpa [stepConfig] using this
  have hwrite : r₁.write = r₂.write := by
    have htape : stepTape c r₁ c.head = stepTape c r₂ c.head := by
      have := congrFun (congrArg Config.tape h) c.head
      simpa [stepConfig] using this
    simpa [stepTape_self] using htape
  have hdir : r₁.dir = r₂.dir := by
    cases h₁ : r₁.dir <;> cases h₂ : r₂.dir
    · rfl
    · exfalso
      rw [h₁, h₂, moveHead_false, moveHead_true] at hhead
      omega
    · exfalso
      rw [h₁, h₂, moveHead_false, moveHead_true] at hhead
      omega
    · rfl
  have hcomp : (⟨r₁.write, r₁.dir, r₁.nextState⟩ : Rule) =
      ⟨r₂.write, r₂.dir, r₂.nextState⟩ := by
    rw [Rule.mk.injEq]
    exact ⟨hwrite, hdir, hstate⟩
  exact hcomp

/-- **公理 2.1（分支触发）**：读到 token 符号的格局至少有两个相异后继。 -/
theorem trigger_ax (L : LocalMachine) (c : Config) (h : (Read c).im = true) :
    ∃ c₁ c₂, next L c c₁ ∧ next L c c₂ ∧ c₁ ≠ c₂ := by
  have hcard : 1 < (L.delta c.state (Read c)).card := by
    have := L.trig c.state (Read c) h
    omega
  obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hcard
  refine ⟨stepConfig c r₁, stepConfig c r₂, ⟨r₁, hr₁, rfl⟩, ⟨r₂, hr₂, rfl⟩, ?_⟩
  intro hEq
  exact hne (rule_eq_of_stepConfig_eq c hEq)

/-- **公理 2.1 的对偶（安静步）**：读到经典符号的格局至多一个后继。 -/
theorem quiet_ax (L : LocalMachine) (c : Config) (h : (Read c).im = false) :
    ∀ c₁ c₂, next L c c₁ → next L c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  have huniq : ∀ a ∈ L.delta c.state (Read c), ∀ b ∈ L.delta c.state (Read c), a = b := by
    apply Finset.card_le_one.mp
    have := L.quiet c.state (Read c) h
    omega
  obtain ⟨r₁, hr₁, rfl⟩ := h₁
  obtain ⟨r₂, hr₂, rfl⟩ := h₂
  rw [huniq r₁ hr₁ r₂ hr₂]

/-- **frame 公理**：一步后继只可能改变读写头格位。 -/
theorem frame_ax (L : LocalMachine) (c c' : Config) (hs : next L c c')
    (n : Nat) (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  obtain ⟨r, _, rfl⟩ := hs
  exact stepTape_of_ne c r hn

/-- **公理 2.2（投影约束）**：经典符号上的确定性步骤写回经典符号。 -/
theorem project_ax (L : LocalMachine) (c c' : Config) (hs : next L c c')
    (h : (Read c).im = false) : (c'.tape c.head).im = false := by
  obtain ⟨r, hmem, rfl⟩ := hs
  have hw : r.write.im = false := L.proj c.state (Read c) r hmem h
  simpa [stepConfig, stepTape_self] using hw

/-- **局部机器即 CBTM**：`delta` 诱导的后继关系满足 `QC.Machine` 的四条公理。 -/
def LocalMachine.toMachine (L : LocalMachine) : Machine where
  next := next L
  trigger := trigger_ax L
  quiet := quiet_ax L
  frame := frame_ax L
  project := project_ax L

/-- `toMachine` 的后继关系就是 `next`。 -/
@[simp] theorem toMachine_next (L : LocalMachine) :
    (LocalMachine.toMachine L).next = next L := rfl

/-! ## 第 3 级：输入编码修复（结束标记 + 单射） -/

/-- 结束标记：实部 `2`（与位值 `0`/`1` 都不同），虚部 `false`（经典符号，不触发分支）。 -/
def endSym : Symbol := ⟨2, false⟩

/-- 修复后的输入编码：`w` 的位，随后是结束标记，再往后是空白。

与 `QC.Decision.encode` 的唯一区别是在下标 `w.length` 处放置 `endSym` 而不是空白。
由于位符号的实部只能是 `0` 或 `1`，而 `endSym` 的实部是 `2`，结束标记的位置
唯一确定输入长度，从而编码成为**单射**。 -/
noncomputable def encode' (w : Word) : Tape :=
  fun n =>
    if h : n < w.length then QC.Decision.bitSym (w.get ⟨n, h⟩)
    else if n = w.length then endSym
    else QC.Decision.blank

/-- 修复后的初始格局：带为 `encode' w`，读写头在 `0`，状态由参数给出。 -/
noncomputable def start' (w : Word) (state : Nat := 0) : Config :=
  ⟨encode' w, 0, state⟩

/-- 结束标记的虚部为 `false`。 -/
theorem endSym_im : endSym.im = false := rfl

/-- 输入长度以内，`encode'` 就是对应的位符号。 -/
theorem encode'_get {w : Word} {n : Nat} (h : n < w.length) :
    encode' w n = QC.Decision.bitSym (w.get ⟨n, h⟩) := by
  show (if h : n < w.length then QC.Decision.bitSym (w.get ⟨n, h⟩) else _) = _
  rw [dif_pos h]

/-- 在下标 `w.length` 处，`encode'` 是结束标记。 -/
theorem encode'_end (w : Word) : encode' w w.length = endSym := by
  show (if h : w.length < w.length then QC.Decision.bitSym (w.get ⟨w.length, h⟩)
    else if w.length = w.length then endSym else QC.Decision.blank) = endSym
  rw [dif_neg (Nat.lt_irrefl w.length), if_pos rfl]

/-- 在输入长度之后，`encode'` 是空白。 -/
theorem encode'_blank (w : Word) {n : Nat} (h : w.length < n) :
    encode' w n = QC.Decision.blank := by
  show (if h : n < w.length then QC.Decision.bitSym (w.get ⟨n, h⟩)
    else if n = w.length then endSym else QC.Decision.blank) = QC.Decision.blank
  rw [dif_neg (Nat.not_lt.mpr (Nat.le_of_lt h)), if_neg (Nat.ne_of_gt h)]

/-- **`encode'` 全经典**：每个格位的虚部都是 `false`。 -/
theorem encode'_im_false (w : Word) (n : Nat) : (encode' w n).im = false := by
  by_cases h : n < w.length
  · rw [encode'_get h]
    rfl
  · by_cases hn : n = w.length
    · rw [hn, encode'_end]
      rfl
    · have hgt : w.length < n := by omega
      rw [encode'_blank w hgt]
      rfl

/-- 位符号的实部不等于 `2`：`bitSym b` 的实部是 `0` 或 `1`。 -/
theorem bitSym_re_ne_two : ∀ b : Bool, (QC.Decision.bitSym b).re ≠ (2 : Q)
  | false => by show (0 : Q) ≠ 2; decide
  | true => by show (1 : Q) ≠ 2; decide

/-- 位符号不可能是结束标记。 -/
theorem bitSym_ne_endSym (b : Bool) : QC.Decision.bitSym b ≠ endSym :=
  fun h => bitSym_re_ne_two b (congrArg Symbol.re h)

/-- 空白不可能是结束标记。 -/
theorem blank_ne_endSym : (QC.Decision.blank : Symbol) ≠ endSym := by
  intro h
  have hre : (QC.Decision.blank : Symbol).re = endSym.re := congrArg Symbol.re h
  exact (by decide : (0 : Q) ≠ (2 : Q)) hre

/-- 位符号的实部相同则位相同：`bitSym` 单射。 -/
theorem bitSym_injective : ∀ {b b' : Bool},
    QC.Decision.bitSym b = QC.Decision.bitSym b' → b = b'
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => by
      have hre : (QC.Decision.bitSym false).re = (QC.Decision.bitSym true).re :=
        congrArg Symbol.re h
      exact absurd hre (by decide : (0 : Q) ≠ (1 : Q))
  | true, false, h => by
      have hre : (QC.Decision.bitSym true).re = (QC.Decision.bitSym false).re :=
        congrArg Symbol.re h
      exact absurd hre (by decide : (1 : Q) ≠ (0 : Q))

/-- **结束标记的位置唯一确定输入长度**：`encode' w` 在 `n` 处是结束标记当且仅当
`n = w.length`。这是解码（"扫描到 `endSym` 恢复长度"）的核心引理。 -/
theorem encode'_end_unique (w : Word) {n : Nat} (h : encode' w n = endSym) :
    n = w.length := by
  by_cases hlt : n < w.length
  · rw [encode'_get hlt] at h
    exact absurd h (bitSym_ne_endSym _)
  · by_cases hgt : w.length < n
    · rw [encode'_blank w hgt] at h
      exact absurd h blank_ne_endSym
    · omega

/-- **编码单射**：不同输入词的编码不同。

证明即"扫描到结束标记"：由 `encode'_end_unique`，两侧的结束标记位置分别是
`w.length` 与 `w'.length`，故长度相等；再在每个 `n < w.length` 处用
`bitSym_injective` 恢复第 `n` 位。 -/
theorem encode'_injective : Function.Injective encode' := by
  intro w w' heq
  have hlen : w.length = w'.length := by
    have hend : encode' w' w.length = endSym := by
      rw [← heq]
      exact encode'_end w
    exact encode'_end_unique w' hend
  exact List.ext_get hlen (fun n h₁ h₂ => by
    have hw : encode' w n = encode' w' n := congrFun heq n
    rw [encode'_get h₁, encode'_get h₂] at hw
    exact bitSym_injective hw)

/-- 单射的"不同词 ⇒ 不同编码"形式。 -/
theorem encode'_ne_of_ne {w w' : Word} (h : w ≠ w') : encode' w ≠ encode' w' :=
  fun heq => h (encode'_injective heq)

/-- **结束标记的扫描位置**：带中结束标记的下标（若不存在结束标记则取 `0`）。

这是解码的第一步；由 `encode'_end_unique`，"第一个结束标记"唯一确定输入长度。 -/
noncomputable def endPos (t : Tape) : Nat := by
  classical
  exact if h : ∃ n, t n = endSym then Classical.choose h else 0

/-- 结束标记位置在 `encode' w` 上恰好是输入长度。 -/
theorem endPos_encode' (w : Word) : endPos (encode' w) = w.length := by
  have hex : ∃ n, encode' w n = endSym := ⟨w.length, encode'_end w⟩
  unfold endPos
  rw [dif_pos hex]
  exact encode'_end_unique w (Classical.choose_spec hex)

/-- 单个符号的解码：`bitSym true`（实部 `1`）解为 `true`，其余解为 `false`。 -/
def bitOfSym (s : Symbol) : Bool := if s = QC.Decision.bitSym true then true else false

/-- 位符号解码正确：`bitSym` 的左逆。 -/
theorem bitOfSym_bitSym (b : Bool) : bitOfSym (QC.Decision.bitSym b) = b := by
  unfold bitOfSym
  cases b
  · have hne : QC.Decision.bitSym false ≠ QC.Decision.bitSym true := by
      intro h
      exact Bool.false_ne_true (bitSym_injective h)
    rw [if_neg hne]
  · rw [if_pos rfl]

/-- **解码函数**：先扫描到结束标记确定输入长度，再逐位读回输入。

这是 `encode'` 的左逆：`decode'_encode'`。 -/
noncomputable def decode' (t : Tape) : Word :=
  (List.range (endPos t)).map (fun n => bitOfSym (t n))

/-- **`decode'` 是 `encode'` 的左逆**：解码恢复原输入。 -/
theorem decode'_encode' (w : Word) : decode' (encode' w) = w := by
  unfold decode'
  rw [endPos_encode' w]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range]
  · intro n h₁ h₂
    simp only [List.getElem_map, List.getElem_range]
    rw [encode'_get h₂, bitOfSym_bitSym]
    rfl

/-- 由左逆再次得到单射（与 `encode'_injective` 等价的另一证明）。 -/
theorem encode'_injective' : Function.Injective encode' := by
  intro w w' h
  rw [← decode'_encode' w, ← decode'_encode' w', h]

/-- 修复后初始格局的带就是 `encode'`。 -/
theorem start'_tape (w : Word) (s : Nat) : (start' w s).tape = encode' w := rfl

/-- 修复后初始格局的读写头在 `0` 号格位。 -/
theorem start'_head (w : Word) (s : Nat) : (start' w s).head = 0 := rfl

/-- 修复后初始格局的控制状态是参数。 -/
theorem start'_state (w : Word) (s : Nat) : (start' w s).state = s := rfl

/-- **修复后初始格局读到的符号是经典符号**（输入全经典）。 -/
theorem start'_read_im_false (w : Word) (s : Nat) : (Read (start' w s)).im = false :=
  encode'_im_false w 0

/-- 修复后初始格局的整条带全零虚部。 -/
theorem start'_noImag (w : Word) (s : Nat) : NoImag (start' w s).tape :=
  encode'_im_false w

/-- 修复后的编码不把空串与 `[false]` 混同（旧编码的缺陷不再出现）。 -/
theorem encode'_nil_ne_encode'_false : encode' ([] : Word) ≠ encode' ([false] : Word) := by
  have hne : ([] : Word) ≠ [false] := by simp
  exact encode'_ne_of_ne hne

/-! ## 第 4 级：经典模拟（局部机器 ↔ 确定性转移函数） -/

/-- 经典符号上唯一规则的存在性见证：由 `quiet` 得 `card = 1`，故转移表非空。 -/
noncomputable def detRuleWitness (L : LocalMachine) (s : Nat) (sym : Symbol)
    (h : sym.im = false) : {r : Rule // r ∈ L.delta s sym} := by
  have hex : ∃ r : Rule, r ∈ L.delta s sym :=
    Finset.card_pos.mp (by have := L.quiet s sym h; omega)
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

/-- 经典符号上由 `quiet` 保证唯一的规则。 -/
noncomputable def detRule (L : LocalMachine) (s : Nat) (sym : Symbol)
    (h : sym.im = false) : Rule :=
  (detRuleWitness L s sym h).1

/-- `detRule` 确实属于转移表。 -/
theorem detRule_mem (L : LocalMachine) (s : Nat) (sym : Symbol) (h : sym.im = false) :
    detRule L s sym h ∈ L.delta s sym :=
  (detRuleWitness L s sym h).2

/-- `detRule` 是转移表中唯一的规则。 -/
theorem detRule_unique (L : LocalMachine) (s : Nat) (sym : Symbol) (h : sym.im = false)
    {r : Rule} (hr : r ∈ L.delta s sym) : r = detRule L s sym h := by
  have hcardle : (L.delta s sym).card ≤ 1 := by
    have := L.quiet s sym h
    omega
  exact Finset.card_le_one.mp hcardle r hr (detRule L s sym h) (detRule_mem L s sym h)

/-- **经典格局上后继的单值性**：读到经典符号时，后继恰为由 `detRule` 给出的那一个。 -/
theorem next_iff_detRule (L : LocalMachine) (c : Config) (h : (Read c).im = false) :
    ∀ c' : Config, next L c c' ↔ c' = stepConfig c (detRule L c.state (Read c) h) := by
  intro c'
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [detRule_unique L c.state (Read c) h hr]
  · rintro rfl
    exact ⟨detRule L c.state (Read c) h, detRule_mem L c.state (Read c) h, rfl⟩

/-- **局部机器的经典运行 = 确定性转移函数的迭代**。

对局部机器 `L` 和输入 `w`：

* 从修复后初始格局 `start' w` 出发，`L.toMachine` 的每条 run 都确定性
  （转移到 `detRule` 给出的唯一后继）；
* 所有可达格局仍全经典（投影约束保护）；
* 经典格局上的后继关系恰由 `detRule` 单值确定。

即：局部机器在经典输入上的计算完全由确定性转移函数 `detRule` 决定。 -/
theorem detLocal_to_machine (L : LocalMachine) (w : Word) :
    CBTMPoly.DeterministicFrom (LocalMachine.toMachine L) (start' w) ∧
    (∀ (c : Config), Reach (LocalMachine.toMachine L).next (start' w) c → NoImag c.tape) ∧
    (∀ (c : Config) (_hrc : Reach (LocalMachine.toMachine L).next (start' w) c) (c' : Config),
      next L c c' ↔
        c' = stepConfig c (detRule L c.state (Read c)
          ((LocalMachine.toMachine L).noImag_reach _hrc (start'_noImag w 0) c.head))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hrc c₁ c₂ h₁ h₂
    exact (LocalMachine.toMachine L).deterministic_of_classical c
      ((LocalMachine.toMachine L).noImag_reach hrc (start'_noImag w 0)) c₁ c₂ h₁ h₂
  · intro c hrc
    exact (LocalMachine.toMachine L).noImag_reach hrc (start'_noImag w 0)
  · intro c hrc c'
    exact next_iff_detRule L c
      ((LocalMachine.toMachine L).noImag_reach hrc (start'_noImag w 0) c.head) c'

/-- 右移 dummy 规则（token 符号上用来满足 `trig`）。 -/
def dummyRight : Rule := ⟨QC.Decision.blank, true, 0⟩

/-- 左移 dummy 规则。 -/
def dummyLeft : Rule := ⟨QC.Decision.blank, false, 0⟩

/-- 两条 dummy 规则相异（方向不同）。 -/
theorem dummyRight_ne_dummyLeft : dummyRight ≠ dummyLeft := by
  intro h
  have hd : dummyRight.dir = dummyLeft.dir := congrArg Rule.dir h
  exact Bool.false_ne_true hd.symm

/-- 确定性转移表诱导的转移表：经典符号上只保留 `f` 给出的那一条规则，
token 符号上放两条 dummy 规则以满足 `trig`。 -/
def detDelta (f : Nat → Symbol → Rule) : Nat → Symbol → Finset Rule :=
  fun s sym => if sym.im = true then {dummyRight, dummyLeft} else {f s sym}

/-- 经典符号上 `detDelta` 只有 `f` 那一条规则。 -/
theorem detDelta_of_classical (f : Nat → Symbol → Rule) {s : Nat} {sym : Symbol}
    (h : sym.im = false) : detDelta f s sym = {f s sym} := by
  show (if sym.im = true then ({dummyRight, dummyLeft} : Finset Rule) else {f s sym}) =
    {f s sym}
  rw [if_neg (by rw [h]; simp)]

/-- token 符号上 `detDelta` 有两条 dummy 规则。 -/
theorem detDelta_of_token (f : Nat → Symbol → Rule) {s : Nat} {sym : Symbol}
    (h : sym.im = true) :
    detDelta f s sym = ({dummyRight, dummyLeft} : Finset Rule) := by
  show (if sym.im = true then ({dummyRight, dummyLeft} : Finset Rule) else {f s sym}) =
    ({dummyRight, dummyLeft} : Finset Rule)
  rw [if_pos h]

/-- **由确定性转移表构造局部机器**。

经典符号上取单条规则 `f s sym`；token 符号上补两条 dummy 规则以满足 `trig`。
`hf` 不是多余的：`proj` 公理要求经典符号上的写回保持经典，故 `f` 必须把经典符号
写到经典符号。 -/
def ofDeterministic (f : Nat → Symbol → Rule)
    (hf : ∀ s sym, sym.im = false → (f s sym).write.im = false) : LocalMachine where
  delta := detDelta f
  trig s sym h := by
    rw [detDelta_of_token f h]
    have hc : ({dummyRight, dummyLeft} : Finset Rule).card = 2 :=
      Finset.card_pair dummyRight_ne_dummyLeft
    omega
  quiet s sym h := by
    rw [detDelta_of_classical f h]
    exact Finset.card_singleton (f s sym)
  proj s sym r hmem h := by
    rw [detDelta_of_classical f h] at hmem
    rw [Finset.mem_singleton] at hmem
    rw [hmem]
    exact hf s sym h

/-- **经典模拟定理**：任意满足投影约束的确定性转移表 `f` 都可实现为一台局部机器，
并且该机器在经典格局上的后继恰为 `f` 给出的规则、后继单值，从修复后输入出发的
运行确定。这是"框架内 P = 经典 P"模拟定理的核心构件。 -/
theorem classicalTM_simulation (f : Nat → Symbol → Rule)
    (hf : ∀ s sym, sym.im = false → (f s sym).write.im = false) :
    ∃ L : LocalMachine,
      (∀ (c c' : Config), NoImag c.tape →
        (next L c c' ↔ c' = stepConfig c (f c.state (Read c)))) ∧
      (∀ (c : Config), NoImag c.tape → ∀ c₁ c₂, next L c c₁ → next L c c₂ → c₁ = c₂) ∧
      (∀ w : Word, CBTMPoly.DeterministicFrom (LocalMachine.toMachine L) (start' w)) := by
  refine ⟨ofDeterministic f hf, ?_, ?_, ?_⟩
  · intro c c' hclass
    have hread : (Read c).im = false := hclass c.head
    have hdelta : (ofDeterministic f hf).delta c.state (Read c) = {f c.state (Read c)} :=
      detDelta_of_classical f hread
    constructor
    · rintro ⟨r, hr, rfl⟩
      rw [hdelta, Finset.mem_singleton] at hr
      rw [hr]
    · intro hc'
      refine ⟨f c.state (Read c), ?_, hc'⟩
      rw [hdelta]
      exact Finset.mem_singleton.mpr rfl
  · intro c hclass c₁ c₂ h₁ h₂
    have hread : (Read c).im = false := hclass c.head
    have hdelta : (ofDeterministic f hf).delta c.state (Read c) = {f c.state (Read c)} :=
      detDelta_of_classical f hread
    obtain ⟨r₁, hr₁, rfl⟩ := h₁
    obtain ⟨r₂, hr₂, rfl⟩ := h₂
    rw [hdelta, Finset.mem_singleton] at hr₁ hr₂
    rw [hr₁, hr₂]
  · intro w c hrc c₁ c₂ h₁ h₂
    exact (LocalMachine.toMachine (ofDeterministic f hf)).deterministic_of_classical c
      ((LocalMachine.toMachine (ofDeterministic f hf)).noImag_reach hrc (start'_noImag w 0))
      c₁ c₂ h₁ h₂

end Local
end QC

/-! ## 公理审计 -/

#print axioms QC.Local.rule_eq_of_stepConfig_eq
#print axioms QC.Local.trigger_ax
#print axioms QC.Local.quiet_ax
#print axioms QC.Local.frame_ax
#print axioms QC.Local.project_ax
#print axioms QC.Local.encode'_im_false
#print axioms QC.Local.encode'_injective
#print axioms QC.Local.encode'_ne_of_ne
#print axioms QC.Local.decode'_encode'
#print axioms QC.Local.encode'_injective'
#print axioms QC.Local.detLocal_to_machine
#print axioms QC.Local.classicalTM_simulation
