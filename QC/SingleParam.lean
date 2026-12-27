/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.PTrivial
import QC.BitParam
import QC.BitKappa
import QC.PaddingBridge

/-!
# QC.SingleParam：单参数输入无需分隔符、经典终止符无损编码、可投影到 bit 图灵机

## 动机与结论（第 4 级文档）

在 `QC.Decision` 中，输入编码 `Decision.encode` 把 `[]` 与 `[false]` 编成同一条带
（`Decision.encode_nil_eq_encode_false`、`Decision.start_nil_eq_start_false`），输入损失，
`PTrivial` 因此机检了 `Decision.not_InP_CBTM_singleton_nil`。本文件说明：**把整个输入
（例如待分解的合数 $N$）当作一个参数时，编码只需要一个经典终止符 `termSym`，不需要任何
α/token 分隔符**；编码 `encTerm` 无损（单射），并且可无损投影到 bit 图灵机编码
（`Local.encode'` / `Local.decode'`）。

同时必须诚实标注两点（第 4 级）：

1. **单参数解决了编码，但不解决 `next` 任意**。`QC.CBTM.Machine.next` 是任意关系，
   `next` 无局部性/可计算性/停机机制约束。单参数编码 `startTerm` 单射时，`next` 的任意性
   使任意语言都能被一台一步机器判定：`∀ L, InPUniformOn startTerm L`
   （`single_param_needs_restricted_next`；对照 `PTrivial.PTrivialOfInjectiveStart` 与
   `single_param_P_degenerate`）。因此 P 类仍退化到 top，必须限制 `next`
   （见下一步 `RestrictedNext`：局部转移表 / 可计算性 / 停机机制）。
2. **早期"每 bit 一个参数"是错误方向**。把参数切细到每一位会引入参数边界的分隔符需求；
   逐位计数被输入长度 `N` 界住（`BitParam.bitparam_no_separation`）、Boolean 层最小证书
   长度恒为 0（`BitKappa.kappaB_eq_zero`）、padding 仍全经典且永不分支
   （`PadBridge.padding_not_a_bridge`）——这些都是塌缩证据（`bit_param_wrong_turn`）。
   正确方向是把整个输入当作**单个参数**，只需一个经典终止符（本文件 `encTerm`）。

## 编码（第 1 级）

* `termSym : QC.Symbol := ⟨-1, false⟩`：经典终止符（`im = false`，不是 token/α）；
* `encTerm w`：`w` 的各位（`bitSym`），下标 `w.length` 处放 `termSym`，之后为 `blank`；
* `startTerm w`：初始格局 `⟨encTerm w, 0, 0⟩`。

关键性质：`encTerm_classical`（整条带 `im = false`，无 token、无 α）、
`encTerm_prefix`、`encTerm_term`、`encTerm_term_iff`（终止符位置唯一确定输入长度）、
`encTerm_injective`、`startTerm_injective`、`encTerm_eq_iff`；显式 `Prop`
`SingleParamNoSeparator` 与 `single_param_no_separator` 机检"单参数编码只需一个位置标记、
无需 α token、且无损"。对照 `start_lossy : Decision.start [] = Decision.start [false]`；
`startTerm_nil_ne_false` 机检单参数编码不再混同 `[]` 与 `[false]`。

## 投影到 bit 图灵机（第 2 级）

`isBitSymbol` 判定经典位符号（`bitSym true` / `bitSym false`，即 `re = 1/0` 且
`im = false`）；`termPos t` 是带上第一个非位符号的位置（即终止符位置）；`toBits t` 从
下标 `0` 读到终止符前，逐位用 `Local.bitOfSym` 还原为 `List Bool`。机检：

* `toBits_encTerm : toBits (encTerm w) = w`（单参数编码可被投影/读回）；
* `toBits_encode' : toBits (Local.encode' w) = w`（同一读法也恢复 bit TM 编码输入）；
* `encTerm_eq_encode'_on_data` 与 `encTerm_term_encode'_term`：`encTerm` 与 `Local.encode'`
  在数据位完全一致，只在位置 `w.length` 的终止符不同（`termSym` vs `Local.endSym`）；
* `encTerm_eq_iff : encTerm w = encTerm w' ↔ w = w'`；
* `projection_lossless`：`toBits ∘ encTerm = id`、`toBits ∘ Local.encode' = id`、
  `Local.decode' ∘ Local.encode' = id`，且 `encTerm`、`Local.encode'` 均单射
  （引用 `Local.encode'_injective`；`Local.encode'` 单射性已机检，故无须假设）。

## 与 P / PTrivial 的衔接（第 3 级）

* `single_param_P_degenerate`：引用 `PTrivial.PTrivialOfInjectiveStart`，机检
  `∀ L, InPUniformOn (Local.start') L`——单参数（单射）编码 + 任意 `next` 下 P 类退化；
* `single_param_needs_restricted_next`：`∀ L, InPUniformOn startTerm L`——本文件对
  `startTerm` 显式构造一步判定机器 `decideMachineTerm`，机检单参数编码下 P 类仍是 top；
* `startTerm_injective_P_nontrivial`：`startTerm` 单射，故旧编码下"P 类不含全部可判定语言"
  的结论失效：不存在可判定但不在 `InPUniformOn startTerm` 中的语言；旧反例 `{[]}` 也进入
  该类（`singleton_nil_inPUniformOn_startTerm`）；
* `bit_param_wrong_turn`：引用 `BitParam.bitparam_no_separation`、
  `BitKappa.kappaB_eq_zero`、`PadBridge.padding_not_a_bridge`，对照"每 bit 参数化"的错误
  方向。

## 诚实边界与实现说明

* 本文件只新增 `QC/SingleParam.lean`，**不修改** `lakefile.toml` / `QC.lean` / `Main.lean`，
  不 commit。
* 全文没有未完成证明、没有自造公理、没有原生判定；文件末 `#print axioms` 给出审计。
  部分定理（构造一步机器、`projection_lossless` 等）使用经典逻辑（`classical`、
  `Classical.choose`），不引入新公理。
* 文件中的"一步判定机器" `decideMachineTerm` 依赖 `next` 的任意性（按 `L` 的真值在
  `next` 中直接分支）；这不是对"真实图灵机"的模拟，也不声称局部性/可计算性。它正是
  说明"单参数 + 任意 `next` 仍退化"的**反例机器**，而不是修复。
* `toBits` 是"读到第一个非位符号为止"的读法：对 `encTerm w` 与 `Local.encode' w`
  终止符分别位于 `w.length`；对其他带该读法可能返回 `[]` 或截断，文件不声称对任意带
  完备。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace SingleParam

open QC.Decision (Word bitSym blank start)

/-! ## 第 1 级：单参数无损编码（全经典） -/

/-- 经典终止符：实部 `-1`（与位值 `0`/`1` 以及 `blank` 的实部 `0` 都不同），虚部
`false`（经典符号，不是 token/α，不触发分支）。 -/
def termSym : QC.Symbol := ⟨-1, false⟩

/-- 单参数编码：`w` 的各位，随后在下标 `w.length` 处放经典终止符 `termSym`，再往后空白。

与 `Decision.encode`（超出长度直接放空白，因而 `[]` 与 `[false]` 碰巧同带）不同，
终止符占据一个独立格位，其位置唯一确定输入长度。 -/
def encTerm (w : Word) : QC.Tape :=
  fun n => if n < w.length then Decision.bitSym (w.getD n false)
           else if n = w.length then termSym else Decision.blank

/-- 单参数编码的初始格局：带为 `encTerm w`，读写头在 `0`，控制状态 `0`。 -/
def startTerm (w : Word) : QC.Config := ⟨encTerm w, 0, 0⟩

/-- 终止符的虚部为 `false`（经典符号，无 token）。 -/
theorem termSym_im : termSym.im = false := rfl

/-- 终止符的实部为 `-1`。 -/
theorem termSym_re : termSym.re = (-1 : Q) := rfl

/-- 终止符与任何位符号都不同（实部 `-1` 与 `0`/`1` 不同）。 -/
theorem termSym_ne_bitSym : ∀ b : Bool, termSym ≠ Decision.bitSym b := by
  intro b h
  have hre : termSym.re = (Decision.bitSym b).re := congrArg QC.Symbol.re h
  rw [termSym_re] at hre
  cases b
  · have h0 : (Decision.bitSym false).re = (0 : Q) := rfl
    rw [h0] at hre
    exact absurd hre (by decide)
  · have h1 : (Decision.bitSym true).re = (1 : Q) := rfl
    rw [h1] at hre
    exact absurd hre (by decide)

/-- 终止符与空白不同（实部 `-1` 与 `0` 不同）。 -/
theorem termSym_ne_blank : termSym ≠ Decision.blank := by
  intro h
  have hre : termSym.re = (Decision.blank : QC.Symbol).re := congrArg QC.Symbol.re h
  rw [termSym_re] at hre
  have h0 : (Decision.blank : QC.Symbol).re = (0 : Q) := rfl
  rw [h0] at hre
  exact absurd hre (by decide)

theorem bitSym_ne_termSym (b : Bool) : Decision.bitSym b ≠ termSym :=
  (termSym_ne_bitSym b).symm

theorem blank_ne_termSym : (Decision.blank : QC.Symbol) ≠ termSym :=
  termSym_ne_blank.symm

/-- 在输入长度以内，编码就是对应的位符号。 -/
theorem encTerm_prefix {w : Word} {n : Nat} (h : n < w.length) :
    encTerm w n = Decision.bitSym (w.getD n false) := by
  unfold encTerm
  rw [if_pos h]

/-- 在下标 `w.length` 处，编码是终止符。 -/
theorem encTerm_term (w : Word) : encTerm w w.length = termSym := by
  unfold encTerm
  rw [if_neg (Nat.lt_irrefl w.length), if_pos rfl]

/-- 在输入长度之后，编码是空白。 -/
theorem encTerm_blank (w : Word) {n : Nat} (h : w.length < n) :
    encTerm w n = Decision.blank := by
  unfold encTerm
  rw [if_neg (Nat.not_lt.mpr (Nat.le_of_lt h)), if_neg (Nat.ne_of_gt h)]

/-- **终止符的位置唯一确定输入长度**：`encTerm w` 在 `n` 处是终止符当且仅当
`n = w.length`。这是解码（扫描到终止符恢复长度）的核心引理。 -/
theorem encTerm_term_iff (w : Word) (n : Nat) :
    encTerm w n = termSym ↔ n = w.length := by
  constructor
  · intro h
    by_cases hlt : n < w.length
    · rw [encTerm_prefix hlt] at h
      exact absurd h (bitSym_ne_termSym _)
    · by_cases heq : n = w.length
      · exact heq
      · have hgt : w.length < n := by omega
        rw [encTerm_blank w hgt] at h
        exact absurd h blank_ne_termSym
  · rintro rfl
    exact encTerm_term w

/-- **无 token、无 α**：单参数编码带在每一个格位的虚部都是 `false`。 -/
theorem encTerm_classical (w : Word) (n : Nat) : (encTerm w n).im = false := by
  by_cases hlt : n < w.length
  · rw [encTerm_prefix hlt]
    rfl
  · by_cases heq : n = w.length
    · rw [heq, encTerm_term]
      rfl
    · have hgt : w.length < n := by omega
      rw [encTerm_blank w hgt]
      rfl

/-- "单参数编码全经典"的显式 `Prop`：终止符与整条编码带的虚部恒为 `false`
（即无 token、无 α）。 -/
def EncTermOnlyClassical : Prop :=
  termSym.im = false ∧ ∀ (w : Word) (n : Nat), (encTerm w n).im = false

theorem encTerm_only_classical : EncTermOnlyClassical :=
  ⟨termSym_im, encTerm_classical⟩

/-- **单参数编码无损（单射）**：不同输入词编码不同。证明即"扫描到终止符"：
两侧终止符位置分别是 `w.length` 与 `w'.length`，故长度相等；再在每个 `n < w.length`
处用 `encTerm_prefix` 与 `Local.bitSym_injective` 恢复第 `n` 位。 -/
theorem encTerm_injective : Function.Injective encTerm := by
  intro w w' heq
  have hlen : w.length = w'.length := by
    have hend : encTerm w' w.length = termSym := by
      rw [← heq]
      exact encTerm_term w
    exact (encTerm_term_iff w' w.length).mp hend
  exact List.ext_get hlen (fun n h₁ h₂ => by
    have hw : encTerm w n = encTerm w' n := congrFun heq n
    rw [encTerm_prefix h₁, encTerm_prefix h₂] at hw
    have hbits : w.getD n false = w'.getD n false := Local.bitSym_injective hw
    rw [PTrivial.getD_eq_getElem_of_lt h₁, PTrivial.getD_eq_getElem_of_lt h₂] at hbits
    exact hbits)

/-- **编码相等当且仅当输入词相等**（无损性逐字形式）。 -/
theorem encTerm_eq_iff (w w' : Word) : encTerm w = encTerm w' ↔ w = w' :=
  ⟨fun h => encTerm_injective h, fun h => by rw [h]⟩

theorem startTerm_tape (w : Word) : (startTerm w).tape = encTerm w := rfl

theorem startTerm_head (w : Word) : (startTerm w).head = 0 := rfl

theorem startTerm_state (w : Word) : (startTerm w).state = 0 := rfl

/-- **单参数初始格局单射**：`startTerm` 由单射编码 `encTerm` 与常数的读写头/控制状态组成。 -/
theorem startTerm_injective : Function.Injective startTerm := by
  intro w w' h
  exact encTerm_injective (congrArg QC.Config.tape h)

theorem startTerm_eq_iff (w w' : Word) : startTerm w = startTerm w' ↔ w = w' :=
  ⟨fun h => startTerm_injective h, fun h => by rw [h]⟩

/-- **旧编码的损失性不再出现**：单参数编码下 `[]` 与 `[false]` 的初始格局不同
（对照 `start_lossy`）。 -/
theorem startTerm_nil_ne_false : startTerm ([] : Word) ≠ startTerm ([false] : Word) := by
  intro h
  have hw : ([] : Word) = [false] := startTerm_injective h
  exact absurd hw (by decide)

/-- 单参数初始格局读到经典符号。 -/
theorem startTerm_read_im_false (w : Word) : (Read (startTerm w)).im = false :=
  encTerm_classical w 0

/-- 单参数初始格局的整条带全零虚部。 -/
theorem startTerm_noImag (w : Word) : NoImag (startTerm w).tape :=
  encTerm_classical w

/-- 对照：旧编码 `Decision.start` 是**有损**的，`[]` 与 `[false]` 的初始格局相同
（引用 `Decision.start_nil_eq_start_false`）。 -/
theorem start_lossy : Decision.start ([] : Word) = Decision.start ([false] : Word) :=
  Decision.start_nil_eq_start_false

/-- **"单参数无需分隔符"的显式 `Prop`**：

1. 编码全经典（`EncTermOnlyClassical`：无 token、无 α）；
2. 仅需一个位置标记 `termSym` 即可定界（`encTerm w w.length = termSym`）；
3. 该位置标记的位置唯一确定输入长度；
4. 编码无损（单射）。

即：参数个数为 1 时，定界只需经典终止符，不需要 α/token 分隔符。 -/
def SingleParamNoSeparator : Prop :=
  EncTermOnlyClassical ∧
    (∀ (w : Word), encTerm w w.length = termSym) ∧
    (∀ (w : Word) (n : Nat), encTerm w n = termSym → n = w.length) ∧
    Function.Injective encTerm

/-- **`single_param_no_separator`**：机检上述显式 `Prop`；其内容就是
`termSym` 全经典 + 位置标记唯一 + `encTerm` 单射。 -/
theorem single_param_no_separator : SingleParamNoSeparator :=
  ⟨encTerm_only_classical, encTerm_term,
    fun w n h => (encTerm_term_iff w n).mp h, encTerm_injective⟩

/-! ## 第 2 级：投影到 bit 图灵机 -/

/-- `isBitSymbol s`：`s` 是经典位符号（`bitSym true` 或 `bitSym false`，即
`re = 1/0` 且 `im = false`）。终止符（`re = -1` 或 `Local.endSym` 的 `re = 2`）不是位符号。 -/
def isBitSymbol (s : QC.Symbol) : Prop :=
  s = Decision.bitSym true ∨ s = Decision.bitSym false

/-- 带上第一个非位符号的位置（即终止符位置）；若不存在则取 `0`。 -/
noncomputable def termPos (t : QC.Tape) : Nat := by
  classical
  exact if h : ∃ n, ¬ isBitSymbol (t n) then Classical.choose h else 0

/-- **从带投影到位串**：从下标 `0` 开始读位符号（`re = 1` 解为 `true`、`re = 0` 解为
`false`），直到遇到第一个非位符号（终止符）为止；终止符及其后不读。 -/
noncomputable def toBits (t : QC.Tape) : List Bool :=
  (List.range (termPos t)).map (fun n => Local.bitOfSym (t n))

/-- 单参数终止符不是位符号（实部 `-1` 不同于 `0`/`1`）。 -/
theorem not_isBitSymbol_termSym : ¬ isBitSymbol termSym := by
  rintro (h | h)
  · exact termSym_ne_bitSym true h
  · exact termSym_ne_bitSym false h

/-- `Local.endSym`（实部 `2`）不是位符号。 -/
theorem endSym_ne_bitSym_true : Local.endSym ≠ Decision.bitSym true := by
  intro h
  have hre : Local.endSym.re = (Decision.bitSym true).re := congrArg QC.Symbol.re h
  have h2 : (Local.endSym : QC.Symbol).re = (2 : Q) := rfl
  have h1 : (Decision.bitSym true).re = (1 : Q) := rfl
  rw [h2, h1] at hre
  exact absurd hre (by decide)

theorem endSym_ne_bitSym_false : Local.endSym ≠ Decision.bitSym false := by
  intro h
  have hre : Local.endSym.re = (Decision.bitSym false).re := congrArg QC.Symbol.re h
  have h2 : (Local.endSym : QC.Symbol).re = (2 : Q) := rfl
  have h0 : (Decision.bitSym false).re = (0 : Q) := rfl
  rw [h2, h0] at hre
  exact absurd hre (by decide)

theorem not_isBitSymbol_endSym : ¬ isBitSymbol Local.endSym := by
  rintro (h | h)
  · exact endSym_ne_bitSym_true h
  · exact endSym_ne_bitSym_false h

/-- **通用投影引理**：若带 `t` 在 `w` 的数据位上恰好是 `bitSym (w.getD n false)`，
在 `w.length` 处是某个非位符号 `x`，其后是空白，则 `toBits t = w`。 -/
theorem toBits_eq_of_spec {t : QC.Tape} {w : Word} {x : QC.Symbol}
    (hpre : ∀ n, n < w.length → t n = Decision.bitSym (w.getD n false))
    (hterm : t w.length = x) (hx : ¬ isBitSymbol x)
    (hrest : ∀ n, w.length < n → t n = Decision.blank) :
    toBits t = w := by
  have hnonbit_iff : ∀ n, ¬ isBitSymbol (t n) ↔ n = w.length := by
    intro n
    constructor
    · intro h
      by_contra hne
      apply h
      by_cases hlt : n < w.length
      · rw [hpre n hlt]
        cases w.getD n false
        · exact Or.inr rfl
        · exact Or.inl rfl
      · have hgt : w.length < n := by omega
        rw [hrest n hgt]
        exact Or.inr rfl
    · rintro rfl
      rw [hterm]
      exact hx
  have hpos : termPos t = w.length := by
    have hex : ∃ n, ¬ isBitSymbol (t n) := ⟨w.length, (hnonbit_iff w.length).mpr rfl⟩
    unfold termPos
    rw [dif_pos hex]
    exact (hnonbit_iff (Classical.choose hex)).mp (Classical.choose_spec hex)
  unfold toBits
  rw [hpos]
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp only [List.getElem_map, List.getElem_range]
    rw [hpre n h₂, Local.bitOfSym_bitSym]
    exact PTrivial.getD_eq_getElem_of_lt h₂

/-- **`toBits_encTerm`**：单参数编码投影到位串后精确恢复原输入。 -/
theorem toBits_encTerm (w : Word) : toBits (encTerm w) = w :=
  toBits_eq_of_spec (x := termSym) (fun _ h => encTerm_prefix h) (encTerm_term w)
    not_isBitSymbol_termSym (fun _ h => encTerm_blank w h)

/-- bit TM 编码 `Local.encode'` 的终止符位置刻画：`n` 处不是位符号当且仅当
`n = w.length`。 -/
theorem encode'_nonBit_iff (w : Word) (n : Nat) :
    ¬ isBitSymbol (Local.encode' w n) ↔ n = w.length := by
  constructor
  · intro h
    by_contra hne
    apply h
    by_cases hlt : n < w.length
    · rw [Local.encode'_get hlt]
      cases w.get ⟨n, hlt⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · have hgt : w.length < n := by omega
      rw [Local.encode'_blank w hgt]
      exact Or.inr rfl
  · rintro rfl
    rw [Local.encode'_end]
    exact not_isBitSymbol_endSym

/-- 同一投影读法 `toBits` 也恢复 bit TM 编码 `Local.encode'` 的输入。 -/
theorem toBits_encode' (w : Word) : toBits (Local.encode' w) = w :=
  toBits_eq_of_spec (x := Local.endSym)
    (fun n h => by
      rw [Local.encode'_get h, PTrivial.getD_eq_getElem_of_lt h])
    (Local.encode'_end w) not_isBitSymbol_endSym (fun _ h => Local.encode'_blank w h)

/-- **`encTerm` 与 `Local.encode'` 在数据位上完全一致**。 -/
theorem encTerm_eq_encode'_on_data {w : Word} {n : Nat} (h : n < w.length) :
    encTerm w n = Local.encode' w n := by
  rw [encTerm_prefix h, Local.encode'_get h, PTrivial.getD_eq_getElem_of_lt h]

/-- 两者只在位置 `w.length` 的终止符上不同：`termSym`（实部 `-1`）与
`Local.endSym`（实部 `2`）。 -/
theorem encTerm_term_encode'_term (w : Word) :
    encTerm w w.length = termSym ∧ Local.encode' w w.length = Local.endSym :=
  ⟨encTerm_term w, Local.encode'_end w⟩

/-- 单参数编码经 `toBits` 的恢复与 bit TM 编码经 `Local.decode'` 的恢复一致。 -/
theorem toBits_encTerm_eq_decode'_encode' (w : Word) :
    toBits (encTerm w) = Local.decode' (Local.encode' w) := by
  rw [toBits_encTerm, Local.decode'_encode']

/-- **`projection_lossless`**：单参数编码可无损投影到 bit 图灵机，且从 bit 编码可唯一恢复。

`Local.encode'` 的单射性已由 `Local.encode'_injective` 机检（故此处无需把它作为假设），
`Local.decode'_encode'` 给出显式左逆。本定理同时机检：

* `toBits (encTerm w) = w`；
* `toBits (Local.encode' w) = w`；
* `Local.decode' (Local.encode' w) = w`；
* `encTerm` 与 `Local.encode'` 均单射。 -/
theorem projection_lossless :
    (∀ w : Word, toBits (encTerm w) = w) ∧
      (∀ w : Word, toBits (Local.encode' w) = w) ∧
      (∀ w : Word, Local.decode' (Local.encode' w) = w) ∧
      Function.Injective encTerm ∧ Function.Injective Local.encode' :=
  ⟨toBits_encTerm, toBits_encode', Local.decode'_encode', encTerm_injective,
    Local.encode'_injective⟩

/-! ## 第 3 级：与 P / PTrivial 的衔接 -/

/-- 单参数编码下的接受格局：带仍是 `encTerm w`，读写头在 `0`，控制状态 `1`。
（带不变，故 `frame` 与 `project` 公理平凡成立。） -/
def acceptCfgT (w : Word) : QC.Config := ⟨encTerm w, 0, 1⟩

/-- 单参数编码下的拒绝格局：带仍是 `encTerm w`，读写头在 `0`，控制状态 `2`。 -/
def rejectCfgT (w : Word) : QC.Config := ⟨encTerm w, 0, 2⟩

theorem acceptCfgT_tape (w : Word) : (acceptCfgT w).tape = encTerm w := rfl

theorem rejectCfgT_tape (w : Word) : (rejectCfgT w).tape = encTerm w := rfl

theorem acceptCfgT_head (w : Word) : (acceptCfgT w).head = 0 := rfl

theorem rejectCfgT_head (w : Word) : (rejectCfgT w).head = 0 := rfl

theorem acceptCfgT_state (w : Word) : (acceptCfgT w).state = 1 := rfl

theorem rejectCfgT_state (w : Word) : (rejectCfgT w).state = 2 := rfl

theorem acceptCfgT_read_im (w : Word) : (Read (acceptCfgT w)).im = false :=
  encTerm_classical w 0

theorem rejectCfgT_read_im (w : Word) : (Read (rejectCfgT w)).im = false :=
  encTerm_classical w 0

theorem acceptPred_acceptCfgT (w : Word) : PTrivial.acceptPred (acceptCfgT w) := rfl

theorem not_acceptPred_rejectCfgT (w : Word) : ¬ PTrivial.acceptPred (rejectCfgT w) := by
  intro h
  have h12 : (2 : Nat) = 1 := h
  omega

theorem acceptCfgT_ne_rejectCfgT (w : Word) : acceptCfgT w ≠ rejectCfgT w := by
  intro h
  have hs : (1 : Nat) = 2 := congrArg QC.Config.state h
  omega

/-- 单参数编码上的一步判定后继关系：

* token（虚部 `1`）按 `trigger` 公理分裂为两个相异后继；
* 若 `c = startTerm w`，唯一走到按 `L w` 选出的接受/拒绝格局；
* 其余格局停机。

`next` 直接按 `L` 的真值分支，正是"任意 `next`"的体现。 -/
noncomputable def decideNextTerm (L : Word → Prop) [DecidablePred L]
    (c c' : QC.Config) : Prop :=
  ((Read c).im = true ∧
      (c' = CBTMPoly.advance c 1 ∨ c' = CBTMPoly.advance c 2)) ∨
    (∃ w : Word, c = startTerm w ∧
      c' = (if L w then acceptCfgT w else rejectCfgT w))

/-- `decideNextTerm` 满足 `trigger` 公理：token 格局的两个后继控制状态分别 `+1`、`+2`。 -/
theorem decideNextTerm_trigger (L : Word → Prop) [DecidablePred L] (c : QC.Config)
    (h : (Read c).im = true) :
    ∃ c₁ c₂ : QC.Config, decideNextTerm L c c₁ ∧ decideNextTerm L c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨CBTMPoly.advance c 1, CBTMPoly.advance c 2, Or.inl ⟨h, Or.inl rfl⟩,
    Or.inl ⟨h, Or.inr rfl⟩, ?_⟩
  intro heq
  have hstate : c.state + 1 = c.state + 2 := congrArg QC.Config.state heq
  omega

/-- `decideNextTerm` 满足 `quiet` 公理：经典格局至多一个后继。

若两个后继都来自经典分支，则 `c = startTerm w₁ = startTerm w₂`，由 `startTerm_injective`
得 `w₁ = w₂`，后继相同。 -/
theorem decideNextTerm_quiet (L : Word → Prop) [DecidablePred L] (c : QC.Config)
    (h : (Read c).im = false) :
    ∀ c₁ c₂ : QC.Config, decideNextTerm L c c₁ → decideNextTerm L c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  rcases h₁ with ⟨ht, _⟩ | ⟨w₁, hc₁, hstep₁⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  rcases h₂ with ⟨ht, _⟩ | ⟨w₂, hc₂, hstep₂⟩
  · rw [h] at ht
    exact absurd ht (by decide)
  have hw : w₁ = w₂ := startTerm_injective (hc₁.symm.trans hc₂)
  subst hw
  exact hstep₁.trans hstep₂.symm

/-- `decideNextTerm` 的每一步都不改变带（只可能改变控制状态）。 -/
theorem decideNextTerm_tape_eq (L : Word → Prop) [DecidablePred L] {c c' : QC.Config}
    (h : decideNextTerm L c c') : c'.tape = c.tape := by
  rcases h with ⟨_, rfl | rfl⟩ | ⟨w, rfl, hstep⟩
  · rfl
  · rfl
  · rw [hstep]
    by_cases hw : L w
    · rw [if_pos hw]
      rfl
    · rw [if_neg hw]
      rfl

/-- `decideNextTerm` 满足 `frame` 公理。 -/
theorem decideNextTerm_frame (L : Word → Prop) [DecidablePred L] {c c' : QC.Config}
    (h : decideNextTerm L c c') {n : Nat} (_hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rw [decideNextTerm_tape_eq L h]

/-- `decideNextTerm` 满足 `project` 公理：经典格局上写回的符号虚部为零。 -/
theorem decideNextTerm_project (L : Word → Prop) [DecidablePred L] {c c' : QC.Config}
    (h : decideNextTerm L c c') (him : (Read c).im = false) :
    (c'.tape c.head).im = false := by
  rcases h with ⟨ht, _⟩ | ⟨w, rfl, hstep⟩
  · rw [him] at ht
    exact absurd ht (by decide)
  · rw [hstep]
    by_cases hw : L w
    · rw [if_pos hw]
      exact encTerm_classical w 0
    · rw [if_neg hw]
      exact encTerm_classical w 0

/-- 经典且控制状态非零的格局在这种机器下必停机（接受/拒绝格局均满足）。 -/
theorem decideNextTerm_halted_of (L : Word → Prop) [DecidablePred L] {c : QC.Config}
    (him : (Read c).im = false) (hs : c.state ≠ 0) :
    ∀ c' : QC.Config, ¬ decideNextTerm L c c' := by
  intro c' h
  rcases h with ⟨ht, _⟩ | ⟨w, hc, _⟩
  · rw [him] at ht
    exact absurd ht (by decide)
  · have hstate : c.state = 0 := by
      rw [hc]
      rfl
    exact hs hstate

/-- 单参数编码上的一步判定机器：给定任意 `L`（仅需经典可判定性以写 `if`），
从 `startTerm w` 一步跳到接受/拒绝格局。四公理由上面的引理给出。 -/
noncomputable def decideMachineTerm (L : Word → Prop) [DecidablePred L] : QC.Machine where
  next := decideNextTerm L
  trigger := decideNextTerm_trigger L
  quiet := decideNextTerm_quiet L
  frame := fun _ _ h _ hn => decideNextTerm_frame L h hn
  project := fun _ _ h him => decideNextTerm_project L h him

/-- 一步公式：从 `startTerm w` 的唯一后继是按 `L w` 选出的接受/拒绝格局。 -/
theorem decideMachineTerm_next (L : Word → Prop) [DecidablePred L] (w : Word)
    (c : QC.Config) :
    (decideMachineTerm L).next (startTerm w) c ↔
      c = (if L w then acceptCfgT w else rejectCfgT w) := by
  change decideNextTerm L (startTerm w) c ↔ _
  constructor
  · intro h
    rcases h with ⟨ht, _⟩ | ⟨w', hcw, hstep⟩
    · rw [startTerm_read_im_false w] at ht
      exact absurd ht (by decide)
    · have hw : w = w' := startTerm_injective hcw
      subst hw
      exact hstep
  · intro h
    exact Or.inr ⟨w, rfl, h⟩

theorem decideMachineTerm_halted_acceptCfgT (L : Word → Prop) [DecidablePred L] (w : Word) :
    Decision.Halted (decideMachineTerm L) (acceptCfgT w) :=
  decideNextTerm_halted_of (L := L) (acceptCfgT_read_im w)
    (by show (1 : Nat) ≠ 0; decide)

theorem decideMachineTerm_halted_rejectCfgT (L : Word → Prop) [DecidablePred L] (w : Word) :
    Decision.Halted (decideMachineTerm L) (rejectCfgT w) :=
  decideNextTerm_halted_of (L := L) (rejectCfgT_read_im w)
    (by show (2 : Nat) ≠ 0; decide)

/-- 单参数编码的一步接受：若 `L w`，从 `startTerm w` 一步到达停机接受格局。 -/
theorem decideMachineTerm_acceptsFrom (L : Word → Prop) [DecidablePred L] {w : Word}
    (hw : L w) :
    Decision.AcceptsFrom (decideMachineTerm L) PTrivial.acceptPred (startTerm w) := by
  refine ⟨acceptCfgT w, ?_, ?_, ?_⟩
  · exact Reach.tail (Reach.refl (startTerm w))
      ((decideMachineTerm_next L w (acceptCfgT w)).mpr (by rw [if_pos hw]))
  · exact decideMachineTerm_halted_acceptCfgT L w
  · exact acceptPred_acceptCfgT w

/-- 单参数编码的一步拒绝：若 `¬ L w`，从 `startTerm w` 一步到达停机拒绝格局。 -/
theorem decideMachineTerm_rejectsFrom (L : Word → Prop) [DecidablePred L] {w : Word}
    (hw : ¬ L w) :
    Decision.RejectsFrom (decideMachineTerm L) PTrivial.acceptPred (startTerm w) := by
  refine ⟨rejectCfgT w, ?_, ?_, ?_⟩
  · exact Reach.tail (Reach.refl (startTerm w))
      ((decideMachineTerm_next L w (rejectCfgT w)).mpr (by rw [if_neg hw]))
  · exact decideMachineTerm_halted_rejectCfgT L w
  · exact not_acceptPred_rejectCfgT w

/-- 单参数编码的一步判定机器判定任意语言 `L`。 -/
theorem decideMachineTerm_decidesLang (L : Word → Prop) [DecidablePred L] :
    PTrivial.DecidesLangOn startTerm (decideMachineTerm L) PTrivial.acceptPred L :=
  ⟨fun _ hw => decideMachineTerm_acceptsFrom L hw,
    fun _ hw => decideMachineTerm_rejectsFrom L hw⟩

/-- 从 `startTerm w` 出发的所有 run 长度 ≤ 1（一步停机）。 -/
theorem decideMachineTerm_time_one (L : Word → Prop) [DecidablePred L] (w : Word) :
    CBTMPoly.TimeBoundedFrom (decideMachineTerm L) (startTerm w) 1 := by
  intro c k hr
  cases hr with
  | refl => exact Nat.zero_le 1
  | step hnext hrest =>
      rcases hnext with ⟨ht, _⟩ | ⟨w₁, hcw, hstep⟩
      · rw [startTerm_read_im_false w] at ht
        exact absurd ht (by decide)
      · have hw : w = w₁ := startTerm_injective hcw
        subst hw
        rw [hstep] at hrest
        by_cases hLw : L w
        · rw [if_pos hLw] at hrest
          cases hrest with
          | refl => omega
          | step hnext2 _ => exact absurd hnext2 (decideMachineTerm_halted_acceptCfgT L w _)
        · rw [if_neg hLw] at hrest
          cases hrest with
          | refl => omega
          | step hnext2 _ => exact absurd hnext2 (decideMachineTerm_halted_rejectCfgT L w _)

/-- 单参数编码上的统一时间界 `1`。 -/
theorem decideMachineTerm_uniformTime (L : Word → Prop) [DecidablePred L] :
    PTrivial.UniformTimeOn startTerm (decideMachineTerm L) (fun _ : Nat => 1) :=
  fun w => decideMachineTerm_time_one L w

/-- 单参数编码上任何机器自动确定：初始带全经典，投影约束沿运行保持。 -/
theorem deterministicFrom_startTerm (M : QC.Machine) (w : Word) :
    CBTMPoly.DeterministicFrom M (startTerm w) := by
  intro c hrc c₁ c₂ h₁ h₂
  exact M.quiet c (M.noImag_reach hrc (startTerm_noImag w) c.head) c₁ c₂ h₁ h₂

/-- 单参数编码上的逐字 P 谓词：`decideMachineTerm L` 在 `startTerm w` 上多项式时间且确定。 -/
theorem decideMachineTerm_isPOnOn (L : Word → Prop) [DecidablePred L] (w : Word) :
    PTrivial.IsPOnOn startTerm (decideMachineTerm L) w :=
  ⟨⟨fun _ : Nat => 1, PTrivial.one_is_polynomial, decideMachineTerm_time_one L w⟩,
    deterministicFrom_startTerm (decideMachineTerm L) w⟩

/-- **单参数 + 任意 `next` 下 P 类退化到全体语言**（无需任何可判定性假设，经典逻辑取
`DecidablePred L`；`next` 是关系，直接按 `L` 的真值定义后继）。 -/
theorem all_languages_inPUniformOn_startTerm (L : Word → Prop) :
    PTrivial.InPUniformOn startTerm L := by
  classical
  refine ⟨decideMachineTerm L, PTrivial.acceptPred, fun _ : Nat => 1,
    PTrivial.one_is_polynomial, fun w => decideMachineTerm_time_one L w,
    fun w => decideMachineTerm_isPOnOn L w, decideMachineTerm_decidesLang L⟩

/-- **`single_param_needs_restricted_next`**：单参数编码解决了"编码无损"的问题，但
`next` 任意时 P 类仍是 top（一步机器判定任意 `L`）。因此还必须限制 `next`（局部/可计算，
及停机机制），见后续 `RestrictedNext`。 -/
theorem single_param_needs_restricted_next :
    ∀ L : Word → Prop, PTrivial.InPUniformOn startTerm L :=
  all_languages_inPUniformOn_startTerm

/-- 对 `startTerm` 的 P 类就是 top：`InPUniformOn startTerm = fun _ => True`。 -/
theorem single_param_P_top_on_startTerm :
    PTrivial.InPUniformOn startTerm = (fun _ : Word → Prop => True) := by
  funext L
  exact propext ⟨fun _ => trivial, fun _ => single_param_needs_restricted_next L⟩

/-- **`single_param_P_degenerate`**：单参数 + 任意 `next` 下 P 退化。这里用 `Local.start'`
（单参数编码 `Local.encode'` + 经典终止符 `endSym`）实例化 `PTrivial` 的精确结果：
对任意语言 `L`，`InPUniformOn Local.start' L` 成立。 -/
theorem single_param_P_degenerate :
    ∀ L : Word → Prop, PTrivial.InPUniformOn (QC.Local.start') L :=
  PTrivial.PTrivialOfInjectiveStart

/-- 旧的损失性反例 `{[]}` 在单参数编码下进入 P 类（与
`Decision.not_InP_CBTM_singleton_nil` 对照）。 -/
theorem singleton_nil_inPUniformOn_startTerm :
    PTrivial.InPUniformOn startTerm (fun w : Word => w = []) :=
  single_param_needs_restricted_next _

/-- **`startTerm_injective_P_nontrivial`**：`startTerm` 单射，因此旧编码下"P 类不含全部
可判定语言"的结论（`PTrivial.exists_decidable_not_inPUniform`）对 `startTerm` 失效：
不仅所有可判定语言都在 `InPUniformOn startTerm` 中，**所有**语言都在其中。 -/
theorem startTerm_injective_P_nontrivial :
    Function.Injective startTerm ∧
      (∀ L : Word → Prop, PTrivial.InPUniformOn startTerm L) ∧
      ¬ (∃ L : Word → Prop, Nonempty (DecidablePred L) ∧
        ¬ PTrivial.InPUniformOn startTerm L) := by
  refine ⟨startTerm_injective, single_param_needs_restricted_next, ?_⟩
  rintro ⟨L, _, hL⟩
  exact hL (single_param_needs_restricted_next L)

/-- **`bit_param_wrong_turn`**：对照"每 bit 一个参数"的错误方向。三条机检塌缩证据：

1. `BitParam.bitparam_no_separation`：逐位参数计数总被输入长度 `N` 界住，无法给出
   超过 `N` 的下界，因而不能分离；
2. `BitKappa.kappaB_eq_zero`：Boolean 层的最小证书长度恒为 `0`（逐位/布尔层塌缩）；
3. `PadBridge.padding_not_a_bridge`：padding 后的输入仍全经典，任何 CBTM 的运行
   永不分支，无法把 α/token 带入经典层。

把参数切细到每一位需要额外的分隔符/token 来标记参数边界；经典层没有 token，故这条
方向（"每 bit 参数化"）只会引入对分隔符的需求与塌缩，而不是无损修复。正确方向是把
整个输入当作**单个参数**，只需一个经典终止符（本文件 `encTerm`）。 -/
theorem bit_param_wrong_turn :
    (∀ (M : QC.Machine) (c₀ : QC.Config) (N : Nat),
        (∀ i < N, i ∈ BitParam.readSet M c₀) →
          ¬ ∃ f : Nat → Nat, N < f N ∧ f N ≤ BitParam.BitParamCount M c₀ N) ∧
      (∀ L : List Bool → Prop, BitKappa.kappaB L = 0) ∧
      (∀ (M : QC.Machine) (w : Word),
        NoImag (Decision.start (PadBridge.padBit w)).tape ∧
          (∀ c : QC.Config,
            Reach M.next (Decision.start (PadBridge.padBit w)) c → (Read c).im = false) ∧
          ¬ ∃ c : QC.Config, Reach M.next (Decision.start (PadBridge.padBit w)) c ∧
            ∃ c₁ c₂ : QC.Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) :=
  ⟨fun M c₀ N hread => BitParam.bitparam_no_separation M c₀ N hread,
   fun L => BitKappa.kappaB_eq_zero L,
   fun M w => PadBridge.padding_not_a_bridge M w⟩

/-! ## 公理审计 -/

#print axioms encTerm_classical
#print axioms encTerm_only_classical
#print axioms encTerm_prefix
#print axioms encTerm_term
#print axioms encTerm_term_iff
#print axioms encTerm_injective
#print axioms encTerm_eq_iff
#print axioms startTerm_injective
#print axioms startTerm_nil_ne_false
#print axioms start_lossy
#print axioms single_param_no_separator
#print axioms toBits_encTerm
#print axioms toBits_encode'
#print axioms encTerm_eq_encode'_on_data
#print axioms encTerm_term_encode'_term
#print axioms toBits_encTerm_eq_decode'_encode'
#print axioms projection_lossless
#print axioms decideMachineTerm_next
#print axioms decideMachineTerm_time_one
#print axioms decideMachineTerm_decidesLang
#print axioms deterministicFrom_startTerm
#print axioms all_languages_inPUniformOn_startTerm
#print axioms single_param_needs_restricted_next
#print axioms single_param_P_top_on_startTerm
#print axioms single_param_P_degenerate
#print axioms singleton_nil_inPUniformOn_startTerm
#print axioms startTerm_injective_P_nontrivial
#print axioms bit_param_wrong_turn

end SingleParam
end QC
