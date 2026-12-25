/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.FiniteTM
import Mathlib.Data.Fintype.Basic

/-!
# QC.PEq：有限 CBTM 的 `P = 经典 P`——三件簿记接口

本文件为「**框架内 `P = 经典 P`**」补齐最后的三件**簿记接口**（bookkeeping
interfaces），把 `QC.FiniteTM` 的**结构层面**双向模拟（`localOf` /
`finiteLocal_to_classical`）升级为**语言类层面**的等式。文件只做簿记闭环，不引入
任何新公理；所有结果机检（`#print axioms` 见文件末尾）。

## 三件接口（摘要）

### 接口 1：编码兼容（第 1 级）

* `wordToFin2 : QC.Decision.Word → List (Fin 2)`：`false ↦ 0`、`true ↦ 1`；
* `wordToFin2_injective`：单射；
* **最强的编码一致形式** `encode_eq_encodeWord_iff`：

  ```
  Local.encode' w n = FiniteTM.encodeWord' binTM (wordToFin2 w) n  ↔  n ≠ w.length
  ```

  即两个编码**逐点相等当且仅当 `n` 不是输入结束位置**。在词前缀 `n < w.length` 上
  完全一致（`encode_agree`）；在 `n = w.length` 处二者**必然不同**：`Local.encode'`
  放结束标记 `endSym = ⟨2, false⟩`，而 `ClassicalTM` 的 `encodeWord'` 用空白
  `blankIdx = ⟨0, _⟩` 补齐（`encode'_end_ne_encodeWord'_end`）；`n > w.length`
  处二者又一致（都是空白）。**这一差异是无条件、精确刻画的**：结束标记只是为了让
  `QC.Local.encode'` 单射，而 `List (Fin k)` 输入本身自带长度。
  另给出任意字母表（`2 ≤ T.k`）的一致版本 `encode_eq_encodeWord`：
  `QC.Decision.encode w = FiniteTM.encodeWord' T (wordToLetter T h w)`（无条件，
  且是**整条带**的等式——旧编码 `encode` 不含结束标记，故与 `encodeWord'` 完全一致）。

### 接口 2：停机约定（第 2 级）

* `HaltAt haltStates c := c.state ∈ haltStates`：**外部停机谓词**（由状态集给定）；
* `HaltsIn M haltStates c := ∃ c', Reach M.next c c' ∧ HaltAt haltStates c'`；
* `HaltStates T : Finset ℕ`（对 `ClassicalTM`）：在**所有**字母上 `delta = none` 的
  状态（状态值集合）。机检 `haltStates_halting`：其成员在任意格局上真停机；
  并**如实给出反例** `halting_not_imp_mem_HaltStates`：停机可以是**逐字母**的
  （`delta q i = none` 只对读到的 `i` 成立），此时状态可能不在 `HaltStates T` 中。
* **`halt_correspondence`**（无条件）：在嵌入 `embCfg` 下，
  `Halting T c`（`delta` 在 (state, read) 处为 `none`）当且仅当
  (i) `T` 在此格局无一步；(ii) 局部机器 `localOf T` 恰走**一条**"写回原符号、
  左移、状态不变"的兜底步 `haltTarget`；(iii) 该局部后继唯一；
  (iv) 局部机器在此格局**永不停机**（`¬ Decision.Halted`，由
  `localMachine_never_halted` 给出）。这正是"`LocalMachine` 结构上不能停机"的
  精确表述，也是必须引入外部停机谓词的原因。

### 接口 3：语言类等式（第 3 级）

* `InP_Classical L`：存在**真正有限**的经典图灵机 `T`、停机/接受状态集
  `haltStates`/`acceptStates` 与多项式 `poly`，使
  (i) 停机由状态集**外部确定**（`Halting T c ↔ c.state ∈ haltStates`）；
  (ii) 在长度 `n` 的全零输入上，**每条**经典 run 的长度 `≤ poly n`；
  (iii) 对**每个**输入字 `w`，从编码输入出发可达一个**真停机**格局，
  其状态属于 `acceptStates` 当且仅当 `L w`。
  其中 `2 ≤ T.k`（二元字母表能力）与 `T.q0.val = 0`（初始状态编号为 0）是
  **显式的规范化假设**：前者是编码 `Word → List (Fin T.k)` 所需，后者使
  `QC.Decision.start w`（状态 `0`）恰为经典初始格局的嵌入。两者都是标准
  图灵机的无害规范形（状态可重编号、字母表可二元化），但本文件**不**机检
  这两个规范化的保持性（见末尾诚实标注）。
* `InP_CBTMFin L`：`InP_CBTM` 的**有限**版本——存在 `FiniteLocal F`（有限字母表
  `Fin F.K`、有限状态 `Fin F.N` 的局部 CBTM）、外部停机状态集与接受状态集、
  多项式 `poly`，使 `truncMachine F haltStates`（把经典符号上落在 `haltStates`
  的行**截断**为无后继的局部机器，见 `truncMachine`）在长度 `n` 的全零输入上
  `TimeBoundedFrom _ _ (poly n)`，且它**判定** `L`（`DecidesLang`）。截断是
  "`LocalMachine` 不能停机"的唯一自然修复：局部机器本身永不停机，但外部状态集
  给出停机。
* **`PEquality_forward`**（无条件）：`InP_Classical L → QC.Decision.InP_CBTM L`。
  构造：由 `ClassicalTM` 直接造一台 `QC.Machine`（`truncMachine (ofClassicalTM T)`，
  即 `localOf T` 在停机状态处截断），它满足 CBTM 四公理；经典机的时间界翻译成
  CBTM 的时间界，经典停机翻译成 `Decision.Halted`（截断后的真停机）。
* **`PEquality_backward`**（带显式假设）：`InP_CBTMFin L → InP_Classical L`。
  构造：`truncClassical F haltStates`——把 `finiteLocal_to_classical F` 在停机状态
  行上改为 `none`；`finiteLocal_step_iff` 的（截断版）双向对应把局部 run 与经典
  run 一一对上，故有限 CBTM 的多项式时间界翻译回经典机的时间界。
* **`PEquality`**：`InP_Classical L ↔ InP_CBTMFin L`，即

  > **`P_CBTM^fin = P_classical`**（有限 CBTM 的 P = 经典 P，簿记闭环）。

  同时 `InP_CBTMFin L → QC.Decision.InP_CBTM L`（`InP_CBTMFin_to_InP_CBTM`），
  故 `PEquality_forward` 也直接落到框架原有的 `InP_CBTM` 上。
* **非空性 sanity check**：`InP_Classical_univ`（恒真语言）与
  `InP_Classical_empty`（空语言）给出具体见证（见证机为 `binTM`：`Fin 2`
  字母表、单状态、处处停机），`InP_CBTMFin_nonempty` 由 `PEquality` 搬运；
  说明两个类都**不是空的**，上述等式不是空洞的。
* 为了实现上面的翻译，本文件另定义了经典 `step` 关系的**精确步数 run**
  `RunStepsC` 与**时间界** `TimeBoundedC`（与 `QC.CBTMPoly.RunSteps` /
  `TimeBoundedFrom` 平行——后者的参数是一台 `QC.Machine`，而不是经典
  `step` 关系），以及 `step` 与 `stepTotal` 之间的桥接（`reach_total_of_reach_step`）。

## 无条件 vs 带显式假设（诚实清单）

**无条件（真正机检，无额外假设）**：

1. 第 1 级：`wordToFin2_injective`、`encode_agree`、
   `encode_eq_encodeWord_iff`、`encode'_end_ne_encodeWord'_end`、
   `encode_eq_encodeWord`（任意 `2 ≤ T.k`），以及所有编码的辅助引理。
2. 第 2 级：`HaltAt`/`HaltsIn` 的定义与单调性、`HaltStates` 及其成员引理、
   反例 `halting_not_imp_mem_HaltStates`、`halt_correspondence` 及四条分拆；
   局部机器"内部永不停机"的一切表述（`localMachine_never_halted` 的推论）。
3. 第 3 级：`PEquality_forward`（经典 → 框架 `InP_CBTM`，**无条件**）；
   `InP_CBTMFin_to_InP_CBTM`（有限 CBTM → 框架 `InP_CBTM`，**无条件**）；
   `truncMachine` 满足 `QC.Machine` 四公理（**无条件**）；
   `truncClassical` 与 `finiteLocal_to_classical` 的截断对应（**无条件**）。

**带显式假设**：

* `InP_Classical` 的定义内含两条**规范化假设**：`2 ≤ T.k`、`T.q0.val = 0`；
  并含"停机由状态集外部确定"的约定（`∀ c, Halting T c ↔ c.state ∈ haltStates`）。
  这些是**定义的一部分**，不是定理的隐含前提：`InP_Classical` 就是"用这类规范形
  经典机判定的语言类"。标准图灵机通过这些规范化保持 P 类不变，但**本文件没有
  机检**"任意经典 P 机 ⇒ 规范形经典机"（见末尾诚实标注）。
* `PEquality_backward` 的前提是有限版 `InP_CBTMFin`，而不是任意 CBTM 的
  `QC.Decision.InP_CBTM`。原因（机检）：`QC.Decision.InP_CBTM` 允许任意
  `QC.Machine`，其状态/字母表可以是无限的、`next` 可以是任意关系；并且
  `QC.Decision.DecidesLang` 用的是**内部**停机 `Decision.Halted`，而有限的
  `LocalMachine` **结构上从不停机**（`localMachine_never_halted`），故
  `DecidesLang` 对 `localOf_machine` 恒假。`InP_CBTMFin` 用外部停机状态集
  `haltStates` 修复这一点，这正是第 2 级接口的用途。
  `QC.Decision.InP_CBTM → InP_Classical` 在本文件框架内**不可证**（需要
  "任意 CBTM 都是有限局部 CBTM 且能编码停机"的假设）；本文件给出可证的最强形式。

## 诚实标注

> **这是「框架内 `P = 经典 P`」的簿记闭环；一般 CBTM（无限字母表/状态）不成立。**

更具体地说：

* 本文件的等式是 **`InP_Classical ↔ InP_CBTMFin`**，其中 `InP_CBTMFin` 显式限定
  **有限**字母表（`Fin F.K`）、**有限**状态（`Fin F.N`）与**外部停机状态集**。
  对无限字母表/状态的一般 CBTM，`QC.Decision.InP_CBTM` 的机器可以是非有限的
  任意关系，本文件的 `FiniteLocal → ClassicalTM` 提取与时间界翻译都失效，等式
  **不成立**（至少本文件没有给出、也不试图给出任何这样的构造）。
* `InP_Classical` 的规范化（二元字母表、`q0 = 0`、停机状态外部确定）是**入口约定**；
  "任意经典 P 机可化为该规范形"是标准但未机检的编译步骤。
* 时间界沿用 `QC.CBTMPoly` 的**精确步数**语义（`TimeBoundedFrom`）与
  `QC.Decision.InP_CBTM` 的**弱**形式（只在全零输入 `List.replicate n false` 上
  有 `poly n` 界）；`InP_CBTMFin` 与 `InP_Classical` 与之一致。
* 单向包含：`InP_CBTMFin → QC.Decision.InP_CBTM` 机检；反向**未机检**（且如上述
  在一般 CBTM 上不可证）。
* 未机检：多带/多字母表与单带二元表的标准等价、`InP_Classical` 规范化的保持性、
  `InP_CBTM` 的强一致版（`InP_CBTMUniform`）与本文件接口的对接。

## 机检状态（审计）

* 本文件以
  `lean -o .lake/build/lib/lean/QC/PEquality.olean QC/PEquality.lean`
  机检通过（**exit 0**），文件中**没有** `sorry` / `admit` / 自造 `axiom` /
  `native_decide`。
* 文件末尾的 `#print axioms` 显示：所有主定理（含 `halt_correspondence`、
  `encode_eq_encodeWord_iff`、`InP_Classical_to_InP_CBTMFin`、
  `InP_CBTMFin_to_InP_CBTM`、`InP_CBTMFin_to_InP_Classical`、
  `PEquality_forward`、`PEquality_backward`、`PEquality`）只依赖
  `propext`、`Quot.sound` 与 `Classical.choice`（Lean 内核/标准公理）；
  其中 `wordToFin2_injective` 连 `Quot.sound` 都不依赖，编码层引理不依赖
  `Classical.choice`。没有 `sorryAx`，也没有本文件新造的公理。

## 记号

* `Word = List Bool`（`QC.Decision.Word`）；`Config' T = (ℕ → Fin T.k) × ℕ × Fin T.m`；
* `Dir = Bool`（`false` 左移，`true` 右移），`moveHead` 为截断减法；
* `Local.encode'` 是带结束标记 `endSym` 的单射编码（`QC.LocalMachine`），
  `FiniteTM.encodeWord'` 是空白补齐的编码（`QC.FiniteTM`）。
-/

set_option autoImplicit false

namespace QC
namespace PEq

/-! ## 第 1 级：编码兼容 -/

/-- 输入串到二元有限字母表：`false ↦ 0`、`true ↦ 1`。 -/
def wordToFin2 : QC.Decision.Word → List (Fin 2) :=
  fun w => w.map (fun b => if b then 1 else 0)

/-- 二元字母表的字母映射（与 `wordToFin2` 中的匿名函数相同，便于给引理命名）。 -/
def bitFin (b : Bool) : Fin 2 := if b then 1 else 0

/-- `wordToFin2` 就是 `List.map bitFin`。 -/
theorem wordToFin2_eq_map (w : QC.Decision.Word) : wordToFin2 w = w.map bitFin := rfl

/-- `bitFin` 单射。 -/
theorem bitFin_injective : Function.Injective bitFin := by
  intro a b h
  cases a <;> cases b <;> simp_all [bitFin]

/-- **`wordToFin2` 单射**：不同输入串映射到不同的二元串。 -/
theorem wordToFin2_injective : Function.Injective wordToFin2 := by
  intro w w' h
  have h' : w.map bitFin = w'.map bitFin := by
    simpa [wordToFin2_eq_map] using h
  exact List.map_injective_iff.mpr bitFin_injective h'

/-- `wordToFin2` 保持长度。 -/
theorem wordToFin2_length (w : QC.Decision.Word) : (wordToFin2 w).length = w.length := by
  simp [wordToFin2]

/-! ### 任意非平凡字母表的字母映射 -/

/-- 位 `b` 在任意非平凡字母表 `Fin T.k` 中的字母（`false ↦ 0`、`true ↦ 1`）。 -/
def bitLetter (T : FiniteTM.ClassicalTM) (h : 2 ≤ T.k) (b : Bool) : Fin T.k :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- 输入串到任意非平凡字母表 `Fin T.k` 的字母串。 -/
def wordToLetter (T : FiniteTM.ClassicalTM) (h : 2 ≤ T.k) (w : QC.Decision.Word) :
    List (Fin T.k) :=
  w.map (bitLetter T h)

/-- `bitLetter` 的嵌入就是对应的位符号。 -/
theorem symOf_bitLetter (T : FiniteTM.ClassicalTM) (h : 2 ≤ T.k) (b : Bool) :
    FiniteTM.symOf T (bitLetter T h b) = QC.Decision.bitSym b := by
  cases b
  · show FiniteTM.symOf T (⟨0, _⟩ : Fin T.k) = QC.Decision.bitSym false
    rfl
  · show FiniteTM.symOf T (⟨1, _⟩ : Fin T.k) = QC.Decision.bitSym true
    rfl

/-- 二元空字母表见证机：字母表 `Fin 2`、单状态、处处停机（`delta = none`），仅为
说明编码兼容性的"宿主" `ClassicalTM`；它不参与任何真正的计算。 -/
def binTM : FiniteTM.ClassicalTM where
  k := 2
  m := 1
  hk := by decide
  hm := by decide
  delta := fun _ _ => none
  q0 := ⟨0, by decide⟩

/-- `bitLetter binTM` 就是 `bitFin`。 -/
theorem bitLetter_binTM (b : Bool) : bitLetter binTM (by decide) b = bitFin b := by
  cases b
  · show (⟨0, _⟩ : Fin 2) = (0 : Fin 2)
    rfl
  · show (⟨1, _⟩ : Fin 2) = (1 : Fin 2)
    rfl

/-- `wordToLetter binTM` 就是 `wordToFin2`。 -/
theorem wordToLetter_binTM (w : QC.Decision.Word) :
    wordToLetter binTM (by decide) w = wordToFin2 w := by
  unfold wordToLetter wordToFin2
  exact List.map_congr_left (fun b _ => bitLetter_binTM b)

/-- **整条带的编码一致**：`QC.Decision.encode`（旧编码，无结束标记）与
`FiniteTM.encodeWord'`（空白补齐）在任意非平凡字母表上**逐点相同**。 -/
theorem encode_eq_encodeWord (T : FiniteTM.ClassicalTM) (h : 2 ≤ T.k)
    (w : QC.Decision.Word) :
    QC.Decision.encode w = FiniteTM.encodeWord' T (wordToLetter T h w) := by
  funext n
  by_cases hn : n < w.length
  · rw [QC.Decision.encode_repr hn,
      FiniteTM.encodeWord'_get T _ (by simpa [wordToLetter] using hn)]
    have hcongr : ((w : List Bool).map (bitLetter T h)).get ⟨n, by simpa using hn⟩
        = bitLetter T h ((w : List Bool).get ⟨n, hn⟩) := by
      show (List.map (bitLetter T h) (w : List Bool)).get ⟨n, by simpa using hn⟩ = _
      simp only [List.get_eq_getElem, List.getElem_map]
    change QC.Decision.bitSym ((w : List Bool).get ⟨n, hn⟩) =
      FiniteTM.symOf T (((w : List Bool).map (bitLetter T h)).get
        ⟨n, by simpa [wordToLetter] using hn⟩)
    rw [hcongr]
    exact (symOf_bitLetter T h ((w : List Bool).get ⟨n, hn⟩)).symm
  · have hle : w.length ≤ n := Nat.le_of_not_lt hn
    rw [QC.Decision.encode_blank_after w n hle,
      FiniteTM.encodeWord'_pad T _ (by simpa [wordToLetter] using hle)]
    show QC.Decision.blank = FiniteTM.symOf T (FiniteTM.blankIdx T)
    rfl

/-- 二元编码与旧编码整条带相同。 -/
theorem encodeWord'_binTM (w : QC.Decision.Word) :
    FiniteTM.encodeWord' binTM (wordToFin2 w) = QC.Decision.encode w := by
  rw [← wordToLetter_binTM w]
  exact (encode_eq_encodeWord binTM (by decide) w).symm

/-- **词前缀上的编码一致（第 1 级要求的形式）**：
在输入长度以内，`QC.Local.encode'` 与 `FiniteTM.encodeWord' binTM (wordToFin2 w)`
逐位相同。 -/
theorem encode_agree (w : QC.Decision.Word) {n : Nat} (hn : n < w.length) :
    QC.Local.encode' w n = FiniteTM.encodeWord' binTM (wordToFin2 w) n := by
  rw [QC.Local.encode'_get hn, encodeWord'_binTM, QC.Decision.encode_repr hn]

/-- 输入长度之后，两个编码又一致（都是空白）。 -/
theorem encode_agree_after (w : QC.Decision.Word) {n : Nat} (hn : w.length < n) :
    QC.Local.encode' w n = FiniteTM.encodeWord' binTM (wordToFin2 w) n := by
  rw [QC.Local.encode'_blank w hn, encodeWord'_binTM,
    QC.Decision.encode_blank_after w n (Nat.le_of_lt hn)]

/-- **在输入结束处，两个编码必然不同**：`Local.encode'` 放结束标记
`endSym = ⟨2, false⟩`，而 `encodeWord'` 用空白 `⟨0, _⟩` 补齐。 -/
theorem encode'_end_ne_encodeWord'_end (w : QC.Decision.Word) :
    QC.Local.encode' w w.length ≠ FiniteTM.encodeWord' binTM (wordToFin2 w) w.length := by
  rw [QC.Local.encode'_end, encodeWord'_binTM,
    QC.Decision.encode_blank_after w w.length (Nat.le_refl _)]
  intro h
  have hre : (2 : Q) = 0 := congrArg QC.Symbol.re h
  exact (by decide : (2 : Q) ≠ 0) hre

/-- **最强的编码一致形式**：两个编码逐点相等**当且仅当**位置不是输入结束处。

* `n < w.length`：都是对应位符号（`encode_agree`）；
* `n = w.length`：`endSym ≠ blank`（`encode'_end_ne_encodeWord'_end`）；
* `n > w.length`：都是空白（`encode_agree_after`）。 -/
theorem encode_eq_encodeWord_iff (w : QC.Decision.Word) (n : Nat) :
    QC.Local.encode' w n = FiniteTM.encodeWord' binTM (wordToFin2 w) n ↔ n ≠ w.length := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy n w.length with hlt | heq | hgt
    · omega
    · subst heq
      exact absurd h (encode'_end_ne_encodeWord'_end w)
    · omega
  · intro hne
    rcases Nat.lt_or_ge n w.length with hlt | hge
    · exact encode_agree w hlt
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · exact absurd heq.symm hne
      · exact encode_agree_after w hgt

/-! ## 第 2 级：停机约定（外部停机谓词） -/

/-- **外部停机谓词**：控制状态落在给定的停机状态集内。

`QC.Local.LocalMachine` 结构上**不能**停机（每个经典符号上都恰有一条规则，
见 `FiniteTM.localMachine_never_halted`），故"停机"必须由框架层面的状态集
（`Decision.Halted` 之外的约定）**外部**给出。 -/
def HaltAt (haltStates : Finset Nat) (c : QC.Config) : Prop := c.state ∈ haltStates

/-- **从格局 `c` 出发在停机状态集内停机**：可达某个状态属于 `haltStates` 的格局。 -/
def HaltsIn (M : QC.Machine) (haltStates : Finset Nat) (c : QC.Config) : Prop :=
  ∃ c', QC.Reach M.next c c' ∧ HaltAt haltStates c'

/-- 时间界版的外部停机：在 `T` 步内到达停机状态。 -/
def HaltsInSteps (M : QC.Machine) (haltStates : Finset Nat) (c : QC.Config) (T : Nat) : Prop :=
  ∃ k, k ≤ T ∧ ∃ c', CBTMPoly.RunSteps M c k c' ∧ HaltAt haltStates c'

/-- 外部接受：到达一个停机状态且该状态属于接受状态集。 -/
def AcceptsIn (M : QC.Machine) (haltStates acceptStates : Finset Nat) (c : QC.Config) : Prop :=
  ∃ c', QC.Reach M.next c c' ∧ HaltAt haltStates c' ∧ HaltAt acceptStates c'

/-- 外部拒绝：到达一个停机状态且该状态**不**属于接受状态集。 -/
def RejectsIn (M : QC.Machine) (haltStates acceptStates : Finset Nat) (c : QC.Config) : Prop :=
  ∃ c', QC.Reach M.next c c' ∧ HaltAt haltStates c' ∧ ¬ HaltAt acceptStates c'

/-- 外部停机的单调性：停机状态集变大，停机仍成立。 -/
theorem haltsIn_mono {M : QC.Machine} {S S' : Finset Nat} {c : QC.Config}
    (hSS' : S ⊆ S') (h : HaltsIn M S c) : HaltsIn M S' c := by
  obtain ⟨c', hr, hc'⟩ := h
  exact ⟨c', hr, hSS' hc'⟩

/-- 外部停机沿可达关系向后传递。 -/
theorem haltsIn_of_reach {M : QC.Machine} {S : Finset Nat} {c d : QC.Config}
    (hr : QC.Reach M.next c d) (h : HaltsIn M S d) : HaltsIn M S c := by
  obtain ⟨c', hr', hc'⟩ := h
  exact ⟨c', QC.Reach.trans hr hr', hc'⟩

/-- **内部停机即外部停机**（对任意机器）：若 `Decision.Halted M c`，则对任何含
`c.state` 的停机状态集，`HaltsIn` 以零步成立。 -/
theorem haltsIn_of_halted {M : QC.Machine} {S : Finset Nat} {c : QC.Config}
    (_h : Decision.Halted M c) (hc : HaltAt S c) : HaltsIn M S c :=
  ⟨c, QC.Reach.refl c, hc⟩

/-- 局部机器的**语义停机**恒假：`Decision.Halted` 在局部机器上不可用。 -/
theorem localMachine_no_halted (L : QC.Local.LocalMachine) (c : QC.Config) :
    Decision.Halted (QC.Local.LocalMachine.toMachine L) c ↔ False :=
  ⟨fun h => FiniteTM.localMachine_never_halted L c h, False.elim⟩

/-- 特别地，`localOf T` 的内部停机谓词恒假，故**必须**使用外部停机谓词。 -/
theorem localOf_no_halted (T : FiniteTM.ClassicalTM) (c : QC.Config) :
    ¬ Decision.Halted (FiniteTM.localOf_machine T) c :=
  FiniteTM.localOf_never_halted T c

/-! ### `ClassicalTM` 的停机状态集 -/

/-- **经典图灵机的停机状态集**：在**所有**字母上 `delta = none` 的状态值。

这是"全局停机"的强约定。注意它可能是**空集**（当 `delta` 处处有定义时），见
`HaltStates_nonempty_iff`；也见反例 `halting_not_imp_mem_HaltStates`：停机通常是
**逐字母**的，不保证状态值属于此集合。 -/
noncomputable def HaltStates (T : FiniteTM.ClassicalTM) : Finset Nat := by
  classical
  exact ((Finset.univ : Finset (Fin T.m)).filter
    (fun q => ∀ i : Fin T.k, T.delta q i = none)).image Fin.val

/-- `HaltStates` 的成员刻画。 -/
theorem mem_HaltStates_iff (T : FiniteTM.ClassicalTM) {s : Nat} :
    s ∈ HaltStates T ↔ ∃ q : Fin T.m, q.val = s ∧ ∀ i : Fin T.k, T.delta q i = none := by
  unfold HaltStates
  classical
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [Finset.mem_filter] at hq
    exact ⟨q, rfl, hq.2⟩
  · rintro ⟨q, rfl, hq⟩
    exact ⟨q, by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ q, hq⟩, rfl⟩

/-- `HaltStates T` 中的状态值在**任意**格局上真停机。 -/
theorem haltStates_halting (T : FiniteTM.ClassicalTM) {c : FiniteTM.Config' T}
    (h : c.2.2.val ∈ HaltStates T) : FiniteTM.Halting T c := by
  obtain ⟨q, hq, hnone⟩ := (mem_HaltStates_iff T).mp h
  have hstate : c.2.2 = q := Fin.ext hq.symm
  unfold FiniteTM.Halting
  rw [hstate]
  exact hnone (c.1 c.2.1)

/-- 停机状态集非空 ⇔ 存在在所有字母上停机的状态。 -/
theorem HaltStates_nonempty_iff (T : FiniteTM.ClassicalTM) :
    (HaltStates T).Nonempty ↔ ∃ q : Fin T.m, ∀ i : Fin T.k, T.delta q i = none := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨q, -, hnone⟩ := (mem_HaltStates_iff T).mp hs
    exact ⟨q, hnone⟩
  · rintro ⟨q, hnone⟩
    exact ⟨q.val, (mem_HaltStates_iff T).mpr ⟨q, rfl, hnone⟩⟩

/-- 读单个字母时停机的机器：`delta q ⟨0, _⟩ = none`、其它字母有转移。 -/
def halfHaltTM : FiniteTM.ClassicalTM where
  k := 2
  m := 1
  hk := by decide
  hm := by decide
  delta := fun _ i => if i.val = 0 then none else some (i, false, ⟨0, by decide⟩)
  q0 := ⟨0, by decide⟩

/-- `halfHaltTM` 没有（全字母）停机状态。 -/
theorem halfHaltTM_HaltStates : HaltStates halfHaltTM = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨q, -, hnone⟩ := (mem_HaltStates_iff halfHaltTM).mp hs
  have h1 := hnone (⟨1, by decide⟩ : Fin 2)
  have hne : ((⟨1, by decide⟩ : Fin 2).val = 0) = False := by decide
  simp [halfHaltTM, hne] at h1

/-- **停机不蕴含"全局停机状态"**（如实处理逐字母停机）：存在经典机 `T` 与格局 `c`，
使 `T` 在 `c` 处停机（`delta = none`），但 `c` 的状态值**不**属于 `HaltStates T`。 -/
theorem halting_not_imp_mem_HaltStates :
    ∃ (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T),
      FiniteTM.Halting T c ∧ c.2.2.val ∉ HaltStates T := by
  refine ⟨halfHaltTM, (fun _ => ⟨0, by decide⟩, 0, ⟨0, by decide⟩), ?_, ?_⟩
  · show halfHaltTM.delta ⟨0, by decide⟩ ⟨0, by decide⟩ = none
    simp [halfHaltTM]
  · rw [halfHaltTM_HaltStates]
    exact Finset.notMem_empty _

/-! ### 嵌入下的停机对应（`halt_correspondence`） -/

/-- 嵌入的经典停机兜底格局，其带与经典格局相同（写回原符号）。 -/
theorem haltTarget_tape (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T) :
    (FiniteTM.embCfg T (FiniteTM.haltTarget T c)).tape = (FiniteTM.embCfg T c).tape := rfl

/-- 嵌入的经典停机兜底格局，其读写头左移一格（截断减法）。 -/
theorem haltTarget_head (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T) :
    (FiniteTM.embCfg T (FiniteTM.haltTarget T c)).head = (FiniteTM.embCfg T c).head - 1 := rfl

/-- 嵌入的经典停机兜底格局，其控制状态不变。 -/
theorem haltTarget_state (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T) :
    (FiniteTM.embCfg T (FiniteTM.haltTarget T c)).state = (FiniteTM.embCfg T c).state := rfl

/-- **经典停机 ⇒ 局部机器走"写回原符号、左移、状态不变"的兜底步**（无条件）。 -/
theorem halt_local_haltTarget (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T)
    (h : FiniteTM.Halting T c) :
    QC.Local.next (FiniteTM.localOf T) (FiniteTM.embCfg T c)
      (FiniteTM.embCfg T (FiniteTM.haltTarget T c)) :=
  (FiniteTM.localOf_step_iff_none T c h _).mpr rfl

/-- **经典停机 ⇒ 局部后继唯一**：局部机器在嵌入的停机格局上唯一的后继就是兜底步。 -/
theorem halt_local_unique (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T)
    (h : FiniteTM.Halting T c) :
    ∀ c' : QC.Config, QC.Local.next (FiniteTM.localOf T) (FiniteTM.embCfg T c) c' →
      c' = FiniteTM.embCfg T (FiniteTM.haltTarget T c) :=
  fun c' hc' => (FiniteTM.localOf_step_iff_none T c h c').mp hc'

/-- **经典停机 ⇒ 局部机器在该格局永不停机**（`localMachine_never_halted` 的直接推论）。 -/
theorem halt_local_never_halted (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T)
    (_h : FiniteTM.Halting T c) :
    ¬ Decision.Halted (FiniteTM.localOf_machine T) (FiniteTM.embCfg T c) :=
  FiniteTM.localOf_never_halted T _

/-- **`halt_correspondence`（第 2 级核心，无条件）**：

在嵌入 `embCfg` 下，经典停机（`delta` 在 (state, read) 处为 `none`）**当且仅当**：

1. 经典机器在此格局无一步（`halting_iff_no_step`）；
2. 局部机器恰好走一条"写回原符号、左移、状态不变"的兜底步；
3. 该局部后继是唯一的；
4. 局部机器在该格局**永不停机**（内部停机谓词恒假）。

其中 2–4 是 `localOf_step_iff_none` 与 `localMachine_never_halted` 的直接推论；
1 与 `halting_iff_no_step` 是定义级别的等价。 -/
theorem halt_correspondence (T : FiniteTM.ClassicalTM) (c : FiniteTM.Config' T) :
    FiniteTM.Halting T c ↔
      (∀ c' : FiniteTM.Config' T, ¬ FiniteTM.step T c c') ∧
      QC.Local.next (FiniteTM.localOf T) (FiniteTM.embCfg T c)
        (FiniteTM.embCfg T (FiniteTM.haltTarget T c)) ∧
      (∀ c' : QC.Config, QC.Local.next (FiniteTM.localOf T) (FiniteTM.embCfg T c) c' →
        c' = FiniteTM.embCfg T (FiniteTM.haltTarget T c)) ∧
      ¬ Decision.Halted (FiniteTM.localOf_machine T) (FiniteTM.embCfg T c) := by
  constructor
  · intro h
    exact ⟨(FiniteTM.halting_iff_no_step T c).mp h,
      halt_local_haltTarget T c h, halt_local_unique T c h, halt_local_never_halted T c h⟩
  · rintro ⟨hno, -, -, -⟩
    exact (FiniteTM.halting_iff_no_step T c).mpr hno

/-! ### `ClassicalTM` 侧的外部停机 -/

/-- `ClassicalTM` 的外部停机谓词（由状态集给定）。 -/
def HaltAtC (T : FiniteTM.ClassicalTM) (haltStates : Finset Nat)
    (c : FiniteTM.Config' T) : Prop := c.2.2.val ∈ haltStates

/-- `ClassicalTM` 的外部停机：经典 `step` 可达状态属于停机状态集。 -/
def HaltsInC (T : FiniteTM.ClassicalTM) (haltStates : Finset Nat)
    (c : FiniteTM.Config' T) : Prop :=
  ∃ c', QC.Reach (FiniteTM.step T) c c' ∧ HaltAtC T haltStates c'

/-- 真停机（`delta = none`）蕴含在任意含该状态的停机状态集上的外部停机（零步）。 -/
theorem haltsInC_of_halting (T : FiniteTM.ClassicalTM) {haltStates : Finset Nat}
    {c : FiniteTM.Config' T} (_h : FiniteTM.Halting T c)
    (hc : c.2.2.val ∈ haltStates) : HaltsInC T haltStates c :=
  ⟨c, QC.Reach.refl c, hc⟩

/-! ### 经典 run 的精确步数（`step` 与 `stepTotal` 的联结点） -/

/-- 经典图灵机的精确步数 run：从 `c` 出发恰好 `k` 步到达 `c'`。 -/
inductive RunStepsC (T : FiniteTM.ClassicalTM) :
    FiniteTM.Config' T → Nat → FiniteTM.Config' T → Prop
  | refl (c : FiniteTM.Config' T) : RunStepsC T c 0 c
  | step {c c' c'' : FiniteTM.Config' T} {k : Nat} :
      FiniteTM.step T c c' → RunStepsC T c' k c'' → RunStepsC T c (k + 1) c''

/-- `k+1` 步经典 run 的一步拆解。 -/
theorem runStepsC_succ {T : FiniteTM.ClassicalTM} {c c' : FiniteTM.Config' T} {k : Nat} :
    RunStepsC T c (k + 1) c' ↔
      ∃ d : FiniteTM.Config' T, FiniteTM.step T c d ∧ RunStepsC T d k c' := by
  constructor
  · intro h
    cases h with
    | step hnext hrest => exact ⟨_, hnext, hrest⟩
  · rintro ⟨d, hnext, hrest⟩
    exact RunStepsC.step hnext hrest

/-- 经典精确步数 run 的拼接。 -/
theorem runStepsC_trans {T : FiniteTM.ClassicalTM} {c c₁ c₂ : FiniteTM.Config' T} {k l : Nat}
    (h₁ : RunStepsC T c k c₁) (h₂ : RunStepsC T c₁ l c₂) :
    RunStepsC T c (k + l) c₂ := by
  revert h₂
  induction h₁ with
  | refl => intro h₂; simpa using h₂
  | step hstep _ ih =>
      intro h₂
      rw [Nat.add_right_comm]
      exact RunStepsC.step hstep (ih h₂)

/-- 经典精确步数 run 给出 `Reach`。 -/
theorem runStepsC_reach {T : FiniteTM.ClassicalTM} {c c' : FiniteTM.Config' T} {k : Nat}
    (h : RunStepsC T c k c') : QC.Reach (FiniteTM.step T) c c' := by
  induction h with
  | refl => exact QC.Reach.refl _
  | step hstep _ ih =>
      exact QC.Reach.trans (QC.Reach.tail (QC.Reach.refl _) hstep) ih

/-- `Reach` 等价于存在精确步数 run。 -/
theorem reach_iff_exists_runStepsC {T : FiniteTM.ClassicalTM} {c c' : FiniteTM.Config' T} :
    QC.Reach (FiniteTM.step T) c c' ↔ ∃ k : Nat, RunStepsC T c k c' := by
  constructor
  · intro hr
    induction hr with
    | refl => exact ⟨0, RunStepsC.refl c⟩
    | tail _ hstep ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, runStepsC_trans hk (RunStepsC.step hstep (RunStepsC.refl _))⟩
  · rintro ⟨k, hk⟩
    exact runStepsC_reach hk

/-- **经典时间界**：从 `c₀` 出发的**每一条**经典 run 的长度都不超过 `T`。 -/
def TimeBoundedC (T : FiniteTM.ClassicalTM) (c₀ : FiniteTM.Config' T) (T' : Nat) : Prop :=
  ∀ c k, RunStepsC T c₀ k c → k ≤ T'

/-- 经典时间界的单调性。 -/
theorem timeBoundedC_mono {T : FiniteTM.ClassicalTM} {c₀ : FiniteTM.Config' T}
    {T₁ T₂ : Nat} (h : TimeBoundedC T c₀ T₁) (hT : T₁ ≤ T₂) : TimeBoundedC T c₀ T₂ :=
  fun c k hr => Nat.le_trans (h c k hr) hT

/-- 经典 `step` run 也是 `stepTotal` run（`step` 蕴含 `stepTotal`）。 -/
theorem reach_total_of_reach_step {T : FiniteTM.ClassicalTM}
    {c d : FiniteTM.Config' T} (h : QC.Reach (FiniteTM.step T) c d) :
    QC.Reach (FiniteTM.stepTotal T) c d := by
  induction h with
  | refl => exact QC.Reach.refl _
  | tail _ hstep ih => exact QC.Reach.tail ih (FiniteTM.stepTotal_of_step T hstep)

/-- **经典真停机 ⇒ 局部外部停机**：若经典机在 `haltStates` 内真停机，则局部机器
从嵌入格局出发在 `haltStates` 内外部停机（零步，因为嵌入的停机格局状态相同）。 -/
theorem haltsIn_local_of_haltsInC (T : FiniteTM.ClassicalTM) (haltStates : Finset Nat)
    {c : FiniteTM.Config' T} (h : HaltsInC T haltStates c) :
    HaltsIn (FiniteTM.localOf_machine T) haltStates (FiniteTM.embCfg T c) := by
  obtain ⟨c', hr, hc'⟩ := h
  have htotal : QC.Reach (FiniteTM.stepTotal T) c c' := reach_total_of_reach_step hr
  have hlocal : QC.Reach (FiniteTM.localOf_machine T).next
      (FiniteTM.embCfg T c) (FiniteTM.embCfg T c') :=
    FiniteTM.localOf_reach_of_stepTotal T htotal
  exact ⟨FiniteTM.embCfg T c', hlocal, hc'⟩

/-! ### 诚实说明：外部停机的两个方向

* `haltsIn_local_of_haltsInC`（**无条件**）：经典真停机（`Halting`）在
  `haltStates` 内 ⇒ 局部机器从嵌入格局出发在 `haltStates` 内外部停机。
* 反向（局部外部停机 ⇒ 经典真停机）对一般 `ClassicalTM` **不**无条件成立：
  局部机器在经典停机处会继续走 `haltTarget` 兜底步（状态不变、可能左移），
  而经典停机可能是**逐字母**的（`halting_not_imp_mem_HaltStates`），
  "状态值落在 `haltStates` 内"本身不保证 `delta = none`，也不保证经典 run
  在到达该状态时就停留。第 3 级用**更强的入口条件**
  `∀ c, FiniteTM.Halting T c ↔ c.2.2.val ∈ haltStates`
  （它是 `InP_Classical` 定义的一部分）使反向成立；`truncMachine` /
  `truncClassical` 的对应定理（`truncMachine_next_emb_iff_ofClassical`、
  `halted_trunc_emb_iff_ofClassical` 等）正是这一约定的机检实现。 -/

/-! ## 第 3 级：语言类与 P 等式 -/

/-! ### 截断机器：让"外部停机"成为真停机

`QC.Local.LocalMachine` 在经典符号上恰有一条规则，故其 `next` 在每个经典格局上
非空，`Decision.Halted` **恒假**（`FiniteTM.localMachine_never_halted`）。
`truncMachine F haltStates` 的做法：在读到经典符号且控制状态属于 `haltStates` 的
格局上**删除**所有后继。这样截断后的 `QC.Machine` 真正停机，且停机位置正是外部
停机状态集；token 符号上的分支规则保持不变（`trigger` 公理仍然成立）。 -/

/-- 把有限局部机器在外部停机状态处**截断**：读到经典符号且控制状态属于
`haltStates` 时无后继，其它情况沿用原局部转移表。 -/
def truncMachine (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat) : QC.Machine where
  next c c' := QC.Local.next F.L c c' ∧ ¬ (c.state ∈ haltStates ∧ (QC.Read c).im = false)
  trigger := by
    intro c hc
    obtain ⟨c₁, c₂, h₁, h₂, hne⟩ := QC.Local.trigger_ax F.L c hc
    exact ⟨c₁, c₂, ⟨h₁, fun hk => by rw [hc] at hk; exact Bool.noConfusion hk.2⟩,
      ⟨h₂, fun hk => by rw [hc] at hk; exact Bool.noConfusion hk.2⟩, hne⟩
  quiet := by
    intro c hc c₁ c₂ h₁ h₂
    by_cases hk : c.state ∈ haltStates
    · exact absurd h₁.2 (fun hkk => hkk ⟨hk, hc⟩)
    · exact QC.Local.quiet_ax F.L c hc c₁ c₂ h₁.1 h₂.1
  frame := by
    intro c c' h n hn
    exact QC.Local.frame_ax F.L c c' h.1 n hn
  project := by
    intro c c' h him
    exact QC.Local.project_ax F.L c c' h.1 him

/-- `truncMachine` 的后继关系的展开。 -/
theorem truncMachine_next (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat)
    (c c' : QC.Config) :
    (truncMachine F haltStates).next c c' ↔
      QC.Local.next F.L c c' ∧ ¬ (c.state ∈ haltStates ∧ (QC.Read c).im = false) :=
  Iff.rfl

/-- **截断机器的停机刻画**：读到经典符号时，`Decision.Halted` 恰为外部停机
（控制状态属于 `haltStates`）。 -/
theorem truncMachine_halted_iff (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat)
    {c : QC.Config} (him : (QC.Read c).im = false) :
    Decision.Halted (truncMachine F haltStates) c ↔ c.state ∈ haltStates := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨c', hc'⟩ := FiniteTM.localMachine_exists_next F.L c
    exact h c' ⟨hc', fun hkk => hk hkk.1⟩
  · intro hk c' hc'
    exact hc'.2 ⟨hk, him⟩

/-- **起始格局的嵌入**：规范化（`2 ≤ T.k`、`T.q0.val = 0`）下，
`QC.Decision.start w` 恰为经典初始格局 `start' T (wordToLetter T hbits w)` 的嵌入。 -/
theorem start_eq_emb_ofClassical (T : FiniteTM.ClassicalTM) (hbits : 2 ≤ T.k)
    (hq0 : T.q0.val = 0) (w : QC.Decision.Word) :
    QC.Decision.start w =
      FiniteTM.embCfg T (FiniteTM.start' T (wordToLetter T hbits w)) := by
  apply CBTMPoly.config_ext
  · show QC.Decision.encode w = FiniteTM.encodeWord' T (wordToLetter T hbits w)
    exact encode_eq_encodeWord T hbits w
  · rfl
  · show (0 : Nat) = T.q0.val
    exact hq0.symm

/-- **经典 P 类（有限经典图灵机）**。

存在真正有限的经典图灵机 `T`、停机状态集 `haltStates`、接受状态集
`acceptStates` 与多项式 `poly`，使得：

1. **规范化入口**：`2 ≤ T.k`（字母表至少二元，用于表示输入位）且
   `T.q0.val = 0`（初始状态编号为 0，使 `QC.Decision.start w` 恰为经典初始格局的嵌入）；
2. **停机由状态集外部确定**：`∀ c, Halting T c ↔ c.2.2.val ∈ haltStates`；
3. **多项式时间**：在长度 `n` 的全零输入上，每条经典 run 的长度 `≤ poly n`；
4. **判定**：对每个输入字 `w`，从编码输入出发可达一个真停机格局，且其状态属于
   `acceptStates` 当且仅当 `L w`。

第 1、2 条是**定义内的显式规范化假设**，见文件头的诚实清单。 -/
def InP_Classical (L : QC.Decision.Word → Prop) : Prop :=
  ∃ (T : FiniteTM.ClassicalTM) (hbits : 2 ≤ T.k)
    (haltStates acceptStates : Finset Nat) (poly : Nat → Nat),
    CBTMPoly.IsPolynomial poly ∧
      T.q0.val = 0 ∧
      (∀ c : FiniteTM.Config' T, FiniteTM.Halting T c ↔ c.2.2.val ∈ haltStates) ∧
      (∀ n : Nat, TimeBoundedC T
        (FiniteTM.start' T (wordToLetter T hbits (List.replicate n false))) (poly n)) ∧
      (∀ w : QC.Decision.Word,
        ∃ c' : FiniteTM.Config' T,
          QC.Reach (FiniteTM.step T) (FiniteTM.start' T (wordToLetter T hbits w)) c' ∧
            FiniteTM.Halting T c' ∧ (c'.2.2.val ∈ acceptStates ↔ L w))

/-- `InP_Classical` 的定义展开。 -/
theorem InP_Classical_iff (L : QC.Decision.Word → Prop) :
    InP_Classical L ↔
      ∃ (T : FiniteTM.ClassicalTM) (hbits : 2 ≤ T.k)
        (haltStates acceptStates : Finset Nat) (poly : Nat → Nat),
        CBTMPoly.IsPolynomial poly ∧
          T.q0.val = 0 ∧
          (∀ c : FiniteTM.Config' T, FiniteTM.Halting T c ↔ c.2.2.val ∈ haltStates) ∧
          (∀ n : Nat, TimeBoundedC T
            (FiniteTM.start' T (wordToLetter T hbits (List.replicate n false))) (poly n)) ∧
          (∀ w : QC.Decision.Word,
            ∃ c' : FiniteTM.Config' T,
              QC.Reach (FiniteTM.step T) (FiniteTM.start' T (wordToLetter T hbits w)) c' ∧
                FiniteTM.Halting T c' ∧ (c'.2.2.val ∈ acceptStates ↔ L w)) :=
  Iff.rfl

/-- **有限 CBTM 的 P 类**：`InP_CBTM` 的**有限**版本。

存在 `FiniteLocal F`（有限字母表 `Fin F.K`、有限状态 `Fin F.N`）、外部停机/接受
状态集与多项式 `poly`，使截断机器 `truncMachine F haltStates`
（i）在长度 `n` 的全零输入上有 `poly n` 精确步数时间界；
（ii）真正**判定** `L`（用 `QC.Decision.DecidesLang`，其中 `Decision.Halted` 由截断
给出）。这就是"有限局部 CBTM 的 P 类"。 -/
def InP_CBTMFin (L : QC.Decision.Word → Prop) : Prop :=
  ∃ (F : FiniteTM.FiniteLocal) (_ : 2 ≤ F.K)
    (haltStates acceptStates : Finset Nat) (poly : Nat → Nat),
    CBTMPoly.IsPolynomial poly ∧
      (∀ n : Nat, CBTMPoly.TimeBoundedFrom (truncMachine F haltStates)
        (QC.Decision.start (List.replicate n false)) (poly n)) ∧
      QC.Decision.DecidesLang (truncMachine F haltStates)
        (fun c : QC.Config => c.state ∈ acceptStates) L

/-- `InP_CBTMFin` 的定义展开。 -/
theorem InP_CBTMFin_iff (L : QC.Decision.Word → Prop) :
    InP_CBTMFin L ↔
      ∃ (F : FiniteTM.FiniteLocal) (_ : 2 ≤ F.K)
        (haltStates acceptStates : Finset Nat) (poly : Nat → Nat),
        CBTMPoly.IsPolynomial poly ∧
          (∀ n : Nat, CBTMPoly.TimeBoundedFrom (truncMachine F haltStates)
            (QC.Decision.start (List.replicate n false)) (poly n)) ∧
          QC.Decision.DecidesLang (truncMachine F haltStates)
            (fun c : QC.Config => c.state ∈ acceptStates) L :=
  Iff.rfl

/-! ### 有限 CBTM P 类 → 框架 `InP_CBTM`（无条件） -/

/-- **`InP_CBTMFin → QC.Decision.InP_CBTM`**（无条件）：截断机器就是一台真正的
`QC.Machine`；时间界直接搬运，确定性由"输入全经典 + 投影约束"自动给出
（`QC.Machine.quiet` 在经典读符号上生效）。 -/
theorem InP_CBTMFin_to_InP_CBTM {L : QC.Decision.Word → Prop} (h : InP_CBTMFin L) :
    QC.Decision.InP_CBTM L := by
  obtain ⟨F, -, haltStates, acceptStates, poly, hp, htime, hdec⟩ := h
  refine ⟨truncMachine F haltStates, fun c : QC.Config => c.state ∈ acceptStates, ?_, hdec⟩
  intro n
  refine ⟨⟨poly, hp, htime n⟩, ?_⟩
  intro c hrc c₁ c₂ h₁ h₂
  have him : (QC.Read c).im = false :=
    (truncMachine F haltStates).noImag_reach hrc
      (QC.Decision.start_noImag (List.replicate n false)) c.head
  exact (truncMachine F haltStates).quiet c him c₁ c₂ h₁ h₂

/-! ### `localOf T` 的截断与经典 `step` 的对应（构造侧） -/

/-- **截断机器在嵌入格局上的后继刻画**（`ofClassicalTM` 版本）：截断机器的后继
恰为经典 `step` 后继的嵌入。 -/
theorem truncMachine_next_emb_iff_ofClassical (T : FiniteTM.ClassicalTM)
    (haltStates : Finset Nat)
    (hconv : ∀ c : FiniteTM.Config' T, FiniteTM.Halting T c ↔ c.2.2.val ∈ haltStates)
    (c : FiniteTM.Config' T) (c' : QC.Config) :
    (truncMachine (FiniteTM.ofClassicalTM T) haltStates).next (FiniteTM.embCfg T c) c' ↔
      ∃ d : FiniteTM.Config' T, FiniteTM.step T c d ∧ c' = FiniteTM.embCfg T d := by
  constructor
  · rintro ⟨hnext, hkeep⟩
    have hread : (QC.Read (FiniteTM.embCfg T c)).im = false := rfl
    have hnotS : c.2.2.val ∉ haltStates := fun hS => hkeep ⟨hS, hread⟩
    have hnh : ¬ FiniteTM.Halting T c := fun hh => hnotS ((hconv c).mp hh)
    have hsome : ∃ r, T.delta c.2.2 (c.1 c.2.1) = some r := by
      obtain ⟨o, ho⟩ : ∃ o, T.delta c.2.2 (c.1 c.2.1) = o := ⟨_, rfl⟩
      cases o with
      | none => exact absurd ho hnh
      | some r => exact ⟨r, ho⟩
    exact (FiniteTM.localOf_step_iff_step T c hsome c').mp hnext
  · rintro ⟨d, hstep, rfl⟩
    refine ⟨FiniteTM.localOf_step_of_step T hstep, ?_⟩
    rintro ⟨hS, -⟩
    exact FiniteTM.not_step_of_halting T ((hconv c).mpr hS) d hstep

/-- **截断机器在嵌入格局上的停机刻画**：`Decision.Halted` 恰为经典真停机。 -/
theorem halted_trunc_emb_iff_ofClassical (T : FiniteTM.ClassicalTM)
    (haltStates : Finset Nat)
    (hconv : ∀ c : FiniteTM.Config' T, FiniteTM.Halting T c ↔ c.2.2.val ∈ haltStates)
    (c : FiniteTM.Config' T) :
    Decision.Halted (truncMachine (FiniteTM.ofClassicalTM T) haltStates)
        (FiniteTM.embCfg T c) ↔ FiniteTM.Halting T c := by
  constructor
  · intro h
    refine (FiniteTM.halting_iff_no_step T c).mpr (fun d hstep => ?_)
    exact h (FiniteTM.embCfg T d)
      ((truncMachine_next_emb_iff_ofClassical T haltStates hconv c (FiniteTM.embCfg T d)).mpr
        ⟨d, hstep, rfl⟩)
  · intro h c' hc'
    obtain ⟨d, hstep, -⟩ :=
      (truncMachine_next_emb_iff_ofClassical T haltStates hconv c c').mp hc'
    exact (FiniteTM.halting_iff_no_step T c).mp h d hstep

/-- **截断机器的 run 就是经典 run**：从嵌入格局 `embCfg T a` 出发的截断 run，
其终点是嵌入的经典格局，且步数完全相同。 -/
theorem runSteps_trunc_emb_ofClassical (T : FiniteTM.ClassicalTM) (haltStates : Finset Nat)
    (hconv : ∀ c : FiniteTM.Config' T, FiniteTM.Halting T c ↔ c.2.2.val ∈ haltStates) :
    ∀ (a : FiniteTM.Config' T) (k : Nat) (c : QC.Config),
      CBTMPoly.RunSteps (truncMachine (FiniteTM.ofClassicalTM T) haltStates)
        (FiniteTM.embCfg T a) k c →
        ∃ d : FiniteTM.Config' T, c = FiniteTM.embCfg T d ∧ RunStepsC T a k d := by
  intro a k
  induction k generalizing a with
  | zero =>
      intro c hr
      rw [CBTMPoly.runSteps_zero_iff] at hr
      exact ⟨a, hr, RunStepsC.refl a⟩
  | succ k ih =>
      intro c hr
      obtain ⟨c₁, hnext, hrest⟩ := CBTMPoly.runSteps_succ.mp hr
      obtain ⟨d₁, hstep, hc₁⟩ :=
        (truncMachine_next_emb_iff_ofClassical T haltStates hconv a c₁).mp hnext
      rw [hc₁] at hrest
      obtain ⟨d, hc, hrd⟩ := ih d₁ c hrest
      exact ⟨d, hc, RunStepsC.step hstep hrd⟩

/-- **经典 run ⇒ 截断机器的 run**（嵌入保持 run）。 -/
theorem reach_trunc_of_classical (T : FiniteTM.ClassicalTM) (haltStates : Finset Nat)
    (hconv : ∀ c : FiniteTM.Config' T, FiniteTM.Halting T c ↔ c.2.2.val ∈ haltStates)
    {a b : FiniteTM.Config' T} (h : QC.Reach (FiniteTM.step T) a b) :
    QC.Reach (truncMachine (FiniteTM.ofClassicalTM T) haltStates).next
      (FiniteTM.embCfg T a) (FiniteTM.embCfg T b) := by
  induction h with
  | refl => exact QC.Reach.refl _
  | tail hreach hstep ih =>
      refine QC.Reach.tail ih ?_
      exact (truncMachine_next_emb_iff_ofClassical T haltStates hconv _ _).mpr ⟨_, hstep, rfl⟩

/-- **经典 P 类 → 有限 CBTM 的 P 类**（`PEquality` 的"正向"构件）。

由 `InP_Classical` 的见证直接造 `FiniteLocal := ofClassicalTM T`，并在停机状态处
截断。经典机的多项式时间界翻译为截断机器的精确步数界（`runSteps_trunc_emb_ofClassical`
给出步数相同），经典停机翻译为 `Decision.Halted`。 -/
theorem InP_Classical_to_InP_CBTMFin {L : QC.Decision.Word → Prop}
    (hL : InP_Classical L) : InP_CBTMFin L := by
  obtain ⟨T, hbits, haltStates, acceptStates, poly, hp, hq0, hconv, htime, hdec⟩ := hL
  refine ⟨FiniteTM.ofClassicalTM T, hbits, haltStates, acceptStates, poly, hp, ?_, ?_⟩
  · -- 时间界
    intro n c k hr
    have hstart : QC.Decision.start (List.replicate n false) =
        FiniteTM.embCfg T
          (FiniteTM.start' T (wordToLetter T hbits (List.replicate n false))) :=
      start_eq_emb_ofClassical T hbits hq0 _
    rw [hstart] at hr
    obtain ⟨d, -, hrd⟩ :=
      runSteps_trunc_emb_ofClassical T haltStates hconv
        (a := FiniteTM.start' T (wordToLetter T hbits (List.replicate n false))) k c hr
    exact htime n d k hrd
  · -- 判定
    constructor
    · intro w hw
      obtain ⟨d, hrd, hhalt, hA⟩ := hdec w
      refine ⟨FiniteTM.embCfg T d, ?_, ?_, ?_⟩
      · have hstart : QC.Decision.start w =
            FiniteTM.embCfg T (FiniteTM.start' T (wordToLetter T hbits w)) :=
          start_eq_emb_ofClassical T hbits hq0 w
        rw [hstart]
        exact reach_trunc_of_classical T haltStates hconv hrd
      · exact (halted_trunc_emb_iff_ofClassical T haltStates hconv d).mpr hhalt
      · exact hA.mpr hw
    · intro w hw
      obtain ⟨d, hrd, hhalt, hA⟩ := hdec w
      refine ⟨FiniteTM.embCfg T d, ?_, ?_, ?_⟩
      · have hstart : QC.Decision.start w =
            FiniteTM.embCfg T (FiniteTM.start' T (wordToLetter T hbits w)) :=
          start_eq_emb_ofClassical T hbits hq0 w
        rw [hstart]
        exact reach_trunc_of_classical T haltStates hconv hrd
      · exact (halted_trunc_emb_iff_ofClassical T haltStates hconv d).mpr hhalt
      · exact fun hF => hw (hA.mp hF)

/-! ### 截断经典机器：从有限局部 CBTM 提取真正的经典图灵机 -/

/-- **截断经典机器**：把 `finiteLocal_to_classical F` 在停机状态行上改为 `none`
（真停机），其它行保持不变。这是从有限局部 CBTM 得到"会停机的经典图灵机"的
关键构造。 -/
noncomputable def truncClassical (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat) :
    FiniteTM.ClassicalTM where
  k := F.K
  m := F.N
  hk := F.hK
  hm := F.hN
  delta := fun q i => if q.val ∈ haltStates then none else some (F.deltaAt q i)
  q0 := ⟨0, F.hN⟩

/-- `truncClassical` 的转移表展开。 -/
theorem truncClassical_delta (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat)
    (q : Fin F.N) (i : Fin F.K) :
    (truncClassical F haltStates).delta q i =
      if q.val ∈ haltStates then none else some (F.deltaAt q i) := rfl

/-- **截断经典机器的停机刻画**：`Halting` 恰为外部停机状态集。 -/
theorem truncClassical_halted_iff (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat)
    (c : FiniteTM.Config' (truncClassical F haltStates)) :
    FiniteTM.Halting (truncClassical F haltStates) c ↔ c.2.2.val ∈ haltStates := by
  unfold FiniteTM.Halting
  rw [truncClassical_delta]
  by_cases hS : c.2.2.val ∈ haltStates
  · rw [if_pos hS]
    exact ⟨fun _ => hS, fun _ => rfl⟩
  · rw [if_neg hS]
    exact ⟨fun h => by simp at h, fun h => absurd h hS⟩

/-- **截断经典机器的一步 = 有限局部机器的经典一步，除非进入停机状态集**。 -/
theorem truncClassical_step_iff (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat)
    (c d : FiniteTM.Config' (FiniteTM.finiteLocal_to_classical F)) :
    FiniteTM.step (truncClassical F haltStates) c d ↔
      c.2.2.val ∉ haltStates ∧
        FiniteTM.step (FiniteTM.finiteLocal_to_classical F) c d := by
  constructor
  · rintro ⟨r, hr, hd⟩
    have hnotS : c.2.2.val ∉ haltStates := by
      intro hS
      rw [truncClassical_delta, if_pos hS] at hr
      cases hr
    refine ⟨hnotS, ?_⟩
    rw [truncClassical_delta, if_neg hnotS] at hr
    have hr' : r = F.deltaAt c.2.2 (c.1 c.2.1) := Option.some.inj hr |>.symm
    subst hr'
    exact ⟨F.deltaAt c.2.2 (c.1 c.2.1), rfl, hd⟩
  · rintro ⟨hnotS, ⟨r, hr, hd⟩⟩
    refine ⟨r, ?_, hd⟩
    rw [truncClassical_delta, if_neg hnotS]
    exact hr

/-- **截断机器的后继 ⇔ 截断经典机器的一步**（嵌入下）。 -/
theorem truncMachine_next_emb_iff_truncClassical (F : FiniteTM.FiniteLocal)
    (haltStates : Finset Nat)
    (c : FiniteTM.Config' (truncClassical F haltStates)) (c' : QC.Config) :
    (truncMachine F haltStates).next
        (FiniteTM.embCfg (truncClassical F haltStates) c) c' ↔
      ∃ d : FiniteTM.Config' (truncClassical F haltStates),
        FiniteTM.step (truncClassical F haltStates) c d ∧
          c' = FiniteTM.embCfg (truncClassical F haltStates) d := by
  constructor
  · rintro ⟨hnext, hkeep⟩
    have hread : (QC.Read (FiniteTM.embCfg (truncClassical F haltStates) c)).im = false := rfl
    have hnotS : c.2.2.val ∉ haltStates := fun hS => hkeep ⟨hS, hread⟩
    obtain ⟨d, hstep, hc'⟩ := (FiniteTM.finiteLocal_step_iff F c c').mp hnext
    exact ⟨d, (truncClassical_step_iff F haltStates c d).mpr ⟨hnotS, hstep⟩, hc'⟩
  · rintro ⟨d, hstep, rfl⟩
    have hnotS : c.2.2.val ∉ haltStates :=
      ((truncClassical_step_iff F haltStates c d).mp hstep).1
    have hstep' : FiniteTM.step (FiniteTM.finiteLocal_to_classical F) c d :=
      ((truncClassical_step_iff F haltStates c d).mp hstep).2
    exact ⟨FiniteTM.finiteLocal_step_of_step F hstep',
      fun hk => hnotS hk.1⟩

/-- **截断机器在嵌入格局上的停机 ⇔ 截断经典机器的停机**。 -/
theorem halted_trunc_emb_iff_truncClassical (F : FiniteTM.FiniteLocal)
    (haltStates : Finset Nat) (c : FiniteTM.Config' (truncClassical F haltStates)) :
    Decision.Halted (truncMachine F haltStates)
        (FiniteTM.embCfg (truncClassical F haltStates) c) ↔
      FiniteTM.Halting (truncClassical F haltStates) c := by
  constructor
  · intro h
    refine (FiniteTM.halting_iff_no_step (truncClassical F haltStates) c).mpr
      (fun d hstep => ?_)
    exact h (FiniteTM.embCfg (truncClassical F haltStates) d)
      ((truncMachine_next_emb_iff_truncClassical F haltStates c
        (FiniteTM.embCfg (truncClassical F haltStates) d)).mpr ⟨d, hstep, rfl⟩)
  · intro h c' hc'
    obtain ⟨d, hstep, -⟩ :=
      (truncMachine_next_emb_iff_truncClassical F haltStates c c').mp hc'
    exact (FiniteTM.halting_iff_no_step (truncClassical F haltStates) c).mp h d hstep

/-- **截断机器的 run 就是截断经典机器的 run**（步数相同，双向）。 -/
theorem runSteps_trunc_emb_of_truncClassical (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat) :
    ∀ (a : FiniteTM.Config' (truncClassical F haltStates)) (k : Nat) (c : QC.Config),
      CBTMPoly.RunSteps (truncMachine F haltStates)
        (FiniteTM.embCfg (truncClassical F haltStates) a) k c →
        ∃ d : FiniteTM.Config' (truncClassical F haltStates),
          c = FiniteTM.embCfg (truncClassical F haltStates) d ∧
            RunStepsC (truncClassical F haltStates) a k d := by
  intro a k
  induction k generalizing a with
  | zero =>
      intro c hr
      rw [CBTMPoly.runSteps_zero_iff] at hr
      exact ⟨a, hr, RunStepsC.refl a⟩
  | succ k ih =>
      intro c hr
      obtain ⟨c₁, hnext, hrest⟩ := CBTMPoly.runSteps_succ.mp hr
      obtain ⟨d₁, hstep, hc₁⟩ :=
        (truncMachine_next_emb_iff_truncClassical F haltStates a c₁).mp hnext
      rw [hc₁] at hrest
      obtain ⟨d, hc, hrd⟩ := ih d₁ c hrest
      exact ⟨d, hc, RunStepsC.step hstep hrd⟩

/-- **截断经典机器的 run ⇒ 截断机器的 run**（嵌入保持 run）。 -/
theorem runSteps_trunc_of_truncClassical (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat) :
    ∀ (a : FiniteTM.Config' (truncClassical F haltStates)) (k : Nat)
      (d : FiniteTM.Config' (truncClassical F haltStates)),
      RunStepsC (truncClassical F haltStates) a k d →
        CBTMPoly.RunSteps (truncMachine F haltStates)
          (FiniteTM.embCfg (truncClassical F haltStates) a) k
          (FiniteTM.embCfg (truncClassical F haltStates) d) := by
  intro a k d h
  induction h with
  | refl => exact CBTMPoly.runSteps_refl _ _
  | step hstep _ ih =>
      exact CBTMPoly.RunSteps.step
        ((truncMachine_next_emb_iff_truncClassical F haltStates _ _).mpr ⟨_, hstep, rfl⟩) ih

/-- **截断机器的可达格局都是嵌入的**，且对应截断经典机器的可达关系。 -/
theorem reach_trunc_to_truncClassical (F : FiniteTM.FiniteLocal) (haltStates : Finset Nat)
    {a : FiniteTM.Config' (truncClassical F haltStates)} {c' : QC.Config}
    (h : QC.Reach (truncMachine F haltStates).next
      (FiniteTM.embCfg (truncClassical F haltStates) a) c') :
    ∃ d : FiniteTM.Config' (truncClassical F haltStates),
      c' = FiniteTM.embCfg (truncClassical F haltStates) d ∧
        QC.Reach (FiniteTM.step (truncClassical F haltStates)) a d := by
  induction h with
  | refl => exact ⟨a, rfl, QC.Reach.refl a⟩
  | tail hreach hstep ih =>
      obtain ⟨d, hb, hrd⟩ := ih
      rw [hb] at hstep
      obtain ⟨e, hse, hc'⟩ :=
        (truncMachine_next_emb_iff_truncClassical F haltStates d _).mp hstep
      exact ⟨e, hc', QC.Reach.tail hrd hse⟩

/-- **有限 CBTM 的 P 类 → 经典 P 类**（`PEquality` 的"反向"构件）。

由 `InP_CBTMFin` 的见证 `F, haltStates, poly` 造截断经典机器
`truncClassical F haltStates`：局部 run 与经典 run 一一对应（截断版
`finiteLocal_step_iff`），故多项式时间界与判定行为都被翻译过去。 -/
theorem InP_CBTMFin_to_InP_Classical {L : QC.Decision.Word → Prop}
    (h : InP_CBTMFin L) : InP_Classical L := by
  classical
  obtain ⟨F, hK2, haltStates, acceptStates, poly, hp, htime, hdec⟩ := h
  refine ⟨truncClassical F haltStates, hK2, haltStates, acceptStates, poly, hp, rfl, ?_, ?_, ?_⟩
  · -- 停机外部确定（定义展开即 `truncClassical_halted_iff`）
    intro c
    exact truncClassical_halted_iff F haltStates c
  · -- 时间界：截断经典 run ↦ 截断机器 run ↦ htime
    intro n c k hr
    have hstart : QC.Decision.start (List.replicate n false) =
        FiniteTM.embCfg (truncClassical F haltStates)
          (FiniteTM.start' (truncClassical F haltStates)
            (wordToLetter (truncClassical F haltStates) hK2 (List.replicate n false))) :=
      start_eq_emb_ofClassical (truncClassical F haltStates) hK2 rfl _
    have hrun : CBTMPoly.RunSteps (truncMachine F haltStates)
        (QC.Decision.start (List.replicate n false)) k
        (FiniteTM.embCfg (truncClassical F haltStates) c) := by
      rw [hstart]
      exact runSteps_trunc_of_truncClassical F haltStates _ k c hr
    exact htime n _ k hrun
  · -- 判定
    intro w
    by_cases hw : L w
    · -- `w ∈ L`：取截断机器的接受 run，翻译回截断经典机器
      obtain ⟨c', hreach, hhalt, hF⟩ := hdec.1 w hw
      have hstart : QC.Decision.start w =
          FiniteTM.embCfg (truncClassical F haltStates)
            (FiniteTM.start' (truncClassical F haltStates)
              (wordToLetter (truncClassical F haltStates) hK2 w)) :=
        start_eq_emb_ofClassical (truncClassical F haltStates) hK2 rfl w
      rw [hstart] at hreach
      obtain ⟨d, hc', hrd⟩ := reach_trunc_to_truncClassical F haltStates hreach
      have hhalt' : FiniteTM.Halting (truncClassical F haltStates) d := by
        rw [hc'] at hhalt
        exact (halted_trunc_emb_iff_truncClassical F haltStates d).mp hhalt
      have hFA : d.2.2.val ∈ acceptStates := by
        rw [hc'] at hF
        exact hF
      exact ⟨d, hrd, hhalt', ⟨fun _ => hw, fun _ => hFA⟩⟩
    · -- `w ∉ L`：取截断机器的拒绝 run
      obtain ⟨c', hreach, hhalt, hF⟩ := hdec.2 w hw
      have hstart : QC.Decision.start w =
          FiniteTM.embCfg (truncClassical F haltStates)
            (FiniteTM.start' (truncClassical F haltStates)
              (wordToLetter (truncClassical F haltStates) hK2 w)) :=
        start_eq_emb_ofClassical (truncClassical F haltStates) hK2 rfl w
      rw [hstart] at hreach
      obtain ⟨d, hc', hrd⟩ := reach_trunc_to_truncClassical F haltStates hreach
      have hhalt' : FiniteTM.Halting (truncClassical F haltStates) d := by
        rw [hc'] at hhalt
        exact (halted_trunc_emb_iff_truncClassical F haltStates d).mp hhalt
      have hnFA : d.2.2.val ∉ acceptStates := by
        rw [hc'] at hF
        exact hF
      exact ⟨d, hrd, hhalt', ⟨fun hA => absurd hA hnFA, fun hL => absurd hL hw⟩⟩

/-! ### P 等式：`P_CBTM^fin = P_classical` -/

/-- **`PEquality_forward`（无条件）**：`InP_Classical L → QC.Decision.InP_CBTM L`。

经典 P 类 → 有限 CBTM P 类（`InP_Classical_to_InP_CBTMFin`）→ 框架原有
`InP_CBTM`（`InP_CBTMFin_to_InP_CBTM`）。 -/
theorem PEquality_forward {L : QC.Decision.Word → Prop} (h : InP_Classical L) :
    QC.Decision.InP_CBTM L :=
  InP_CBTMFin_to_InP_CBTM (InP_Classical_to_InP_CBTMFin h)

/-- **`PEquality_backward`（有限 CBTM 版，带显式有限性假设）**：
`InP_CBTMFin L → InP_Classical L`。

注意前提是**有限**版的 `InP_CBTMFin`，不是任意 CBTM 的
`QC.Decision.InP_CBTM`（原因见文件头诚实清单：一般 CBTM 的机器可能无限、
`next` 任意，且内部停机 `Decision.Halted` 对局部机器恒假）。 -/
theorem PEquality_backward {L : QC.Decision.Word → Prop} (h : InP_CBTMFin L) :
    InP_Classical L :=
  InP_CBTMFin_to_InP_Classical h

/-- **`PEquality`（簿记闭环）**：`P_CBTM^fin = P_classical`。

有限 CBTM 的 P 类（有限字母表、有限状态、外部停机状态集、精确步数多项式界）
与经典 P 类（本文件的规范形定义）**逐语言相等**。 -/
theorem PEquality (L : QC.Decision.Word → Prop) : InP_Classical L ↔ InP_CBTMFin L :=
  ⟨InP_Classical_to_InP_CBTMFin, InP_CBTMFin_to_InP_Classical⟩

/-- 有限 CBTM 的 P 类也包含在框架 `InP_CBTM` 中（单向，无条件）。 -/
theorem PEquality_forward_fin {L : QC.Decision.Word → Prop} (h : InP_CBTMFin L) :
    QC.Decision.InP_CBTM L :=
  InP_CBTMFin_to_InP_CBTM h

/-! ### 非空性 sanity check（两个类都不是空的） -/

/-- `binTM` 的转移表处处为 `none`，故任何 run 长度都是 0。 -/
theorem timeBoundedC_zero_of_total_none (T : FiniteTM.ClassicalTM)
    (c₀ : FiniteTM.Config' T)
    (h : ∀ (q : Fin T.m) (i : Fin T.k), T.delta q i = none) : TimeBoundedC T c₀ 0 := by
  intro c k hr
  cases hr with
  | refl => exact Nat.zero_le 0
  | step hstep _ =>
      obtain ⟨r, hr', -⟩ := hstep
      rw [h _ _] at hr'
      cases hr'

/-- **恒真语言在 `InP_Classical` 中**：见证为 `binTM`（处处停机、无输入计算）。

说明 `InP_Classical` 的定义不是空洞的（`P` 类至少含恒真语言）。 -/
theorem InP_Classical_univ : InP_Classical (fun _ : QC.Decision.Word => True) := by
  refine ⟨binTM, by decide, ({0} : Finset Nat), ({0} : Finset Nat),
    (fun _ => 0), CBTMPoly.isPolynomial_const 0, rfl, ?_, ?_, ?_⟩
  · intro c
    have hval : c.2.2.val = 0 := by
      have hlt := c.2.2.isLt
      have hm : binTM.m = 1 := rfl
      omega
    exact ⟨fun _ => by rw [hval]; exact Finset.mem_singleton.mpr rfl, fun _ => rfl⟩
  · intro n
    exact timeBoundedC_zero_of_total_none binTM _ (fun _ _ => rfl)
  · intro w
    refine ⟨FiniteTM.start' binTM (wordToLetter binTM (by decide) w), QC.Reach.refl _, rfl, ?_⟩
    have hval : (FiniteTM.start' binTM (wordToLetter binTM (by decide) w)).2.2.val = 0 := by
      have hlt := (FiniteTM.start' binTM (wordToLetter binTM (by decide) w)).2.2.isLt
      have hm : binTM.m = 1 := rfl
      omega
    exact ⟨fun _ => trivial, fun _ => by rw [hval]; exact Finset.mem_singleton.mpr rfl⟩

/-- **空语言在 `InP_Classical` 中**：同一台 `binTM`，接受状态集取空。 -/
theorem InP_Classical_empty : InP_Classical (fun _ : QC.Decision.Word => False) := by
  refine ⟨binTM, by decide, ({0} : Finset Nat), (∅ : Finset Nat),
    (fun _ => 0), CBTMPoly.isPolynomial_const 0, rfl, ?_, ?_, ?_⟩
  · intro c
    have hval : c.2.2.val = 0 := by
      have hlt := c.2.2.isLt
      have hm : binTM.m = 1 := rfl
      omega
    exact ⟨fun _ => by rw [hval]; exact Finset.mem_singleton.mpr rfl, fun _ => rfl⟩
  · intro n
    exact timeBoundedC_zero_of_total_none binTM _ (fun _ _ => rfl)
  · intro w
    refine ⟨FiniteTM.start' binTM (wordToLetter binTM (by decide) w), QC.Reach.refl _, rfl, ?_⟩
    exact ⟨fun h => Finset.notMem_empty _ h, fun h => h.elim⟩

/-- `InP_Classical` 非空。 -/
theorem InP_Classical_nonempty : ∃ L : QC.Decision.Word → Prop, InP_Classical L :=
  ⟨fun _ => True, InP_Classical_univ⟩

/-- `InP_CBTMFin` 非空（由 `PEquality` 搬运）。 -/
theorem InP_CBTMFin_nonempty : ∃ L : QC.Decision.Word → Prop, InP_CBTMFin L :=
  ⟨fun _ => True, (PEquality _).mp InP_Classical_univ⟩

/-! ## 公理审计 -/

#print axioms QC.PEq.wordToFin2_injective
#print axioms QC.PEq.encode_eq_encodeWord
#print axioms QC.PEq.encode_agree
#print axioms QC.PEq.encode_eq_encodeWord_iff
#print axioms QC.PEq.encode'_end_ne_encodeWord'_end
#print axioms QC.PEq.halting_not_imp_mem_HaltStates
#print axioms QC.PEq.haltStates_halting
#print axioms QC.PEq.halt_correspondence
#print axioms QC.PEq.localMachine_no_halted
#print axioms QC.PEq.HaltStates_nonempty_iff
#print axioms QC.PEq.haltsIn_local_of_haltsInC
#print axioms QC.PEq.truncMachine_halted_iff
#print axioms QC.PEq.truncMachine_next_emb_iff_ofClassical
#print axioms QC.PEq.runSteps_trunc_emb_ofClassical
#print axioms QC.PEq.InP_Classical_to_InP_CBTMFin
#print axioms QC.PEq.InP_CBTMFin_to_InP_CBTM
#print axioms QC.PEq.truncClassical_halted_iff
#print axioms QC.PEq.truncClassical_step_iff
#print axioms QC.PEq.truncMachine_next_emb_iff_truncClassical
#print axioms QC.PEq.runSteps_trunc_of_truncClassical
#print axioms QC.PEq.reach_trunc_to_truncClassical
#print axioms QC.PEq.InP_CBTMFin_to_InP_Classical
#print axioms QC.PEq.PEquality_forward
#print axioms QC.PEq.PEquality_backward
#print axioms QC.PEq.PEquality
#print axioms QC.PEq.InP_Classical_univ
#print axioms QC.PEq.InP_Classical_empty
#print axioms QC.PEq.InP_CBTMFin_nonempty

end PEq
end QC
