/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaUnify
import QC.KappaRelative

/-!
# QC：判定与语言类——$\mathbf P_{\mathrm{CBTM}}$ 从机器谓词到语言类的桥梁

## 动机

`QC.CBTMPoly.IsP_CBTM M c₀ n` 是一个**机器谓词**：它同时依赖机器 `M`、初始格局 `c₀`
与输入长度参数 `n`，并且把"输入"当作一个任意的初始格局（`c₀` 从何而来并不在谓词内）。
本文件把它升级为**语言类** `InP_CBTM : (Word → Prop) → Prop`：

* 第 1 级把输入串 `Word = List Bool` **编码**成 CBTM 的带（`encode`、`start`、
  `inputLen`），补上"输入从哪来"这一层；
* 第 2 级形式化**停机**（`Halted`、`HaltsFrom`）、**接受/拒绝**（`AcceptsFrom`、
  `RejectsFrom`）与**判定**（`DecidesFrom`），并证明其基本相容性
  （在 0 层 κ 界下接受与拒绝不能同时发生）；
* 第 3 级给出语言类 `InP_CBTM`，机检它与机器谓词 `IsP_CBTM` 的展开关系
  （`InP_CBTM_iff`、`InP_CBTM_iff_polyTime`、`InP_CBTM_iff_canon`）、
  非空性（`haltMachine` 判定恒真语言与空语言）、对语言等价性的替换
  （`InP_CBTM_congr`）与对补语言的封闭性（`InP_CBTM_compl`）；
* 第 4 级是诚实标注：哪些部分**没有**做（见下面"未做的部分"一节）。

## 关键结构发现

### 输入编码是全经典的

`encode w` 只使用 `bitSym`（虚部恒为 `false`）与 `blank`（虚部为 `false`），故
`encode_im_false`：输入带全零虚部。由 CBTM 的**投影约束**（`Machine.noImag_reach`），
从 `start w` 出发的**任何**可达格局整条带仍全零虚部。因此：

> **`deterministicFrom_start`：任何 CBTM 从任何输入格局 `start w` 出发都是确定性的；
> 进而 `canon_start`：任何 CBTM 在 `start w` 上的相对 κ 界为 0。**

这是一个重要推论：`IsP_CBTM` 里"确定性"那一半在输入格局上是**自动成立**的，
`InP_CBTM` 的实际内容只有多项式时间界与判定行为；这由
`InP_CBTM_iff_polyTime` 机检（定义里可以完全去掉确定性而不改变语言类）。

### 输入编码是**有损**的：`encode [] = encode [false]`

`bitSym false = blank = ⟨0, false⟩`，所以空串与单字符串 `[false]` 编码出**同一条带**。
于是任何机器、任何接受谓词 `F` 都无法区分 `[]` 与 `[false]`：
`start [] = start [false]`。由此：

* 语言 `{[]}` **不在** `InP_CBTM` 中（`not_InP_CBTM_singleton_nil`），因为判定它要求
  在同一个初始格局上既接受又拒绝；
* 于是朴素的单调性 `L ⊆ L' → InP_CBTM L → InP_CBTM L'` **为假**
  （`not_InP_CBTM_mono`：空语言 ⊆ `{[]}`）；
* 可证的替代是"等价语言可替换"`InP_CBTM_congr` / `InP_CBTM_congr_iff`。

### 判定的端点唯一性

若 `Canon M c 0`（从 `c` 出发的每条 run 分支步数都不超过 0），则从 `c` 出发的
**一切停机格局至多一个**（`halted_endpoint_unique` / `haltsFrom_unique`）。于是接受与
拒绝不能同时发生（`decides_deterministic_unique`）。由 `canon_start`，这对**任何**
机器与**任何**输入格局 `start w` 都成立。

## 分级内容

**第 1 级（输入与编码）**
`Word`、`blank`、`bitSym`、`encode`、`start`、`inputLen`；
`encode_repr`、`encode_blank_after`、`encode_im_false`、`start_read_im_false`、
`start_noImag`、`reach_noImag_start`、`deterministicFrom_start`、`canon_start`、
`encode_replicate_false`、`start_replicate_false`、以及有损性
`encode_nil_eq_encode_false` / `start_nil_eq_start_false`。

**第 2 级（停机 / 接受 / 拒绝 / 判定）**
`Halted`、`HaltsFrom`、`AcceptsFrom`、`RejectsFrom`、`DecidesFrom`；
`halts_of_accepts`、`halts_of_rejects`、`haltsFrom_of_reach`、`acceptsFrom_of_reach`、
`rejectsFrom_of_reach`、`haltsFrom_iff_accepts_or_rejects`（`F` 可判定时）、
`halted_endpoint_unique`、`haltsFrom_unique`、`decides_deterministic_unique`、
`decidesFrom_not_both`、`accepts_rejects_not_both_start`。

**第 3 级（语言类）**
`AcceptsLang`、`RejectsLang`、`DecidesLang`、`InP_CBTM`、`InP_CBTMUniform`；
`decidesFrom_of_decidesLang`、`decidesLang_iff_halts_endpoints`；
`InP_CBTM_iff`、`InP_CBTM_iff_polyTime`、`InP_CBTM_iff_canon`、`InP_CBTM_decides`、
`InP_CBTM_decidesFrom`；`polyTime_haltMachine_start`、`isP_CBTM_haltMachine_start`、
`isP_CBTM_haltMachine_start_replicate`；`InP_CBTM_univ`、`InP_CBTM_empty`、
`InP_CBTM_nonempty`、`InP_CBTM_congr`、`InP_CBTM_compl`、`InP_CBTM_compl_classical`；
`InP_CBTMUniform_to_InP_CBTM`、`InP_CBTMUniform_univ`、`InP_CBTMUniform_nonempty`、
`not_InP_CBTM_singleton_nil`、`not_InP_CBTM_mono`。

## 未做的部分（诚实标注，第 4 级）

1. **拒绝的构造性**：本文件把"拒绝"定义为"可达一个停机的非接受格局"（存在式），
   没有在**机器层面**构造"翻转接受/拒绝状态"的补机器；补语言的封闭性
   `InP_CBTM_compl` 是在接受谓词上取补 `F ↦ ¬F` 实现的（同一台机器、同一个多项式界），
   不需要修改后继关系。机器层面的补机器构造（以及与之配套的"停机格局状态可读"接口）
   未做。
2. **`F` 的可判定性**：接受谓词是 `F : Config → Prop`，`InP_CBTM` 不要求
   `DecidablePred F`；本文件只在少数辅助定理（`haltsFrom_iff_accepts_or_rejects`、
   `decidesLang_iff_halts_endpoints`、`InP_CBTM_decidesFrom`、`InP_CBTM_compl`）
   里把 `L` 或 `F` 的可判定性作为**假设**加入。没有从 `DecidesLang` 构造出可判定的
   接受谓词，也没有证明 `DecidesLang → DecidesFrom` 可以去掉可判定性假设。
3. **与经典 $\mathbf P$ 的对应**：没有证明 `InP_CBTM` 等于标准图灵机模型下的 $\mathbf P$
   （没有模拟/编译定理，也没有与二进制串判定的等价性）；`QC.CBTMPoly` 的
   "多项式时间"是对**单次 run 长度**的上界，CBTM 的 `next` 又是任意关系，
   所以本文件的语言类只是框架内的类比，不能直接传递为经典 $\mathbf P$ 的结论。
4. **多项式条件只作用在一族输入上**：按任务规范，`InP_CBTM` 的多项式时间界只要求对
   `start (List.replicate n false)`（长度为 `n` 的全零输入）成立，而 `DecidesLang` 则对
   **一切** `Word` 要求判定。这是一个刻意保留的弱条件；本文件另给强版本
   `InP_CBTMUniform`（对**每个**输入字 `w` 都要求 `IsP_CBTM M (start w) (inputLen w)`），
   并机检 `InP_CBTMUniform L → InP_CBTM L`，反向未证明（可能需要机器扩充输入的接口）。

## 实现说明

* 只依赖 `QC.KappaUnify`（从而 `QC.KappaRelative`、`QC.CBTMPoly`、
  `QC.PCharacterization`），不引入新公理；不使用 `sorry`/`admit`/`native_decide`。
* 文件末尾 `#print axioms` 给出审计；除 `InP_CBTM_compl_classical` 等少数显式
  `classical` 的定理外，主定理只依赖 Lean 核心公理（`propext`、`Quot.sound`），
  其中不少甚至不依赖任何公理。
* `encode` 按任务规范标为 `noncomputable`；其内容其实是可计算的（只用到 `List.get`
  与 `Nat` 的 `<` 判定），标注不影响任何定理。
-/

set_option autoImplicit false

namespace QC
namespace Decision

/-! ## 第 1 级：输入与编码 -/

/-- 输入串：`Bool` 的有限序列（二进制串）。 -/
def Word := List Bool

/-- 空白符号：实部 `0`、虚部 `false`。输入带超出输入长度的部分填空白。 -/
def blank : Symbol := ⟨0, false⟩

/-- 位 `b` 的编码符号：`true ↦ 1`、`false ↦ 0`，虚部恒为 `false`（经典位）。 -/
def bitSym (b : Bool) : Symbol := ⟨(if b then 1 else 0 : Q), false⟩

/-- 输入编码：第 `n` 个格位放 `w` 的第 `n` 位，超出长度放空白。

这是"语言类"这一层的入口：CBTM 只认识带，`encode` 把有限串变成带。 -/
noncomputable def encode (w : Word) : Tape :=
  fun n => if h : n < w.length then bitSym (w.get ⟨n, h⟩) else blank

/-- 初始格局：带是输入编码，读写头在 `0` 号格位，控制状态由参数给定（默认 `0`）。 -/
noncomputable def start (w : Word) (state : Nat := 0) : Config := ⟨encode w, 0, state⟩

/-- 输入长度。 -/
def inputLen (w : Word) : Nat := w.length

/-! ### 编码的基本性质 -/

/-- 位符号的虚部恒为 `false`（输入全经典）。 -/
theorem bitSym_im (b : Bool) : (bitSym b).im = false := rfl

/-- 空白符号的虚部为 `false`。 -/
theorem blank_im : (blank : Symbol).im = false := rfl

/-- 在输入长度以内，编码就是对应的位符号。 -/
theorem encode_repr {w : Word} {n : Nat} (h : n < w.length) :
    encode w n = bitSym (w.get ⟨n, h⟩) := by
  show (if h : n < w.length then bitSym (w.get ⟨n, h⟩) else blank) =
    bitSym (w.get ⟨n, h⟩)
  rw [dif_pos h]

/-- 超出输入长度，编码是空白。 -/
theorem encode_blank_after (w : Word) (n : Nat) (h : w.length ≤ n) :
    encode w n = blank := by
  show (if h : n < w.length then bitSym (w.get ⟨n, h⟩) else blank) = blank
  rw [dif_neg (Nat.not_lt.mpr h)]

/-- **输入全经典**：编码带在每一个格位的虚部都是 `false`。 -/
theorem encode_im_false (w : Word) (n : Nat) : (encode w n).im = false := by
  by_cases h : n < w.length
  · rw [encode_repr h]; rfl
  · rw [encode_blank_after w n (Nat.le_of_not_lt h)]; rfl

/-- 初始格局的带。 -/
theorem start_tape (w : Word) (s : Nat) : (start w s).tape = encode w := rfl

/-- 初始格局的读写头在 `0` 号格位。 -/
theorem start_head (w : Word) (s : Nat) : (start w s).head = 0 := rfl

/-- 初始格局的控制状态是参数。 -/
theorem start_state (w : Word) (s : Nat) : (start w s).state = s := rfl

/-- 初始格局读到的符号就是输入编码的第 `0` 位。 -/
theorem read_start (w : Word) (s : Nat) : Read (start w s) = encode w 0 := rfl

/-- **初始格局读到虚部 `false` 的符号**（输入全经典）。 -/
theorem start_read_im_false (w : Word) : (Read (start w)).im = false :=
  encode_im_false w 0

/-- 初始格局的整条带全零虚部。 -/
theorem start_noImag (w : Word) : NoImag (start w).tape :=
  encode_im_false w

/-- 由投影约束：从输入格局出发的**任何**可达格局，整条带仍全零虚部。 -/
theorem reach_noImag_start (M : Machine) (w : Word) {c : Config}
    (hr : Reach M.next (start w) c) : NoImag c.tape :=
  M.noImag_reach hr (start_noImag w)

/-- **结构发现（自动确定性）**：任何 CBTM 从任何输入格局 `start w` 出发都是确定性的——
投影约束把输入的全经典性沿整条计算链保持下来，于是读到虚部 `0` 的每一步后继唯一。 -/
theorem deterministicFrom_start (M : Machine) (w : Word) :
    CBTMPoly.DeterministicFrom M (start w) := by
  intro c hr c₁ c₂ h₁ h₂
  exact M.quiet c (reach_noImag_start M w hr c.head) c₁ c₂ h₁ h₂

/-- **结构发现（自动 0 层 κ 界）**：任何 CBTM 在输入格局 `start w` 上的相对 κ 界为 `0`。 -/
theorem canon_start (M : Machine) (w : Word) : KappaCanon.Canon M (start w) 0 := by
  refine (KappaRelative.kappaLeFrom_zero_iff M (start w)).mpr ?_
  intro c hr c' _
  exact reach_noImag_start M w hr c.head

/-- 全零输入（`List.replicate n false`）编码成 `CBTMPoly.zeroTape`。 -/
theorem encode_replicate_false (n : Nat) :
    encode (List.replicate n false) = CBTMPoly.zeroTape := by
  funext m
  by_cases h : m < (List.replicate n false).length
  · rw [encode_repr h]
    have hget : (List.replicate n false).get ⟨m, h⟩ = false := by simp
    rw [hget]
    rfl
  · rw [encode_blank_after _ _ (Nat.le_of_not_lt h)]
    rfl

/-- 全零输入 `List.replicate n false` 的初始格局就是 `CBTMPoly.haltCfg`。 -/
theorem start_replicate_false (n : Nat) :
    start (List.replicate n false) = CBTMPoly.haltCfg := by
  apply CBTMPoly.config_ext
  · show encode (List.replicate n false) = CBTMPoly.zeroTape
    exact encode_replicate_false n
  · rfl
  · rfl

/-! ### 输入编码的有损性（重要的反例来源） -/

/-- **编码不单射**：空串与 `[false]` 编码出同一条带（`bitSym false = blank`）。 -/
theorem encode_nil_eq_encode_false :
    encode ([] : Word) = encode ([false] : Word) := by
  have h0 : encode ([] : Word) = encode (List.replicate 0 false) := rfl
  have h1 : encode ([false] : Word) = encode (List.replicate 1 false) := rfl
  rw [h0, h1, encode_replicate_false 0, encode_replicate_false 1]

/-- **初始格局不单射**：`start [] = start [false]`——任何机器/接受谓词都无法区分这两个串。 -/
theorem start_nil_eq_start_false : start ([] : Word) = start ([false] : Word) := by
  apply CBTMPoly.config_ext
  · exact encode_nil_eq_encode_false
  · rfl
  · rfl

/-! ## 第 2 级：停机、接受、拒绝、判定 -/

/-- `Halted M c`：格局 `c` 没有后继（机器已停机）。 -/
def Halted (M : Machine) (c : Config) : Prop := ∀ c', ¬ M.next c c'

/-- `HaltsFrom M c`：从 `c` 出发可达某个停机格局。 -/
def HaltsFrom (M : Machine) (c : Config) : Prop :=
  ∃ c', Reach M.next c c' ∧ Halted M c'

/-- `AcceptsFrom M F c`：从 `c` 出发可达某个停机格局 `c'`，且 `F c'` 成立
（`F : Config → Prop` 是"接受格局"谓词）。 -/
def AcceptsFrom (M : Machine) (F : Config → Prop) (c : Config) : Prop :=
  ∃ c', Reach M.next c c' ∧ Halted M c' ∧ F c'

/-- `RejectsFrom M F c`：从 `c` 出发可达某个停机格局 `c'`，且 `¬ F c'`。 -/
def RejectsFrom (M : Machine) (F : Config → Prop) (c : Config) : Prop :=
  ∃ c', Reach M.next c c' ∧ Halted M c' ∧ ¬ F c'

/-- `DecidesFrom M F c`：从 `c` 出发必停机，且"接受"与"拒绝"互补
（`AcceptsFrom ↔ ¬ RejectsFrom`）。 -/
def DecidesFrom (M : Machine) (F : Config → Prop) (c : Config) : Prop :=
  HaltsFrom M c ∧ (AcceptsFrom M F c ↔ ¬ RejectsFrom M F c)

/-- 接受蕴含停机。 -/
theorem halts_of_accepts {M : Machine} {F : Config → Prop} {c : Config}
    (h : AcceptsFrom M F c) : HaltsFrom M c := by
  obtain ⟨c', hr, hh, _⟩ := h
  exact ⟨c', hr, hh⟩

/-- 拒绝蕴含停机。 -/
theorem halts_of_rejects {M : Machine} {F : Config → Prop} {c : Config}
    (h : RejectsFrom M F c) : HaltsFrom M c := by
  obtain ⟨c', hr, hh, _⟩ := h
  exact ⟨c', hr, hh⟩

/-- 判定蕴含停机。 -/
theorem decidesFrom_halts {M : Machine} {F : Config → Prop} {c : Config}
    (h : DecidesFrom M F c) : HaltsFrom M c :=
  h.1

/-- 判定的定义展开。 -/
theorem decidesFrom_iff {M : Machine} {F : Config → Prop} {c : Config} :
    DecidesFrom M F c ↔
      HaltsFrom M c ∧ (AcceptsFrom M F c ↔ ¬ RejectsFrom M F c) :=
  Iff.rfl

/-- 停机沿可达关系向后传递。 -/
theorem haltsFrom_of_reach {M : Machine} {c d : Config}
    (hr : Reach M.next c d) (h : HaltsFrom M d) : HaltsFrom M c := by
  obtain ⟨e, hr', hh⟩ := h
  exact ⟨e, Reach.trans hr hr', hh⟩

/-- 接受沿可达关系向后传递。 -/
theorem acceptsFrom_of_reach {M : Machine} {F : Config → Prop} {c d : Config}
    (hr : Reach M.next c d) (h : AcceptsFrom M F d) : AcceptsFrom M F c := by
  obtain ⟨e, hr', hh, hF⟩ := h
  exact ⟨e, Reach.trans hr hr', hh, hF⟩

/-- 拒绝沿可达关系向后传递。 -/
theorem rejectsFrom_of_reach {M : Machine} {F : Config → Prop} {c d : Config}
    (hr : Reach M.next c d) (h : RejectsFrom M F d) : RejectsFrom M F c := by
  obtain ⟨e, hr', hh, hnF⟩ := h
  exact ⟨e, Reach.trans hr hr', hh, hnF⟩

/-- 判定排除同时接受与拒绝。 -/
theorem decidesFrom_not_both {M : Machine} {F : Config → Prop} {c : Config}
    (h : DecidesFrom M F c) : ¬ (AcceptsFrom M F c ∧ RejectsFrom M F c) := by
  rintro ⟨ha, hr⟩
  exact (h.2.mp ha) hr

/-- `F` 可判定时，停机等价于"接受或拒绝"——这正是 `F` 可判定性的作用所在。 -/
theorem haltsFrom_iff_accepts_or_rejects {M : Machine} {F : Config → Prop} {c : Config}
    [DecidablePred F] :
    HaltsFrom M c ↔ AcceptsFrom M F c ∨ RejectsFrom M F c := by
  constructor
  · rintro ⟨c', hr, hh⟩
    by_cases hF : F c'
    · exact Or.inl ⟨c', hr, hh, hF⟩
    · exact Or.inr ⟨c', hr, hh, hF⟩
  · rintro (ha | hr)
    · exact halts_of_accepts ha
    · exact halts_of_rejects hr

/-! ### 0 层 κ 界下的端点唯一性 -/

/-- **停机端点唯一**：若 `Canon M c₀ 0`，则从 `c₀` 出发的一切停机格局至多一个。

证明：两条 run 的终点在同一条确定性链上（`KappaRelative.quiet_run_unique`）；若一个可
到达另一个，后者必等于前者（前者的停机性），故两者相等。 -/
theorem halted_endpoint_unique {M : Machine} {c₀ : Config}
    (hcanon : KappaCanon.Canon M c₀ 0) {c₁ c₂ : Config}
    (h₁ : Reach M.next c₀ c₁) (hh₁ : Halted M c₁)
    (h₂ : Reach M.next c₀ c₂) (hh₂ : Halted M c₂) : c₁ = c₂ := by
  have hquiet := (KappaRelative.kappaLeFrom_zero_iff M c₀).mp hcanon
  obtain ⟨n, hn⟩ := KappaRelative.runsExact_of_reach h₁
  obtain ⟨m, hm⟩ := KappaRelative.runsExact_of_reach h₂
  rcases KappaRelative.quiet_run_unique hquiet hn hm with h | h
  · exact (CBTMPoly.reach_eq_of_no_next hh₁ c₂ h).symm
  · exact CBTMPoly.reach_eq_of_no_next hh₂ c₁ h

/-- **停机格局唯一存在**：`Canon 0` 下，若从 `c` 出发停机，则停机格局**唯一**。 -/
theorem haltsFrom_unique {M : Machine} {c : Config} (hcanon : KappaCanon.Canon M c 0)
    (h : HaltsFrom M c) :
    ∃ c', Reach M.next c c' ∧ Halted M c' ∧
      ∀ d, Reach M.next c d → Halted M d → d = c' := by
  obtain ⟨c₀, hr₀, hh₀⟩ := h
  refine ⟨c₀, hr₀, hh₀, ?_⟩
  intro d hr hh
  exact halted_endpoint_unique hcanon hr hh hr₀ hh₀

/-- **核心相容性定理**：若 `Canon M c 0`，则从 `c` 出发"接受"与"拒绝"不能同时成立。

证明：接受与拒绝各给出一条跑到停机格局的 run；两条 run 的终点在同一条确定性链上
（`quiet_run_unique`），且都停机，故两个终点相等；于是一个终点同时满足 `F` 与 `¬ F`，
矛盾。 -/
theorem decides_deterministic_unique {M : Machine} {F : Config → Prop} {c : Config}
    (hcanon : KappaCanon.Canon M c 0) :
    ¬ (AcceptsFrom M F c ∧ RejectsFrom M F c) := by
  rintro ⟨⟨c₁, hr₁, hh₁, hF₁⟩, ⟨c₂, hr₂, hh₂, hnF₂⟩⟩
  have heq : c₁ = c₂ := halted_endpoint_unique hcanon hr₁ hh₁ hr₂ hh₂
  rw [heq] at hF₁
  exact hnF₂ hF₁

/-- 由输入编码的自动 0 层 κ 界：**任何**机器、**任何**输入串，接受与拒绝不能同时成立。 -/
theorem accepts_rejects_not_both_start (M : Machine) (F : Config → Prop) (w : Word) :
    ¬ (AcceptsFrom M F (start w) ∧ RejectsFrom M F (start w)) :=
  decides_deterministic_unique (canon_start M w)

/-! ## 第 3 级：语言类 -/

/-- `AcceptsLang M F L`：机器 `M` 与接受谓词 `F` 接受语言 `L` 的每个串。 -/
def AcceptsLang (M : Machine) (F : Config → Prop) (L : Word → Prop) : Prop :=
  ∀ w : Word, L w → AcceptsFrom M F (start w)

/-- `RejectsLang M F L`：机器 `M` 与接受谓词 `F` 拒绝每个不在 `L` 中的串。 -/
def RejectsLang (M : Machine) (F : Config → Prop) (L : Word → Prop) : Prop :=
  ∀ w : Word, ¬ L w → RejectsFrom M F (start w)

/-- `DecidesLang M F L`：机器 `M` 判定语言 `L`（接受 `L`、拒绝其补）。 -/
def DecidesLang (M : Machine) (F : Config → Prop) (L : Word → Prop) : Prop :=
  AcceptsLang M F L ∧ RejectsLang M F L

/-- `DecidesLang` 的定义展开。 -/
theorem decidesLang_iff {M : Machine} {F : Config → Prop} {L : Word → Prop} :
    DecidesLang M F L ↔ AcceptsLang M F L ∧ RejectsLang M F L :=
  Iff.rfl

/-- **判定语言蕴含逐字判定**：若 `DecidesLang M F L`，则对每个串 `w`，从 `start w`
出发 `DecidesFrom M F`（必停机且接受与拒绝互补）。这里 `L` 的可判定性用于对 `L w`
作情形区分。 -/
theorem decidesFrom_of_decidesLang {M : Machine} {F : Config → Prop} {L : Word → Prop}
    [DecidablePred L] (h : DecidesLang M F L) (w : Word) : DecidesFrom M F (start w) := by
  obtain ⟨hacc, hrej⟩ := h
  have hnotboth := accepts_rejects_not_both_start M F w
  refine ⟨?_, ?_⟩
  · by_cases hw : L w
    · exact halts_of_accepts (hacc w hw)
    · exact halts_of_rejects (hrej w hw)
  · constructor
    · intro ha hr
      exact hnotboth ⟨ha, hr⟩
    · intro hnr
      by_cases hw : L w
      · exact hacc w hw
      · exact absurd (hrej w hw) hnr

/-- **判定的端点刻画**（`L` 可判定时）：`DecidesLang M F L` 等价于"对每个串 `w`，
机器从 `start w` 必停机，且**每个**停机格局都按 `F` 正确分类 `w`"。 -/
theorem decidesLang_iff_halts_endpoints {M : Machine} {F : Config → Prop} {L : Word → Prop}
    [DecidablePred L] :
    DecidesLang M F L ↔
      ∀ w : Word, HaltsFrom M (start w) ∧
        ∀ c', Reach M.next (start w) c' → Halted M c' → (F c' ↔ L w) := by
  constructor
  · rintro ⟨hacc, hrej⟩ w
    by_cases hw : L w
    · obtain ⟨c₁, hr₁, hh₁, hF₁⟩ := hacc w hw
      refine ⟨⟨c₁, hr₁, hh₁⟩, ?_⟩
      intro c' hr' hh'
      have hc : c' = c₁ := halted_endpoint_unique (canon_start M w) hr' hh' hr₁ hh₁
      rw [hc]
      exact ⟨fun _ => hw, fun _ => hF₁⟩
    · obtain ⟨c₁, hr₁, hh₁, hnF₁⟩ := hrej w hw
      refine ⟨⟨c₁, hr₁, hh₁⟩, ?_⟩
      intro c' hr' hh'
      have hc : c' = c₁ := halted_endpoint_unique (canon_start M w) hr' hh' hr₁ hh₁
      rw [hc]
      exact ⟨fun hF => absurd hF hnF₁, fun hL => absurd hL hw⟩
  · intro h
    constructor
    · intro w hw
      obtain ⟨⟨c', hr', hh'⟩, hend⟩ := h w
      exact ⟨c', hr', hh', (hend c' hr' hh').mpr hw⟩
    · intro w hw
      obtain ⟨⟨c', hr', hh'⟩, hend⟩ := h w
      exact ⟨c', hr', hh', fun hF => hw ((hend c' hr' hh').mp hF)⟩

/-- **语言类 $\mathbf P_{\mathrm{CBTM}}$**：`L` 属于该语言类，如果存在一台机器 `M` 与接受
谓词 `F`，使 `M` 在长度为 `n` 的全零输入 `start (List.replicate n false)` 上是多项式时间
确定性的（`IsP_CBTM`），并且 `M` 判定语言 `L`。

这是把机器谓词 `CBTMPoly.IsP_CBTM` 升级为语言类的定义。 -/
def InP_CBTM (L : Word → Prop) : Prop :=
  ∃ (M : Machine) (F : Config → Prop),
    (∀ n : Nat, CBTMPoly.IsP_CBTM M (start (List.replicate n false)) n) ∧
      DecidesLang M F L

/-- **`InP_CBTM` 的定义展开**：等价于"存在多项式时间确定机器 + 判定"。 -/
theorem InP_CBTM_iff (L : Word → Prop) :
    InP_CBTM L ↔
      ∃ (M : Machine) (F : Config → Prop),
        (∀ n : Nat, CBTMPoly.IsP_CBTM M (start (List.replicate n false)) n) ∧
          DecidesLang M F L :=
  Iff.rfl

/-- **`InP_CBTM` 的等价刻画（去掉确定性）**：由输入格局上的自动确定性
（`deterministicFrom_start`），定义里的"确定性"那一半是多余的——`InP_CBTM` 等价于
"存在多项式时间的机器使其判定 `L`"。 -/
theorem InP_CBTM_iff_polyTime (L : Word → Prop) :
    InP_CBTM L ↔
      ∃ (M : Machine) (F : Config → Prop),
        (∀ n : Nat, CBTMPoly.PolyTimeOnInput M (start (List.replicate n false)) n) ∧
          DecidesLang M F L := by
  constructor
  · rintro ⟨M, F, hp, hdec⟩
    exact ⟨M, F, fun n => (hp n).1, hdec⟩
  · rintro ⟨M, F, hp, hdec⟩
    exact ⟨M, F, fun n => ⟨hp n, deterministicFrom_start M (List.replicate n false)⟩, hdec⟩

/-- **`InP_CBTM` 的等价刻画（κ 版）**：用"多项式时间 ∧ 相对 κ = 0"（`KappaCanon.Canon`）
表示。这里用 `KappaCanon.isP_CBTM_iff_canon` 把 `IsP_CBTM` 换成"多项式时间 + 0 层 κ 界"，
是 `QC.PCharacterization` 主定理在语言类定义中的直接应用。 -/
theorem InP_CBTM_iff_canon (L : Word → Prop) :
    InP_CBTM L ↔
      ∃ (M : Machine) (F : Config → Prop),
        (∀ n : Nat, CBTMPoly.PolyTimeOnInput M (start (List.replicate n false)) n ∧
          KappaCanon.Canon M (start (List.replicate n false)) 0) ∧
          DecidesLang M F L := by
  constructor
  · rintro ⟨M, F, hp, hdec⟩
    exact ⟨M, F, fun n =>
      (KappaCanon.isP_CBTM_iff_canon M (start (List.replicate n false)) n).mp (hp n), hdec⟩
  · rintro ⟨M, F, hp, hdec⟩
    exact ⟨M, F, fun n =>
      (KappaCanon.isP_CBTM_iff_canon M (start (List.replicate n false)) n).mpr (hp n), hdec⟩

/-- **`InP_CBTM` 蕴含"存在判定机器"**。 -/
theorem InP_CBTM_decides {L : Word → Prop} (h : InP_CBTM L) :
    ∃ (M : Machine) (F : Config → Prop), DecidesLang M F L := by
  obtain ⟨M, F, _, hdec⟩ := h
  exact ⟨M, F, hdec⟩

/-- **`InP_CBTM` 蕴含"存在逐字判定的机器"**（`L` 可判定时）：语言类定义中的判定行为
在每个具体输入上给出 `DecidesFrom`。 -/
theorem InP_CBTM_decidesFrom {L : Word → Prop} [DecidablePred L] (h : InP_CBTM L) :
    ∃ (M : Machine) (F : Config → Prop),
      (∀ n : Nat, CBTMPoly.IsP_CBTM M (start (List.replicate n false)) n) ∧
        ∀ w : Word, DecidesFrom M F (start w) := by
  obtain ⟨M, F, hp, hdec⟩ := h
  exact ⟨M, F, hp, fun w => decidesFrom_of_decidesLang hdec w⟩

/-! ### 非空性：`haltMachine` 判定恒真语言与空语言 -/

/-- `haltMachine` 从任何输入格局立刻停机（输入读到虚部 `false`）。 -/
theorem haltMachine_halted_of_read_false {c : Config} (h : (Read c).im = false) :
    Halted CBTMPoly.haltMachine c := by
  intro c' hnext
  have htrue : (Read c).im = true := hnext.1
  rw [h] at htrue
  exact absurd htrue (by decide)

/-- `haltMachine` 从任何输入格局 `start w` 是多项式时间的（常数多项式 `0`）。 -/
theorem polyTime_haltMachine_start (w : Word) (n : Nat) :
    CBTMPoly.PolyTimeOnInput CBTMPoly.haltMachine (start w) n :=
  ⟨fun _ => 0, CBTMPoly.isPolynomial_const 0,
    CBTMPoly.haltMachine_timeBounded_of_read_false (start_read_im_false w)⟩

/-- `haltMachine` 从任何输入格局 `start w` 是多项式时间确定性的。 -/
theorem isP_CBTM_haltMachine_start (w : Word) (n : Nat) :
    CBTMPoly.IsP_CBTM CBTMPoly.haltMachine (start w) n :=
  ⟨polyTime_haltMachine_start w n, deterministicFrom_start CBTMPoly.haltMachine w⟩

/-- **复用机器谓词层**：全零输入 `start (List.replicate n false)` 的初始格局就是
`CBTMPoly.haltCfg`（`start_replicate_false`），故 `CBTMPoly.isP_CBTM_haltMachine` 直接
给出 `haltMachine` 在该输入上的 `IsP_CBTM`。 -/
theorem isP_CBTM_haltMachine_start_replicate (n : Nat) :
    CBTMPoly.IsP_CBTM CBTMPoly.haltMachine (start (List.replicate n false)) n := by
  rw [start_replicate_false n]
  exact CBTMPoly.isP_CBTM_haltMachine n

/-- **恒真语言属于 `InP_CBTM`**：机器 `haltMachine`、接受谓词 `fun _ => True`。 -/
theorem InP_CBTM_univ : InP_CBTM (fun _ : Word => True) := by
  refine ⟨CBTMPoly.haltMachine, fun _ : Config => True,
    fun n => isP_CBTM_haltMachine_start (List.replicate n false) n, ?_, ?_⟩
  · intro w _
    exact ⟨start w, Reach.refl (start w),
      haltMachine_halted_of_read_false (start_read_im_false w), trivial⟩
  · intro w h
    exact absurd trivial h

/-- **空语言属于 `InP_CBTM`**：机器 `haltMachine`、接受谓词 `fun _ => False`。 -/
theorem InP_CBTM_empty : InP_CBTM (fun _ : Word => False) := by
  refine ⟨CBTMPoly.haltMachine, fun _ : Config => False,
    fun n => isP_CBTM_haltMachine_start (List.replicate n false) n, ?_, ?_⟩
  · intro w h
    exact h.elim
  · intro w _
    exact ⟨start w, Reach.refl (start w),
      haltMachine_halted_of_read_false (start_read_im_false w), fun h => h⟩

/-- **非空性**：`InP_CBTM` 是空类吗？不是——恒真语言就在其中（同见 `InP_CBTM_univ`）。 -/
theorem InP_CBTM_nonempty : ∃ L : Word → Prop, InP_CBTM L :=
  ⟨fun _ : Word => True, InP_CBTM_univ⟩

/-! ### 语言类的封闭性 -/

/-- **可证版本的"单调性"**：等价的（逐点 `↔` 的）语言可互相替换。朴素的包含单调性为假，
见 `not_InP_CBTM_mono`。 -/
theorem InP_CBTM_congr {L L' : Word → Prop} (h : ∀ w : Word, L w ↔ L' w)
    (hL : InP_CBTM L) : InP_CBTM L' := by
  obtain ⟨M, F, hp, hacc, hrej⟩ := hL
  exact ⟨M, F, hp, (fun w hw => hacc w ((h w).mpr hw)),
    (fun w hw => hrej w (fun hLw => hw ((h w).mp hLw)))⟩

/-- 语言等价时 `InP_CBTM` 等价。 -/
theorem InP_CBTM_congr_iff {L L' : Word → Prop} (h : ∀ w : Word, L w ↔ L' w) :
    InP_CBTM L ↔ InP_CBTM L' :=
  ⟨InP_CBTM_congr h, InP_CBTM_congr (fun w => (h w).symm)⟩

/-- **补语言封闭性**（`L` 可判定时）：若 `L ∈ InP_CBTM`，则 `¬L ∈ InP_CBTM`。同一台机器
`M`、同一个多项式界，只把接受谓词换成 `F ↦ ¬F`。 -/
theorem InP_CBTM_compl {L : Word → Prop} [DecidablePred L] (h : InP_CBTM L) :
    InP_CBTM (fun w : Word => ¬ L w) := by
  obtain ⟨M, F, hp, hacc, hrej⟩ := h
  refine ⟨M, fun c => ¬ F c, hp, ?_, ?_⟩
  · intro w hw
    exact hrej w hw
  · intro w hw
    have hL : L w := by
      by_cases hh : L w
      · exact hh
      · exact absurd hh hw
    obtain ⟨c', hr, hh, hF⟩ := hacc w hL
    exact ⟨c', hr, hh, fun hnF => hnF hF⟩

/-- **补语言封闭性**（用经典逻辑去掉 `L` 的可判定性假设）。 -/
theorem InP_CBTM_compl_classical {L : Word → Prop} (h : InP_CBTM L) :
    InP_CBTM (fun w : Word => ¬ L w) := by
  classical
  obtain ⟨M, F, hp, hacc, hrej⟩ := h
  refine ⟨M, fun c => ¬ F c, hp, ?_, ?_⟩
  · intro w hw
    exact hrej w hw
  · intro w hw
    have hL : L w := Classical.not_not.mp hw
    obtain ⟨c', hr, hh, hF⟩ := hacc w hL
    exact ⟨c', hr, hh, fun hnF => hnF hF⟩

/-! ### 反例：输入编码有损，故包含单调性不成立 -/

/-- **语言 `{[]}` 不属于 `InP_CBTM`**：任何机器与接受谓词都无法区分 `[]` 与 `[false]`
（因为 `start [] = start [false]`），而判定 `{[]}` 会要求在同一个初始格局上既接受又拒绝。 -/
theorem not_InP_CBTM_singleton_nil : ¬ InP_CBTM (fun w : Word => w = []) := by
  rintro ⟨M, F, _hp, hacc, hrej⟩
  have hacc_nil : AcceptsFrom M F (start ([] : Word)) := hacc [] rfl
  have hne : ¬ (([false] : Word) = []) := by simp
  have hrej_false : RejectsFrom M F (start ([false] : Word)) := hrej [false] hne
  rw [← start_nil_eq_start_false] at hrej_false
  exact accepts_rejects_not_both_start M F [] ⟨hacc_nil, hrej_false⟩

/-- **包含单调性为假**：`L ⊆ L'` 与 `InP_CBTM L` 不蕴含 `InP_CBTM L'`。反例取
`L = ∅`、`L' = {[]}`。 -/
theorem not_InP_CBTM_mono :
    ¬ (∀ (L L' : Word → Prop), (∀ w : Word, L w → L' w) →
        InP_CBTM L → InP_CBTM L') := by
  intro hmono
  have h : InP_CBTM (fun w : Word => w = []) :=
    hmono (fun _ : Word => False) (fun w : Word => w = [])
      (fun _ hf => False.elim hf) InP_CBTM_empty
  exact not_InP_CBTM_singleton_nil h

/-- 包含单调性的具体反例是（空语言，`{[]}`）。 -/
theorem not_InP_CBTM_mono_witness :
    ∃ L L' : Word → Prop,
      (∀ w : Word, L w → L' w) ∧ InP_CBTM L ∧ ¬ InP_CBTM L' :=
  ⟨fun _ : Word => False, fun w : Word => w = [],
    fun _ hf => False.elim hf, InP_CBTM_empty, not_InP_CBTM_singleton_nil⟩

/-- **可证版本的"单调性"（语言等价）**：`InP_CBTM` 只依赖语言的逐点真值。 -/
theorem InP_CBTM_ext {L L' : Word → Prop} (h : ∀ w : Word, L w ↔ L' w) :
    InP_CBTM L ↔ InP_CBTM L' :=
  InP_CBTM_congr_iff h

/-! ### 强版本：对一切输入字的多项式时间界

按任务规范，`InP_CBTM` 只要求机器在长度为 `n` 的**全零输入** `start (List.replicate n false)`
上多项式时间；`DecidesLang` 却对一切串要求判定。这是刻意保留的弱条件。这里给出自然强版本
`InP_CBTMUniform`（对**每个**输入字 `w` 都有以 `inputLen w` 为参数的多项式时间界），并证明
它蕴含弱版本。 -/

/-- 强版本语言类：对**每个**输入字 `w`，机器 `M` 在 `start w` 上以 `inputLen w` 为输入
长度参数是多项式时间确定性的，并且判定 `L`。 -/
def InP_CBTMUniform (L : Word → Prop) : Prop :=
  ∃ (M : Machine) (F : Config → Prop),
    (∀ w : Word, CBTMPoly.IsP_CBTM M (start w) (inputLen w)) ∧ DecidesLang M F L

/-- 强版本的定义展开。 -/
theorem InP_CBTMUniform_iff (L : Word → Prop) :
    InP_CBTMUniform L ↔
      ∃ (M : Machine) (F : Config → Prop),
        (∀ w : Word, CBTMPoly.IsP_CBTM M (start w) (inputLen w)) ∧
          DecidesLang M F L :=
  Iff.rfl

/-- **强版本蕴含弱版本**：`List.replicate n false` 的长度是 `n`。 -/
theorem InP_CBTMUniform_to_InP_CBTM {L : Word → Prop} (h : InP_CBTMUniform L) :
    InP_CBTM L := by
  obtain ⟨M, F, hp, hdec⟩ := h
  refine ⟨M, F, ?_, hdec⟩
  intro n
  simpa [inputLen] using hp (List.replicate n false)

/-- **强版本非空**：`haltMachine` 判定恒真语言，且对一切输入字数多项式时间。 -/
theorem InP_CBTMUniform_univ : InP_CBTMUniform (fun _ : Word => True) := by
  refine ⟨CBTMPoly.haltMachine, fun _ : Config => True,
    fun w => isP_CBTM_haltMachine_start w (inputLen w), ?_, ?_⟩
  · intro w _
    exact ⟨start w, Reach.refl (start w),
      haltMachine_halted_of_read_false (start_read_im_false w), trivial⟩
  · intro w h
    exact absurd trivial h

/-- 强版本非空（存在形式）。 -/
theorem InP_CBTMUniform_nonempty : ∃ L : Word → Prop, InP_CBTMUniform L :=
  ⟨fun _ : Word => True, InP_CBTMUniform_univ⟩

/-- 强版本的空语言：`haltMachine`、`F := fun _ => False`。 -/
theorem InP_CBTMUniform_empty : InP_CBTMUniform (fun _ : Word => False) := by
  refine ⟨CBTMPoly.haltMachine, fun _ : Config => False,
    fun w => isP_CBTM_haltMachine_start w (inputLen w), ?_, ?_⟩
  · intro w h
    exact h.elim
  · intro w _
    exact ⟨start w, Reach.refl (start w),
      haltMachine_halted_of_read_false (start_read_im_false w), fun h => h⟩

/-- **强版本也不能判定 `{[]}`**：编码有损性对强版本同样致命。 -/
theorem not_InP_CBTMUniform_singleton_nil :
    ¬ InP_CBTMUniform (fun w : Word => w = []) := by
  rintro ⟨M, F, _hp, hacc, hrej⟩
  have hacc_nil : AcceptsFrom M F (start ([] : Word)) := hacc [] rfl
  have hne : ¬ (([false] : Word) = []) := by simp
  have hrej_false : RejectsFrom M F (start ([false] : Word)) := hrej [false] hne
  rw [← start_nil_eq_start_false] at hrej_false
  exact accepts_rejects_not_both_start M F [] ⟨hacc_nil, hrej_false⟩

/-- 强版本的包含单调性同样为假。 -/
theorem not_InP_CBTMUniform_mono :
    ¬ (∀ (L L' : Word → Prop), (∀ w : Word, L w → L' w) →
        InP_CBTMUniform L → InP_CBTMUniform L') := by
  intro hmono
  have h : InP_CBTMUniform (fun w : Word => w = []) :=
    hmono (fun _ : Word => False) (fun w : Word => w = [])
      (fun _ hf => False.elim hf) InP_CBTMUniform_empty
  exact not_InP_CBTMUniform_singleton_nil h

/-! ## 公理审计 -/

#print axioms encode_repr
#print axioms encode_blank_after
#print axioms encode_im_false
#print axioms start_read_im_false
#print axioms start_noImag
#print axioms reach_noImag_start
#print axioms deterministicFrom_start
#print axioms canon_start
#print axioms encode_replicate_false
#print axioms start_replicate_false
#print axioms encode_nil_eq_encode_false
#print axioms start_nil_eq_start_false
#print axioms halts_of_accepts
#print axioms halts_of_rejects
#print axioms decidesFrom_not_both
#print axioms haltsFrom_iff_accepts_or_rejects
#print axioms halted_endpoint_unique
#print axioms haltsFrom_unique
#print axioms decides_deterministic_unique
#print axioms accepts_rejects_not_both_start
#print axioms decidesFrom_of_decidesLang
#print axioms decidesLang_iff_halts_endpoints
#print axioms InP_CBTM_iff
#print axioms InP_CBTM_iff_polyTime
#print axioms InP_CBTM_iff_canon
#print axioms InP_CBTM_decides
#print axioms InP_CBTM_decidesFrom
#print axioms polyTime_haltMachine_start
#print axioms isP_CBTM_haltMachine_start
#print axioms isP_CBTM_haltMachine_start_replicate
#print axioms InP_CBTM_univ
#print axioms InP_CBTM_empty
#print axioms InP_CBTM_nonempty
#print axioms InP_CBTM_congr
#print axioms InP_CBTM_congr_iff
#print axioms InP_CBTM_compl
#print axioms InP_CBTM_compl_classical
#print axioms InP_CBTM_ext
#print axioms not_InP_CBTM_singleton_nil
#print axioms not_InP_CBTM_mono
#print axioms not_InP_CBTM_mono_witness
#print axioms InP_CBTMUniform_iff
#print axioms InP_CBTMUniform_to_InP_CBTM
#print axioms InP_CBTMUniform_univ
#print axioms InP_CBTMUniform_empty
#print axioms InP_CBTMUniform_nonempty
#print axioms not_InP_CBTMUniform_singleton_nil
#print axioms not_InP_CBTMUniform_mono

end Decision
end QC
