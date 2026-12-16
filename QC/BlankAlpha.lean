/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Decision
import QC.ShorKappa

/-!
# QC.BlankAlpha：把合数输入之后的空白符用作 α

## 动机

在 ACC₀-CBTM 的编码层（`QC.Decision`）里，输入词 `w : Word` 被编码成一条带：输入区
是经典位 `Decision.bitSym`，空白区是 `Decision.blank = ⟨0, false⟩`。`Decision.encode`
是**有损**的：`encode [] = encode [false]`（`Decision.encode_nil_eq_encode_false`），
于是语言类层出现不可判定现象（`Decision.not_InP_CBTM_singleton_nil`、包含单调性为假）。

本文件机检的约定是：**把合数输入之后的空白符用作 α（一次选择 / 量子分支点）**，即
空白区不再是经典空白，而是 token `⟨0, true⟩`：

* `alphaAt w = |w|`：α 的位置 = 输入长度；
* `tapeWithAlpha w`：输入区仍是经典位，空白区（`n ≥ |w|`）全是 token；
* `startAlpha w`：读写头在 `0` 号格位、控制状态 `0` 的初始格局。

本文件只新建自身，不修改 `lakefile.toml` / `QC.lean` / `Main.lean`。

## 主要机检结论

**第 1 级（α 的定义与规范性）**
`alphaAt`、`tapeWithAlpha`、`startAlpha`；
`alphaAt_determined`、`alphaAt_first_token`、`alphaAt_classical_before`、
`tapeWithAlpha_token`、`tapeWithAlpha_classical`、`tapeWithAlpha_token_iff`、
`alphaAt_unique`（第一个 token 的位置恰是 `|w|`）、`tapeWithAlpha_injective`
（α 约定是无损编码）、`tapeWithAlpha_eq_encode_of_lt`（只改空白区）。

**第 2 级（自然停机）——必须报告的修正**
任务书的字面设想是"token 同时是终止符"。但在四公理下，`Machine.trigger` 是**结构公理**：
读到 token 的格局**必须**分裂为两个相异后继。因此"读到 token 的格局没有后继"与四公理
不相容；`KappaEncoding.zero_kappa_stuck_on_token` 成立恰是因为它的**全局**前提
`Kappa.KappaLe M 0` 不可满足（`KappaEncoding.not_kappaLe_zero`）。

本文件给出四公理下最强的相容形式（相对 κ 版本）：

* `tokens_persist_of_kappa_zero`：κ = 0 的 run 不会破坏空白区 token；
* `no_token_read_of_kappa_zero`：κ = 0 的机器永远读不到 token；
* `alpha_barrier_of_kappa_zero`：κ = 0 的 run 永远在输入区内（`head < |w|`）；
* `alpha_is_natural_halt`：打包 (1) α 屏障、(2) 字面"到达 `head ≥ |w|` 即停机"
  （空前提）、(3) 未停机 ⟹ 在输入区内；
* `alpha_region_forces_kappa`：**能走到 α 区的机器必有 κ ≥ 1**——这才是"α 是选择点"
  的真正内容（token 不是终止符，而是分支点）；
* `zero_kappa_stuck_at_alpha`（任务字面命题，相对版本）与
  `zero_kappa_stuck_at_alpha_global`（直接引用 `zero_kappa_stuck_on_token` +
  `tapeWithAlpha_token` 的全局空前提版本）；
* 边界：`no_kappa_zero_at_empty`（空输入时 α 在 `0` 号格位，κ = 0 不可能）、
  `kappaLeFrom_zero_alpha_nonempty`（非空输入下相对 κ = 0 的假设不空）。

**第 3 级（存在性可检测）**

* `tapeHasToken` / `tapeWithAlpha_hasToken` / `tapeWithAlpha_hasToken_decidable`：
  token 存在性在带层可判定，且对**一切**输入恒真（α 位置给出见证）；
* `token_detectable`：κ = 0 机器在可达格局上可检测——有后继 ⟹ 读到经典位；
  读到 token ⟹ 无后继；读到经典位 ⟹ 后继唯一；
* 任务书要求的字面双条件 `(∃ c', M.next c c') ↔ (Read c).im = false` 的 `←` 方向
  （"读到经典位就有后继"）**不是四公理的推论**：机器可以在经典格局上停机。机检：
  `token_detectable_iff_of_total`（附加"经典格局上总有后继"时双条件成立）与
  `token_detectable_iff_fails`（`haltMachine` 上的机检反例）；
* `token_presence_does_not_help`：检测位在整条 run 上恒 `false`，α 区 token 始终存在
  但不可达；`token_detection_no_information`：任何只依赖检测位的谓词取常值。

**第 4 级（结论与边界）**

* `blank_alpha_closes_encoding_gap` / `BlankAlphaClosesGap`：三条同时成立——
  (i) 实例是 Boolean 词且编码无损（`alpha_separates_encoding_loss`：`Decision.encode`
  混淆 `[]` 与 `[false]`，`tapeWithAlpha` 区分它们）；(ii) α 位置由输入唯一确定；
  (iii) 读 token 的分支机器 κ⃗ = 1（`ShorKappa.one_kappa_eq_one`），且走到 α 区的
  机器 κ ≥ 1（`alpha_region_forces_kappa`）；
* `lower_bound_remains_open` / `RemainingGap`：**公开问题**——"一次 α 分支的结果是否在
  多项式时间内可算"（真实分支结果语言是否属于 `Decision.InP_CBTM`，与 P vs BQP 相关）。
  本文件**不证明也不否定**；`RemainingGap.answer_independent` 机检"已证结论对候选语言的
  成员性取任何真值都成立"，`branch_result_extremes` 机检两种极端（`InP_CBTM` 的恒真语言
  与 `¬InP_CBTM` 的 `{[]}`）都与 α 约定相容。

## 与任务书的两处名称说明

1. 本 checkout 中**不存在** `QC/TokenChoice.lean`（`appendToken`、`startToken`、
   `kappa_zero_no_token_step`、`token_branch_multi` 均不存在）。故第 4 级 (iii) 按任务书
   备选要求改引 `ShorKappa.one_kappa_eq_one`；token 计数的下界另在 `QC.AlphaBridge`
   （`token_branching_multi` 等）中，本文件未使用。
2. 任务书中的 `Kappa.KappaLeFrom` 在工程中不存在同名定义。相对 κ 只有两种：
   `KappaEncoding.KappaLeFrom`（存在式上界，较弱）与 `KappaRelative.KappaLeFrom`
   （全称 run 的精确分支计数，工程的正式定义）。本文件使用
   `KappaRelative.KappaLeFrom`，全局形式用 `Kappa.KappaLe`。

## 实现说明

* 只依赖 `QC.Decision`（传递地给出 `QC.CBTM`、`QC.KappaStructure`、`QC.KappaEncoding`、
  `QC.KappaRelative`）与 `QC.ShorKappa`；自成一体、不改动任何已有文件。
* 不使用 `sorry` / `admit` / 自造 axiom / `native_decide`；文件末尾 `#print axioms`
  给出审计：全部主定理只依赖 Lean 核心公理 `propext`、`Quot.sound`（部分还依赖
  `Classical.choice`），没有出现 `sorryAx`。
-/

set_option autoImplicit false

namespace QC
namespace BlankAlpha

/-! ## 第 1 级：空白符作 α 的定义与规范性 -/

/-- 输入串：Boolean 词的有限序列（沿用 `Decision.Word = List Bool`）。 -/
abbrev Word := Decision.Word

/-- **α 的位置**：合数输入之后的第一个空白符位置 = 输入长度。 -/
def alphaAt (w : Word) : Nat := w.length

/-- **带 α 的输入带**：输入区（`n < |w|`）是经典位符号，输入之后的空白区
（`n ≥ |w|`）是被当作 α 的 token `⟨0, true⟩`。

与 `Decision.encode` 的唯一区别是空白区的虚部：`Decision.encode` 之后是
`blank = ⟨0, false⟩`（经典空白），这里换成 `⟨0, true⟩`（α / token）。 -/
def tapeWithAlpha (w : Word) : Tape :=
  fun n => if n < w.length then Decision.bitSym (w.getD n false) else ⟨0, true⟩

/-- **带 α 的初始格局**：读写头在 `0` 号格位、控制状态 `0`。 -/
def startAlpha (w : Word) : Config := ⟨tapeWithAlpha w, 0, 0⟩

/-- **超出输入长度即 token**。 -/
theorem tapeWithAlpha_token {w : Word} {n : Nat} (h : w.length ≤ n) :
    (tapeWithAlpha w n).im = true := by
  show (if n < w.length then Decision.bitSym (w.getD n false) else (⟨0, true⟩ : Symbol)).im = true
  rw [if_neg (Nat.not_lt.mpr h)]

/-- **输入区是经典位**。 -/
theorem tapeWithAlpha_classical {w : Word} {n : Nat} (h : n < w.length) :
    (tapeWithAlpha w n).im = false := by
  show (if n < w.length then Decision.bitSym (w.getD n false) else (⟨0, true⟩ : Symbol)).im = false
  rw [if_pos h]
  rfl

/-- 输入区内 `tapeWithAlpha w` 的具体取值。 -/
theorem tapeWithAlpha_classical_eq {w : Word} {n : Nat} (h : n < w.length) :
    tapeWithAlpha w n = Decision.bitSym (w.getD n false) := by
  show (if n < w.length then Decision.bitSym (w.getD n false) else (⟨0, true⟩ : Symbol)) =
    Decision.bitSym (w.getD n false)
  rw [if_pos h]

/-- 空白区内 `tapeWithAlpha w` 的具体取值。 -/
theorem tapeWithAlpha_token_eq {w : Word} {n : Nat} (h : w.length ≤ n) :
    tapeWithAlpha w n = (⟨0, true⟩ : Symbol) := by
  show (if n < w.length then Decision.bitSym (w.getD n false) else (⟨0, true⟩ : Symbol)) =
    (⟨0, true⟩ : Symbol)
  rw [if_neg (Nat.not_lt.mpr h)]

/-- **token 位置的刻画**：格位 `n` 是 token 当且仅当 `n ≥ |w|`。 -/
theorem tapeWithAlpha_token_iff (w : Word) (n : Nat) :
    (tapeWithAlpha w n).im = true ↔ w.length ≤ n := by
  constructor
  · intro h
    by_contra hlt
    exact absurd (tapeWithAlpha_classical (Nat.lt_of_not_le hlt)) (by rw [h]; decide)
  · exact tapeWithAlpha_token

/-- **规范性（α 位置只依赖 `w`）**：`alphaAt` 的值就是输入长度。 -/
theorem alphaAt_determined (w : Word) : alphaAt w = w.length := rfl

/-- **α 处的符号是 token**：位置 `alphaAt w` 的虚部为 `true`。 -/
theorem alphaAt_first_token (w : Word) : (tapeWithAlpha w (alphaAt w)).im = true :=
  tapeWithAlpha_token (Nat.le_refl w.length)

/-- **α 之前全经典**：位置 `< alphaAt w` 的虚部全为 `false`。 -/
theorem alphaAt_classical_before (w : Word) (m : Nat) (hm : m < alphaAt w) :
    (tapeWithAlpha w m).im = false :=
  tapeWithAlpha_classical hm

/-- **α 位置唯一**：若某条带（就是 `tapeWithAlpha w`）在 `n` 处是 token、而在 `n`
之前全经典，则 `n` 必是输入长度 `|w|`。 -/
theorem alphaAt_unique {w : Word} {n : Nat}
    (htok : (tapeWithAlpha w n).im = true)
    (hclass : ∀ m, m < n → (tapeWithAlpha w m).im = false) : n = w.length := by
  have h1 : w.length ≤ n := (tapeWithAlpha_token_iff w n).mp htok
  have h2 : ¬ w.length < n := by
    intro hlt
    have hfalse := hclass w.length hlt
    rw [tapeWithAlpha_token (Nat.le_refl w.length)] at hfalse
    exact absurd hfalse (by decide)
  omega

/-- `Decision.bitSym` 单射。 -/
theorem bitSym_injective : Function.Injective Decision.bitSym := by
  intro a b h
  have hre : (Decision.bitSym a).re = (Decision.bitSym b).re := congrArg Symbol.re h
  simp only [Decision.bitSym] at hre
  cases a <;> cases b <;> simp_all

/-- 长度以内 `getD` 就是取元素。 -/
theorem getD_eq_getElem {l : List Bool} {n : Nat} (h : n < l.length) :
    l.getD n false = l.get ⟨n, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- 长度以外 `getD` 是默认值 `false`。 -/
theorem getD_eq_false_of_length_le {l : List Bool} {n : Nat} (h : l.length ≤ n) :
    l.getD n false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- **单射性**：`tapeWithAlpha` 是单射。α 的位置编码了输入长度，输入区编码了输入数据，
故两条信息都不丢失（对照 `Decision.encode` 的有损性，见 `Decision.encode_nil_eq_encode_false`）。 -/
theorem tapeWithAlpha_injective : Function.Injective tapeWithAlpha := by
  intro w₁ w₂ h
  have hlen : w₁.length = w₂.length := by
    apply Nat.le_antisymm
    · have h' : (tapeWithAlpha w₁ w₂.length).im = (tapeWithAlpha w₂ w₂.length).im :=
        congrArg Symbol.im (congrFun h w₂.length)
      rw [tapeWithAlpha_token (Nat.le_refl w₂.length)] at h'
      exact (tapeWithAlpha_token_iff w₁ w₂.length).mp h'
    · have h' : (tapeWithAlpha w₂ w₁.length).im = (tapeWithAlpha w₁ w₁.length).im :=
        congrArg Symbol.im (congrFun h.symm w₁.length)
      rw [tapeWithAlpha_token (Nat.le_refl w₁.length)] at h'
      exact (tapeWithAlpha_token_iff w₂ w₁.length).mp h'
  have hget : ∀ n, w₁.getD n false = w₂.getD n false := by
    intro n
    by_cases hn : n < w₁.length
    · have hn₂ : n < w₂.length := by omega
      have heq := congrFun h n
      rw [tapeWithAlpha_classical_eq hn, tapeWithAlpha_classical_eq hn₂] at heq
      exact bitSym_injective heq
    · have hn₂ : ¬ n < w₂.length := by omega
      rw [getD_eq_false_of_length_le (Nat.le_of_not_lt hn),
        getD_eq_false_of_length_le (Nat.le_of_not_lt hn₂)]
  apply List.ext_getElem?
  intro n
  by_cases hn : n < w₁.length
  · have hn₂ : n < w₂.length := by omega
    rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn₂]
    have hd := hget n
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn₂] at hd
    simpa using hd
  · have hn₂ : ¬ n < w₂.length := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hn),
      List.getElem?_eq_none (Nat.le_of_not_lt hn₂)]

/-! ### 与 `Decision.encode` 的关系 -/

/-- 输入区内 `tapeWithAlpha w` 与 `Decision.encode w` 逐位一致：α 约定只改动空白区。 -/
theorem tapeWithAlpha_eq_encode_of_lt {w : Word} {n : Nat} (h : n < w.length) :
    tapeWithAlpha w n = Decision.encode w n := by
  rw [tapeWithAlpha_classical_eq h, Decision.encode_repr h, getD_eq_getElem h]

/-- 空输入时 α 就在 `0` 号格位：初始格局直接读到 token。 -/
theorem startAlpha_nil_read_im : (Read (startAlpha ([] : Word))).im = true := by
  show (tapeWithAlpha ([] : Word) 0).im = true
  exact tapeWithAlpha_token (Nat.zero_le 0)

/-- 非空输入时初始格局读到经典位。 -/
theorem startAlpha_read_classical {w : Word} (h : 0 < w.length) :
    (Read (startAlpha w)).im = false := by
  show (tapeWithAlpha w 0).im = false
  exact tapeWithAlpha_classical h

/-- 初始格局的带。 -/
theorem startAlpha_tape (w : Word) : (startAlpha w).tape = tapeWithAlpha w := rfl

/-- 初始格局的读写头位置。 -/
theorem startAlpha_head (w : Word) : (startAlpha w).head = 0 := rfl

/-- 初始格局的控制状态。 -/
theorem startAlpha_state (w : Word) : (startAlpha w).state = 0 := rfl

/-- 初始格局读到的符号。 -/
theorem startAlpha_read (w : Word) : Read (startAlpha w) = tapeWithAlpha w 0 := rfl

/-- 长度非零时初始格局读数的虚部为 `false`。 -/
theorem startAlpha_im_false_of_pos {w : Word} (h : 0 < w.length) :
    (Read (startAlpha w)).im = false :=
  startAlpha_read_classical h

/-! ## 第 2 级：自然停机——α 屏障与 κ 下界

### 一个必须报告的修正：token 不是"终止符"，而是"分支点"

CBTM 的 `trigger` 公理是**结构公理**：任何读到虚部 `1` 的格局都**必须**分裂为两个相异
后继。因此"读到 token 的格局没有后继"（即 token 充当终止符）与四公理不相容——
`KappaEncoding.zero_kappa_stuck_on_token` 之所以成立，是因为它假设了**全局**
`Kappa.KappaLe M 0`，而该假设在四公理下不可满足（`KappaEncoding.not_kappaLe_zero`）。

在**相对** κ（`KappaRelative.KappaLeFrom`，任务书中的 `Kappa.KappaLeFrom`）下，正确的最强
陈述是**屏障（barrier）**：

* κ = 0 的机器从 `startAlpha w` 出发的 run **永远走不进** α 区（`head < |w|`）；
* 反过来说，任何能到达 α 区的机器都必须有 κ ≥ 1（`alpha_region_forces_kappa`）。

这两条合起来刻画了"α 是空白区的选择点"：0 层机器够不着它，够得着它就必须付出一次
选择（分支）。任务书要求的字面命题 `alpha_is_natural_halt`（"run 停在 head ≥ |w| 处"）
在四公理下其假设不可满足，故以**屏障 + 不可达**的形式机检（见
`alpha_is_natural_halt`、`no_run_reaches_alpha_of_kappa_zero`）。 -/

/-- `TokensFrom L t`：带 `t` 从位置 `L` 起全是 token。 -/
def TokensFrom (L : Nat) (t : Tape) : Prop := ∀ k, L ≤ k → (t k).im = true

/-- **一步保持空白区 token**：若当前格局读到经典位（`im = false`），则一步之后读写头
格位的虚部为 `false`（`project`），其余格位不变（`frame`）——故 `< L` 之外的 token 全部
保留。 -/
theorem tokens_persist_step {M : Machine} {L : Nat} {c c' : Config}
    (hnext : M.next c c') (hread : (Read c).im = false) (h : TokensFrom L c.tape) :
    TokensFrom L c'.tape := by
  intro k hk
  by_cases hkc : k = c.head
  · subst hkc
    exfalso
    have htrue : (Read c).im = true := h c.head hk
    rw [hread] at htrue
    exact Bool.noConfusion htrue
  · rw [M.frame c c' hnext k hkc]
    exact h k hk

/-- **无分支步的 run 保持空白区 token**：若一条精确计数 run 的分支步数为 `0`，则起点
空白区的 token 在终点仍全在。 -/
theorem tokens_persist_of_quiet_run_aux {M : Machine} {L : Nat} :
    ∀ {c₀ c : Config} {n : Nat}, KappaRelative.RunsExact M c₀ n c →
      TokensFrom L c₀.tape → n = 0 → TokensFrom L c.tape := by
  intro c₀ c n hrun
  refine KappaRelative.RunsExact.rec
    (motive := fun c₀ n c _ => TokensFrom L c₀.tape → n = 0 → TokensFrom L c.tape)
    ?_ ?_ ?_ hrun
  · intro c h₀ _
    exact h₀
  · intro c c' c'' k hstep htail ih h₀ hn
    exact ih (tokens_persist_step hstep.1 hstep.2 h₀) hn
  · intro c c' c'' k hstep htail ih h₀ hn
    exact (Nat.succ_ne_zero k hn).elim

/-- **无分支步的 run 保持空白区 token**（`startAlpha w` 特化）。 -/
theorem tokens_persist_of_quiet_run {M : Machine} {w : Word} {c : Config} {n : Nat}
    (h : KappaRelative.RunsExact M (startAlpha w) n c) (hn : n = 0) :
    ∀ k, w.length ≤ k → (c.tape k).im = true :=
  tokens_persist_of_quiet_run_aux (L := w.length) h
    (fun k hk => tapeWithAlpha_token (w := w) (n := k) hk) hn

/-- **相对 κ = 0 的 run 保持空白区 token**：从 `startAlpha w` 可达的任何格局，其带上
位置 `≥ |w|` 的格位仍全是 token。

证明：对可达关系归纳；每一步由 κ = 0 的 0 层刻画必读到经典位（`kappaLeFrom_zero_iff`），
于是 `tokens_persist_step` 可用。 -/
theorem tokens_persist_of_kappa_zero {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) :
    ∀ {c : Config}, Reach M.next (startAlpha w) c → TokensFrom w.length c.tape := by
  intro c hr
  refine Reach.rec (motive := fun c _ => TokensFrom w.length c.tape)
    (fun k hk => tapeWithAlpha_token (w := w) (n := k) hk) ?_ hr
  intro b c hreach hstep ih
  have hread : (Read b).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M (startAlpha w)).mp hκ b hreach c hstep
  exact tokens_persist_step hstep hread ih

/-- **α 区 token 的持久性**（逐格形式）。 -/
theorem alpha_token_persists {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0)
    {c : Config} (hr : Reach M.next (startAlpha w) c) {k : Nat} (hk : w.length ≤ k) :
    (c.tape k).im = true :=
  tokens_persist_of_kappa_zero hκ hr k hk

/-- **读到 token 必然分支**（`trigger` 公理）：token 是选择点，不是终止符。 -/
theorem token_forces_branch {M : Machine} {c : Config} (h : (Read c).im = true) :
    ∃ c₁ c₂, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂ :=
  M.trigger c h

/-- **κ = 0 的机器永远读不到 token**：若某个可达格局读到 token，`trigger` 给出两个后继，
而 κ = 0 的 0 层刻画要求该步读到经典位——矛盾。 -/
theorem no_token_read_of_kappa_zero {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) :
    ∀ c, Reach M.next (startAlpha w) c → (Read c).im = false := by
  intro c hr
  cases hread : (Read c).im
  · rfl
  · obtain ⟨c₁, c₂, hnext, _, _⟩ := M.trigger c hread
    have hfalse : (Read c).im = false :=
      (KappaRelative.kappaLeFrom_zero_iff M (startAlpha w)).mp hκ c hr c₁ hnext
    rw [hread] at hfalse
    exact Bool.noConfusion hfalse

/-- **α 屏障**：κ = 0 的机器从 `startAlpha w` 出发的任何 run 都到不了 α 区
（读写头始终在输入区 `head < |w|`）。

证明：若 `head ≥ |w|`，则持久性给出读到 token，而 `no_token_read_of_kappa_zero` 说
读到的是经典位，矛盾。 -/
theorem alpha_barrier_of_kappa_zero {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) :
    ∀ c, Reach M.next (startAlpha w) c → c.head < w.length := by
  intro c hr
  by_contra hlt
  have hge : w.length ≤ c.head := Nat.le_of_not_lt hlt
  have htok : (Read c).im = true := tokens_persist_of_kappa_zero hκ hr c.head hge
  have hfalse := no_token_read_of_kappa_zero hκ c hr
  rw [htok] at hfalse
  exact Bool.noConfusion hfalse

/-- **第 2 级（任务字面命题）**：若 κ = 0 的机器从 `startAlpha w` 可达一个
`head ≥ |w|` 的格局 `c`，则 `c` 没有任何后继。

注：由 `alpha_barrier_of_kappa_zero`，这个假设在四公理下**不可满足**（
`no_run_reaches_alpha_of_kappa_zero`）；命题本身仍按任务要求机检（空前提的真命题）。 -/
theorem zero_kappa_stuck_at_alpha {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0)
    {c : Config} (hr : Reach M.next (startAlpha w) c) (hhead : w.length ≤ c.head) :
    ∀ c', ¬ M.next c c' := by
  intro c' hnext
  have htok : (Read c).im = true := tokens_persist_of_kappa_zero hκ hr c.head hhead
  have hfalse : (Read c).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M (startAlpha w)).mp hκ c hr c' hnext
  rw [htok] at hfalse
  exact Bool.noConfusion hfalse

/-- **全局 κ 版本（直接引用 `KappaEncoding.zero_kappa_stuck_on_token` 与
`tapeWithAlpha_token`）**：若 `Kappa.KappaLe M 0`，则 α 区（`n ≥ |w|`）的**任意**
控制状态格局都没有后继——token 在读到的意义上是"终止符"。

注：`Kappa.KappaLe M 0` 在四公理下对任何机器都不可满足（`KappaEncoding.not_kappaLe_zero`），
故此定理按任务要求机检但前提为空。真正非空的相对版本是 `zero_kappa_stuck_at_alpha`。 -/
theorem zero_kappa_stuck_at_alpha_global (M : Machine) (hκ : Kappa.KappaLe M 0)
    (w : Word) {n s : Nat} (hn : w.length ≤ n) :
    ∀ c', ¬ M.next (⟨tapeWithAlpha w, n, s⟩ : Config) c' :=
  KappaEncoding.zero_kappa_stuck_on_token hκ
    (c := ⟨tapeWithAlpha w, n, s⟩) (tapeWithAlpha_token hn)

/-- **α 区不可达**：κ = 0 的机器从 `startAlpha w` 出发根本走不到 α 区。

这就是"自然停机"在四公理下的**最强可证形式**：run 如果不停，它只会停在输入区里；
`head ≥ |w|` 的假设本身与该 κ 界矛盾。 -/
theorem no_run_reaches_alpha_of_kappa_zero {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) :
    ¬ ∃ c, Reach M.next (startAlpha w) c ∧ w.length ≤ c.head := by
  rintro ⟨c, hr, hge⟩
  exact absurd (alpha_barrier_of_kappa_zero hκ c hr) (Nat.not_lt.mpr hge)

/-- **第 2 级（"α 即自然停机"的最强可证形式）**：κ = 0 的机器从 `startAlpha w` 出发：

1. 一切可达格局的读写头都在输入区（`head < |w|`）——α 区是屏障；
2. 字面意义下，任何到达 `head ≥ |w|` 的可达格局都已停机（空前提版本）；
3. 任何未停机的可达格局必在输入区内。

对照：任务书希望"run 在 head ≥ |w| 处结束、token 同时是终止符"。由于 `trigger` 公理，
读到 token 的格局**必须**有两个相异后继，故"token = 终止符"与四公理不相容；本定理给出
最强的相容陈述：0 层机器**够不着** α 区，而够得着 α 区的机器必须付出分支
（`alpha_region_forces_kappa`）。 -/
theorem alpha_is_natural_halt {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) :
    (∀ c, Reach M.next (startAlpha w) c → c.head < w.length) ∧
      (∀ c, Reach M.next (startAlpha w) c → w.length ≤ c.head → Decision.Halted M c) ∧
        (∀ c, Reach M.next (startAlpha w) c → ¬ Decision.Halted M c → c.head < w.length) :=
  ⟨alpha_barrier_of_kappa_zero hκ,
   fun c hr hge => zero_kappa_stuck_at_alpha hκ hr hge,
   fun c hr hh => by
     by_contra hge
     exact hh (zero_kappa_stuck_at_alpha hκ hr (Nat.le_of_not_lt hge))⟩

/-- **第 2 级（α 是真正的选择点）**：任何能从 `startAlpha w` 走到 α 区（`head ≥ |w|`）
的机器，其相对 κ 界必 `≥ 1`。

证明：走到 α 区的 run 若分支数为 0，则由 `tokens_persist_of_quiet_run` 该格局读到 token；
`trigger` 给出后继，接上一条分支步得到分支数 `n+1` 的 run，于是任何 κ 界 `m ≥ n+1 ≥ 1`；
若分支数 `n ≥ 1` 则更直接。 -/
theorem alpha_region_forces_kappa {M : Machine} {w : Word}
    (hex : ∃ c, Reach M.next (startAlpha w) c ∧ w.length ≤ c.head) :
    ∀ m, KappaRelative.KappaLeFrom M (startAlpha w) m → 1 ≤ m := by
  intro m hκ
  obtain ⟨c, hr, hge⟩ := hex
  obtain ⟨n, hrun⟩ := KappaRelative.runsExact_of_reach hr
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have htok : (Read c).im = true :=
      tokens_persist_of_quiet_run hrun hn c.head hge
    obtain ⟨c₁, c₂, hnext, _, _⟩ := M.trigger c htok
    have hb : Kappa.BranchStep M c c₁ := ⟨hnext, htok⟩
    have hstep : KappaRelative.RunsExact M (startAlpha w) (n + 1) c₁ :=
      KappaRelative.runsExact_branch_suffix hrun hb
    have hle : n + 1 ≤ m := hκ c₁ (n + 1) hstep
    omega
  · have hle : n ≤ m := hκ c n hrun
    omega

/-- **α 可达 ⟹ κ ≥ 1**：能到达 α 区的机器不是 0 层机器。 -/
theorem not_kappaLeFrom_zero_of_alpha_reachable {M : Machine} {w : Word}
    (hex : ∃ c, Reach M.next (startAlpha w) c ∧ w.length ≤ c.head) :
    ¬ KappaRelative.KappaLeFrom M (startAlpha w) 0 := by
  intro hκ
  have h := alpha_region_forces_kappa hex 0 hκ
  exact absurd h (by decide)

/-- **边界情形**：空输入时 α 就在 `0` 号格位，初始格局直接读到 token，由 `trigger`
必然分裂——因此**不存在**相对 κ = 0 的机器从 `startAlpha []` 出发。 -/
theorem no_kappa_zero_at_empty :
    ¬ ∃ M : Machine, KappaRelative.KappaLeFrom M (startAlpha ([] : Word)) 0 := by
  rintro ⟨M, hκ⟩
  obtain ⟨c₁, c₂, hnext, _, _⟩ := M.trigger (startAlpha ([] : Word)) startAlpha_nil_read_im
  have hfalse : (Read (startAlpha ([] : Word))).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M (startAlpha ([] : Word))).mp hκ
      (startAlpha ([] : Word)) (Reach.refl _) c₁ hnext
  rw [startAlpha_nil_read_im] at hfalse
  exact Bool.noConfusion hfalse

/-- **假设非空**：存在机器与非空输入使相对 κ = 0 成立（`haltMachine` 在
`startAlpha [true]` 上直接读到经典位并立即停机）。 -/
theorem kappaLeFrom_zero_alpha_nonempty :
    ∃ (M : Machine) (w : Word), KappaRelative.KappaLeFrom M (startAlpha w) 0 := by
  refine ⟨CBTMPoly.haltMachine, [true],
    (KappaRelative.kappaLeFrom_zero_iff CBTMPoly.haltMachine (startAlpha [true])).mpr ?_⟩
  intro c hr c' hnext
  have hread0 : (Read (startAlpha ([true] : Word))).im = false :=
    startAlpha_read_classical (by decide)
  have hhalt : Decision.Halted CBTMPoly.haltMachine (startAlpha ([true] : Word)) :=
    Decision.haltMachine_halted_of_read_false hread0
  have hc : c = startAlpha ([true] : Word) :=
    KappaEncoding.reach_eq_of_no_next_of_machine hhalt c hr
  rw [hc]
  exact startAlpha_read_classical (by decide)

/-! ## 第 3 级：存在性可检测

"α 存在"（空白区里存在 token）在**带层**是可判定的（α 位置给出直接见证，且该存在性对
一切输入恒真）。在**机器层**，检测表现为后继行为：对相对 κ = 0 的机器，

* token ⟹ 无后继（`zero_kappa_stuck_at_alpha`）；
* 有后继 ⟹ 读到经典位；
* 经典位 ⟹ 后继唯一（`quiet` 公理）。

任务书要求的字面双条件 `(∃ c', M.next c c') ↔ (Read c).im = false` 的 `←` 方向
（"读到经典位就有后继"）**不是四公理的推论**：机器可以在经典格局上停机
（`token_detectable_iff_fails` 用 `haltMachine` 机检这一点）。因此本文件机检：

* 可证的三条检测性质（`token_detectable`）；
* 在额外假设"经典格局上总有后继"（不停机）下的完整双条件
  （`token_detectable_iff_of_total`）；
* 字面双条件 `←` 方向的反例（`token_detectable_iff_fails`）。 -/

/-- 带上存在 token。 -/
def tapeHasToken (t : Tape) : Prop := ∃ n, (t n).im = true

/-- α 约定下 token 必然存在（α 位置即见证）。 -/
theorem tapeWithAlpha_hasToken (w : Word) : tapeHasToken (tapeWithAlpha w) :=
  ⟨w.length, tapeWithAlpha_token (w := w) (n := w.length) (Nat.le_refl w.length)⟩

/-- **存在性可检测（带层）**：token 存在性可判定，且对**一切**输入恒真——
α 位置 `|w|` 直接给出见证。 -/
@[reducible] def tapeWithAlpha_hasToken_decidable (w : Word) :
    Decidable (tapeHasToken (tapeWithAlpha w)) :=
  isTrue (tapeWithAlpha_hasToken w)

/-- "检测到 token"的检测位：就是当前读到符号的虚部。 -/
def detectToken (c : Config) : Bool := (Read c).im

/-- 检测位就是读数的虚部（定义展开）。 -/
theorem detectToken_eq_im (c : Config) : detectToken c = (Read c).im := rfl

/-- **第 3 级（可检测性，最强可证形式）**：对相对 κ = 0 的机器，在每个可达格局上：

1. 若该格局有后继，则读到经典位（token 格局不可能有后继）；
2. 若读到 token，则该格局没有后继；
3. 若读到经典位，则后继唯一（`quiet`）。

即"下一格是不是 token"完全由**后继行为**检测：token ⟹ 无后继，经典 ⟹ 后继唯一。 -/
theorem token_detectable {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) :
    ∀ c, Reach M.next (startAlpha w) c →
      (((∃ c', M.next c c') → (Read c).im = false) ∧
        ((Read c).im = true → ∀ c', ¬ M.next c c') ∧
          ((Read c).im = false → ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂)) := by
  intro c hr
  have hfalse := no_token_read_of_kappa_zero hκ c hr
  refine ⟨fun _ => hfalse, ?_, ?_⟩
  · intro htrue c' hnext
    rw [hfalse] at htrue
    exact Bool.noConfusion htrue
  · intro _ c₁ c₂ h₁ h₂
    exact M.quiet c hfalse c₁ c₂ h₁ h₂

/-- **第 3 级（完整双条件，附加"不停机"假设）**：若机器在可达的经典格局上总有后继
（即不会在经典输入区里停机），则检测是精确的双条件
`(∃ c', M.next c c') ↔ (Read c).im = false`。

`←` 方向正是需要这条额外假设的地方：`quiet` 公理只给"至多一个后继"，不给"存在后继"。 -/
theorem token_detectable_iff_of_total {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0)
    (hTotal : ∀ c, Reach M.next (startAlpha w) c → (Read c).im = false → ∃ c', M.next c c') :
    ∀ c, Reach M.next (startAlpha w) c →
      ((∃ c', M.next c c') ↔ (Read c).im = false) := by
  intro c hr
  exact ⟨fun hex => (token_detectable hκ c hr).1 hex, fun hfalse => hTotal c hr hfalse⟩

/-- **字面双条件的 `←` 方向不可证（机检反例）**：存在满足四公理的机器与一个格局，
读到经典位却**没有**后继——`haltMachine` 在经典输入上立即停机。故不能把
`token_detectable` 加强成无条件的双条件。 -/
theorem token_detectable_iff_fails :
    ∃ (M : Machine) (c : Config), (Read c).im = false ∧ ∀ c', ¬ M.next c c' :=
  ⟨CBTMPoly.haltMachine, Decision.start ([] : Word), Decision.start_read_im_false [],
    Decision.haltMachine_halted_of_read_false (Decision.start_read_im_false [])⟩

/-- **第 3 级（推论：检测不提供分支结果）**：κ = 0 的机器能检测"下一格是否是 token"
（`token_detectable`），但该检测在整条 run 上是**常数**：

1. 一切可达格局都读到经典位（检测位恒 `false`）；
2. α 区 token 始终存在（`TokensFrom`），但它只在**够不着**的区域；
3. 读写头始终在输入区内。

于是检测本身不提供任何分支信息：真正使用 α 的分支是 α 选择点，它要求 κ ≥ 1
（`alpha_region_forces_kappa`）。 -/
theorem token_presence_does_not_help {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) :
    (∀ c, Reach M.next (startAlpha w) c → detectToken c = false) ∧
      (∀ c, Reach M.next (startAlpha w) c → TokensFrom w.length c.tape) ∧
        (∀ c, Reach M.next (startAlpha w) c → c.head < w.length) :=
  ⟨fun c hr => no_token_read_of_kappa_zero hκ c hr,
   fun c hr => tokens_persist_of_kappa_zero (c := c) hκ hr,
   alpha_barrier_of_kappa_zero hκ⟩

/-- **检测位不携带任何信息**：任何只依赖检测位的谓词 `f : Bool → Prop` 在一切可达格局上
取常值。即"检测结果只是一个 Bool"，与分支/判定结果无关。 -/
theorem token_detection_no_information {M : Machine} {w : Word}
    (hκ : KappaRelative.KappaLeFrom M (startAlpha w) 0) (f : Bool → Prop) :
    ∀ c c', Reach M.next (startAlpha w) c → Reach M.next (startAlpha w) c' →
      (f (detectToken c) ↔ f (detectToken c')) := by
  intro c c' hr hr'
  have h1 : detectToken c = false := no_token_read_of_kappa_zero hκ c hr
  have h2 : detectToken c' = false := no_token_read_of_kappa_zero hκ c' hr'
  rw [h1, h2]

/-! ## 第 4 级：结论与边界 -/

/-- **α 位置的唯一刻画**：`n` 是 `tapeWithAlpha w` 的"第一个 token"当且仅当
`n = |w|`。 -/
theorem alpha_position_iff (w : Word) (n : Nat) :
    ((tapeWithAlpha w n).im = true ∧ ∀ m, m < n → (tapeWithAlpha w m).im = false) ↔
      n = w.length := by
  constructor
  · rintro ⟨htok, hclass⟩
    exact alphaAt_unique htok hclass
  · intro h
    subst h
    exact ⟨tapeWithAlpha_token (Nat.le_refl w.length),
      fun m hm => tapeWithAlpha_classical hm⟩

/-- **编码缺口的具体见证**：`Decision.encode` 把 `[]` 与 `[false]` 编码成同一条带
（`Decision.encode_nil_eq_encode_false`，这是 `not_InP_CBTM_singleton_nil` 的根源），
而空白符作 α 的 `tapeWithAlpha` 能区分它们（单射性）——这就是本约定"关闭编码缺口"的
最直接机检内容：α 的位置把输入长度编码进带，`[]` 与 `[false]` 不再混淆。 -/
theorem alpha_separates_encoding_loss :
    Decision.encode ([] : Word) = Decision.encode ([false] : Word) ∧
      tapeWithAlpha ([] : Word) ≠ tapeWithAlpha ([false] : Word) := by
  refine ⟨Decision.encode_nil_eq_encode_false, ?_⟩
  intro h
  have hnil : ([] : Word) = [false] := tapeWithAlpha_injective h
  exact absurd hnil (by decide)

/-- **第 4 级（结论包）**：空白符作 α 的约定同时满足三条：

(i) 实例是 Boolean 词，且编码**无损**（`tapeWithAlpha` 单射，对照 `Decision.encode`
的有损性）；
(ii) token 的位置 `= |w|`，由输入唯一确定；
(iii) 读 token 的分支机器有 `κ⃗ = 1`（`ShorKappa.one_kappa_eq_one`），且任何能从
`startAlpha w` 走到 α 区的机器必有 `κ ≥ 1`（`alpha_region_forces_kappa`）。 -/
structure BlankAlphaClosesGap : Prop where
  /-- (i) 实例类型就是 Boolean 词 `List Bool`。 -/
  boolean_instance : Word = List Bool
  /-- (i) 编码无损：`tapeWithAlpha` 单射。 -/
  lossless_encoding : Function.Injective tapeWithAlpha
  /-- (i) 编码缺口的具体见证：`Decision.encode` 混淆 `[]` 与 `[false]`，α 约定区分它们。 -/
  separates_encoding_loss : Decision.encode ([] : Word) = Decision.encode ([false] : Word) ∧
    tapeWithAlpha ([] : Word) ≠ tapeWithAlpha ([false] : Word)
  /-- (ii) α 位置由输入唯一确定（第一个 token 的唯一位置）。 -/
  alpha_position : ∀ (w : Word) (n : Nat),
    ((tapeWithAlpha w n).im = true ∧ ∀ m, m < n → (tapeWithAlpha w m).im = false) ↔
      n = w.length
  /-- (ii) α 位置就是 `alphaAt w = |w|`。 -/
  alpha_position_eq : ∀ w : Word, alphaAt w = w.length
  /-- (iii) 读 token 的分支机器：一次选择层数恰为 1。 -/
  branch_kappa_one : Kappa.KappaLe ShorKappa.oneMachine 1 ∧
    ¬ Kappa.KappaLe ShorKappa.oneMachine 0
  /-- (iii) 能从 `startAlpha w` 走到 α 区的机器必有 κ ≥ 1。 -/
  alpha_forces_kappa : ∀ (M : Machine) (w : Word),
    (∃ c, Reach M.next (startAlpha w) c ∧ w.length ≤ c.head) →
      ∀ m, KappaRelative.KappaLeFrom M (startAlpha w) m → 1 ≤ m

/-- **第 4 级（主定理：空白符作 α 关闭编码缺口）**：三条同时成立——见
`BlankAlphaClosesGap`。 -/
theorem blank_alpha_closes_encoding_gap : BlankAlphaClosesGap :=
  { boolean_instance := rfl
    lossless_encoding := tapeWithAlpha_injective
    separates_encoding_loss := alpha_separates_encoding_loss
    alpha_position := alpha_position_iff
    alpha_position_eq := alphaAt_determined
    branch_kappa_one := ShorKappa.one_kappa_eq_one
    alpha_forces_kappa := fun _M _w hex m hκ => alpha_region_forces_kappa hex m hκ }

/-- 分支结果的 P 可算性谓词：Boolean 词层上的分支结果语言 `L` 是否属于
`Decision.InP_CBTM`。 -/
def BranchResultInP (L : Word → Prop) : Prop := Decision.InP_CBTM L

/-- **开放问题的显式接口**：一个 α 分支结果问题 = 一个 Boolean 词语言 + 其 `P_CBTM`
成员性命题。`membership` 是**未填真值的槽位**：本文件不证明也不否定它。 -/
structure BranchResultQuestion where
  /-- 分支结果对应的 Boolean 词语言。 -/
  language : Word → Prop
  /-- 成员性槽位（开放问题的真值，本文件不填）。 -/
  membership : Prop
  /-- 槽位的定义就是 `P_CBTM` 成员性。 -/
  membership_def : membership = BranchResultInP language

/-- 一个具体的开放问题接口实例。 -/
def branchResultQuestionExample : BranchResultQuestion where
  language := fun _ : Word => True
  membership := BranchResultInP (fun _ : Word => True)
  membership_def := rfl

/-- **两条极端相容**：同一 α 约定下，分支结果既可以是 `P_CBTM` 语言（恒真语言），
也可以不是（`{[]}`）。因此 α 的位置 / 可检测性 / κ 下界这些已机检事实**不能**判定
"分支结果是否 P 可算"。 -/
theorem branch_result_extremes :
    (∃ L : Word → Prop, BranchResultInP L) ∧
      (∃ L : Word → Prop, ¬ BranchResultInP L) :=
  ⟨⟨fun _ : Word => True, Decision.InP_CBTM_univ⟩,
   ⟨fun w : Word => w = [], Decision.not_InP_CBTM_singleton_nil⟩⟩

/-- **第 4 级（遗留缺口）**：本文件结论 + "α 约定对分支结果的 P 可算性保持中立"。

**公开问题**（本文件不证明也不否定）：一次 α 分支的**结果**是否在多项式时间内可算，
即真实 α 分支结果对应的 Boolean 词语言是否属于 `Decision.InP_CBTM`。这与 P vs BQP
相关，是公开问题。本文件只机检 α 约定本身（位置、可检测性、κ 下界），不触及答案：
下面的结构机检"已证事实对候选语言的成员性取任何真值都成立"（`answer_independent`）。 -/
structure RemainingGap : Prop where
  /-- 已机检：α 位置唯一、编码无损、κ ≥ 1。 -/
  verified : BlankAlphaClosesGap
  /-- 已机检：α 约定对分支结果的语言类成员性保持中立（两种极端都存在）。 -/
  alpha_neutral : (∃ L : Word → Prop, BranchResultInP L) ∧
    (∃ L : Word → Prop, ¬ BranchResultInP L)
  /-- 开放问题的接口非空（`BranchResultQuestion` 有实例）。 -/
  question_nonempty : Nonempty BranchResultQuestion
  /-- 已机检事实与"分支结果是否 P 可算"的真值**无关**：对每个候选语言 `L`，
      把 `BranchResultInP L` 或其否定作为额外假设都不会改变已证结论。 -/
  answer_independent : ∀ L : Word → Prop,
    (BranchResultInP L → BlankAlphaClosesGap) ∧
      (¬ BranchResultInP L → BlankAlphaClosesGap)

/-- **第 4 级（下界仍开放）**：显式接口 `RemainingGap` 的实例化。

「分支结果是否 P 可算」是公开问题：本文件不证明也不否定，只机检 α 约定
（位置唯一、存在性可检测、κ 下界 ≥ 1）以及"这些事实与上述问题的答案无关"
（`RemainingGap.answer_independent`）。 -/
theorem lower_bound_remains_open : RemainingGap :=
  { verified := blank_alpha_closes_encoding_gap
    alpha_neutral := branch_result_extremes
    question_nonempty := ⟨branchResultQuestionExample⟩
    answer_independent := fun _L =>
      ⟨fun _ => blank_alpha_closes_encoding_gap, fun _ => blank_alpha_closes_encoding_gap⟩ }

/-! ## 公理审计 -/

#print axioms alphaAt_determined
#print axioms alphaAt_first_token
#print axioms alphaAt_classical_before
#print axioms tapeWithAlpha_token
#print axioms tapeWithAlpha_classical
#print axioms tapeWithAlpha_token_iff
#print axioms alphaAt_unique
#print axioms bitSym_injective
#print axioms tapeWithAlpha_injective
#print axioms tapeWithAlpha_eq_encode_of_lt
#print axioms startAlpha_nil_read_im
#print axioms startAlpha_read_classical
#print axioms tokens_persist_step
#print axioms tokens_persist_of_quiet_run_aux
#print axioms tokens_persist_of_quiet_run
#print axioms tokens_persist_of_kappa_zero
#print axioms alpha_token_persists
#print axioms token_forces_branch
#print axioms no_token_read_of_kappa_zero
#print axioms alpha_barrier_of_kappa_zero
#print axioms zero_kappa_stuck_at_alpha
#print axioms zero_kappa_stuck_at_alpha_global
#print axioms no_run_reaches_alpha_of_kappa_zero
#print axioms alpha_is_natural_halt
#print axioms alpha_region_forces_kappa
#print axioms not_kappaLeFrom_zero_of_alpha_reachable
#print axioms no_kappa_zero_at_empty
#print axioms kappaLeFrom_zero_alpha_nonempty
#print axioms tapeWithAlpha_hasToken
#print axioms token_detectable
#print axioms token_detectable_iff_of_total
#print axioms token_detectable_iff_fails
#print axioms token_presence_does_not_help
#print axioms token_detection_no_information
#print axioms alpha_position_iff
#print axioms alpha_separates_encoding_loss
#print axioms blank_alpha_closes_encoding_gap
#print axioms branch_result_extremes
#print axioms lower_bound_remains_open

end BlankAlpha
end QC
