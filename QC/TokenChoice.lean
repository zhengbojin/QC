/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Decision
import QC.ShorKappa
import QC.RTrigger

/-!
# QC：token 选择构造——关闭编码缺口，把问题化为纯下界

`QC.KappaEncoding` 机检了" κ 下界依赖编码"：同一个判定问题在 token 前缀编码 `e1` 下的
相对最小 κ 是 `1`，在纯数据编码 `e2` 下是 `0`（`e1_minKappaRelative` /
`e2_minKappaRelative`）。因此编码相对的 κ ≥ 1 **不能**直接推出经典分离——这被称为
**编码缺口**。

本文件形式化"输入末尾补一个 token，在该位置做 `r` 元分支"这条构造：

```
appendToken w = fun n => if n < w.length then bitSym (w.getD n false) else ⟨0, true⟩
```

即：把长度为 `n` 的 Boolean 词原样放在带的前 `n` 格，第 `n` 格（及其后）放一个虚部为
`true` 的 token——选择点**在带上**，是实例数据的一部分，而不是编码的产物。本文件机检：

* **第 1 级（输入与选择点）**：`appendToken` / `startToken` 的定义与基本性质。token 位
  正好是 `w.length ≤ n` 的格位（`appendToken_token_iff`），输入位处虚部恒为 `false`
  （`appendToken_classical`），且 `appendToken` 单射（`appendToken_injective`）：不同的
  Boolean 词给出不同的带，编码是**无损**的。
  * 注意一处对任务规格的**修正**：任务要求 `(Read (startToken w)).im = false`，但读写头在
    0 号格位，当 `w = []` 时 0 号格位就是 token，该命题为假。本文件给出**条件版**
    `startToken_read_classical (0 < w.length)`（正长度词的读写头读到经典位），并另外机检
    空词情形 `startToken_read_token_of_length_zero`（读到 token）。两者合起来覆盖所有情形。

* **第 2 级（P 机器读不了 token）**：
  * `kappa_zero_no_token_step`：若相对 κ ≤ 0，则从 `startToken w` **可达**的格局只要读到
    token 就没有任何后继（由 `KappaRelative.kappaLeFrom_zero_iff` 与 `trigger` 公理合成）；
  * `tokenTail_of_reach`：κ ≤ 0 时，可达格局的 token 尾巴保持不变（token 位始终是 token）；
  * `kappaZero_implies_no_token_read`：**κ ≤ 0 推出的"run 不读 token 位"接口**
    （`TokenFreeRun M w`：从 `startToken w` 出发的每一步，读写头都在输入前缀内，
    `head < w.length`）。这正是任务要求的条件形式；
  * `p_decider_ignores_token`：**条件版**的"停机状态不依赖 token 部分"——显式假设
    `TokenBlindCoupling M w`（`M` 对 token 位是"盲"的：两个分别从 `startToken w` 与
    `startBlank w` 出发、在输入前缀上一致的可达格局，一步之后仍可配对）。在该假设下，
    token 侧的一切停机格局都在 blank 侧有同状态的停机对应物。**无条件版不可证**，原因见
    下面"诚实边界"第 2 条；
  * 非空性：`p_decider_ignores_token_haltMachine` 给出具体实例（`haltMachine` 在正长度
    输入上立即停机，两侧停机状态同为 `0`，耦合假设平凡成立）。

* **第 3 级（编码缺口关闭）**：
  * `BridgeCtx (n r) : Prop`：三条（外加元数非平凡性）——(i) 实例是 Boolean 词；
    (ii) 选择点在带上（`appendToken` 的 token 位由 `w.length` 唯一确定）；
    (iii) 读选择点的分支机器恰有一次选择（κ⃗ = 1）：二元 CBTM 一侧引用
    `ShorKappa.one_kappa_eq_one`（`branch_machine_kappa_eq_one`），并机检其**相对**版本
    `oneMachine_relative_kappa_eq_one_of_token`（从任意"读到 token"的格局出发的相对 κ
    恰为 1）；`r ≥ 2` 时引用 `RTrigger.oneR_kappa_eq_one`（r 元分支机器相对 κ⃗_r = 1）；
  * `bridge_closes_encoding_gap : 1 ≤ r → BridgeCtx n r`：构造性证明三条均成立；
  * `token_branch_multi`：若一条 run 读了 `n` 个 token，则该 run 的分支步数 ≥ `n`
    （对 token 计数关系 `ReadsToken` 归纳，映射到 `KappaRelative.RunsExact` 的
    `branch` / `quiet` 构造子）；由此 `token_reads_bounded_by_kappa`：κ ≤ k 的机器在一条
    run 中至多读 k 个 token；
  * `token_read_forces_kappa_pos`：任何读到 token 的 run 都逼出相对 κ ≥ 1；
  * `not_kappaLeFrom_zero_startToken_nil`：**空词边界被彻底关闭**——对 `w = []`，
    `startToken []` 读到 token，`trigger` 强制分支，故**任何**机器从它出发的相对 κ 都不为 0。

* **第 4 级（下界仍开放——显式假设接口，本文件不证明也不否定）**：
  * `DecidesTokenLangPos`：在 token 增广输入上判定语言（只对正长度词要求，空词已被上一条
    定理排除，见"诚实边界"第 3 条）；
  * `LowerBoundOpen L`：**下界缺口命题**——不存在相对 κ ≤ 0 的判定机器在 token 增广输入上
    判定 `L`；
  * `lower_bound_is_open L`：文档性陈述，把 `L` 处的剩余缺口写成一个 `Prop` 值命题；
  * `RemainingGap L`：显式假设接口（`hgap : LowerBoundOpen L`）。任何声称"该构造给出
    分离"的结论都必须先填上这个字段；
  * `not_lowerBoundOpen_univ`：非平凡性检查——`LowerBoundOpen` 对常真语言为假
    （`haltMachine` 是 κ ≤ 0 的判定机器），故它不是空洞真命题；
  * `no_zero_layer_decider_of_gap`：接口的消费演示。

## 本构造关闭什么、不关闭什么

* **关闭的是编码缺口**：实例是 Boolean 词（第 1 级，`appendToken_injective` 说明编码无损）；
  选择点在带上，其位置由实例长度唯一确定（`appendToken_token_iff`：token 位恰是
  `w.length ≤ n`，没有任何编码自由度）；读选择点的分支机器恰有一次选择、κ⃗ = 1
  （第 3 级，`BridgeCtx` 第 (iii) 条）。因此 `κ ≥ 1` 在这里不再是编码的人为产物。
* **未关闭的是下界缺口**：第 4 级的 `LowerBoundOpen L`——"κ ≤ 0 的机器能否算出分支谓词"。
  本文件**不**证明也不否定它；它是一个公开问题的显式形式化接口。

## 诚实边界（重要）

1. **`startToken_read_classical` 是条件版**：任务规格给的
   `(Read (startToken w)).im = false` 在 `w = []` 时为假（0 号格位即 token）。本文件给出
   `0 < w.length → (Read (startToken w)).im = false` 与 `w.length = 0 → (Read ...).im = true`，
   两者穷尽所有情形，没有隐藏假设。
2. **"停机状态不依赖 token"的无条件版不可证**：`QC.Machine` 的 `next` 是一个**任意关系**，
   公理只约束"读到什么"（`Read` 只看读写头格位）与"写回什么"，**不约束 `next` 可以读取
   带上的哪些格位**。因此 `next` 完全可以检查 `c.tape (c.head + 1)` 等非读写头格位，从而
   在"token 位是 token"与"token 位是 blank"两侧给出不同行为，而相对 κ ≤ 0 只限制**读写头
   读到什么**、不限制这种旁路读取。所以本文件把该结论形式化为 `p_decider_ignores_token`，
   其假设 `TokenBlindCoupling M w` 显式要求两侧进程的逐步配对；由第 2 级定理，
   `kappaZero_implies_no_token_read`（**无条件**）给出该假设所依赖的"token 侧不读 token 位"
   这一半内容。
3. **空词与正长度词**：`w = []` 时 `startToken []` 的读写头就在 token 上，`trigger` 强制
   分支，κ ≤ 0 不可能（`not_kappaLeFrom_zero_startToken_nil`，无条件、对**任何**机器）。
   因此第 4 级的语言类只对正长度词量化；这是由已机检的定理强制的边界，而不是回避。
4. **本文件只使用已有机器、不构造新的"分离机器"**：第 3 级的二元分支机器取
   `ShorKappa.oneMachine`，r 元分支机器取 `RTrigger.oneRMachine`；本文件新增的是**相对 κ**
   版本（`oneMachine_relative_kappa_eq_one_of_token`），使"恰有一次选择"是相对于
   token 选择点、而不是全局（全局 κ ≤ 0 对任何机器都不可满足，见
   `KappaEncoding.not_kappaLe_zero`）。

## 实现说明

* 只依赖 `QC.Decision`、`QC.ShorKappa`、`QC.RTrigger`（从而 `QC.CBTM`、
  `QC.KappaRelative`、`QC.KappaEncoding`、`QC.KappaStructure`），不引入新公理；
* 无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；文件末尾 `#print axioms` 给出审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unnecessarySimpa false

namespace QC
namespace TokenChoice

/-! ## 第 1 级：输入与选择点 -/

/-- `List.getD` 在界内就是 `List.get`（核心库只有 `getD_eq_getElem?_getD`，这里给出所需形式）。 -/
theorem list_getD_of_lt {α : Type} {l : List α} {n : Nat} (h : n < l.length) (d : α) :
    l.getD n d = l.get ⟨n, h⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- **输入末尾补一个 token**：`n < w.length` 处是第 `n` 个经典位（`bitSym`，虚部 `false`），
`w.length ≤ n` 处是虚部 `true` 的 token（选择点；对所有尾格都放 token）。 -/
def appendToken (w : Decision.Word) : QC.Tape :=
  fun n => if n < w.length then Decision.bitSym (w.getD n false) else ⟨0, true⟩

/-- token 增广输入的初始格局：读写头在 `0` 号格位，控制状态 `0`。 -/
def startToken (w : Decision.Word) : QC.Config := ⟨appendToken w, 0, 0⟩

/-- 在输入长度以内，`appendToken` 就是对应的经典位。 -/
theorem appendToken_repr (w : Decision.Word) (n : Nat) (h : n < w.length) :
    appendToken w n = Decision.bitSym (w.getD n false) := by
  show (if n < w.length then Decision.bitSym (w.getD n false) else (⟨0, true⟩ : Symbol)) = _
  rw [if_pos h]

/-- 在输入长度以外，`appendToken` 是 token。 -/
theorem appendToken_token_eq (w : Decision.Word) (n : Nat) (h : w.length ≤ n) :
    appendToken w n = (⟨0, true⟩ : Symbol) := by
  show (if n < w.length then Decision.bitSym (w.getD n false) else (⟨0, true⟩ : Symbol)) = _
  rw [if_neg (Nat.not_lt.mpr h)]

/-- **`appendToken_token`**：`n ≥ w.length` 处是 token（虚部 `true`）。 -/
theorem appendToken_token (w : Decision.Word) (n : Nat) (h : w.length ≤ n) :
    (appendToken w n).im = true := by
  rw [appendToken_token_eq w n h]

/-- **`appendToken_classical`**：`n < w.length` 处是经典位（虚部 `false`）。 -/
theorem appendToken_classical (w : Decision.Word) (n : Nat) (h : n < w.length) :
    (appendToken w n).im = false := by
  rw [appendToken_repr w n h]
  exact Decision.bitSym_im _

/-- **选择点的精确位置**：`appendToken w n` 是 token **当且仅当** `n ≥ w.length`。

即：token 位由实例长度唯一确定，没有任何编码自由度——这正是"选择点在带上"的形式内容。 -/
theorem appendToken_token_iff (w : Decision.Word) (n : Nat) :
    (appendToken w n).im = true ↔ w.length ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have hfalse := appendToken_classical w n (Nat.not_le.mp hlt)
    rw [h] at hfalse
    exact absurd hfalse (by decide)
  · exact appendToken_token w n

/-- `bitSym` 单射：`true ↦ 1`、`false ↦ 0` 且 `(0 : Q) ≠ 1`。 -/
theorem bitSym_injective : Function.Injective Decision.bitSym := by
  intro a b h
  have hre : (Decision.bitSym a).re = (Decision.bitSym b).re := congrArg Symbol.re h
  cases a with
  | false =>
    cases b with
    | false => rfl
    | true =>
      have h01 : (0 : Q) = 1 := by simpa [Decision.bitSym] using hre
      exact absurd h01 KappaEncoding.rat_zero_ne_one
  | true =>
    cases b with
    | false =>
      have h10 : (1 : Q) = 0 := by simpa [Decision.bitSym] using hre
      exact absurd h10.symm KappaEncoding.rat_zero_ne_one
    | true => rfl

/-- **`appendToken_injective`**：不同的 Boolean 词给出不同的 tape（编码无损）。 -/
theorem appendToken_injective : Function.Injective appendToken := by
  intro w₁ w₂ heq
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (appendToken w₁ w₁.length).im = true :=
        appendToken_token w₁ w₁.length (Nat.le_refl _)
      have h2 : (appendToken w₂ w₁.length).im = false :=
        appendToken_classical w₂ w₁.length hlt
      have hc := congrFun heq w₁.length
      have h1' : (appendToken w₂ w₁.length).im = true := hc ▸ h1
      have hfalse : (false : Bool) = true := h2 ▸ h1'
      exact absurd hfalse (by decide)
    · have h1 : (appendToken w₂ w₂.length).im = true :=
        appendToken_token w₂ w₂.length (Nat.le_refl _)
      have h2 : (appendToken w₁ w₂.length).im = false :=
        appendToken_classical w₁ w₂.length hlt
      have hc := congrFun heq w₂.length
      have h1' : (appendToken w₁ w₂.length).im = true := hc.symm ▸ h1
      have hfalse : (false : Bool) = true := h2 ▸ h1'
      exact absurd hfalse (by decide)
  refine List.ext_getElem hlen ?_
  intro i h₁ h₂
  have hgetD : w₁.getD i false = w₂.getD i false := by
    apply bitSym_injective
    have hc := congrFun heq i
    exact (appendToken_repr w₁ i h₁).symm.trans (hc.trans (appendToken_repr w₂ i h₂))
  exact (list_getD_of_lt h₁ false).symm.trans (hgetD.trans (list_getD_of_lt h₂ false))

/-- 把 token 位替换为 blank 的同一条带：`n < w.length` 处是经典位，其余处是 `blank`。 -/
def appendBlank (w : Decision.Word) : QC.Tape :=
  fun n => if n < w.length then Decision.bitSym (w.getD n false) else Decision.blank

/-- "把 token 位替换为 blank"的初始格局（第 2 级对照用的另一侧）。 -/
def startBlank (w : Decision.Word) : QC.Config := ⟨appendBlank w, 0, 0⟩

/-- `appendBlank` 就是 `Decision.encode`：`Decision.encode` 的超出部分正是 `blank`。 -/
theorem appendBlank_eq_encode (w : Decision.Word) : appendBlank w = Decision.encode w := by
  funext n
  by_cases hn : n < w.length
  · show (if n < w.length then Decision.bitSym (w.getD n false) else Decision.blank) =
      Decision.encode w n
    rw [if_pos hn, Decision.encode_repr hn, list_getD_of_lt hn]
  · show (if n < w.length then Decision.bitSym (w.getD n false) else Decision.blank) =
      Decision.encode w n
    rw [if_neg hn, Decision.encode_blank_after w n (Nat.le_of_not_lt hn)]

/-- `startBlank w` 就是 `Decision.start w`（同一条 tape、同一个读写头）。 -/
theorem startBlank_eq_start (w : Decision.Word) : startBlank w = Decision.start w := by
  show (⟨appendBlank w, 0, 0⟩ : QC.Config) = Decision.start w
  rw [appendBlank_eq_encode]
  rfl

/-- 在输入前缀上，`appendToken` 与 `appendBlank` 完全一致。 -/
theorem appendToken_agrees_blank (w : Decision.Word) (n : Nat) (h : n < w.length) :
    appendToken w n = appendBlank w n := by
  show (if n < w.length then Decision.bitSym (w.getD n false) else (⟨0, true⟩ : Symbol)) =
    (if n < w.length then Decision.bitSym (w.getD n false) else Decision.blank)
  rw [if_pos h, if_pos h]

/-- 正长度输入下，`startToken` 的读写头读到经典位（读写头在 0 号格位）。 -/
theorem startToken_read_classical (w : Decision.Word) (h : 0 < w.length) :
    (Read (startToken w)).im = false :=
  appendToken_classical w 0 h

/-- 空词时 `startToken []` 的读写头读到 token（0 号格位就是 token）。 -/
theorem startToken_read_token_of_length_zero (w : Decision.Word) (h : w.length = 0) :
    (Read (startToken w)).im = true :=
  appendToken_token w 0 (Nat.le_of_eq h)

/-! ## 第 2 级：P 机器读不了 token -/

/-- **`kappa_zero_no_token_step`**：若相对 κ ≤ 0（从 `c₀` 出发），则从 `c₀` 可达的格局只要
读到 token，就**没有**任何后继。

证明：`KappaRelative.kappaLeFrom_zero_iff` 说可达格局的每一步都读到虚部 `false`，与读到
token（虚部 `true`）矛盾。（对照 `KappaEncoding.zero_kappa_stuck_on_token`：那是**全局**
`KappaLe M 0` 的版本；由于全局形式对任何机器都不可满足——`KappaEncoding.not_kappaLe_zero`
——相对化版本才是可用的。） -/
theorem kappa_zero_no_token_step {M : Machine} {c₀ c : Config}
    (hk : KappaRelative.KappaLeFrom M c₀ 0) (hr : Reach M.next c₀ c)
    (hm : (Read c).im = true) : ∀ c', ¬ M.next c c' := by
  intro c' hnext
  have hf : (Read c).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff M c₀).mp hk c hr c' hnext
  rw [hm] at hf
  exact absurd hf (by decide)

/-- **token 尾巴的不变性**：相对 κ ≤ 0 时，从 `startToken w` 可达的任何格局在 token 位
（`w.length ≤ n`）上仍然是 token。

证明对 `Reach` 归纳：若某一步的读写头正好落在 token 位，则当前格局读到 token，由
`kappa_zero_no_token_step` 该步不存在；否则由 `frame` 公理该格位不变。 -/
theorem tokenTail_of_reach {M : Machine} {w : Decision.Word}
    (hk : KappaRelative.KappaLeFrom M (startToken w) 0) :
    ∀ {c : Config}, Reach M.next (startToken w) c →
      ∀ n, w.length ≤ n → c.tape n = ⟨0, true⟩ := by
  intro c hr
  refine Reach.rec (motive := fun b _ => ∀ n, w.length ≤ n → b.tape n = (⟨0, true⟩ : Symbol))
    ?base ?step hr
  · intro n hn
    exact appendToken_token_eq w n hn
  · intro b c' hpre hstep ih n hn
    by_cases hnh : n = b.head
    · subst hnh
      have hread : (Read b).im = true := by
        show (b.tape b.head).im = true
        rw [ih b.head hn]
      exact absurd hstep (kappa_zero_no_token_step hk hpre hread c')
    · rw [M.frame b c' hstep n hnh]
      exact ih n hn

/-- **"run 不读 token 位"的接口**：从 `startToken w` 出发的每一步，其读写头都在输入前缀内
（`c.head < w.length`）。 -/
def TokenFreeRun (M : Machine) (w : Decision.Word) : Prop :=
  ∀ c, Reach M.next (startToken w) c → ∀ c', M.next c c' → c.head < w.length

/-- **`kappaZero_implies_no_token_read`**：相对 κ ≤ 0 **无条件推出**"run 不读 token 位"
（`TokenFreeRun`）——这正是任务要求的、由 `kappa_zero_no_token_step` 推出的条件形式。 -/
theorem kappaZero_implies_no_token_read {M : Machine} {w : Decision.Word}
    (hk : KappaRelative.KappaLeFrom M (startToken w) 0) : TokenFreeRun M w := by
  intro c hr c' hstep
  by_cases hge : w.length ≤ c.head
  · have htail := tokenTail_of_reach hk hr c.head hge
    have hread : (Read c).im = true := by
      show (c.tape c.head).im = true
      rw [htail]
    exact absurd hstep (kappa_zero_no_token_step hk hr hread c')
  · exact Nat.lt_of_not_le hge

/-- **token 以下的一致性**：读写头位置、控制状态相同，且输入前缀（`n < w.length`）上的
带内容相同。 -/
def AgreeBelow (w : Decision.Word) (c d : Config) : Prop :=
  c.head = d.head ∧ c.state = d.state ∧ ∀ n, n < w.length → c.tape n = d.tape n

/-- **显式的"token 盲"耦合假设接口**（`p_decider_ignores_token` 的假设）。

* `forward`：token 侧走一步（且读写头在输入前缀内，从而两侧读到的符号相同），blank 侧
  有对应的一步，且配对关系保持；
* `backward`：blank 侧走一步，token 侧有对应的一步（用于继承停机性，不需要读写头在
  输入前缀内这一条件）。

**为什么需要它**：`QC.Machine.next` 是任意关系，公理只约束读写头读到什么、写回什么，
不约束 `next` 可以旁路读取哪些带格位；因此两侧（token 位为 token vs blank）的行为原则上
可以不同，无条件版结论不可证。见文件头"诚实边界"第 2 条。 -/
structure TokenBlindCoupling (M : Machine) (w : Decision.Word) : Prop where
  /-- token 侧一步可配对到 blank 侧。 -/
  forward : ∀ {c d : Config}, Reach M.next (startToken w) c → Reach M.next (startBlank w) d →
    AgreeBelow w c d → c.head < w.length → ∀ c', M.next c c' →
      ∃ d', M.next d d' ∧ AgreeBelow w c' d'
  /-- blank 侧一步可回配对到 token 侧。 -/
  backward : ∀ {c d : Config}, Reach M.next (startToken w) c → Reach M.next (startBlank w) d →
    AgreeBelow w c d → ∀ d', M.next d d' → ∃ c', M.next c c' ∧ AgreeBelow w c' d'

/-- 两个初始格局在输入前缀上一致。 -/
theorem startToken_startBlank_agreeBelow (w : Decision.Word) :
    AgreeBelow w (startToken w) (startBlank w) := by
  refine ⟨rfl, rfl, ?_⟩
  intro n hn
  exact appendToken_agrees_blank w n hn

/-- **耦合可达引理**：在 `TokenBlindCoupling` 与相对 κ ≤ 0 下，token 侧的每个可达格局
都有 blank 侧的可达对应物，且在输入前缀上一致。 -/
theorem coupling_reach {M : Machine} {w : Decision.Word}
    (hk : KappaRelative.KappaLeFrom M (startToken w) 0) (hcoup : TokenBlindCoupling M w) :
    ∀ {c : Config}, Reach M.next (startToken w) c →
      ∃ d, Reach M.next (startBlank w) d ∧ AgreeBelow w c d := by
  intro c hr
  refine Reach.rec
    (motive := fun b _ => ∃ d, Reach M.next (startBlank w) d ∧ AgreeBelow w b d)
    ?base ?step hr
  · exact ⟨startBlank w, Reach.refl _, startToken_startBlank_agreeBelow w⟩
  · intro b c' hpre hstep ih
    obtain ⟨d, hd, hag⟩ := ih
    have hlt : b.head < w.length := kappaZero_implies_no_token_read hk b hpre c' hstep
    obtain ⟨d', hd', hag'⟩ := hcoup.forward hpre hd hag hlt c' hstep
    exact ⟨d', Reach.tail hd hd', hag'⟩

/-- **`p_decider_ignores_token`（条件版）**：在相对 κ ≤ 0 与显式耦合假设
`TokenBlindCoupling M w` 下，"停机状态不依赖 token 部分"——token 侧任何可达的停机格局
`cf`，都在 blank 侧（token 位替换为 blank 的同一条 tape）有**同状态**的停机格局 `df`。

无条件版不可证（见文件头"诚实边界"第 2 条）；另一半内容
`kappaZero_implies_no_token_read` 是无条件的。 -/
theorem p_decider_ignores_token {M : Machine} {w : Decision.Word}
    (hk : KappaRelative.KappaLeFrom M (startToken w) 0) (hcoup : TokenBlindCoupling M w)
    {cf : Config} (hr : Reach M.next (startToken w) cf) (hcf : Decision.Halted M cf) :
    ∃ df, Reach M.next (startBlank w) df ∧ Decision.Halted M df ∧ df.state = cf.state := by
  obtain ⟨df, hdf, hag⟩ := coupling_reach hk hcoup hr
  refine ⟨df, hdf, ?_, hag.2.1.symm⟩
  intro d' hstep'
  obtain ⟨c', hstep, _⟩ := hcoup.backward hr hdf hag d' hstep'
  exact hcf c' hstep

/-- blank 侧的初始格局读到经典位（正长度输入）。 -/
theorem startBlank_read_classical (w : Decision.Word) (h : 0 < w.length) :
    (Read (startBlank w)).im = false := by
  rw [startBlank_eq_start]
  show (Decision.encode w 0).im = false
  rw [Decision.encode_repr h]
  exact Decision.bitSym_im _

/-- `haltMachine` 从 `startToken w`（正长度输入）出发相对 κ ≤ 0：它在经典读数的初始格局上
立即停机，唯一的可达格局就是初始格局本身。 -/
theorem haltMachine_kappaLeFrom_startToken_zero (w : Decision.Word) (h : 0 < w.length) :
    KappaRelative.KappaLeFrom CBTMPoly.haltMachine (startToken w) 0 := by
  have hno : ∀ c', ¬ CBTMPoly.haltMachine.next (startToken w) c' :=
    Decision.haltMachine_halted_of_read_false (startToken_read_classical w h)
  refine (KappaRelative.kappaLeFrom_zero_iff _ _).mpr ?_
  intro c hreach c' hstep
  have hc : c = startToken w := KappaEncoding.reach_eq_of_no_next_of_machine hno c hreach
  rw [hc] at hstep
  exact absurd hstep (hno c')

/-- `haltMachine` 满足"token 盲"耦合假设（两侧都立即停机，配对条件空洞成立）。 -/
theorem haltMachine_tokenBlindCoupling (w : Decision.Word) (h : 0 < w.length) :
    TokenBlindCoupling CBTMPoly.haltMachine w := by
  have hno : ∀ c', ¬ CBTMPoly.haltMachine.next (startToken w) c' :=
    Decision.haltMachine_halted_of_read_false (startToken_read_classical w h)
  have hnoB : ∀ c', ¬ CBTMPoly.haltMachine.next (startBlank w) c' :=
    Decision.haltMachine_halted_of_read_false (startBlank_read_classical w h)
  refine ⟨?_, ?_⟩
  · intro c d hrc _hrd _hag _hlt c' hstep
    have hc : c = startToken w := KappaEncoding.reach_eq_of_no_next_of_machine hno c hrc
    rw [hc] at hstep
    exact absurd hstep (hno c')
  · intro c d _hrc hrd _hag d' hstep
    have hd : d = startBlank w := KappaEncoding.reach_eq_of_no_next_of_machine hnoB d hrd
    rw [hd] at hstep
    exact absurd hstep (hnoB d')

/-- **非空性**：`p_decider_ignores_token` 的具体实例——`haltMachine` 在正长度输入上两侧的
停机状态相同（同为 `startToken w` 的控制状态）。 -/
theorem p_decider_ignores_token_haltMachine (w : Decision.Word) (h : 0 < w.length) :
    ∃ df, Reach CBTMPoly.haltMachine.next (startBlank w) df ∧
      Decision.Halted CBTMPoly.haltMachine df ∧ df.state = (startToken w).state :=
  p_decider_ignores_token (M := CBTMPoly.haltMachine) (w := w) (cf := startToken w)
    (haltMachine_kappaLeFrom_startToken_zero w h) (haltMachine_tokenBlindCoupling w h)
    (Reach.refl _) (Decision.haltMachine_halted_of_read_false (startToken_read_classical w h))

/-! ## 第 3 级：编码缺口关闭 -/

/-- 引用并重述 `ShorKappa.one_kappa_eq_one`：二元一次选择机器 `oneMachine` 的 κ⃗ 恰为 1
（全局形式）。 -/
theorem branch_machine_kappa_eq_one :
    Kappa.KappaLe ShorKappa.oneMachine 1 ∧ ¬ Kappa.KappaLe ShorKappa.oneMachine 0 :=
  ShorKappa.one_kappa_eq_one

/-- `oneMachine` 从"读到经典位"的任意格局出发相对 κ ≤ 0：此后每一步都读到经典位，
后继唯一。 -/
theorem oneMachine_zero_of_read_false (c : Config) (h : (Read c).im = false) :
    KappaRelative.KappaLeFrom ShorKappa.oneMachine c 0 := by
  refine (KappaRelative.kappaLeFrom_zero_iff _ _).mpr ?_
  intro c' hreach c'' hstep
  induction hreach with
  | refl => exact h
  | tail _ hstep' _ => exact ShorKappa.oneNext_read_false hstep'

/-- **相对 κ ≤ 1**：`oneMachine` 从"读到 token"的任意格局出发，第一步至多一次选择，
之后全确定性——相对 κ ≤ 1。（该界实际上对任意格局都成立：`oneMachine` 不移动读写头，
一步之后读写头格位的虚部已被清零。） -/
theorem oneMachine_kappaLeFrom_one_of_token (c : Config) (_h : (Read c).im = true) :
    KappaRelative.KappaLeFrom ShorKappa.oneMachine c 1 := by
  have hstep : ∀ c', ShorKappa.oneMachine.next c c' →
      KappaRelative.KappaLeFrom ShorKappa.oneMachine c' 0 := by
    intro c' hnext
    exact oneMachine_zero_of_read_false c' (ShorKappa.oneNext_read_false hnext)
  have h := KappaRelative.kappaLeFrom_succ hstep
  simpa using h

/-- **相对 κ = 1**：`oneMachine` 从"读到 token"的任意格局出发的相对 κ⃗ **恰好为 1**——
上界 `oneMachine_kappaLeFrom_one_of_token`，下界由 `trigger` 公理（读到 token 必分裂）与
0 层刻画（读到 `false`）矛盾给出。这把"恰有一次选择"相对化到 token 选择点，比全局的
`branch_machine_kappa_eq_one` 更贴合本构造。 -/
theorem oneMachine_relative_kappa_eq_one_of_token (c : Config) (h : (Read c).im = true) :
    KappaRelative.KappaLeFrom ShorKappa.oneMachine c 1 ∧
      ¬ KappaRelative.KappaLeFrom ShorKappa.oneMachine c 0 := by
  refine ⟨oneMachine_kappaLeFrom_one_of_token c h, ?_⟩
  intro hk
  obtain ⟨c₁, _c₂, h₁, _h₂, _hne⟩ := ShorKappa.oneMachine.trigger c h
  have hf : (Read c).im = false :=
    (KappaRelative.kappaLeFrom_zero_iff ShorKappa.oneMachine c).mp hk c (Reach.refl c) c₁ h₁
  rw [h] at hf
  exact absurd hf (by decide)

/-- **`BridgeCtx (n r)`：桥接上下文的三条**（外加元数非平凡性 `1 ≤ r`）：

1. (i) 实例是 Boolean 词：存在 `w : Decision.Word`，`w.length = n`；
2. (ii) 选择点在 tape 上：所有长度 `n` 的词，`appendToken` 的 token 位恰在 `n` 及以后
   （`appendToken_token`）；
3. (iii) 读选择点的分支机器恰有一次选择（κ⃗ = 1）：
   * 二元 CBTM 一侧：存在读到 token 的机器与格局，其**相对** κ 恰为 1
     （`ShorKappa.oneMachine` 在 token 选择点，见
     `oneMachine_relative_kappa_eq_one_of_token`；其全局版本是
     `ShorKappa.one_kappa_eq_one`，见 `branch_machine_kappa_eq_one`）；
   * `r ≥ 2` 时 r 元一侧：`RTrigger.oneRMachine` 在其 token 格局上相对 κ⃗_r = 1
     （`RTrigger.oneR_kappa_eq_one`）。 -/
def BridgeCtx (n r : Nat) : Prop :=
  (1 ≤ r) ∧
  (∃ w : Decision.Word, w.length = n) ∧
  (∀ w : Decision.Word, w.length = n → ∀ m : Nat, n ≤ m → (appendToken w m).im = true) ∧
  ((∃ (M : Machine) (c : Config), (Read c).im = true ∧
      KappaRelative.KappaLeFrom M c 1 ∧ ¬ KappaRelative.KappaLeFrom M c 0) ∧
    (2 ≤ r → ∃ (M : RTrigger.RMachine r) (c : RTrigger.RConfig r),
      (RTrigger.RRead c).lab ≠ 0 ∧ RTrigger.RLeFrom M c 1 ∧ ¬ RTrigger.RLeFrom M c 0))

/-- **`bridge_closes_encoding_gap`**：`1 ≤ r` 时桥接上下文**构造性成立**——三条全部机检：
(i) 取 `w = List.replicate n false`（长度 `n`）；(ii) 由 `appendToken_token`；(iii) 二元侧取
`ShorKappa.oneMachine` 在 `⟨appendToken w, n, 0⟩`（读写头正对头部 token）上的相对 κ = 1，
`r ≥ 2` 时 r 元侧取 `RTrigger.oneR_kappa_eq_one`。 -/
theorem bridge_closes_encoding_gap {n r : Nat} (hr : 1 ≤ r) : BridgeCtx n r := by
  set w₀ : Decision.Word := List.replicate n false with hw₀
  have hw₀len : w₀.length = n := by rw [hw₀]; simp
  have hbinary : ∃ (M : Machine) (c : Config), (Read c).im = true ∧
      KappaRelative.KappaLeFrom M c 1 ∧ ¬ KappaRelative.KappaLeFrom M c 0 := by
    refine ⟨ShorKappa.oneMachine, ⟨appendToken w₀, n, 0⟩, ?_, ?_⟩
    · exact appendToken_token w₀ n (le_of_eq hw₀len)
    · exact oneMachine_relative_kappa_eq_one_of_token _ (appendToken_token w₀ n
        (le_of_eq hw₀len))
  refine ⟨hr, ⟨w₀, hw₀len⟩, ?_, hbinary, ?_⟩
  · intro w hw m hm
    have hm' : w.length ≤ m := by rw [hw]; exact hm
    exact appendToken_token w m hm'
  · intro hr2
    exact ⟨RTrigger.oneRMachine hr2, RTrigger.oneRCfg,
      RTrigger.oneRCfg_read_ne_zero hr2, RTrigger.oneR_kappa_eq_one hr2⟩

/-- 一条 run 中"读到 token"的步数计数关系（与 `KappaRelative.RunsExact` 平行：token 读
正是分支步，`branch` 构造子计一次，`quiet` 不计）。 -/
inductive ReadsToken (M : Machine) : Config → Nat → Config → Prop
  | refl (c) : ReadsToken M c 0 c
  | quiet {c c' c'' n} : Kappa.QuietStep M c c' → ReadsToken M c' n c'' → ReadsToken M c n c''
  | branch {c c' c'' n} : Kappa.BranchStep M c c' → ReadsToken M c' n c'' →
      ReadsToken M c (n + 1) c''

/-- **`token_branch_multi`**：若一条 run 读了 `n` 个 token，则该 run 的分支步数 ≥ `n`。

证明：对 `ReadsToken` 归纳，把每个构造子映射到 `KappaRelative.RunsExact` 的 `refl` /
`quiet` / `branch` 构造子——token 读强制一个分支步（公理 2.1），经典步不增加分支数。 -/
theorem token_branch_multi {M : Machine} {c c' : Config} {n : Nat}
    (h : ReadsToken M c n c') : ∃ k, KappaRelative.RunsExact M c k c' ∧ n ≤ k := by
  induction h with
  | refl c => exact ⟨0, KappaRelative.RunsExact.refl c, Nat.le_refl 0⟩
  | quiet hs _ ih =>
      obtain ⟨k, hrun, hnk⟩ := ih
      exact ⟨k, KappaRelative.RunsExact.quiet hs hrun, hnk⟩
  | branch hs _ ih =>
      obtain ⟨k, hrun, hnk⟩ := ih
      exact ⟨k + 1, KappaRelative.RunsExact.branch hs hrun, Nat.succ_le_succ hnk⟩

/-- 反向映射：分支步就是 token 读，故 `RunsExact` 精确计数给出 token 读计数。 -/
theorem readsToken_of_runsExact {M : Machine} {c c' : Config} {k : Nat}
    (h : KappaRelative.RunsExact M c k c') : ReadsToken M c k c' := by
  induction h with
  | refl c => exact ReadsToken.refl c
  | quiet hs _ ih => exact ReadsToken.quiet hs ih
  | branch hs _ ih => exact ReadsToken.branch hs ih

/-- **κ 界限制 token 读**：相对 κ ≤ k 的机器，从 `c₀` 出发的任何一条 run 至多读 `k` 个
token（`token_branch_multi` + `KappaLeFrom` 的全称界）。 -/
theorem token_reads_bounded_by_kappa {M : Machine} {c₀ : Config} {k n : Nat}
    (hk : KappaRelative.KappaLeFrom M c₀ k) {c' : Config} (h : ReadsToken M c₀ n c') :
    n ≤ k := by
  obtain ⟨k', hrun, hle⟩ := token_branch_multi h
  exact Nat.le_trans hle (hk c' k' hrun)

/-- **读到 token 逼出 κ ≥ 1**：任何在 run 中途读到 token 的机器，从 `startToken w` 出发的
相对 κ 不可能为 0（否则 `kappa_zero_no_token_step` 与该步矛盾）。这是"token 在带上 ⟹
选择点无法被 0 层机器消化"的机检内容。 -/
theorem token_read_forces_kappa_pos {M : Machine} {w : Decision.Word} {c c' : Config}
    (hr : Reach M.next (startToken w) c) (hnext : M.next c c') (hread : (Read c).im = true) :
    ¬ KappaRelative.KappaLeFrom M (startToken w) 0 :=
  fun hk => kappa_zero_no_token_step hk hr hread c' hnext

/-- **空词边界被彻底关闭**：`startToken []` 的读写头（0 号格位）就读到 token，`trigger`
强制分裂，故**任何**机器从它出发的相对 κ 都不为 0。这解释了为什么第 4 级的语言类只对
正长度词量化：对 `w = []`，κ ≤ 0 的判定机器根本不存在（无条件、无需假设）。 -/
theorem not_kappaLeFrom_zero_startToken_nil (M : Machine) :
    ¬ KappaRelative.KappaLeFrom M (startToken ([] : Decision.Word)) 0 := by
  intro hk
  have hread : (Read (startToken ([] : Decision.Word))).im = true :=
    appendToken_token ([] : Decision.Word) 0 (Nat.zero_le 0)
  obtain ⟨c₁, _c₂, h₁, _h₂, _hne⟩ := M.trigger (startToken ([] : Decision.Word)) hread
  exact kappa_zero_no_token_step hk (Reach.refl _) hread c₁ h₁

/-! ## 第 4 级：下界仍开放（显式假设接口） -/

/-- 在 token 增广输入上判定语言 `L`：正长度词 `w` 被接受当且仅当 `L w`。

空词 `w = []` 被排除：对任何机器，从 `startToken []` 出发 κ ≤ 0 都不可能
（`not_kappaLeFrom_zero_startToken_nil`），故把空词放进全称量化只会使 κ ≤ 0 假设为空。 -/
def DecidesTokenLangPos (M : Machine) (F : Config → Prop) (L : Decision.Word → Prop) : Prop :=
  (∀ w : Decision.Word, 0 < w.length → L w → Decision.AcceptsFrom M F (startToken w)) ∧
  (∀ w : Decision.Word, 0 < w.length → ¬ L w → Decision.RejectsFrom M F (startToken w))

/-- **下界缺口命题**：不存在相对 κ ≤ 0（在 token 增广输入上）的判定机器判定 `L`。

这正是把编码缺口关闭之后剩下的**纯下界问题**：token 选择点已在带上，κ ≥ 1 不再是编码的
人为产物，因此要否定"分支谓词可由 0 层机器算出"就必须真正证明 `LowerBoundOpen L`。
本文件**不**证明也不否定它。 -/
def LowerBoundOpen (L : Decision.Word → Prop) : Prop :=
  ¬ ∃ (M : Machine) (F : Config → Prop),
      (∀ w : Decision.Word, 0 < w.length → KappaRelative.KappaLeFrom M (startToken w) 0) ∧
        DecidesTokenLangPos M F L

/-- **`lower_bound_is_open`（文档性陈述）**：把分支语言 `L` 处的剩余缺口写成一个 `Prop`
值命题——"下界仍未证明"。本文件既不证明也不否定 `lower_bound_is_open L`；它只是公开
问题的显式形式化占位（`RemainingGap` 是它的结构包装）。 -/
def lower_bound_is_open (L : Decision.Word → Prop) : Prop := LowerBoundOpen L

/-- **`RemainingGap L`：剩余缺口的显式假设接口**。

任何声称"token 选择构造给出分离"的结论都必须先提供 `hgap : LowerBoundOpen L`——这正是
公开问题所在。本文件只定义接口、不提供实例（否则就等于证明了下界）。 -/
structure RemainingGap (L : Decision.Word → Prop) : Prop where
  /-- 未证明的公开问题：`L` 没有 0 层判定机器。 -/
  hgap : LowerBoundOpen L

/-- `RemainingGap L` 与 `LowerBoundOpen L` 等价（接口只是包装）。 -/
theorem remainingGap_iff (L : Decision.Word → Prop) : RemainingGap L ↔ LowerBoundOpen L :=
  ⟨fun h => h.hgap, fun h => ⟨h⟩⟩

/-- 接口消费演示：若已填上下界缺口 `RemainingGap L`，则不存在 0 层判定机器——这正是
"把问题化为纯下界"后所剩下的唯一一步。 -/
theorem no_zero_layer_decider_of_gap {L : Decision.Word → Prop} (hgap : RemainingGap L) :
    ¬ ∃ (M : Machine) (F : Config → Prop),
      (∀ w : Decision.Word, 0 < w.length → KappaRelative.KappaLeFrom M (startToken w) 0) ∧
        DecidesTokenLangPos M F L :=
  hgap.hgap

/-- `haltMachine` 在 token 增广输入上判定常真语言（正长度词）：它读到经典位立即停机，
接受谓词取恒真。 -/
theorem haltMachine_decidesTokenLangPos_true :
    DecidesTokenLangPos CBTMPoly.haltMachine (fun _ => True) (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · intro w hw _
    exact ⟨startToken w, Reach.refl _,
      Decision.haltMachine_halted_of_read_false (startToken_read_classical w hw), trivial⟩
  · intro _w _ h
    exact absurd trivial h

/-- **非平凡性检查**：`LowerBoundOpen` 不是空洞真命题——常真语言有 κ ≤ 0 的判定机器
（`haltMachine`），故 `LowerBoundOpen (fun _ => True)` 为假。这说明第 4 级的接口有真实
内容（是否成立取决于 `L`，不是自动成立）。 -/
theorem not_lowerBoundOpen_univ : ¬ LowerBoundOpen (fun _ : Decision.Word => True) := by
  intro h
  exact h ⟨CBTMPoly.haltMachine, fun _ => True,
    fun w hw => haltMachine_kappaLeFrom_startToken_zero w hw,
    haltMachine_decidesTokenLangPos_true⟩

/-- **构造的完整账本**：`bridge` 是已机检的编码缺口关闭（第 3 级），`gap` 是仍未证明的
下界缺口（第 4 级）。本文件能提供的正是这两部分；任何"分离"结论都必须在此账本上再补
`gap` 字段的证据。 -/
structure TokenChoiceLedger (n r : Nat) where
  /-- 已关闭的编码缺口（本文件机检存在）。 -/
  bridge : BridgeCtx n r
  /-- 构造所产生的分支语言。 -/
  L : Decision.Word → Prop
  /-- 未关闭的下界缺口（公开问题）。 -/
  gap : RemainingGap L

/-! ## 公理审计 -/

#print axioms appendToken_repr
#print axioms appendToken_token
#print axioms appendToken_classical
#print axioms appendToken_token_iff
#print axioms appendToken_injective
#print axioms appendBlank_eq_encode
#print axioms startBlank_eq_start
#print axioms startToken_read_classical
#print axioms startToken_read_token_of_length_zero
#print axioms kappa_zero_no_token_step
#print axioms tokenTail_of_reach
#print axioms kappaZero_implies_no_token_read
#print axioms startToken_startBlank_agreeBelow
#print axioms coupling_reach
#print axioms p_decider_ignores_token
#print axioms startBlank_read_classical
#print axioms haltMachine_kappaLeFrom_startToken_zero
#print axioms haltMachine_tokenBlindCoupling
#print axioms p_decider_ignores_token_haltMachine
#print axioms branch_machine_kappa_eq_one
#print axioms oneMachine_zero_of_read_false
#print axioms oneMachine_kappaLeFrom_one_of_token
#print axioms oneMachine_relative_kappa_eq_one_of_token
#print axioms bridge_closes_encoding_gap
#print axioms token_branch_multi
#print axioms readsToken_of_runsExact
#print axioms token_reads_bounded_by_kappa
#print axioms token_read_forces_kappa_pos
#print axioms not_kappaLeFrom_zero_startToken_nil
#print axioms haltMachine_decidesTokenLangPos_true
#print axioms not_lowerBoundOpen_univ
#print axioms remainingGap_iff
#print axioms no_zero_layer_decider_of_gap

end TokenChoice
end QC
