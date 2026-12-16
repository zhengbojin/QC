/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Decision
import QC.ShorKappa

/-!
# QC.AlphaBridge：padding 桥能做到什么、做不到什么

本文件把"padding 解码器（把奇数位 `1` 解码成 `im = true`）"作为一条**桥**来形式化，
并机检它的**能力边界**：

* 它能做到：在**数据层**（`Tape` 的实部 / `Bool` 串的 `getD` 层）把 α-数据搬运、
  恢复、并在 Boolean 层用可判定的 pull-back 语言表述（第 1、2 级）；数据层甚至可以被
  一台显式的 κ⃗ = 0 机器按确定时间表从 `encode w` 写出来（`dataAlpha_data_reachable`）。
* 它做不到：把 `im = true`（token）作为**机器可达**的带内容造出来（第 1 级末），
  更做不到把"一次选择"搬进 Boolean 层（第 3、4 级）。

## 最重要的发现：`decodeAlpha_det` 的原陈述为假

任务书第 1 级要求机检

> 存在一台**确定性**机器（`κ⃗ = 0`）把 `Decision.encode w` 变成 `decodeAlpha w`。

在 ACC₀-CBTM 的四条公理下这是**不可能**的，而且与确定性无关：

* `decodeAlpha w` 在奇数位（例如 `1` 号位）带 `im = true`，即含 token；
* `Decision.encode w` 整条带虚部全零（`Decision.encode_im_false`）；
* 本文件机检 `im_step_mono`：**任何**一步之后某格位有 token，则该格位一步之前就有 token
  （token 只能被毁灭，不能被创造——这是投影约束公理的真正力量）；
* 于是沿任何 `Reach` token 位点只减不增（`im_reach_mono`），
  所以从 `encode w` 出发**任何机器**（不要求确定性！）都到不了 `decodeAlpha w`
  （`decodeAlpha_not_reachable`、`decodeAlpha_det_impossible`）。

这不是构造偷懒，而是形式化揭示的硬障碍：**投影约束把经典世界与 token 世界隔开，
桥在机器层是断的**。本文件因此把第 1 级的"解码器可实现性"改写为两部分：

* 不可能性（最强否定形式）：`decodeAlpha_not_reachable` / `decodeAlpha_det_impossible`；
* 精确的数据层刻画（最强肯定形式）：奇数位 token / 偶数位数据分层
  （`decodeAlpha_odd_token`、`decodeAlpha_even_classical`）、偶数位完整恢复
  （`decodeAlpha_data`）、带层单射性的精确表征（`decodeAlpha_eq_iff`）；
* **数据层的机器可实现性**（正结果的精确范围）：显式的数据搬运机器 `dataMachineE`
  （`κ⃗ = 0`）按"从高到低写偶数位"的时间表把 `decodeAlpha w` 的偶数位数据写到带上，
  写出的带 `NoImag`（无 token）——`dataAlpha_data_reachable`。

对照起来：**数据（实部）可搬运，token（虚部/选择）不可搬运**——这正是本文件的主题。

## 第二个发现：`decodeAlpha` 字面单射性为假

`decodeAlpha` 用 `List.getD ... false` 读输入，故尾部 `false` 填充**不可见**：
`decodeAlpha [] = decodeAlpha [false]`（`decodeAlpha_nil_eq_false`、
`decodeAlpha_not_injective`）。这与 `Decision.encode` 本身的编码有损性
（`Decision.encode_nil_eq_encode_false`）完全一致：桥继承了这一损失。
精确的单射性刻画是 `decodeAlpha_eq_iff`：

> `decodeAlpha w₁ = decodeAlpha w₂ ↔ ∀ n, w₁.getD n false = w₂.getD n false`。

即桥**恰好**把 `Nat → Bool`（`getD` 表征）单射地嵌入带；Boolean 串本身只在
"尾部 false 填充"意义下可恢复。`decodeAlpha_data` 给出每个比特的显式恢复公式。
去掉了尾部 `false` 填充之后，单射性本身成立：`NoTrailingFalse w := w = [] ∨ w.getLast? = some true`，
`decodeAlpha_eq_of_trim` / `decodeAlpha_injective_trim` 机检
"规范表示上 `decodeAlpha` 单射"（子类型形式）。

## 第 2 级：pull-back 语言

* `alphaLang t := ∃ i, (t i).im = true`（"含 token"）；
* `pullback_alphaLang`：`alphaLang (decodeAlpha w) ↔ True`——恒真，
  且**与 `w` 无关**（`pullback_alphaLang_const`）：token 的"存在性"不能携带任何数据；
* `pullback_dataLang`：真正的数据 pull-back —— 第 `k` 个数据位
  `dataLang k t := (t (2k)).re = 1` 拉回到 Boolean 层恰是 `w.getD k false = true`；
* `pullback_decidable`：pull-back 语言可判定（直接由第 1 级的奇偶结构算出）。

## 第 3 级："一次选择"不是 tape 级操作

* `TokenRun`：带 token 计数的 run（每读一个 token 至少一步 branch 步）；
  `tokenRun_runsExact`／`kappaLeFrom_ge_tokenRun`：若一台机器必须读 `k` 个 token，
  则任何相对 κ 界都满足 `k ≤ m`（`token_branching_multi`）；
* `oneCfg_tokenRun_one`：`ShorKappa.oneMachine` 的初始格局**恰好**读到一个 token；
* `oneMachine_kappaFrom_le_one`／`oneMachine_kappaFrom_ge_one`：相对 κ **恰为 1**；
* `oneChoice_not_tape`（`OneChoiceNotFromTape` 打包）：这次选择的 token 被**原语式地放在
  初始格局里**（`oneCfg` 不在任何 `Decision.encode` 的像中），而任何从 Boolean 输入
  `Decision.start w` 出发的机器**永远不会发生分支步**（`classical_start_no_branch`）。
  即：一次选择来自机器原语（初始格局），不是来自输入带。

## 第 4 级：结论

`BridgeTransportDataOnly` 把上述结论打包：

* 桥在数据层是好的（可恢复、可去掉尾部填充后单射、可判定、可翻译为 Boolean 层语言），
  且数据层由一台显式的 κ⃗ = 0 机器可实现（`dataAlpha_data_reachable`）；
* 桥在 token 层是断的（token 造不出来，`decodeAlpha` 不可达）；
* `κ⃗ = 1` 的"一次选择"来自机器原语，不从 Boolean 层来；
* 故**桥能编码数据，不能编码选择**——`bridge_transports_data_only`。

## 实现说明

* 只依赖工程已有的 `QC.Decision` 与 `QC.ShorKappa`，不引入新公理；
* 不使用 `sorry` / `admit` / `native_decide`；
* 文件末尾 `#print axioms` 给出审计。
-/

set_option autoImplicit false

namespace QC
namespace AlphaBridge

/-! ## 第 1 级：解码器 `decodeAlpha` -/

/-- **padding 桥的解码器**：输入 Boolean 串 `w`，输出一条 tape：奇数位放 token
（`⟨0, true⟩`），偶数位 `2k` 放 `w` 的第 `k` 位（`true ↦ 1`、`false ↦ 0`，虚部为 `false`）。

注意超出 `w` 长度时用 `getD k false = false`，因此尾部 `false` 填充不可见
（见 `decodeAlpha_not_injective`）。 -/
def decodeAlpha (w : List Bool) : Tape :=
  fun n =>
    if n % 2 = 1 then ⟨0, true⟩
    else ⟨(if w.getD (n / 2) false then 1 else 0 : ℚ), false⟩

/-- **第 1 级（奇数位 = token）**：`decodeAlpha` 在奇数位的虚部恒为 `true`。 -/
theorem decodeAlpha_odd_token (w : List Bool) {n : Nat} (h : n % 2 = 1) :
    (decodeAlpha w n).im = true := by
  unfold decodeAlpha
  rw [if_pos h]

/-- **第 1 级（偶数位 = 经典数据）**：`decodeAlpha` 在偶数位的虚部恒为 `false`。 -/
theorem decodeAlpha_even_classical (w : List Bool) {n : Nat} (h : n % 2 = 0) :
    (decodeAlpha w n).im = false := by
  unfold decodeAlpha
  rw [if_neg (by rw [h]; decide)]

/-- 奇数位的实部恒为 `0`（token 位不携带数据）。 -/
theorem decodeAlpha_odd_re (w : List Bool) (k : Nat) :
    (decodeAlpha w (2 * k + 1)).re = 0 := by
  unfold decodeAlpha
  rw [if_pos (CBTMPoly.two_mul_add_one_mod_two k)]

/-- 偶数位 `2k` 的实部恰是 `w` 的第 `k` 位（`true ↦ 1`、`false ↦ 0`）。 -/
theorem decodeAlpha_even_re (w : List Bool) (k : Nat) :
    (decodeAlpha w (2 * k)).re = (if w.getD k false then (1 : ℚ) else 0) := by
  unfold decodeAlpha
  rw [if_neg (by rw [CBTMPoly.two_mul_mod_two]; decide), CBTMPoly.two_mul_div_two]

/-- 偶数位 `2k` 的虚部为 `false`。 -/
theorem decodeAlpha_even_im_false (w : List Bool) (k : Nat) :
    (decodeAlpha w (2 * k)).im = false :=
  decodeAlpha_even_classical w (CBTMPoly.two_mul_mod_two k)

/-- **第 1 级（从偶数位恢复每个比特）**：`decodeAlpha w` 的第 `2k` 位实部为 `1`
当且仅当 `w` 的第 `k` 位为 `true`。这是"从偶数位恢复 `w`"的精确内容。 -/
theorem decodeAlpha_data (w : List Bool) (k : Nat) :
    (decodeAlpha w (2 * k)).re = 1 ↔ w.getD k false = true := by
  rw [decodeAlpha_even_re]
  cases h : w.getD k false <;> simp

/-- `Bool` 值由它的 `1 / 0` 编码确定。 -/
theorem bool_eq_of_ite_eq {a b : Bool}
    (h : (if a then (1 : ℚ) else 0) = (if b then 1 else 0)) : a = b := by
  cases a with
  | false =>
      cases b with
      | false => rfl
      | true => exact absurd (h : (0 : ℚ) = 1) ShorKappa.rat_zero_ne_one
  | true =>
      cases b with
      | false =>
          exact absurd (h : (1 : ℚ) = 0)
            (fun hh => ShorKappa.rat_zero_ne_one hh.symm)
      | true => rfl

/-- **第 1 级（单射性的精确刻画）**：两条解码带相等，当且仅当两个串的 `getD` 表征
（"把一切超出长度的位置读作 `false`" 的函数）相等。

这是 `decodeAlpha` 单射性的**最强真版本**：`decodeAlpha` 恰好把 `Nat → Bool`
（`getD` 表征）单射地嵌入 `Tape`；而 `List Bool` 本身的字面单射性为假
（`decodeAlpha_not_injective`，尾部 `false` 填充不可见）。 -/
theorem decodeAlpha_eq_iff {w₁ w₂ : List Bool} :
    decodeAlpha w₁ = decodeAlpha w₂ ↔ ∀ n, w₁.getD n false = w₂.getD n false := by
  constructor
  · intro h n
    have hre : (decodeAlpha w₁ (2 * n)).re = (decodeAlpha w₂ (2 * n)).re := by rw [h]
    rw [decodeAlpha_even_re w₁ n, decodeAlpha_even_re w₂ n] at hre
    exact bool_eq_of_ite_eq hre
  · intro h
    funext n
    unfold decodeAlpha
    by_cases hn : n % 2 = 1
    · rw [if_pos hn, if_pos hn]
    · rw [if_neg hn, if_neg hn, h (n / 2)]

/-- **第 1 级（单射性反例）**：`[]` 与 `[false]` 解码出同一条带——尾部 `false`
填充不可见。与 `Decision.encode_nil_eq_encode_false` 的损失性一致。 -/
theorem decodeAlpha_nil_eq_false : decodeAlpha ([] : List Bool) = decodeAlpha [false] := by
  rw [decodeAlpha_eq_iff]
  intro n
  cases n with
  | zero => rfl
  | succ n => simp

/-- **第 1 级（单射性为假）**：`decodeAlpha` 不是单射。 -/
theorem decodeAlpha_not_injective : ¬ Function.Injective decodeAlpha := by
  intro hinj
  have heq : ([] : List Bool) = [false] := hinj decodeAlpha_nil_eq_false
  exact absurd heq (by simp)

/-! ### 第 1 级（单射性的最强真版本：去掉尾部 `false` 填充后单射） -/

/-- `getD` 在长度以内就是取元素。 -/
theorem getD_eq_getElem {l : List Bool} {n : Nat} (h : n < l.length) :
    l.getD n false = l[n] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- `getD` 在长度以外是默认值 `false`。 -/
theorem getD_eq_false_of_length_le {l : List Bool} {n : Nat} (h : l.length ≤ n) :
    l.getD n false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

/-- 带 `true` 哨兵的列表在哨兵处的 `getD` 为 `true`。 -/
theorem getD_append_true_self (l : List Bool) :
    (l ++ [true]).getD l.length false = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl l.length)]
  simp

/-- `getD` 表征相等 + 长度相等 ⇒ 列表相等。 -/
theorem list_eq_of_getD_eq {l₁ l₂ : List Bool}
    (h : ∀ n, l₁.getD n false = l₂.getD n false) (hl : l₁.length = l₂.length) :
    l₁ = l₂ := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < l₁.length
  · have hn₂ : n < l₂.length := by omega
    rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn₂]
    have hd := h n
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hn₂] at hd
    simpa using hd
  · have hn₂ : ¬ n < l₂.length := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hn),
      List.getElem?_eq_none (Nat.le_of_not_lt hn₂)]

/-- "无尾部 `false` 填充"的规范表示：空串，或以 `true` 结尾。 -/
def NoTrailingFalse (w : List Bool) : Prop := w = [] ∨ w.getLast? = some true

/-- **第 1 级（单射性的最强真版本）**：在"无尾部 `false` 填充"的规范表示上，
`decodeAlpha` 是单射。即：从偶数位可以**完全**恢复 `w`（`getD` 层恰好如此，
字面恢复则必须按此规范去掉尾部 `false` 填充）。 -/
theorem decodeAlpha_eq_of_trim {w₁ w₂ : List Bool}
    (h : decodeAlpha w₁ = decodeAlpha w₂)
    (h₁ : NoTrailingFalse w₁) (h₂ : NoTrailingFalse w₂) : w₁ = w₂ := by
  have hD : ∀ n, w₁.getD n false = w₂.getD n false := decodeAlpha_eq_iff.mp h
  rcases h₁ with rfl | h₁
  · rcases h₂ with rfl | h₂
    · rfl
    · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h₂
      have hd := hD ys.length
      rw [List.getD_nil, getD_append_true_self] at hd
      exact absurd hd (by decide)
  · rcases h₂ with rfl | h₂
    · obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h₁
      have hd := hD ys.length
      rw [List.getD_nil, getD_append_true_self] at hd
      exact absurd hd.symm (by decide)
    · obtain ⟨ys₁, rfl⟩ := List.getLast?_eq_some_iff.mp h₁
      obtain ⟨ys₂, rfl⟩ := List.getLast?_eq_some_iff.mp h₂
      have hlen : ys₁.length = ys₂.length := by
        apply Nat.le_antisymm
        · by_contra hlt
          have hlt' : ys₂.length < ys₁.length := Nat.lt_of_not_le hlt
          have hle : (ys₂ ++ [true]).length ≤ ys₁.length := by
            simp
            omega
          have hd := hD ys₁.length
          rw [getD_append_true_self, getD_eq_false_of_length_le hle] at hd
          exact absurd hd (by decide)
        · by_contra hlt
          have hlt' : ys₁.length < ys₂.length := Nat.lt_of_not_le hlt
          have hle : (ys₁ ++ [true]).length ≤ ys₂.length := by
            simp
            omega
          have hd := hD ys₂.length
          rw [getD_append_true_self, getD_eq_false_of_length_le hle] at hd
          exact absurd hd.symm (by decide)
      have hwlen : (ys₁ ++ [true]).length = (ys₂ ++ [true]).length := by
        simp [hlen]
      exact list_eq_of_getD_eq hD hwlen

/-- **第 1 级（单射性，子类型形式）**：在规范表示的子类型
`{w // NoTrailingFalse w}` 上 `decodeAlpha` 是单射。 -/
theorem decodeAlpha_injective_trim :
    Function.Injective (fun w : {w : List Bool // NoTrailingFalse w} => decodeAlpha w.1) := by
  intro w₁ w₂ h
  exact Subtype.ext (decodeAlpha_eq_of_trim h w₁.2 w₂.2)

/-! ## 第 1 级（续）：token 不能被任何机器创造——解码器不可由 CBTM 实现 -/

/-- **核心结构事实（token 只减不增，逐位版本）**：一步之后某格位带 token，
则该格位一步之前就带 token。

证明：一步只可能改动读写头格位（`Machine.frame`）。若读写头格位就是该格位：
读到 token 则之前已有 token；读到经典符号则由投影约束（`Machine.project`）写回的
虚部必为 `false`，不可能在新带上有 token。 -/
theorem im_step_mono {M : Machine} {c c' : Config} (h : M.next c c') (n : Nat) :
    (c'.tape n).im = true → (c.tape n).im = true := by
  by_cases hn : n = c.head
  · rw [hn]
    cases him : (Read c).im with
    | true => exact fun _ => him
    | false =>
        intro htrue
        have hfalse : (c'.tape c.head).im = false := M.project c c' h him
        rw [hfalse] at htrue
        exact absurd htrue (by decide)
  · intro htrue
    rw [M.frame c c' h n hn] at htrue
    exact htrue

/-- **token 只减不增，沿可达关系版本**：可达格局的某个格位带 token，
则初始格局的同一格位带 token。 -/
theorem im_reach_mono {M : Machine} {c c' : Config} (hr : Reach M.next c c') (n : Nat) :
    (c'.tape n).im = true → (c.tape n).im = true := by
  induction hr with
  | refl => exact id
  | tail _ hstep ih => exact fun h => ih (im_step_mono hstep n h)

/-- **token 集合沿可达关系单调不增**：若初始带上没有 token，则任何可达格局的带上
都没有 token。

这比 `Machine.noImag_reach`（虚部全零的传递）更强的逐位版本：token 位点只会消失。 -/
theorem noImag_reach_of_noImag {M : Machine} {c c' : Config} (hr : Reach M.next c c') :
    NoImag c.tape → NoImag c'.tape :=
  fun h n =>
    have hnot : ¬ (c'.tape n).im = true := fun htrue =>
      absurd (im_reach_mono hr n htrue) (by rw [h n]; decide)
    show (c'.tape n).im = false from by
      cases hb : (c'.tape n).im
      · rfl
      · exact absurd hb hnot

/-- **α-语言（"含 token"）**：带上存在某个格位虚部为 `true`。 -/
def alphaLang (t : Tape) : Prop := ∃ i : Nat, (t i).im = true

/-- **解码结果带上确实有 token**（`1` 号位）。 -/
theorem decodeAlpha_hasToken (w : List Bool) : alphaLang (decodeAlpha w) :=
  ⟨1, decodeAlpha_odd_token w (by decide)⟩

/-- **任何机器都不能从无 token 的带创造 token（一般形式）**：若初始带虚部全零，
则任何可达格局的带上都没有 token——特别地，任何含 token 的带都不可达。

这是本文件"桥在机器层是断的"的**一般结构定理**：token 只能被毁灭，不能被创造。 -/
theorem alphaLang_not_reachable_of_noImag {M : Machine} {c c' : Config}
    (hr : Reach M.next c c') (h : NoImag c.tape) : ¬ alphaLang c'.tape := by
  rintro ⟨i, hi⟩
  have hf : (c'.tape i).im = false := noImag_reach_of_noImag hr h i
  rw [hf] at hi
  exact absurd hi (by decide)

/-- **编码带上没有 token**：`Decision.encode w` 的整条带虚部全零。 -/
theorem encode_noToken (w : List Bool) : NoImag (Decision.encode w) :=
  Decision.encode_im_false w

/-- **解码器不可实现（不可能性，最强否定形式）**：从**任何**机器的角度，
`Decision.encode w` 都到不了 `decodeAlpha w`。

甚至不需要确定性假设：token 在机器步下不能被创造，而 `decodeAlpha w` 必经
`1` 号位带 token，`Decision.encode w` 整条带无 token。 -/
theorem decodeAlpha_not_reachable (M : Machine) (w : List Bool) :
    ¬ ∃ c : Config, Reach M.next (Decision.start w) c ∧ c.tape = decodeAlpha w := by
  rintro ⟨c, hr, htape⟩
  have hno : NoImag c.tape := Decision.reach_noImag_start M w hr
  have htrue : (c.tape 1).im = true := by
    rw [htape]
    exact decodeAlpha_odd_token w (by decide)
  have hfalse : (c.tape 1).im = false := hno 1
  rw [hfalse] at htrue
  exact absurd htrue (by decide)

/-- **第 1 级（`decodeAlpha_det` 的否定形式）**：不存在"确定性解码器"——

> 不存在机器 `M`、格局 `c`，使得 `KappaLeFrom M (start w) 0`、
> `Reach M.next (start w) c` 且 `c.tape = decodeAlpha w`。

原任务陈述的 `decodeAlpha_det` 恰好是这句话的肯定形式，故它为**假**。
注意否定不需要 `KappaLeFrom` 假设：`decodeAlpha_not_reachable` 更强。 -/
theorem decodeAlpha_det_impossible (w : List Bool) :
    ¬ ∃ (M : Machine) (c : Config),
        KappaRelative.KappaLeFrom M (Decision.start w) 0 ∧
          Reach M.next (Decision.start w) c ∧ c.tape = decodeAlpha w := by
  rintro ⟨M, c, _hκ, hr, htape⟩
  exact decodeAlpha_not_reachable M w ⟨c, hr, htape⟩

/-- **任务书 `decodeAlpha_det` 的原陈述**（作为命题命名，便于对照）：

> 存在机器 `M`、格局 `c`，使得 `KappaLeFrom M (start w) 0`、`Reach M.next (start w) c`
> 且 `c.tape = decodeAlpha w`。

本文件机检该命题对一切 `w` **为假**：`decodeAlpha_det_false`。 -/
def DecodeAlphaDet (w : List Bool) : Prop :=
  ∃ (M : Machine) (c : Config),
    KappaRelative.KappaLeFrom M (Decision.start w) 0 ∧
      Reach M.next (Decision.start w) c ∧ c.tape = decodeAlpha w

/-- **第 1 级（原陈述为假）**：`decodeAlpha_det` 的原陈述不成立。 -/
theorem decodeAlpha_det_false (w : List Bool) : ¬ DecodeAlphaDet w :=
  decodeAlpha_det_impossible w

/-! ## 第 1 级（补充）：数据层是机器可实现的——显式的 κ = 0 数据搬运机器

上一节机检了**含 token 的解码带**不可由任何机器从经典输入达到。与之对照，
本节给出**数据层的正结果**：`decodeAlpha w` 的偶数位实部（真正的 α-数据）
可以只用一个读写头、按确定的写入时间表，由一台 κ = 0 的机器从 `Decision.encode w`
写出来——但写出的带上**没有 token**（`NoImag`），因为任何机器步都写不出 token。

这精确说明：桥搬运的是**数据**（实部），不是**选择**（虚部）。

时间表：机器先用一步把读写头移到 `2P`（`P` 取输入长度），然后从高到低处理偶数位
`2P, 2P-2, …, 0`：在 `2k` 号位写入 `(原带 k 号位).re`（虚部清零），再把头移到
`2(k-1)`。只写偶数位，奇数位保持原样（因而始终无 token）；降序处理保证读 `k` 号位时
它还没被写过。 -/

/-- 删去虚部标记（经典投影）：只保留实部。 -/
def eraseIm (t : Tape) : Tape := fun n => ⟨(t n).re, false⟩

/-- `decodeAlpha w` 的经典数据投影（偶数位数据 + 奇数位清成 `0`、无 token）。 -/
def dataAlpha (w : List Bool) : Tape := eraseIm (decodeAlpha w)

/-- 数据投影带上没有 token。 -/
theorem dataAlpha_noImag (w : List Bool) : NoImag (dataAlpha w) := by
  intro n
  unfold dataAlpha eraseIm
  rfl

/-- **输入编码的实部就是对应比特**：`(encode w n).re = (if w.getD n false then 1 else 0)`。 -/
theorem encode_re (w : List Bool) (n : Nat) :
    (Decision.encode w n).re = (if w.getD n false then (1 : ℚ) else 0) := by
  by_cases h : n < w.length
  · rw [Decision.encode_repr h, getD_eq_getElem h]
    rfl
  · rw [Decision.encode_blank_after w n (Nat.le_of_not_lt h),
      getD_eq_false_of_length_le (Nat.le_of_not_lt h)]
    rfl

/-- **数据投影的偶数位实部**：`dataAlpha w` 在 `2k` 号位的实部等于 `encode w` 在
`k` 号位的实部——即解码带偶数位携带的正是原输入的数据。 -/
theorem dataAlpha_even_re (w : List Bool) (k : Nat) :
    (dataAlpha w (2 * k)).re = (Decision.encode w k).re := by
  unfold dataAlpha eraseIm
  rw [decodeAlpha_even_re, ← encode_re w k]

/-- 数据搬运机器的确定性工作步（参数 `P` 为数据区上界，实际取输入长度）。

阶段（`config.state`）：`0` = 起始跳转；`1` = 从高到低处理偶数位数据；其余 = 停机不动。 -/
def dataStepE (P : Nat) (c : Config) : Config :=
  match c.state with
  | 0 => ⟨c.tape, 2 * P, 1⟩
  | 1 => ⟨Function.update c.tape c.head ⟨(c.tape (c.head / 2)).re, false⟩,
      if c.head = 0 then 0 else c.head - 2, if c.head = 0 then 2 else 1⟩
  | _ => c

/-- 数据搬运机器的后继关系：读到 token 时按公理 2.1 分裂为两个相异后继（作为与
四公理兼容的 fallback）；读到经典符号时走确定性工作步 `dataStepE P`。

注：实际 run 中读写头永远只读到经典符号（`NoImag` 不变式），故分支 fallback 从不触发。 -/
def dataNextE (P : Nat) (c c' : Config) : Prop :=
  ((Read c).im = true ∧
      (c' = ⟨Function.update c.tape c.head (ShorKappa.sym 0 false), c.head, c.state⟩ ∨
       c' = ⟨Function.update c.tape c.head (ShorKappa.sym 1 false), c.head, c.state⟩)) ∨
    ((Read c).im = false ∧ c' = dataStepE P c)

/-- `dataNextE` 满足 `trigger` 公理。 -/
theorem dataNextE_trigger (P : Nat) (c : Config) (h : (Read c).im = true) :
    ∃ c₁ c₂ : Config, dataNextE P c c₁ ∧ dataNextE P c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨⟨Function.update c.tape c.head (ShorKappa.sym 0 false), c.head, c.state⟩,
    ⟨Function.update c.tape c.head (ShorKappa.sym 1 false), c.head, c.state⟩,
    Or.inl ⟨h, Or.inl rfl⟩, Or.inl ⟨h, Or.inr rfl⟩, ?_⟩
  intro heq
  exact ShorKappa.update_head_ne (c := c) (congrArg Config.tape heq)

/-- `dataNextE` 满足 `quiet` 公理。 -/
theorem dataNextE_quiet (P : Nat) (c : Config) (h : (Read c).im = false) :
    ∀ c₁ c₂ : Config, dataNextE P c c₁ → dataNextE P c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  rcases h₁ with ⟨him, -⟩ | ⟨-, hc₁⟩
  · rw [h] at him
    cases him
  · rcases h₂ with ⟨him, -⟩ | ⟨-, hc₂⟩
    · rw [h] at him
      cases him
    · rw [hc₁, hc₂]

/-- `dataStepE` 只改动读写头格位。 -/
theorem dataStepE_frame (P : Nat) (c : Config) {n : Nat} (hn : n ≠ c.head) :
    (dataStepE P c).tape n = c.tape n := by
  unfold dataStepE
  split
  · rfl
  · change Function.update c.tape c.head ⟨(c.tape (c.head / 2)).re, false⟩ n = c.tape n
    exact Function.update_of_ne hn _ _
  · rfl

/-- `dataStepE` 写回的符号虚部为零。 -/
theorem dataStepE_project (P : Nat) (c : Config) (him : (Read c).im = false) :
    ((dataStepE P c).tape c.head).im = false := by
  unfold dataStepE
  split
  · exact him
  · change (Function.update c.tape c.head ⟨(c.tape (c.head / 2)).re, false⟩ c.head).im = false
    simp [Function.update_self]
  · exact him

/-- `dataNextE` 满足 `frame` 公理。 -/
theorem dataNextE_frame (P : Nat) {c c' : Config} (h : dataNextE P c c') {n : Nat}
    (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rcases h with ⟨-, hc'⟩ | ⟨-, hc'⟩
  · rcases hc' with rfl | rfl
    · change (Function.update c.tape c.head (ShorKappa.sym 0 false)) n = c.tape n
      exact Function.update_of_ne hn _ _
    · change (Function.update c.tape c.head (ShorKappa.sym 1 false)) n = c.tape n
      exact Function.update_of_ne hn _ _
  · rw [hc']
    exact dataStepE_frame P c hn

/-- `dataNextE` 满足 `project` 公理。 -/
theorem dataNextE_project (P : Nat) {c c' : Config} (h : dataNextE P c c')
    (him : (Read c).im = false) : (c'.tape c.head).im = false := by
  rcases h with ⟨-, hc'⟩ | ⟨-, hc'⟩
  · rcases hc' with rfl | rfl
    · change (Function.update c.tape c.head (ShorKappa.sym 0 false) c.head).im = false
      simp [Function.update_self, ShorKappa.sym]
    · change (Function.update c.tape c.head (ShorKappa.sym 1 false) c.head).im = false
      simp [Function.update_self, ShorKappa.sym]
  · rw [hc']
    exact dataStepE_project P c him

/-- **数据搬运机器**（参数 `P` 为数据区上界）。 -/
def dataMachineE (P : Nat) : Machine where
  next := dataNextE P
  trigger := dataNextE_trigger P
  quiet := dataNextE_quiet P
  frame := fun _ _ h _ hn => dataNextE_frame P h hn
  project := fun _ _ h him => dataNextE_project P h him

/-- 读到经典符号时，数据搬运机器走出确定性工作步。 -/
theorem dataMachineE_next_quiet (P : Nat) {c : Config} (h : (Read c).im = false) :
    (dataMachineE P).next c (dataStepE P c) :=
  Or.inr ⟨h, rfl⟩

/-- 阶段不变式（读写头在偶数位 `2j`、状态 `1`）：

* `≤ 2j` 的格位仍是原带；
* `> j` 的偶数位 `2k` 已是目标值 `⟨(原带 k).re, false⟩`；
* 奇数位始终是原带；
* 全带无 token。 -/
def InvE (t₀ : Tape) (j : Nat) (t : Tape) : Prop :=
  (∀ n, n ≤ 2 * j → t n = t₀ n) ∧
    (∀ k, j < k → t (2 * k) = ⟨(t₀ k).re, false⟩) ∧
      (∀ k, t (2 * k + 1) = t₀ (2 * k + 1)) ∧ NoImag t

/-- 初始时（处理区间上界 `P` 之外原带实部为零）阶段不变式成立。 -/
theorem invE_self (t₀ : Tape) (P : Nat) (h₀ : NoImag t₀)
    (hzero : ∀ k : Nat, P < k → (t₀ k).re = 0) : InvE t₀ P t₀ := by
  refine ⟨fun _ _ => rfl, ?_, fun _ => rfl, h₀⟩
  intro k hk
  have him : (t₀ (2 * k)).im = false := h₀ (2 * k)
  have hre2 : (t₀ (2 * k)).re = 0 := hzero (2 * k) (by omega)
  have hre1 : (t₀ k).re = 0 := hzero k hk
  rw [show t₀ (2 * k) = ⟨(t₀ (2 * k)).re, (t₀ (2 * k)).im⟩ from rfl, hre2, hre1, him]

/-- 奇数位置不等于 `2b`（用于说明更新偶数位不影响奇数位）。 -/
theorem odd_two_mul_add_one_ne (a b : Nat) : 2 * a + 1 ≠ 2 * b := by
  intro he
  have hmod := congrArg (fun n : Nat => n % 2) he
  rw [CBTMPoly.two_mul_add_one_mod_two a, CBTMPoly.two_mul_mod_two b] at hmod
  exact absurd hmod (by decide)

/-- 状态 `1` 的一步（读写头在 `2(j+1)`）：写 `2(j+1)` 号偶数位，头移到 `2j`。 -/
theorem dataStepE_tape_state1 (P : Nat) (t : Tape) (m : Nat) :
    (dataStepE P ⟨t, m, 1⟩).tape = Function.update t m ⟨(t (m / 2)).re, false⟩ := rfl

/-- 状态 `1`（读写头在非零偶数位 `m`）一步后的读写头位置：`m - 2`。 -/
theorem dataStepE_head_state1 (P : Nat) (t : Tape) (m : Nat) (hm : m ≠ 0) :
    (dataStepE P ⟨t, m, 1⟩).head = m - 2 := by
  show (if m = 0 then 0 else m - 2) = m - 2
  rw [if_neg hm]

/-- 状态 `1`（读写头在非零位置）一步后仍在状态 `1`。 -/
theorem dataStepE_state_state1 (P : Nat) (t : Tape) (m : Nat) (hm : m ≠ 0) :
    (dataStepE P ⟨t, m, 1⟩).state = 1 := by
  show (if m = 0 then 2 else 1) = 1
  rw [if_neg hm]

/-- 状态 `1` 从 `2(j+1)` 走一步后，阶段不变式从上界 `j+1` 降到 `j`。 -/
theorem dataStepE_inv_succ (P : Nat) (t₀ : Tape) (j : Nat) (t : Tape)
    (h : InvE t₀ (j + 1) t) :
    InvE t₀ j (dataStepE P ⟨t, 2 * (j + 1), 1⟩).tape := by
  rw [dataStepE_tape_state1]
  rw [show (2 * (j + 1)) / 2 = j + 1 from CBTMPoly.two_mul_div_two (j + 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [Function.update_of_ne (by omega)]
    exact h.1 n (by omega)
  · intro k hk
    by_cases hk' : k = j + 1
    · subst hk'
      rw [Function.update_self]
      simpa using congrArg (fun s : Symbol => (⟨s.re, false⟩ : Symbol))
        (h.1 (j + 1) (by omega))
    · rw [Function.update_of_ne (by omega)]
      exact h.2.1 k (by omega)
  · intro k
    rw [Function.update_of_ne (odd_two_mul_add_one_ne k (j + 1))]
    exact h.2.2.1 k
  · intro n
    by_cases hn : n = 2 * (j + 1)
    · subst hn
      rw [Function.update_self]
    · rw [Function.update_of_ne hn]
      exact h.2.2.2 n

/-- 状态 `1`（读写头在 `0` 号位）一步：写 `0` 号位的数据，然后停机阶段。 -/
theorem dataStepE_tape_state1_zero (P : Nat) (t : Tape) :
    (dataStepE P ⟨t, 0, 1⟩).tape = Function.update t 0 ⟨(t 0).re, false⟩ := by
  show Function.update t 0 ⟨(t (0 / 2)).re, false⟩ = Function.update t 0 ⟨(t 0).re, false⟩
  rw [show (0 : Nat) / 2 = 0 from by decide]

/-- 上界降到 `0` 后，再走一步就把所有偶数位都写成目标值。 -/
theorem dataStepE_even_target (P : Nat) (t₀ : Tape) (t : Tape) (h : InvE t₀ 0 t)
    (k : Nat) : ((dataStepE P ⟨t, 0, 1⟩).tape (2 * k)).re = (t₀ k).re := by
  rw [dataStepE_tape_state1_zero]
  cases k with
  | zero =>
      rw [Function.update_self]
      simpa using congrArg Symbol.re (h.1 0 (by omega))
  | succ k =>
      rw [Function.update_of_ne (by omega)]
      simpa using congrArg Symbol.re (h.2.1 (k + 1) (by omega))

/-- **数据层可达性（归纳主引理）**：在阶段不变式下，数据搬运机器从
`⟨t, 2j, 1⟩` 出发能把所有偶数位写成目标值。 -/
theorem reach_from_invE (P : Nat) (t₀ : Tape) (h₀ : NoImag t₀) :
    ∀ (j : Nat) (t : Tape), InvE t₀ j t →
      ∃ c : Config, Reach (dataMachineE P).next ⟨t, 2 * j, 1⟩ c ∧
        (∀ k : Nat, (c.tape (2 * k)).re = (t₀ k).re) := by
  intro j
  induction j with
  | zero =>
      intro t h
      have hread : (Read (⟨t, 0, 1⟩ : Config)).im = false := by
        show (t 0).im = false
        rw [h.1 0 (by omega)]
        exact h₀ 0
      refine ⟨dataStepE P ⟨t, 0, 1⟩,
        Reach.tail (Reach.refl _) (dataMachineE_next_quiet P hread), ?_⟩
      exact dataStepE_even_target P t₀ t h
  | succ j ih =>
      intro t h
      have hm : 2 * (j + 1) ≠ 0 := by omega
      have hread : (Read (⟨t, 2 * (j + 1), 1⟩ : Config)).im = false := by
        show (t (2 * (j + 1))).im = false
        rw [h.1 (2 * (j + 1)) (by omega)]
        exact h₀ _
      let c₁ : Config := dataStepE P ⟨t, 2 * (j + 1), 1⟩
      have hstep : (dataMachineE P).next ⟨t, 2 * (j + 1), 1⟩ c₁ :=
        dataMachineE_next_quiet P hread
      have hinv : InvE t₀ j c₁.tape := dataStepE_inv_succ P t₀ j t h
      obtain ⟨c₂, hreach₂, heven⟩ := ih c₁.tape hinv
      have hc₁ : c₁ = ⟨c₁.tape, 2 * j, 1⟩ := by
        apply CBTMPoly.config_ext
        · rfl
        · show (dataStepE P ⟨t, 2 * (j + 1), 1⟩).head = 2 * j
          rw [dataStepE_head_state1 P t (2 * (j + 1)) hm]
          omega
        · show (dataStepE P ⟨t, 2 * (j + 1), 1⟩).state = 1
          exact dataStepE_state_state1 P t (2 * (j + 1)) hm
      rw [← hc₁] at hreach₂
      exact ⟨c₂, Reach.trans (Reach.tail (Reach.refl _) hstep) hreach₂, heven⟩

/-- **第 1 级（数据层的正结果，`decodeAlpha_det` 的最强真替代）**：

对每个 Boolean 串 `w`，存在一台机器 `M` 与格局 `c`，使得：

* `κ(M; start w) = 0`：整条 run 全确定性（`KappaLeFrom M (start w) 0`）；
* `encode w ⟶* c`；
* `c` 的带上**没有 token**（`NoImag`）；
* **所有偶数位携带 `decodeAlpha w` 的偶数位数据**：`(c.tape (2k)).re = (dataAlpha w (2k)).re`。

即：桥的**数据**部分可以被一台确定性机器直接写出来；token（选择）部分不能。 -/
theorem dataAlpha_data_reachable (w : List Bool) :
    ∃ (M : Machine) (c : Config), KappaRelative.KappaLeFrom M (Decision.start w) 0 ∧
      Reach M.next (Decision.start w) c ∧ NoImag c.tape ∧
        (∀ k : Nat, (c.tape (2 * k)).re = (dataAlpha w (2 * k)).re) := by
  have h₀ : NoImag (Decision.encode w) := Decision.encode_im_false w
  have hzero : ∀ k : Nat, w.length < k → (Decision.encode w k).re = 0 := by
    intro k hk
    rw [encode_re w k, getD_eq_false_of_length_le (Nat.le_of_lt hk)]
    rfl
  have hread0 : (Read (Decision.start w)).im = false := Decision.start_read_im_false w
  have hstep0 : (dataMachineE w.length).next (Decision.start w)
      (dataStepE w.length (Decision.start w)) :=
    dataMachineE_next_quiet w.length hread0
  have hstart : dataStepE w.length (Decision.start w) =
      ⟨Decision.encode w, 2 * w.length, 1⟩ := by
    apply CBTMPoly.config_ext <;> rfl
  have hstep0' : (dataMachineE w.length).next (Decision.start w)
      ⟨Decision.encode w, 2 * w.length, 1⟩ := by
    rwa [hstart] at hstep0
  obtain ⟨c, hreach, heven⟩ :=
    reach_from_invE w.length (Decision.encode w) h₀ w.length (Decision.encode w)
      (invE_self (Decision.encode w) w.length h₀ hzero)
  refine ⟨dataMachineE w.length, c, ?_, ?_, ?_, ?_⟩
  · refine (KappaRelative.kappaLeFrom_zero_iff _ _).mpr ?_
    intro c₁ hr _ _
    have hno : NoImag c₁.tape :=
      (dataMachineE w.length).noImag_reach hr (Decision.start_noImag w)
    exact hno c₁.head
  · exact Reach.trans (Reach.tail (Reach.refl _) hstep0') hreach
  · exact (dataMachineE w.length).noImag_reach
      (Reach.trans (Reach.tail (Reach.refl _) hstep0') hreach) (Decision.start_noImag w)
  · intro k
    rw [heven k, ← dataAlpha_even_re w k]

/-! ## 第 2 级：pull-back 语言——把 α-数据搬到 Boolean 层 -/

/-- "含 token"的 pull-back 语言（Boolean 层）。 -/
def pullbackLang : List Bool → Prop := fun w => alphaLang (decodeAlpha w)

/-- **第 2 级（pull-back 的真值）**：`decodeAlpha w` 恒含 token（`1` 号位），
故"含 token"的 pull-back 语言恒真。 -/
theorem pullback_alphaLang (w : List Bool) : pullbackLang w ↔ True :=
  ⟨fun _ => trivial, fun _ => decodeAlpha_hasToken w⟩

/-- **第 2 级（pull-back 不含数据）**：pull-back 语言是**常真**语言，与 `w` 无关——
"token 的存在性"本身不能携带任何信息。 -/
theorem pullback_alphaLang_const : pullbackLang = fun _ : List Bool => True := by
  funext w
  exact propext (pullback_alphaLang w)

/-- **第 2 级（pull-back 可判定）**：pull-back 语言 `fun w => alphaLang (decodeAlpha w)`
可判定——直接由第 1 级的奇数位结构（`1` 号位恒为 token）算出。 -/
@[reducible] def pullback_decidable : DecidablePred pullbackLang :=
  fun w => isTrue (decodeAlpha_hasToken w)

/-- pull-back 语言不区分任何两个串：Boolean 层完全看不到 token 的信息。 -/
theorem pullback_alphaLang_indistinguishable (w₁ w₂ : List Bool) :
    pullbackLang w₁ ↔ pullbackLang w₂ :=
  (pullback_alphaLang w₁).trans (pullback_alphaLang w₂).symm

/-- **第 2 级（数据 pull-back 语言）**：第 `k` 个数据位为 `1` 的带谓词。 -/
def dataLang (k : Nat) (t : Tape) : Prop := (t (2 * k)).re = 1

/-- **第 2 级（数据 pull-back：真正的"把 α-数据搬到 Boolean 层"）**：
`dataLang k (decodeAlpha w)` 恰等价于 `w.getD k false = true`。

与 `pullback_alphaLang`（恒真、无信息）相比，这条才是桥搬运的**数据**内容：
带上的偶数位数据与 Boolean 串的第 `k` 位一一对应。 -/
theorem pullback_dataLang (w : List Bool) (k : Nat) :
    dataLang k (decodeAlpha w) ↔ w.getD k false = true :=
  decodeAlpha_data w k

/-- **第 2 级（数据 pull-back 可判定）**：对每个 `k`，第 `k` 位数据语言可判定。 -/
@[reducible] def pullback_dataLang_decidable (k : Nat) :
    DecidablePred (fun w : List Bool => dataLang k (decodeAlpha w)) := by
  intro w
  cases h : w.getD k false with
  | false =>
      exact isFalse (by
        show ¬ dataLang k (decodeAlpha w)
        rw [pullback_dataLang w k, h]
        decide)
  | true =>
      exact isTrue (by
        show dataLang k (decodeAlpha w)
        rw [pullback_dataLang w k, h])

/-! ## 第 3 级：一次选择不是 tape 级操作 -/

/-- **`TokenRun M c k c'`**：从 `c` 到 `c'` 的一条 run，其中**读到 token** 的步数恰为 `k`
（确定性步不计；读到 token 的步必须是 `M.next` 步）。 -/
inductive TokenRun (M : Machine) : Config → Nat → Config → Prop
  /-- 空 run 读到 0 个 token。 -/
  | refl (c : Config) : TokenRun M c 0 c
  /-- 确定性步（读到 `im = false`）不增加 token 计数。 -/
  | quiet {c c' c'' : Config} {k : Nat} :
      Kappa.QuietStep M c c' → TokenRun M c' k c'' → TokenRun M c k c''
  /-- 读到 token 的步至少是一次分支步，使计数加一。 -/
  | token {c c' c'' : Config} {k : Nat} :
      M.next c c' → (Read c).im = true → TokenRun M c' k c'' → TokenRun M c (k + 1) c''

/-- **第 3 级（读 token 的步都是分支步）**：每条 `TokenRun` 都可以补成一条精确计数
分支步的 `RunsExact`，且 `TokenRun` 的 token 计数不超过其分支数。 -/
theorem tokenRun_runsExact {M : Machine} {c c' : Config} {k : Nat}
    (h : TokenRun M c k c') :
    ∃ n : Nat, KappaRelative.RunsExact M c n c' ∧ k ≤ n := by
  induction h with
  | refl c => exact ⟨0, KappaRelative.RunsExact.refl c, Nat.le_refl 0⟩
  | quiet hstep _ ih =>
      obtain ⟨n, hn, hkn⟩ := ih
      exact ⟨n, KappaRelative.RunsExact.quiet hstep hn, hkn⟩
  | token hnext him _ ih =>
      obtain ⟨n, hn, hkn⟩ := ih
      exact ⟨n + 1, KappaRelative.RunsExact.branch ⟨hnext, him⟩ hn,
        Nat.succ_le_succ hkn⟩

/-- **第 3 级（token 下界）**：若从 `c₀` 出发有一条读到 `k` 个 token 的 run，
则任何相对 κ 界 `m` 都满足 `k ≤ m`。

即：**读 `k` 个 token 至少需要 `k` 层选择**（每个 token 读到时刻都强制一次分支）。 -/
theorem kappaLeFrom_ge_tokenRun {M : Machine} {c₀ c' : Config} {k m : Nat}
    (h : TokenRun M c₀ k c') (hκ : KappaRelative.KappaLeFrom M c₀ m) : k ≤ m := by
  obtain ⟨n, hn, hkn⟩ := tokenRun_runsExact h
  exact Nat.le_trans hkn (hκ c' n hn)

/-- **`token_branching_multi`**：若一台机器在从 `c₀` 出发的判定过程中必须读 `k` 个
token，则从 `c₀` 出发的**每一条** run 的分支步数都 ≥ `k`；故相对 κ 界不可能小于 `k`。

（这是"每读一个 token 至少一次 branch 步"的计数版本：`TokenRun` 的每一步 token
都对应 `RunsExact` 的一次 branch 构造子。） -/
theorem token_branching_multi {M : Machine} {c₀ c' : Config} {k m : Nat}
    (h : TokenRun M c₀ k c') (hκ : KappaRelative.KappaLeFrom M c₀ m) : k ≤ m :=
  kappaLeFrom_ge_tokenRun h hκ

/-- **`oneCfg` 读到 token**：一次选择机器的初始格局在 `0` 号位读到 `im = true`。 -/
theorem oneCfg_read_im : (Read ShorKappa.oneCfg).im = true :=
  ShorKappa.oneCfg_read_im

/-- **一次选择机器的初始格局恰好读到一个 token**（`TokenRun` 计数为 `1`）。 -/
theorem oneCfg_tokenRun_one :
    TokenRun ShorKappa.oneMachine ShorKappa.oneCfg 1 ShorKappa.branchCfg₀ :=
  TokenRun.token ShorKappa.oneBranch.1 ShorKappa.oneCfg_read_im
    (TokenRun.refl ShorKappa.branchCfg₀)

/-- **全零虚部的格局上没有分支步**：读到符号的虚部恒为 `false`，故每一步都是 quiet 步。 -/
theorem no_branchStep_of_noImag {M : Machine} {c c' : Config} (h : NoImag c.tape) :
    ¬ Kappa.BranchStep M c c' := by
  rintro ⟨-, him⟩
  have hf : (Read c).im = false := h c.head
  rw [hf] at him
  exact absurd him (by decide)

/-- 全零虚部格局上的一切 run 分支步数都是 0：`NoImag` 的带上不存在 token，
因而每一步都是 quiet 步。 -/
theorem runsExact_eq_zero_of_noImag {M : Machine} {c c' : Config} {n : Nat}
    (h : NoImag c.tape) (hr : KappaRelative.RunsExact M c n c') : n = 0 := by
  revert h
  induction hr with
  | refl c => intro _; rfl
  | quiet hstep _ ih => intro h; exact ih (M.noImag_step h hstep.1)
  | branch hstep _ _ =>
      intro h
      exact absurd hstep (no_branchStep_of_noImag h)

/-- **第 3 级（一次选择机器的相对 κ ≤ 1）**：从 `oneCfg` 出发的一切 run 的分支步数
都不超过 `1`：第一步之后整条带虚部全零（`ShorKappa.inv_of_oneCfg_next`），此后全确定性。 -/
theorem oneMachine_kappaFrom_le_one :
    KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 1 := by
  intro c n hrun
  cases hrun with
  | refl c => omega
  | quiet hstep _ =>
      have him : (Read ShorKappa.oneCfg).im = true := ShorKappa.oneCfg_read_im
      rw [hstep.2] at him
      exact absurd him (by decide)
  | branch hstep hsub =>
      have hinv : NoImag _ := ShorKappa.inv_of_oneCfg_next hstep.1
      have hk : _ = 0 := runsExact_eq_zero_of_noImag hinv hsub
      omega

/-- **第 3 级（一次选择机器的相对 κ ≥ 1）**：`oneCfg` 读到 token，
故任何相对 κ 界都至少是 `1`（`token_branching_multi` 的实例）。 -/
theorem oneMachine_kappaFrom_ge_one (m : Nat)
    (h : KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg m) : 1 ≤ m :=
  kappaLeFrom_ge_tokenRun oneCfg_tokenRun_one h

/-- **第 3 级（一次选择机器的相对 κ 恰为 1）**。 -/
theorem oneMachine_kappaFrom_eq_one :
    KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 1 ∧
      ¬ KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 0 := by
  refine ⟨oneMachine_kappaFrom_le_one, ?_⟩
  intro h0
  exact absurd (oneMachine_kappaFrom_ge_one 0 h0) (by decide)

/-- **第 3 级（经典输入上永不分叉）**：从任何 Boolean 输入 `Decision.start w` 出发，
**任何**机器（包括 `oneMachine`）在可达格局上都不会发生分支步。

因为输入带整条虚部全零，投影约束保证可达格局仍全零（`Decision.reach_noImag_start`），
于是读到符号的虚部恒为 `false`。 -/
theorem classical_start_no_branch (M : Machine) (w : List Bool) :
    ∀ (c c' : Config), Reach M.next (Decision.start w) c → ¬ Kappa.BranchStep M c c' := by
  intro c c' hr hb
  have hno : NoImag c.tape := Decision.reach_noImag_start M w hr
  exact no_branchStep_of_noImag hno hb

/-- 全零虚部格局的每一步都是 quiet 步（读到 `im = false`）。 -/
theorem quiet_of_noImag {M : Machine} {c c' : Config} (h : NoImag c.tape)
    (hnext : M.next c c') : Kappa.QuietStep M c c' :=
  ⟨hnext, h c.head⟩

/-- **一次选择的 token 不在任何 Boolean 输入的像中**：`oneCfg` 不是任何
`Decision.start w s`——初始格局上的 token 是**原语式**给定的，不能由编码产生。 -/
theorem oneCfg_not_encoded_start (w : List Bool) (s : Nat) :
    Decision.start w s ≠ ShorKappa.oneCfg := by
  intro h
  have hread : Read (Decision.start w s) = Read ShorKappa.oneCfg := congrArg Read h
  have hfalse : (Read (Decision.start w s)).im = false := by
    rw [Decision.read_start]
    exact Decision.encode_im_false w 0
  rw [hread, ShorKappa.oneCfg_read_im] at hfalse
  exact absurd hfalse (by decide)

/-- **第 3 级（`oneChoice_not_tape`）**："一次选择"不是 tape 级操作，而是机器原语。

打包的机检内容：

1. `oneCfg` 的读数虚部为 `true`（选择点的 token 在**初始格局**里）；
2. 该 token 已强制两个相异分支后继（公理 2.1 在初始格局上的实例）；
3. `oneCfg` **不是**任何 `Decision.start w s`：Boolean 编码造不出这个 token；
4. 从任何 Boolean 输入出发，**任何**机器都永不分叉（`classical_start_no_branch`）——
   选择不可能由输入带触发。

结论：`κ⃗ = 1` 来自机器原语（初始格局的两个后继），不是读输入 tape 上的 token 触发的
"tape 级操作"——Boolean 层的 tape 上根本没有 token，也永远不会有。 -/
structure OneChoiceNotFromTape : Prop where
  /-- 选择点：初始格局读到 `im = true`。 -/
  initial_token : (Read ShorKappa.oneCfg).im = true
  /-- 初始格局确实分裂为两个相异后继。 -/
  initial_branch : ∃ c₁ c₂ : Config,
    Kappa.BranchStep ShorKappa.oneMachine ShorKappa.oneCfg c₁ ∧
      Kappa.BranchStep ShorKappa.oneMachine ShorKappa.oneCfg c₂ ∧ c₁ ≠ c₂
  /-- `oneCfg` 不是任何 Boolean 输入的初始格局。 -/
  not_from_encoding : ∀ (w : List Bool) (s : Nat), Decision.start w s ≠ ShorKappa.oneCfg
  /-- 从 Boolean 输入出发任何机器都永不分叉：选择不能由输入触发。 -/
  classical_input_never_branches : ∀ (M : Machine) (w : List Bool) (c c' : Config),
    Reach M.next (Decision.start w) c → ¬ Kappa.BranchStep M c c'
  /-- 一次选择机器的相对 κ 恰为 1。 -/
  kappa_one : KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 1 ∧
    ¬ KappaRelative.KappaLeFrom ShorKappa.oneMachine ShorKappa.oneCfg 0

/-- **第 3 级（主定理）**：一次选择确实来自机器原语，不是 tape 级操作。 -/
theorem oneChoice_not_tape : OneChoiceNotFromTape :=
  { initial_token := ShorKappa.oneCfg_read_im
    initial_branch := ShorKappa.one_branch_pair
    not_from_encoding := oneCfg_not_encoded_start
    classical_input_never_branches := classical_start_no_branch
    kappa_one := oneMachine_kappaFrom_eq_one }

/-! ## 第 4 级：结论——桥能编码数据，不能编码选择 -/

/-- **桥的能力边界（第 4 级打包）**：padding 解码桥把 α-**数据**搬到 Boolean 层，
但 $\vec\kappa = 1$ 的"一次选择"来自机器原语，故桥**不能**把"一次选择"搬进 Boolean 层。 -/
structure BridgeTransportDataOnly : Prop where
  /-- 数据搬运：偶数位完整恢复 `getD` 表征。 -/
  data_recoverable : ∀ (w : List Bool) (k : Nat),
    (decodeAlpha w (2 * k)).re = 1 ↔ w.getD k false = true
  /-- 数据搬运的精确单射性刻画（尾部 `false` 填充不可见）。 -/
  data_equality : ∀ w₁ w₂ : List Bool,
    decodeAlpha w₁ = decodeAlpha w₂ ↔ ∀ n, w₁.getD n false = w₂.getD n false
  /-- 单射性的最强真版本：去掉尾部 `false` 填充后单射。 -/
  trim_injective : ∀ w₁ w₂ : List Bool, NoTrailingFalse w₁ → NoTrailingFalse w₂ →
    decodeAlpha w₁ = decodeAlpha w₂ → w₁ = w₂
  /-- 字面单射性为假：桥继承 `Decision.encode` 的损失（`[]` 与 `[false]` 不可区分）。 -/
  not_literally_injective : ¬ Function.Injective decodeAlpha
  /-- **数据层的正结果**：数据由一台 κ = 0 的机器可写（写出后带上无 token）。 -/
  data_machine_reachable : ∀ w : List Bool,
    ∃ (M : Machine) (c : Config), KappaRelative.KappaLeFrom M (Decision.start w) 0 ∧
      Reach M.next (Decision.start w) c ∧ NoImag c.tape ∧
        (∀ k : Nat, (c.tape (2 * k)).re = (dataAlpha w (2 * k)).re)
  /-- token 位：奇数位恒为 token，偶数位恒为经典数据。 -/
  token_data_split : (∀ (w : List Bool) {n : Nat}, n % 2 = 1 → (decodeAlpha w n).im = true) ∧
    (∀ (w : List Bool) {n : Nat}, n % 2 = 0 → (decodeAlpha w n).im = false)
  /-- 第 2 级：含 token 语言的 pull-back 恒真、可判定、不携带数据。 -/
  alpha_pullback : pullbackLang = fun _ : List Bool => True
  alpha_pullback_decidable : Nonempty (DecidablePred pullbackLang)
  /-- 第 2 级：数据 pull-back 语言可判定。 -/
  data_pullback_decidable : ∀ k : Nat,
    Nonempty (DecidablePred (fun w : List Bool => dataLang k (decodeAlpha w)))
  /-- 桥在机器层是断的：任何机器（不需确定性）都不能从 `encode w` 造出 `decodeAlpha w`。 -/
  decoder_not_implementable : ∀ (M : Machine) (w : List Bool),
    ¬ ∃ c : Config, Reach M.next (Decision.start w) c ∧ c.tape = decodeAlpha w
  /-- 更一般：任何机器都不能从无 token 的带创造 token。 -/
  token_not_creatable : ∀ (M : Machine) (c c' : Config),
    Reach M.next c c' → NoImag c.tape → ¬ alphaLang c'.tape
  /-- 否定 `decodeAlpha_det` 的原陈述（更强：不需要 κ 界）。 -/
  decodeAlpha_det_impossible : ∀ w : List Bool,
    ¬ ∃ (M : Machine) (c : Config),
        KappaRelative.KappaLeFrom M (Decision.start w) 0 ∧
          Reach M.next (Decision.start w) c ∧ c.tape = decodeAlpha w
  /-- 第 3 级：一次选择来自机器原语，不是 tape 级操作。 -/
  choice_not_tape : OneChoiceNotFromTape
  /-- 第 3 级：读 `k` 个 token 至少需要 `k` 层选择。 -/
  token_lower_bound : ∀ (M : Machine) (c₀ c' : Config) (k m : Nat),
    TokenRun M c₀ k c' → KappaRelative.KappaLeFrom M c₀ m → k ≤ m

/-- **第 4 级（主定理）**：padding 桥能编码 α-数据、不能编码"一次选择"。

即：桥的**数据层**是完整的（恢复、单射性刻画、可判定 pull-back），
但 **token 层/选择层**是不可搬运的——token 不能由任何机器步创造，
`decodeAlpha` 从经典输入不可达；`κ⃗ = 1` 的"一次选择"来自机器原语而非输入带。 -/
theorem bridge_transports_data_only : BridgeTransportDataOnly :=
  { data_recoverable := decodeAlpha_data
    data_equality := fun _ _ => decodeAlpha_eq_iff
    trim_injective := fun _ _ h₁ h₂ h => decodeAlpha_eq_of_trim h h₁ h₂
    not_literally_injective := decodeAlpha_not_injective
    data_machine_reachable := dataAlpha_data_reachable
    token_data_split := ⟨fun w => decodeAlpha_odd_token w,
      fun w => decodeAlpha_even_classical w⟩
    alpha_pullback := pullback_alphaLang_const
    alpha_pullback_decidable := ⟨pullback_decidable⟩
    data_pullback_decidable := fun k => ⟨pullback_dataLang_decidable k⟩
    decoder_not_implementable := decodeAlpha_not_reachable
    token_not_creatable := fun _ _ _ hr h => alphaLang_not_reachable_of_noImag hr h
    decodeAlpha_det_impossible := decodeAlpha_det_impossible
    choice_not_tape := oneChoice_not_tape
    token_lower_bound := fun _ _ _ _ _ => token_branching_multi }

/-! ## 公理审计 -/

#print axioms decodeAlpha_odd_token
#print axioms decodeAlpha_even_classical
#print axioms decodeAlpha_data
#print axioms decodeAlpha_eq_iff
#print axioms decodeAlpha_not_injective
#print axioms decodeAlpha_eq_of_trim
#print axioms decodeAlpha_injective_trim
#print axioms encode_re
#print axioms dataAlpha_noImag
#print axioms dataAlpha_even_re
#print axioms dataAlpha_data_reachable
#print axioms dataMachineE
#print axioms im_step_mono
#print axioms im_reach_mono
#print axioms noImag_reach_of_noImag
#print axioms alphaLang_not_reachable_of_noImag
#print axioms no_branchStep_of_noImag
#print axioms decodeAlpha_not_reachable
#print axioms decodeAlpha_det_impossible
#print axioms decodeAlpha_det_false
#print axioms pullback_alphaLang
#print axioms pullback_alphaLang_const
#print axioms pullback_decidable
#print axioms pullback_dataLang
#print axioms pullback_dataLang_decidable
#print axioms tokenRun_runsExact
#print axioms kappaLeFrom_ge_tokenRun
#print axioms token_branching_multi
#print axioms runsExact_eq_zero_of_noImag
#print axioms oneMachine_kappaFrom_le_one
#print axioms oneMachine_kappaFrom_ge_one
#print axioms oneMachine_kappaFrom_eq_one
#print axioms classical_start_no_branch
#print axioms oneCfg_not_encoded_start
#print axioms oneChoice_not_tape
#print axioms bridge_transports_data_only

end AlphaBridge
end QC
