/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Decision
import QC.PTime
import QC.CBTMPoly
import QC.KappaCompose
import QC.KappaMeta

/-!
# QC：隔位 padding——作为编码成立，作为 α→Boolean 的桥**不成立**

## 问题

"隔位 padding"把输入字 `w` 的每一位 `b` 展开成两位 `(b, 1)`：偶数位放原比特、
奇数位放常数 `true`。要检验的问题是：

> 这种 padding 能否成为从 **α**（虚部 token 层、非确定性分支层）到 **Boolean**
> （经典层、框架内 P 类可读的输入）的**桥**——即，能否通过把输入摆成"所有格位
> 都是经典符号"的隔位形式，把 α 层的选择/token 信息编码进经典输入，从而让框架内
> 的 P 类"看见"α 结构？

本文件给出机检的**否定回答**，并把否定拆成三个层次：

* **作为编码：成立。** `padBit` 单射、有显式左逆 `unpadBit`
  （`padBit_injective`、`unpadBit_padBit`）。更强的：虽然原始输入编码
  `Decision.encode` 是**有损**的（`Decision.encode [] = Decision.encode [false]`），
  padding 之后却变得**无损**：`encode ∘ padBit` 是单射
  （`encode_padBit_injective`）。所以 padding 是一个忠实编码；它（在框架的接口
  意义下）还是"多项式可译"的（第 3 级的 `Transducer`）。
* **作为桥：不成立。** 桥的设想依赖"奇数位的 `1` 是 token/α 标记"；但 α 是
  `Symbol.im` 槽，**不是** `Symbol.re` 的值。`bitSym true = ⟨1, false⟩` 的虚部仍是
  `false`（`bit_one_im_false`），因此 padding **一个 token 也没有引入**
  （`encode_padBit_im_false`）。于是从 padding 后的输入出发，**任何** CBTM 的整条
  运行都保持全零虚部、全程确定、**永不分叉**（`padding_not_a_bridge`，此结论不依赖
  任何假设）。padding 无法把 α 的"分支"带给经典层。
* **P 层：本框架无法承载"padding 不变性"，并已机检反例。** 第 3 级把"机器模拟接口"
  作为显式假设 `Simulates` 给出条件形式的 P 不变性与 `padding_cannot_separate`；
  第 4 级末节进一步机检：框架的两个 P 类**不**满足该假设
  （`not_simulates_*`、`padding_invariance_fails_in_framework`），因为输入映射
  `start = encode` 有损、而 P 类语言只认 `start` 的等价类
  （`decidesLang_start_invariant`）。这是框架输入编码的缺陷，不是 padding 的缺陷；
  "padding 是多项式时间双射 ⟹ P 不变"是关于预期 P 模型的事实，超出本框架的接口。

## 分级内容

**第 1 级（隔位 padding 与解 padding）**
`padBit`、`unpadBit`；`padBit_nil`、`padBit_cons`、`padBit_length`、
`unpadBit_length`、`Word_getD_eq_getElem`、`Word_getD_of_length_le`、
`padBit_getD_even`、`unpadBit_padBit`、`padBit_injective`。

**第 2 级（比特 1 ≠ α 标记；padding 不引入 token）**
`bit_one_im_false`、`bit_one_not_token`、`bit_one_re`、`bitSym_one_eq`、
`token_ne_bit_one`、`bitSym_injective`、`padBit_all_classical`；
`encode_eq_bitSym_getD`、`encode_padBit_eq_bitSym`、`encode_padBit_im_false`、
`encode_padBit_not_token`；`encode_padBit_zero`、`encode_padBit_one`、
`encode_padBit_nil_one`、`encode_cons_cons`、`encode_padBit_succ`、
`encode_padBit_injective`。
机器层（"桥不成立"的直接内容）：`padBit_start_noImag`、`padBit_reach_noImag`、
`padBit_reach_read_im_false`、`padBit_deterministicFrom`、`padBit_canon_zero`、
`padBit_no_branch`、`padding_not_a_bridge`。

**第 3 级（P 在编码下的不变性，条件形式）**
`Transducer`（任务规范的结构）、`transducerOfFun`、`padBit_transducer`、
`unpadBit_transducer`、`padBit_is_transducer`、`unpadBit_is_transducer`；
`Simulates`（本框架**缺失**的机器层模拟接口）、`simulates_id`、`simulates_comp`、
`invariant_of_simulates`；`P_closed_under_decode`、
`P_CBTM_invariant_under_pad`、`P_invariant_under_pad`；`padLang`、`unpadLang`、
`padLang_def`、`unpadLang_def`、`unpadLang_padLang`、`padLang_padBit`、
`padLang_injective`。

**第 4 级（结论：padding 不能分离）**
`padBit_is_poly_bijection`；`padding_cannot_separate`（条件形式）、
`padding_cannot_separate_of_invariance`（字面形式）、`padding_cannot_push_out`、
`padding_cannot_pull_in`；`padding_separation_is_encoding_artifact`、
`padding_membership_not_encoding_independent`、`kappa_meta_citation`。
另有机检**反例**（诚实标注，见本节末与下文）：`decidesLang_start_invariant`、
`InP_CBTM_start_invariant`、`InPUniform_start_invariant`、`bitD`、`bitF`、
`bitD_iff_bitF_start`、`haltMachine_decides_bitD`、`InP_CBTM_bitD`、
`InPUniform_bitD`、`start_true_eq_start_true_false`、
`not_InP_CBTM_unpadBit_bitD`、`not_InP_CBTM_padBit_bitD`、
`not_InPUniform_unpadBit_bitD`、`not_InPUniform_padBit_bitD`、
`not_simulates_unpadBit_CBTM`、`not_simulates_padBit_CBTM`、
`not_simulates_unpadBit_Uniform`、`not_simulates_padBit_Uniform`、
`padding_invariance_fails_in_framework`——即第 3 级的 `Simulates` 假设对框架的
两个 P 类**不可满足**，P 不变性在本框架内不可机检。

**第 5 级（文档）** 即本节与下文"结论""诚实标注"。一句话：**padding 作为编码成立，
作为桥不成立**——padding 不引入 token（`im` 槽不变）、不产生分支（任何机器在
padding 后输入上全程确定）；P 成员性不变只是对**预期 P 模型**的条件陈述，框架的
两个 P 类因其有损输入编码甚至不满足该陈述的前提（第 4 级反例）。

## 结论（对"padding 桥"提问的形式化否定回答）

1. **α 是 `im` 槽，不是 `re` 值。** 把 `true`（`re = 1`）放进输入不产生 token；
   `bitSym true` 的虚部恒为 `false`。padding 后的整条输入带仍然全经典
   （`encode_padBit_im_false`）。
2. **padding 后不存在分支。** 对任意机器 `M` 与任意字 `w`，从 `start (padBit w)`
   出发的每个可达格局都读到虚部 `false`，故没有分支步（`padding_not_a_bridge`）。
   桥要能传递 α 的分支结构，而这里根本没有分支可传。
3. **P 成员性在 padding 下不变（条件形式；框架内前提不可满足）。** `padBit` /
   `unpadBit` 是一对互逆的字映射（`unpadBit_padBit`）；一旦承认机器层的模拟接口
   （`Simulates C padBit`、`Simulates C unpadBit`），就有
   `InP_CBTM L ↔ InP_CBTM (L ∘ unpadBit)`（`P_CBTM_invariant_under_pad`）与
   `InPUniform L ↔ InPUniform (L ∘ unpadBit)`（`P_invariant_under_pad`）。
   于是在该前提下 padding **不能**把语言推出 P、也**不能**把语言拉进 P
   （`padding_cannot_separate`）。**诚实标注**：该前提对框架的两个 P 类实际上
   **不可满足**（`not_simulates_*`、`padding_invariance_fails_in_framework`，
   原因见第 4 级末节与诚实标注 6）；因此"padding 是多项式时间双射 ⟹ P 不变"
   是关于预期 P 模型（单射输入编码 + 模拟层）的事实，不能在当前框架内机检。
4. **若 padding 真的改变了 P 成员性，那个改变是"表示层的产物"而非语言层的分离。**
   `padding_separation_is_encoding_artifact` 把
   `QC.KappaMeta.no_equiv_of_encoding_dependent` 实例化到"同一抽象语言的两种表示"
   上：按表示取值的 P 成员性谓词不可能等于任何只依赖抽象语言的编码无关性质。
   这正是 `QC.KappaMeta.kappa_lower_bound_cannot_imply_P_membership`
   （`kappa_meta_citation`）的同一逻辑形状在 padding 上的类比。
5. **框架 P 类的真实结构（机检反例）。** 框架的 P 类只认 `start` 的等价类：
   被机器判定的语言必对 `start` 不变（`decidesLang_start_invariant`），而
   `start [] = start [false]`、`start [true] = start [true, false]` 说明该等价类
   比字相等粗。于是 padding 的拉回可以离开 P 类：`bitD 0 ∘ unpadBit` 在
   `[true]` 与 `[true, false]` 上取值不同，故**不在** `InP_CBTM` / `InPUniform`
   （`not_InP_CBTM_unpadBit_bitD`、`not_InPUniform_unpadBit_bitD`）。这**不是**
   padding 的缺陷，而是框架输入编码 `encode` 有损（`Decision.encode [] =
   Decision.encode [false]`）的后果；要形式化"P 在多项式编码下不变"必须先修好
   输入编码（对照 `QC.Local.encode'`）并补上模拟层。

## 诚实标注（哪些没有做，为什么）

1. **P 不变性是条件形式，缺的是机器层串联/输出接口。** `Decision.InP_CBTM L` 的
   判定行为由**具体机器**承载；`QC.KappaCompose.P_CBTM_seq` 只能把两台机器在
   **带相位标签的格局**上串联（`tag1`），且**没有**"这台机器在 `start w` 上输出
   编码后的字 `encode (f w)`"这样的输出接口。因此本文件把"`f` 可在框架内模拟"
   作为显式假设 `Simulates C f` 携带：`P_closed_under_decode`、
   `P_CBTM_invariant_under_pad`、`P_invariant_under_pad` 都是**条件形式**。
   作为补偿，第 3 级机检了该接口的代数性质：对恒等封闭（`simulates_id`）、
   对复合封闭（`simulates_comp`），且两个方向的接口一起给出双向不变性
   （`invariant_of_simulates`）。更进一步，第 4 级末节**机检反例**说明：对框架的
   两个 P 类，这个接口不仅"没做"，而是**不可满足**（`not_simulates_*`、
   `padding_invariance_fails_in_framework`）；原因是输入映射 `start` 有损，
   而不是 padding 本身的性质（见第 6 条）。
2. **`Transducer` 不证明"计算"。** 按任务规范，`Transducer.hcorrect` 取 `True`
   （"输出正确性以显式假设携带"）。因此 `padBit_transducer` / `unpadBit_transducer`
   的构造只说明"附带的机器在所有输入上都有常数多项式时间界"，**不**说明它真的把
   `w` 变成 `padBit w`。原因：`Decision.encode` 有损（`encode [] = encode [false]`），
   机器无法从带上恢复输入长度，"输出正确"在现有编码接口下无法表述。真正携带
   "padding 可译"内容的是显式假设 `Simulates`。
3. **"桥不成立"的机检形式是"不来 token、不分叉"。** 本文件证明：对**任何**机器，
   从 padding 后输入出发的整条运行全零虚部、因此全程确定
   （`padding_not_a_bridge`）。这是对"padding 能成为 α→Boolean 桥"设想的直接否定
   ——桥要传递分支结构，而 padding 后不存在任何分支。但本文件没有、也不能在现有
   公理下证明"α 无法经任何其它方式转成 Boolean"这类全局不可能性。
4. **与 `QC.Padding` 的对照。** 那里 padding 用 `false`（`QC.Padding.pad`，每 bit
   后跟一个 padding `0`），此处按任务用 `true`。两者虚部都为 `false`；`re` 槽取 0
   还是 1 与 token 性无关，这正是第 2 级"α 是 `im` 槽，不是 `re` 值"的内容。
5. **不使用 `sorry`/`admit`/自造 axiom/`native_decide`**；文件末 `#print axioms`
   审计。绝大多数定理只用 Lean 核心公理（`propext`、`Quot.sound`）；第 4 级
   "分离是编码相关的产物"与末节反例链（`decidesLang_start_invariant` 起）用
   `classical` 做真假情形区分，故额外引入核心公理 `Classical.choice`。
6. **框架的两个 P 类不满足 padding 不变性（机检反例，重要）。** 框架的 P 类只认
   `start` 的等价类：任何 `DecidesLang` 判定的语言必对 `start` 不变
   （`decidesLang_start_invariant`）。由于 `encode` 有损，`start` 的等价类严粗于
   字相等（`start [] = start [false]`、`start [true] = start [true, false]`），
   而 padding 的拉回未必保持该不变性：`bitD 0 ∘ unpadBit` 在等价的 `[true]` 与
   `[true, false]` 上取值不同（`unpadBit_singleton_true`：前者解码为 `[]`；
   `unpadBit_true_false`：后者解码为 `[true]`），故它不在任一 P 类中
   （`not_InP_CBTM_unpadBit_bitD`、`not_InPUniform_unpadBit_bitD`），
   `padBit` 方向同理（`not_InP_CBTM_padBit_bitD`、`not_InPUniform_padBit_bitD`）。
   因此第 3 级的条件形式在框架内是空的，第 4 级"padding 不能分离"只能表述为
   **关于预期模型的条件命题**。本文件没有构造"真实的、单射输入编码下的 P 类"，
   也没有模拟层；这是本任务最重要的卡点，且它是编码层的缺陷、不是 padding 的缺陷。

## 实现说明

* 依赖：`QC.Decision`（`Word`、`bitSym`、`blank`、`encode`、`start`、`InP_CBTM`、
  `encode_im_false`、`canon_start` 等）、`QC.PTime`（`InPUniform`）、
  `QC.CBTMPoly`（`IsPolynomial`、`TimeBoundedFrom`、`haltMachine`）、
  `QC.KappaCompose`（机器串联接口，文档引用）、`QC.KappaMeta`（编码相关性的抽象
  元定理）。
* 技术细节：`Word` 是 `List Bool` 的 `def`，Lean 的类型类搜索不会自动展开它，
  故 `padBit_all_classical` 用底层的 `List.Mem` 陈述（而非 `∈` 记号依赖的
  `Membership` 实例）；其余涉及列表的引理一律用 `getD`/`List.get` 陈述，
  避免类型类展开问题。
* 只依赖 Lean 核心库与 Mathlib 的既有模块，不引入新公理。
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedVariables false

namespace QC
namespace PadBridge

open Decision

/-! ## 第 1 级：隔位 padding 与解 padding -/

/-- **隔位 padding**：每一位原比特后插入一个 `true` 位。

即 `padBit [b₀, b₁, …] = [b₀, true, b₁, true, …]`：偶数位放原比特、奇数位放
常数 `true`。 -/
def padBit : Word → Word := fun w => w.flatMap (fun b => [b, true])

/-- **隔位解 padding**：取偶数位（0 号、2 号、…）恢复原比特。

`unpadBit (padBit w) = w`（`unpadBit_padBit`），故 `padBit` 单射
（`padBit_injective`）。 -/
def unpadBit : Word → Word :=
  fun w => (List.range (w.length / 2)).map (fun i => w.getD (2 * i) false)

/-- `padBit [] = []`。 -/
@[simp] theorem padBit_nil : padBit [] = [] := rfl

/-- `padBit` 作用在 `cons` 上：`padBit (b :: t) = b :: true :: padBit t`。 -/
@[simp] theorem padBit_cons (b : Bool) (t : Word) :
    padBit (b :: t) = b :: true :: padBit t := by
  simp [padBit]

/-- **长度**：`(padBit w).length = 2 * w.length`。 -/
theorem padBit_length (w : Word) : (padBit w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b t ih =>
      rw [padBit_cons]
      simp only [List.length_cons, ih]
      omega

/-- 解 padding 的长度：`(unpadBit w).length = w.length / 2`。 -/
theorem unpadBit_length (w : Word) : (unpadBit w).length = w.length / 2 := by
  simp [unpadBit]

/-- 在界内时 `getD` 就是 `List.get`。 -/
theorem Word_getD_eq_getElem (w : Word) {i : Nat} (h : i < w.length) :
    w.getD i false = w.get ⟨i, h⟩ :=
  (List.getElem_eq_getD (l := w) (i := i) (h := h) false).symm

/-- 越界时 `getD` 取默认值 `false`。 -/
theorem Word_getD_of_length_le (w : Word) {i : Nat} (h : w.length ≤ i) :
    w.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := w) (i := i) h]
  rfl

/-- **偶位提取**：`padBit w` 的 `2i` 号位就是 `w` 的 `i` 号位。 -/
theorem padBit_getD_even (w : Word) (i : Nat) :
    (padBit w).getD (2 * i) false = w.getD i false := by
  induction w generalizing i with
  | nil => rfl
  | cons b t ih =>
      rw [padBit_cons]
      cases i with
      | zero => rfl
      | succ j =>
          have h2 : 2 * (j + 1) = 2 * j + 2 := by omega
          rw [h2]
          show (b :: true :: padBit t).getD ((2 * j + 1) + 1) false =
            (b :: t).getD (j + 1) false
          rw [List.getD_cons_succ, List.getD_cons_succ]
          exact ih j

/-- **`unpadBit` 是 `padBit` 的左逆**：`unpadBit (padBit w) = w`。 -/
theorem unpadBit_padBit (w : Word) : unpadBit (padBit w) = w := by
  unfold unpadBit
  rw [padBit_length]
  rw [Nat.mul_div_cancel_left w.length (by decide : 0 < 2)]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [padBit_getD_even]
    exact Word_getD_eq_getElem (w := w) (i := i) h2

/-- **`padBit` 是单射**（编码无损）：由左逆 `unpadBit` 直接得到。 -/
theorem padBit_injective : Function.Injective padBit := by
  intro w w' h
  rw [← unpadBit_padBit w, h, unpadBit_padBit w']

/-- `padBit` 不把非空字映成空字。 -/
theorem padBit_ne_nil {w : Word} (h : w ≠ []) : padBit w ≠ [] := by
  intro hpad
  have hlen : (padBit w).length = 0 := by rw [hpad]; rfl
  rw [padBit_length] at hlen
  exact h (List.eq_nil_of_length_eq_zero (by omega))

/-! ## 第 2 级：比特 1 ≠ α 标记（padding 不引入 token） -/

/-- **比特 `1` 不是 token**：`bitSym true = ⟨1, false⟩`，虚部（α/token 槽）仍是
`false`。 -/
theorem bit_one_im_false : (bitSym true).im = false := rfl

/-- 比特 `1` 不满足 token 条件（`im = true` 不成立）。 -/
theorem bit_one_not_token : ¬ ((bitSym true).im = true) := by
  rw [bit_one_im_false]
  exact Bool.false_ne_true

/-- 比特 `1` 的实部是 `1`：padding 用的 `true` 只占据**实部**槽。 -/
theorem bit_one_re : (bitSym true).re = 1 := rfl

/-- `bitSym true` 就是符号 `⟨1, false⟩`。 -/
theorem bitSym_one_eq : bitSym true = (⟨1, false⟩ : Symbol) := rfl

/-- **真正的 token 符号 `⟨1, true⟩` 与 `bitSym true` 不同**：α 标记在 `im` 槽，
不在 `re` 槽。 -/
theorem token_ne_bit_one : (⟨1, true⟩ : Symbol) ≠ bitSym true := by
  intro h
  have him : (true : Bool) = false := congrArg Symbol.im h
  exact Bool.false_ne_true him.symm

/-- `bitSym` 是单射（实部 0/1 区分两个比特）。 -/
theorem bitSym_injective : Function.Injective bitSym := by
  intro a b h
  have hre : (if a then (1 : Q) else 0) = (if b then (1 : Q) else 0) :=
    congrArg Symbol.re h
  cases a <;> cases b <;> first | rfl | exact absurd hre (by decide)

/-- **`padBit w` 的每一位都是布尔值**（平凡：`Bool` 只有两个值）。

配合 `encode_padBit_eq_bitSym`，这说明 padding 后的带**只由位符号构成**，没有 token。
（用 `List.Mem` 显式陈述：`Word` 是 `List Bool` 的 `def`，`∈` 记号依赖的类型类搜索
不会自动展开它，故这里直接写底层的列表成员关系。） -/
theorem padBit_all_classical (w : Word) :
    ∀ b : Bool, List.Mem b (padBit w) → b = true ∨ b = false := by
  intro b _
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **`encode` 的每个格位都是某个位符号 `bitSym b`**：

由 `Decision.encode` 的定义（界内取 `bitSym`、界外取 `blank = bitSym false`）直接得到。
这是"`encode` 不产生 token"的逐格形式。 -/
theorem encode_eq_bitSym_getD (w : Word) (n : Nat) :
    encode w n = bitSym (w.getD n false) := by
  show (if h : n < w.length then bitSym (w.get ⟨n, h⟩) else blank) =
    bitSym (w.getD n false)
  by_cases h : n < w.length
  · rw [dif_pos h, Word_getD_eq_getElem (w := w) (i := n) h]
  · have hge : w.length ≤ n := Nat.le_of_not_lt h
    rw [dif_neg h, Word_getD_of_length_le (w := w) (i := n) hge]
    rfl

/-- padding 后的带逐格都是位符号。 -/
theorem encode_padBit_eq_bitSym (w : Word) (n : Nat) :
    encode (padBit w) n = bitSym ((padBit w).getD n false) :=
  encode_eq_bitSym_getD (padBit w) n

/-- **关键（第 2 级）：padding 没有引入任何 token。**

`encode (padBit w)` 的每个格位的虚部都是 `false`——即使 padding 位是 `1`（`re = 1`），
它的 `im` 槽仍是 `false`。这就是"α 是 `im` 槽，不是 `re` 值"的机检内容。 -/
theorem encode_padBit_im_false (w : Word) (n : Nat) :
    (encode (padBit w) n).im = false :=
  encode_im_false (padBit w) n

/-- padding 后的带在任何格位都不是 token。 -/
theorem encode_padBit_not_token (w : Word) (n : Nat) :
    ¬ ((encode (padBit w) n).im = true) := by
  rw [encode_padBit_im_false w n]
  exact Bool.false_ne_true

/-! ### padding 后的编码是**无损**的（对照 `Decision.encode` 的有损性） -/

/-- padding 后 0 号格位是原字 0 号位的位符号。 -/
theorem encode_padBit_zero (b : Bool) (t : Word) :
    encode (padBit (b :: t)) 0 = bitSym b := by
  rw [padBit_cons, encode_eq_bitSym_getD]
  rfl

/-- **非空字在 padding 后有可检测标记**：1 号格位恒为 `bitSym true = ⟨1, false⟩`。 -/
theorem encode_padBit_one (b : Bool) (t : Word) :
    encode (padBit (b :: t)) 1 = bitSym true := by
  rw [padBit_cons, encode_eq_bitSym_getD]
  rfl

/-- 空字在 padding 后 1 号格位是空白。 -/
theorem encode_padBit_nil_one : encode (padBit ([] : Word)) 1 = blank := by
  rw [padBit_nil]
  exact encode_blank_after [] 1 (by simp)

/-- 编码在开头两个格位上"平移"：`encode (b :: b' :: l) (n+2) = encode l n`。 -/
theorem encode_cons_cons (b b' : Bool) (l : Word) (n : Nat) :
    encode (b :: b' :: l) (n + 2) = encode l n := by
  rw [encode_eq_bitSym_getD, encode_eq_bitSym_getD]
  rfl

/-- padding 编码的平移：`encode (padBit (b :: t)) (n+2) = encode (padBit t) n`。 -/
theorem encode_padBit_succ (b : Bool) (t : Word) (n : Nat) :
    encode (padBit (b :: t)) (n + 2) = encode (padBit t) n := by
  rw [padBit_cons, encode_cons_cons]

/-- padding 后的带：把字 `w` 送到带 `encode (padBit w)`。 -/
noncomputable def encodePadBit (w : Word) : Tape := encode (padBit w)

/-- **`encode ∘ padBit` 是单射**：padding 修复了 `Decision.encode` 的有损性。

证明：`encode` 在开头两格上只依赖 `b` 与 `true`（`encode_padBit_zero`、
`encode_padBit_one`），故非空性可检测；剩下的部分按 `encode_padBit_succ` 平移，
用归纳假设恢复尾串。 -/
theorem encode_padBit_injective : Function.Injective encodePadBit := by
  intro w
  induction w with
  | nil =>
      intro v hv
      cases v with
      | nil => rfl
      | cons b t =>
          have h0 : encodePadBit ([] : Word) 1 = blank := encode_padBit_nil_one
          have h1 : encodePadBit (b :: t) 1 = bitSym true := encode_padBit_one b t
          have hc := congrFun hv 1
          rw [h0, h1] at hc
          have hre : (0 : Q) = 1 := congrArg Symbol.re hc
          exact absurd hre (by decide)
  | cons b t ih =>
      intro v hv
      cases v with
      | nil =>
          have h0 : encodePadBit ([] : Word) 1 = blank := encode_padBit_nil_one
          have h1 : encodePadBit (b :: t) 1 = bitSym true := encode_padBit_one b t
          have hc := congrFun hv 1
          rw [h1, h0] at hc
          have hre : (1 : Q) = 0 := congrArg Symbol.re hc
          exact absurd hre (by decide)
      | cons b' t' =>
          have hb : b = b' := by
            have h1 : encodePadBit (b :: t) 0 = bitSym b := encode_padBit_zero b t
            have h2 : encodePadBit (b' :: t') 0 = bitSym b' :=
              encode_padBit_zero b' t'
            have hc := congrFun hv 0
            rw [h1, h2] at hc
            exact bitSym_injective hc
          have hpad : encodePadBit t = encodePadBit t' := by
            funext n
            have hc := congrFun hv (n + 2)
            change encode (padBit (b :: t)) (n + 2) =
              encode (padBit (b' :: t')) (n + 2) at hc
            rw [encode_padBit_succ b t n, encode_padBit_succ b' t' n] at hc
            exact hc
          have ht : t = t' := ih hpad
          rw [hb, ht]

/-! ### 机器层：padding 后任何机器全程确定、永不分叉（"桥不成立"） -/

/-- padding 后输入的初始带整条全经典。 -/
theorem padBit_start_noImag (w : Word) : NoImag (start (padBit w)).tape :=
  start_noImag (padBit w)

/-- 从 padding 后输入出发的任何可达格局，整条带仍全经典。 -/
theorem padBit_reach_noImag (M : Machine) (w : Word) {c : Config}
    (hr : Reach M.next (start (padBit w)) c) : NoImag c.tape :=
  reach_noImag_start M (padBit w) hr

/-- 从 padding 后输入出发的任何可达格局，读到的符号虚部为 `false`。 -/
theorem padBit_reach_read_im_false (M : Machine) (w : Word) {c : Config}
    (hr : Reach M.next (start (padBit w)) c) : (Read c).im = false :=
  padBit_reach_noImag M w hr c.head

/-- **padding 后任何机器都是确定性的**（不依赖任何假设，直接由投影约束得到）。 -/
theorem padBit_deterministicFrom (M : Machine) (w : Word) :
    CBTMPoly.DeterministicFrom M (start (padBit w)) :=
  deterministicFrom_start M (padBit w)

/-- **padding 后任何机器的相对 κ 界为 0**。 -/
theorem padBit_canon_zero (M : Machine) (w : Word) :
    KappaCanon.Canon M (start (padBit w)) 0 :=
  canon_start M (padBit w)

/-- **padding 后没有任何分支步**：从 padding 后输入出发的可达格局都只有一个后继。 -/
theorem padBit_no_branch (M : Machine) (w : Word) {c : Config}
    (hr : Reach M.next (start (padBit w)) c) :
    ¬ ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂ :=
  M.no_branch_of_classical c (padBit_reach_noImag M w hr)

/-- **总结（第 2 级，"padding 不是桥"的机检形式）**：对**任何**机器 `M` 与任何字
`w`，从 `start (padBit w)` 出发：

* 初始带全经典（`NoImag`）；
* 每个可达格局读到的虚部为 `false`（α/token 从未出现）；
* 因此没有任何可达分支步——padding 无法把 α 的分支结构带给经典层。 -/
theorem padding_not_a_bridge (M : Machine) (w : Word) :
    NoImag (start (padBit w)).tape ∧
      (∀ c : Config, Reach M.next (start (padBit w)) c → (Read c).im = false) ∧
        ¬ ∃ c : Config, Reach M.next (start (padBit w)) c ∧
          ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂ := by
  refine ⟨padBit_start_noImag w, fun c hr => padBit_reach_read_im_false M w hr, ?_⟩
  rintro ⟨c, hr, hb⟩
  exact padBit_no_branch M w hr hb

/-! ## 第 3 级：P 在编码下的不变性（条件形式） -/

/-- **`Transducer`（任务规范的结构）**：把字 `w` 送到字 `f w` 的"可译"接口。

字段说明：

* `f`：字映射；`M`：附带机器；`poly`：多项式时间界；`isPoly`：`poly` 是多项式；
* `htime`：`M` 从**每个**输入格局 `start w` 出发都在 `poly w.length` 步内停机；
* `hcorrect`：按任务规范取 `True`——**输出正确性**（`M` 在 `start w` 上产生
  `encode (f w)`）**未**形式化，作为显式假设在文档中携带（见文件头诚实标注 2）。

**重要**：`hcorrect := True` 意味着这个结构**不**证明"`M` 计算 `f`"；它只证明
"附带的机器是多项式时间的"。真正携带"可译"内容的是 `Simulates` 接口。 -/
structure Transducer where
  /-- 字映射 -/
  f : Word → Word
  /-- 附带机器（多项式时间） -/
  M : Machine
  /-- 多项式时间界 -/
  poly : Nat → Nat
  /-- `poly` 是多项式 -/
  isPoly : CBTMPoly.IsPolynomial poly
  /-- 从每个输入 `start w` 出发，`M` 在 `poly w.length` 步内停机 -/
  htime : ∀ w : Word, CBTMPoly.TimeBoundedFrom M (start w) (poly w.length)
  /-- 输出正确性：按任务规范以 `True` 携带（显式假设；见结构文档与文件头） -/
  hcorrect : ∀ w : Word, True

/-- 任意字映射都可装配成 `Transducer`（附带机器取 `haltMachine`、时间界取常数
`0`）。这是 `hcorrect := True` 的直接推论：结构不约束计算内容。 -/
def transducerOfFun (f : Word → Word) : Transducer where
  f := f
  M := CBTMPoly.haltMachine
  poly := fun _ => 0
  isPoly := CBTMPoly.isPolynomial_const 0
  htime := fun w =>
    CBTMPoly.haltMachine_timeBounded_of_read_false (start_read_im_false w)
  hcorrect := fun _ => trivial

/-- `padBit` 是 `Transducer`（构造性给出；输出正确性按规范以显式假设携带）。 -/
def padBit_transducer : Transducer := transducerOfFun padBit

/-- `unpadBit` 是 `Transducer`（构造性给出；输出正确性按规范以显式假设携带）。 -/
def unpadBit_transducer : Transducer := transducerOfFun unpadBit

/-- 存在 `Transducer` 其字映射为 `padBit`。 -/
theorem padBit_is_transducer : ∃ T : Transducer, T.f = padBit :=
  ⟨padBit_transducer, rfl⟩

/-- 存在 `Transducer` 其字映射为 `unpadBit`。 -/
theorem unpadBit_is_transducer : ∃ T : Transducer, T.f = unpadBit :=
  ⟨unpadBit_transducer, rfl⟩

/-- **`Simulates C f`：本框架缺失的机器层模拟接口**。

表示："对语言类 `C`，前复合 `L ↦ L ∘ f` 保持成员性"——即存在一台机器把输入
`w` 译成 `f w` 并接上 `C` 的判定机。`QC.KappaCompose.P_CBTM_seq` 只能把机器在
**相位标签格局**上串联、没有"输出 = `encode (f w)`"的接口，所以本文件把该接口
作为显式假设携带（见文件头诚实标注 1）。 -/
def Simulates (C : (Word → Prop) → Prop) (f : Word → Word) : Prop :=
  ∀ L : Word → Prop, C L → C (fun w => L (f w))

/-- 恒等映射总是可模拟（不需要任何机器）。 -/
theorem simulates_id (C : (Word → Prop) → Prop) : Simulates C id := by
  intro L hL
  simpa using hL

/-- **模拟接口对复合封闭**：若 `f`、`g` 可模拟，则 `f ∘ g` 可模拟。 -/
theorem simulates_comp {C : (Word → Prop) → Prop} {f g : Word → Word}
    (hf : Simulates C f) (hg : Simulates C g) : Simulates C (f ∘ g) := by
  intro L hL
  have h1 : C (fun w => L (f w)) := hf L hL
  have h2 : C (fun w => (fun v => L (f v)) (g w)) := hg (fun v => L (f v)) h1
  simpa [Function.comp] using h2

/-- **双向不变性（抽象形式）**：若 `C` 对逐点等价的语言可替换（`hext`），且
`f`、`g` 都可模拟、`g ∘ f = id`，则 `C L ↔ C (L ∘ g)`。

两个方向各用一半：`→` 用 `g` 的模拟；`←` 用 `f` 的模拟把 `L ∘ g` 拉回
`L ∘ g ∘ f`，而 `g ∘ f = id`，再用 `hext`。 -/
theorem invariant_of_simulates {C : (Word → Prop) → Prop}
    (hext : ∀ (L L' : Word → Prop), (∀ w : Word, L w ↔ L' w) → (C L ↔ C L'))
    {f g : Word → Word} (hf : Simulates C f) (hg : Simulates C g)
    (hgf : ∀ w : Word, g (f w) = w) (L : Word → Prop) :
    C L ↔ C (fun w => L (g w)) := by
  constructor
  · intro hL
    exact hg L hL
  · intro hLg
    have h1 : C (fun w => (fun v => L (g v)) (f w)) :=
      hf (fun v => L (g v)) hLg
    have hpt : ∀ w : Word, (fun w => L (g (f w))) w ↔ L w := by
      intro w
      show L (g (f w)) ↔ L w
      rw [hgf w]
    exact (hext (fun w => L (g (f w))) L hpt).mp h1

/-- **`P_closed_under_decode`（条件形式）**：若 `decode` 是 `Transducer` 且其字映射
可模拟（`Simulates Decision.InP_CBTM decode.f`），则
`L ∈ P_CBTM ⟹ L ∘ decode.f ∈ P_CBTM`。

**条件形式的说明**：见文件头诚实标注 1——框架没有"把译码机接到判定机前面"的
机器层串联/输出接口，故模拟接口是显式假设。 -/
theorem P_closed_under_decode (T : Transducer)
    (hsim : Simulates Decision.InP_CBTM T.f)
    {L : Word → Prop} (hL : Decision.InP_CBTM L) :
    Decision.InP_CBTM (fun w => L (T.f w)) :=
  hsim L hL

/-- **P 成员性在 padding 下双向不变（弱定义 `InP_CBTM`，条件形式）**。

假设 `padBit` 与 `unpadBit` 都可模拟（显式接口）；由于
`unpadBit (padBit w) = w`（`unpadBit_padBit`），两个方向的模拟接口给出
`InP_CBTM L ↔ InP_CBTM (fun w => L (unpadBit w))`。 -/
theorem P_CBTM_invariant_under_pad
    (hpad : Simulates Decision.InP_CBTM padBit)
    (hunpad : Simulates Decision.InP_CBTM unpadBit)
    (L : Word → Prop) :
    Decision.InP_CBTM L ↔ Decision.InP_CBTM (fun w => L (unpadBit w)) :=
  invariant_of_simulates
    (fun _ _ h => Decision.InP_CBTM_congr_iff h) hpad hunpad unpadBit_padBit L

/-- **P 成员性在 padding 下双向不变（统一定义 `InPUniform`，条件形式）**：
`InPUniform L ↔ InPUniform (fun w => L (unpadBit w))`。

**注**：该条件对框架的 `InPUniform` 实际不可满足
（`not_simulates_unpadBit_Uniform`、`not_simulates_padBit_Uniform`），
见第 4 级末节的诚实标注。 -/
theorem P_invariant_under_pad
    (hpad : Simulates PTime.InPUniform padBit)
    (hunpad : Simulates PTime.InPUniform unpadBit)
    (L : Word → Prop) :
    PTime.InPUniform L ↔ PTime.InPUniform (fun w => L (unpadBit w)) :=
  invariant_of_simulates
    (fun _ _ h => PTime.InPUniform_congr_iff h) hpad hunpad unpadBit_padBit L

/-! ### 语言层的 padding 拉回（`padLang`）与编码忠实性 -/

/-- **语言的 padding 拉回**："padding 后的语言" `padLang L := fun w => L (unpadBit w)`。

对 `w = padBit v` 有 `padLang L (padBit v) = L v`（`padLang_padBit`）。 -/
def padLang (L : Word → Prop) : Word → Prop := fun w => L (unpadBit w)

/-- padding 拉回的逆方向：`unpadLang L := fun w => L (padBit w)`。 -/
def unpadLang (L : Word → Prop) : Word → Prop := fun w => L (padBit w)

/-- `padLang` 的定义展开。 -/
theorem padLang_def (L : Word → Prop) : padLang L = fun w => L (unpadBit w) := rfl

/-- `unpadLang` 的定义展开。 -/
theorem unpadLang_def (L : Word → Prop) : unpadLang L = fun w => L (padBit w) := rfl

/-- `unpadLang` 是 `padLang` 的左逆：padding 在语言层无损。 -/
theorem unpadLang_padLang (L : Word → Prop) : unpadLang (padLang L) = L := by
  funext w
  simp [unpadLang, padLang, unpadBit_padBit]

/-- 对 padding 后的字，`padLang L` 还原为 `L`。 -/
theorem padLang_padBit (L : Word → Prop) (w : Word) :
    padLang L (padBit w) ↔ L w := by
  show L (unpadBit (padBit w)) ↔ L w
  rw [unpadBit_padBit]

/-- **`padLang` 是单射**：padding 在**语言层**也是忠实编码，不塌缩不同语言。 -/
theorem padLang_injective : Function.Injective padLang := by
  intro L₁ L₂ h
  funext w
  have h' := congrFun h (padBit w)
  simpa [padLang, unpadBit_padBit] using h'

/-! ## 第 4 级：结论——padding 不能分离 -/

/-- **隔位 padding 是多项式时间双射（编码意义下）**：

* `padBit` 单射、`unpadBit` 是左逆（双向可译）；
* `padBit`、`unpadBit` 都是 `Transducer`（附带机器多项式时间）。

注：`Transducer` 的"多项式"部分由 `isPoly` 机检；"计算正确"部分按规范以显式假设
携带（见文件头诚实标注 2）。 -/
theorem padBit_is_poly_bijection :
    Function.Injective padBit ∧
      (∀ w : Word, unpadBit (padBit w) = w) ∧
        (∃ T : Transducer, T.f = padBit ∧ CBTMPoly.IsPolynomial T.poly) ∧
          (∃ T : Transducer, T.f = unpadBit ∧ CBTMPoly.IsPolynomial T.poly) :=
  ⟨padBit_injective, unpadBit_padBit,
    ⟨padBit_transducer, rfl, padBit_transducer.isPoly⟩,
    ⟨unpadBit_transducer, rfl, unpadBit_transducer.isPoly⟩⟩

/-- **`padding_cannot_separate`（字面形式）**：若 `L` 与它的 padding 版本
`fun w => L (unpadBit w)` 的 P 成员性等价，则 padding **不能**使某语言在
`∈ P` / `∉ P` 之间移动——不存在 `L` 使 `L` 在 P 中而 `L ∘ unpadBit` 不在，
也不存在反方向的分离。 -/
theorem padding_cannot_separate_of_invariance
    (hinv : ∀ L : Word → Prop,
      Decision.InP_CBTM L ↔ Decision.InP_CBTM (fun w => L (unpadBit w))) :
    ¬ ∃ L : Word → Prop,
      (Decision.InP_CBTM L ∧ ¬ Decision.InP_CBTM (fun w => L (unpadBit w))) ∨
        (Decision.InP_CBTM (fun w => L (unpadBit w)) ∧ ¬ Decision.InP_CBTM L) := by
  rintro ⟨L, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact h2 ((hinv L).mp h1)
  · exact h2 ((hinv L).mpr h1)

/-- **`padding_cannot_separate`（条件形式的结论定理）**：一旦给出 `padBit` /
`unpadBit` 的模拟接口（第 3 级），padding 就不能使任何语言在 P 成员性上分离。

**注**：该条件对框架的两个 P 类实际不可满足（`not_simulates_*`）；结论仍是关于
预期 P 模型的正确条件陈述，见第 4 级末节的诚实标注。 -/
theorem padding_cannot_separate
    (hpad : Simulates Decision.InP_CBTM padBit)
    (hunpad : Simulates Decision.InP_CBTM unpadBit) :
    ¬ ∃ L : Word → Prop,
      (Decision.InP_CBTM L ∧ ¬ Decision.InP_CBTM (fun w => L (unpadBit w))) ∨
        (Decision.InP_CBTM (fun w => L (unpadBit w)) ∧ ¬ Decision.InP_CBTM L) :=
  padding_cannot_separate_of_invariance
    (fun L => P_CBTM_invariant_under_pad hpad hunpad L)

/-- padding 不能把语言**推出** P。 -/
theorem padding_cannot_push_out
    (hpad : Simulates Decision.InP_CBTM padBit)
    (hunpad : Simulates Decision.InP_CBTM unpadBit) :
    ¬ ∃ L : Word → Prop,
      Decision.InP_CBTM L ∧ ¬ Decision.InP_CBTM (fun w => L (unpadBit w)) := by
  rintro ⟨L, h1, h2⟩
  exact h2 ((P_CBTM_invariant_under_pad hpad hunpad L).mp h1)

/-- padding 不能把语言**拉进** P。 -/
theorem padding_cannot_pull_in
    (hpad : Simulates Decision.InP_CBTM padBit)
    (hunpad : Simulates Decision.InP_CBTM unpadBit) :
    ¬ ∃ L : Word → Prop,
      Decision.InP_CBTM (fun w => L (unpadBit w)) ∧ ¬ Decision.InP_CBTM L := by
  rintro ⟨L, h1, h2⟩
  exact h2 ((P_CBTM_invariant_under_pad hpad hunpad L).mpr h1)

/-! ### 元定理：padding 的"分离"是编码相关的产物（对照 `QC.KappaMeta`） -/

/-- **若 padding 真的改变了 P 成员性，那个改变是"表示层的产物"而非语言层的分离。**

把 `QC.KappaMeta.no_equiv_of_encoding_dependent` 实例化到"同一抽象语言的两种表示"：

* 编码类型 `Bool`：`false` = 未 padding 表示，`true` = padding 表示；
* `lift : Bool → (Word → Prop)` 常值 `L`——两种表示承载**同一个**抽象语言；
* `Q b`：该表示下的 P 成员性；
* `Pabs`：只依赖抽象语言 `L` 的编码无关性质。

`Q` 在两种表示上取值不同（`hsep`），故由抽象元定理，`Q` 不可能等于任何
`Pabs ∘ lift`——即"padding 后的 P 成员性"不是语言的抽象性质。 -/
theorem padding_separation_is_encoding_artifact
    (L : Word → Prop)
    (hsep : ¬ (Decision.InP_CBTM L ↔ Decision.InP_CBTM (padLang L)))
    (Pabs : (Word → Prop) → Prop) :
    ¬ ∀ b : Bool,
      (if b then Decision.InP_CBTM (padLang L) else Decision.InP_CBTM L) ↔ Pabs L := by
  classical
  have hboth : ¬ (Decision.InP_CBTM L ∧ Decision.InP_CBTM (padLang L)) := by
    rintro ⟨h1, h2⟩
    exact hsep ⟨fun _ => h2, fun _ => h1⟩
  have hsome : Decision.InP_CBTM L ∨ Decision.InP_CBTM (padLang L) := by
    by_cases h : Decision.InP_CBTM L
    · exact Or.inl h
    · by_cases h' : Decision.InP_CBTM (padLang L)
      · exact Or.inr h'
      · exact absurd ⟨fun hL => absurd hL h, fun hpad => absurd hpad h'⟩ hsep
  rcases hsome with hL | hPad
  · have hPadFalse : ¬ Decision.InP_CBTM (padLang L) := fun h => hboth ⟨hL, h⟩
    refine KappaMeta.no_equiv_of_encoding_dependent
      (Enc := Bool) (Prob := Word → Prop)
      (lift := fun _ => L) (Pabs := Pabs)
      (Q := fun b : Bool =>
        if b then Decision.InP_CBTM (padLang L) else Decision.InP_CBTM L)
      (e₁ := false) (e₂ := true) rfl ?_ ?_
    · simpa using hL
    · intro h
      exact hPadFalse (by simpa using h)
  · have hLFalse : ¬ Decision.InP_CBTM L := fun h => hboth ⟨h, hPad⟩
    refine KappaMeta.no_equiv_of_encoding_dependent
      (Enc := Bool) (Prob := Word → Prop)
      (lift := fun _ => L) (Pabs := Pabs)
      (Q := fun b : Bool =>
        if b then Decision.InP_CBTM (padLang L) else Decision.InP_CBTM L)
      (e₁ := true) (e₂ := false) rfl ?_ ?_
    · simpa using hPad
    · intro h
      exact hLFalse (by simpa using h)

/-- **padding 版本"编码相关谓词不能等价于编码无关谓词"**（与
`QC.KappaMeta.kappa_lower_bound_cannot_imply_P_membership` 同形）：

不存在编码无关的命题 `c` 等价于"按表示取值的 padding P 成员性"。即：padding 若
改变了 P 成员性，那个改变**不能**被表述为任何固定的、与表示无关的命题。 -/
theorem padding_membership_not_encoding_independent
    (L : Word → Prop)
    (hsep : ¬ (Decision.InP_CBTM L ↔ Decision.InP_CBTM (padLang L))) :
    ¬ ∃ c : Prop,
      ∀ b : Bool,
        (if b then Decision.InP_CBTM (padLang L) else Decision.InP_CBTM L) ↔ c := by
  rintro ⟨c, hc⟩
  exact padding_separation_is_encoding_artifact L hsep (fun _ => c) (fun b => hc b)

/-- **引用 `QC.KappaMeta.kappa_lower_bound_cannot_imply_P_membership`**（机检包装）：
不存在编码无关的命题等价于编码相对的 κ 下界谓词 `KLB`。这是第 4 级元定理的
原型：**编码相关的谓词不可能等于编码无关的性质**。padding 的情形
（`padding_membership_not_encoding_independent`）是同一逻辑形状的实例化。 -/
theorem kappa_meta_citation :
    ¬ ∃ c : Prop, ∀ e : KappaEncoding.Encoding, KappaMeta.KLB e ↔ c :=
  KappaMeta.kappa_lower_bound_cannot_imply_P_membership

/-- **总判断（机检的分级结论）**：隔位 padding

1. 是忠实编码：`padBit` 单射、`unpadBit` 左逆、`encode ∘ padBit` 单射；
2. 不引入 token：`encode (padBit w)` 全零虚部；
3. 不产生分支：任何机器从 padding 后输入出发都不分叉。

（P 层的内容见 `padding_cannot_separate`（条件形式）与第 4 级末节的框架内反例
`padding_invariance_fails_in_framework`。） -/
theorem padding_verdict :
    Function.Injective padBit ∧
      (∀ w : Word, unpadBit (padBit w) = w) ∧
        Function.Injective encodePadBit ∧
          (∀ (w : Word) (n : Nat), (encode (padBit w) n).im = false) ∧
            (∀ (M : Machine) (w : Word),
              ¬ ∃ c : Config, Reach M.next (start (padBit w)) c ∧
                ∃ c₁ c₂ : Config, M.next c c₁ ∧ M.next c c₂ ∧ c₁ ≠ c₂) :=
  ⟨padBit_injective, unpadBit_padBit, encode_padBit_injective,
    fun w n => encode_padBit_im_false w n,
    fun M w => (padding_not_a_bridge M w).2.2⟩

/-! ### 诚实标注（机检反例）：框架 P 类**不**在 padding 下不变

第 3 级的 `P_CBTM_invariant_under_pad` / `P_invariant_under_pad` 把"机器层模拟接口"
作为显式假设 `Simulates` 携带。本节机检一个更强（也更不客气）的事实：**对该框架的
两个 P 类，这个接口根本不可满足**——`Decision.InP_CBTM` 与 `PTime.InPUniform` 都
不是 padding 不变的。原因不在 padding，而在输入映射本身：

* `Decision.start`（即 `encode`）**有损**：`start [] = start [false]`
  （`Decision.start_nil_eq_start_false`）、`start [true] = start [true, false]`
  （`start_true_eq_start_true_false`）；
* 因此被机器判定的语言必须对 `start` 的等价类不变（`decidesLang_start_invariant`）；
* 但 padding 的拉回可以破坏这个不变性：`bitD 0 ∘ unpadBit` 在 `start` 等价的
  `[true]` 与 `[true, false]` 上取值不同（`not_InP_CBTM_unpadBit_bitD`）。

**结论（如实说明）**：在**当前框架**里，"padding 是多项式时间双射 ⟹ P 成员性不变"
不能机检：它要求单射的输入编码与真正的机器模拟层，二者都超出本框架的接口。
因此第 3、4 级的条件形式是我们在框架内能给出的最强陈述；而"padding 作为桥不成立"
的第 1、2 级结论（不来 token、不分叉）是**无条件**的，不受这一限制影响。
真实模型（经典 P 在多项式时间可逆编码下不变）不在本框架的公理范围内。 -/

/-- 任何被机器判定的语言都对 `start` 的等价类不变（`DecidesLang` 的直接推论）：

若 `start w = start w'`，则同一台机器从相同初始格局出发的行为相同；由
`accepts_rejects_not_both_start`，接受与拒绝不能同时发生，故 `L w = L w'`。 -/
theorem decidesLang_start_invariant {M : Machine} {F : Config → Prop} {L : Word → Prop}
    (h : Decision.DecidesLang M F L) {w w' : Word} (hs : start w = start w') :
    L w ↔ L w' := by
  obtain ⟨hacc, hrej⟩ := h
  constructor
  · intro hw
    by_contra hw'
    have hA : AcceptsFrom M F (start w) := hacc w hw
    have hR : RejectsFrom M F (start w') := hrej w' hw'
    rw [← hs] at hR
    exact Decision.accepts_rejects_not_both_start M F w ⟨hA, hR⟩
  · intro hw'
    by_contra hw
    have hA : AcceptsFrom M F (start w') := hacc w' hw'
    have hR : RejectsFrom M F (start w) := hrej w hw
    rw [hs] at hR
    exact Decision.accepts_rejects_not_both_start M F w' ⟨hA, hR⟩

/-- `InP_CBTM` 的语言对 `start` 的等价类不变。 -/
theorem InP_CBTM_start_invariant {L : Word → Prop} (hL : Decision.InP_CBTM L)
    {w w' : Word} (hs : start w = start w') : L w ↔ L w' := by
  obtain ⟨M, F, _hp, hdec⟩ := hL
  exact decidesLang_start_invariant hdec hs

/-- `InPUniform` 的语言对 `start` 的等价类不变。 -/
theorem InPUniform_start_invariant {L : Word → Prop} (hL : PTime.InPUniform L)
    {w w' : Word} (hs : start w = start w') : L w ↔ L w' := by
  obtain ⟨M, F, p, _hp, _hU, _hP, hdec⟩ := hL
  exact decidesLang_start_invariant hdec hs

/-- 语言 `bitD k`：只看第 `k` 位数据（`getD` 的默认值 `false` 把越界读成 `false`）。 -/
def bitD (k : Nat) (w : Word) : Prop := w.getD k false = true

/-- 与 `bitD k` 配套的接受谓词：带的第 `k` 个格位实部为 `1`。 -/
def bitF (k : Nat) (c : Config) : Prop := (c.tape k).re = 1

/-- `bitD k` 在初始格局上等价于 `bitF k`（`encode` 的第 `k` 格位是 `bitSym`）。 -/
theorem bitD_iff_bitF_start (k : Nat) (w : Word) : bitD k w ↔ bitF k (start w) := by
  unfold bitD bitF
  rw [Decision.start_tape, encode_eq_bitSym_getD]
  cases h : w.getD k false
  · constructor
    · intro hf; exact absurd hf (by decide)
    · intro hre; exact absurd hre (by decide)
  · constructor <;> intro _ <;> rfl

/-- `haltMachine` 用接受谓词 `bitF k` 判定 `bitD k`。 -/
theorem haltMachine_decides_bitD (k : Nat) :
    Decision.DecidesLang CBTMPoly.haltMachine (bitF k) (bitD k) := by
  constructor
  · intro w hw
    exact ⟨start w, Reach.refl _, Decision.haltMachine_halted_of_read_false
      (start_read_im_false w), (bitD_iff_bitF_start k w).mp hw⟩
  · intro w hw
    exact ⟨start w, Reach.refl _, Decision.haltMachine_halted_of_read_false
      (start_read_im_false w), fun hF => hw ((bitD_iff_bitF_start k w).mpr hF)⟩

/-- `bitD k` 属于（弱定义）`InP_CBTM`：`haltMachine` 立即停机，时间界为常数 `0`。 -/
theorem InP_CBTM_bitD (k : Nat) : Decision.InP_CBTM (bitD k) :=
  ⟨CBTMPoly.haltMachine, bitF k,
    fun n => Decision.isP_CBTM_haltMachine_start (List.replicate n false) n,
    haltMachine_decides_bitD k⟩

/-- `bitD k` 属于 `InPUniform`：`haltMachine` 的统一时间界取常数 `0`。 -/
theorem InPUniform_bitD (k : Nat) : PTime.InPUniform (bitD k) := by
  refine ⟨CBTMPoly.haltMachine, bitF k, fun _ => 0,
    CBTMPoly.isPolynomial_const 0, ?_, ?_, haltMachine_decides_bitD k⟩
  · intro w
    exact CBTMPoly.haltMachine_timeBounded_of_read_false (start_read_im_false w)
  · intro w
    exact ⟨Decision.polyTime_haltMachine_start w w.length,
      Decision.deterministicFrom_start CBTMPoly.haltMachine w⟩

/-- `start [true] = start [true, false]`：`encode` 在末尾的 `false` 与空白无法区分。 -/
theorem encode_true_eq_encode_true_false :
    encode ([true] : Word) = encode ([true, false] : Word) := by
  funext n
  rw [encode_eq_bitSym_getD, encode_eq_bitSym_getD]
  congr 1
  rcases n with _ | n
  · rfl
  rcases n with _ | n
  · rfl
  · rfl

/-- `start` 不在单词层面单射：`start [true] = start [true, false]`。 -/
theorem start_true_eq_start_true_false :
    start ([true] : Word) = start ([true, false] : Word) := by
  apply CBTMPoly.config_ext
  · change encode ([true] : Word) = encode ([true, false] : Word)
    exact encode_true_eq_encode_true_false
  · rfl
  · rfl

/-- `unpadBit [true] = []`。 -/
theorem unpadBit_singleton_true : unpadBit ([true] : Word) = [] := by
  unfold unpadBit
  rw [show ([true] : Word).length = 1 from rfl, Nat.div_eq_of_lt (by decide : 1 < 2)]
  rfl

/-- `unpadBit [true, false] = [true]`。 -/
theorem unpadBit_true_false : unpadBit ([true, false] : Word) = [true] := by
  unfold unpadBit
  rw [show ([true, false] : Word).length = 2 from rfl, Nat.div_self (by decide : 0 < 2)]
  rfl

/-- `padBit [false] = [false, true]`。 -/
theorem padBit_false : padBit ([false] : Word) = [false, true] := by
  rw [show ([false] : Word) = false :: [] from rfl, padBit_cons]
  rfl

/-- `bitD 0 ∘ unpadBit` 在 `[true]` 上为假。 -/
theorem unpadBit_pullback_bitD_zero_true : ¬ bitD 0 (unpadBit ([true] : Word)) := by
  unfold bitD
  rw [unpadBit_singleton_true]
  show ¬ ((([] : Word).getD 0 false) = true)
  decide

/-- `bitD 0 ∘ unpadBit` 在 `[true, false]` 上为真。 -/
theorem unpadBit_pullback_bitD_zero_false : bitD 0 (unpadBit ([true, false] : Word)) := by
  unfold bitD
  rw [unpadBit_true_false]
  show ((([true] : Word).getD 0 false) = true)
  rfl

/-- `bitD 1 ∘ padBit` 在 `[]` 上为假。 -/
theorem padBit_pullback_bitD_one_nil : ¬ bitD 1 (padBit ([] : Word)) := by
  unfold bitD
  rw [padBit_nil]
  show ¬ ((([] : Word).getD 1 false) = true)
  decide

/-- `bitD 1 ∘ padBit` 在 `[false]` 上为真。 -/
theorem padBit_pullback_bitD_one_false : bitD 1 (padBit ([false] : Word)) := by
  unfold bitD
  rw [padBit_false]
  show ((([false, true] : Word).getD 1 false) = true)
  rfl

/-- **反例（弱定义 `InP_CBTM`）**：`bitD 0 ∘ unpadBit` **不**属于 `InP_CBTM`。 -/
theorem not_InP_CBTM_unpadBit_bitD :
    ¬ Decision.InP_CBTM (fun w => bitD 0 (unpadBit w)) := by
  intro hP
  have hinv := InP_CBTM_start_invariant hP start_true_eq_start_true_false
  have h2 : (fun w => bitD 0 (unpadBit w)) ([true, false] : Word) :=
    unpadBit_pullback_bitD_zero_false
  exact unpadBit_pullback_bitD_zero_true (hinv.mpr h2)

/-- **反例（弱定义 `InP_CBTM`，`padBit` 方向）**：`bitD 1 ∘ padBit` 不属于 `InP_CBTM`。 -/
theorem not_InP_CBTM_padBit_bitD :
    ¬ Decision.InP_CBTM (fun w => bitD 1 (padBit w)) := by
  intro hP
  have hinv := InP_CBTM_start_invariant hP Decision.start_nil_eq_start_false
  have h2 : (fun w => bitD 1 (padBit w)) ([false] : Word) :=
    padBit_pullback_bitD_one_false
  exact padBit_pullback_bitD_one_nil (hinv.mpr h2)

/-- **反例（`InPUniform`）**：`bitD 0 ∘ unpadBit` **不**属于 `InPUniform`。 -/
theorem not_InPUniform_unpadBit_bitD :
    ¬ PTime.InPUniform (fun w => bitD 0 (unpadBit w)) := by
  intro hP
  have hinv := InPUniform_start_invariant hP start_true_eq_start_true_false
  have h2 : (fun w => bitD 0 (unpadBit w)) ([true, false] : Word) :=
    unpadBit_pullback_bitD_zero_false
  exact unpadBit_pullback_bitD_zero_true (hinv.mpr h2)

/-- **反例（`InPUniform`，`padBit` 方向）**：`bitD 1 ∘ padBit` 不属于 `InPUniform`。 -/
theorem not_InPUniform_padBit_bitD :
    ¬ PTime.InPUniform (fun w => bitD 1 (padBit w)) := by
  intro hP
  have hinv := InPUniform_start_invariant hP Decision.start_nil_eq_start_false
  have h2 : (fun w => bitD 1 (padBit w)) ([false] : Word) :=
    padBit_pullback_bitD_one_false
  exact padBit_pullback_bitD_one_nil (hinv.mpr h2)

/-- **第 3 级假设对弱 P 类不可满足（`unpadBit` 方向）**。 -/
theorem not_simulates_unpadBit_CBTM : ¬ Simulates Decision.InP_CBTM unpadBit :=
  fun h => not_InP_CBTM_unpadBit_bitD (h (bitD 0) (InP_CBTM_bitD 0))

/-- **第 3 级假设对弱 P 类不可满足（`padBit` 方向）**。 -/
theorem not_simulates_padBit_CBTM : ¬ Simulates Decision.InP_CBTM padBit :=
  fun h => not_InP_CBTM_padBit_bitD (h (bitD 1) (InP_CBTM_bitD 1))

/-- **第 3 级假设对 `InPUniform` 不可满足（`unpadBit` 方向）**。 -/
theorem not_simulates_unpadBit_Uniform : ¬ Simulates PTime.InPUniform unpadBit :=
  fun h => not_InPUniform_unpadBit_bitD (h (bitD 0) (InPUniform_bitD 0))

/-- **第 3 级假设对 `InPUniform` 不可满足（`padBit` 方向）**。 -/
theorem not_simulates_padBit_Uniform : ¬ Simulates PTime.InPUniform padBit :=
  fun h => not_InPUniform_padBit_bitD (h (bitD 1) (InPUniform_bitD 1))

/-- **第 4 级结论的准确边界（机检）**：框架的两个 P 类都**不**满足
"`L` 与 `fun w => L (unpadBit w)` 的 P 成员性等价"这一前提。

因此 `padding_cannot_separate_of_invariance` 的前提在本框架中不可满足；
`padding_cannot_separate` 的结论仍然正确，但它是关于**预期 P 模型**的条件陈述。
"padding 是多项式时间双射，故不能把语言推出 P"这一论证要成为本框架内的定理，
需要先把输入编码换成单射的（对照 `QC.Local.encode'`）并补上机器模拟层——那超出
本文件与 `QC.Decision` / `QC.PTime` 的接口范围。 -/
theorem padding_invariance_fails_in_framework :
    ¬ (∀ L : Word → Prop, Decision.InP_CBTM L ↔ Decision.InP_CBTM (padLang L)) ∧
      ¬ (∀ L : Word → Prop, PTime.InPUniform L ↔ PTime.InPUniform (padLang L)) := by
  constructor
  · intro hinv
    exact not_InP_CBTM_unpadBit_bitD ((hinv (bitD 0)).mp (InP_CBTM_bitD 0))
  · intro hinv
    exact not_InPUniform_unpadBit_bitD ((hinv (bitD 0)).mp (InPUniform_bitD 0))

/-! ## 公理审计 -/

#print axioms padBit_length
#print axioms unpadBit_padBit
#print axioms padBit_injective
#print axioms bit_one_im_false
#print axioms bit_one_not_token
#print axioms padBit_all_classical
#print axioms encode_eq_bitSym_getD
#print axioms encode_padBit_im_false
#print axioms encode_padBit_not_token
#print axioms encode_padBit_injective
#print axioms padBit_reach_read_im_false
#print axioms padBit_deterministicFrom
#print axioms padBit_canon_zero
#print axioms padBit_no_branch
#print axioms padding_not_a_bridge
#print axioms transducerOfFun
#print axioms padBit_transducer
#print axioms simulates_id
#print axioms simulates_comp
#print axioms invariant_of_simulates
#print axioms P_closed_under_decode
#print axioms P_CBTM_invariant_under_pad
#print axioms P_invariant_under_pad
#print axioms unpadLang_padLang
#print axioms padLang_injective
#print axioms padBit_is_poly_bijection
#print axioms padding_cannot_separate
#print axioms padding_cannot_push_out
#print axioms padding_cannot_pull_in
#print axioms padding_separation_is_encoding_artifact
#print axioms padding_membership_not_encoding_independent
#print axioms kappa_meta_citation
#print axioms padding_verdict
#print axioms decidesLang_start_invariant
#print axioms InP_CBTM_start_invariant
#print axioms InPUniform_start_invariant
#print axioms bitD_iff_bitF_start
#print axioms haltMachine_decides_bitD
#print axioms InP_CBTM_bitD
#print axioms InPUniform_bitD
#print axioms encode_true_eq_encode_true_false
#print axioms start_true_eq_start_true_false
#print axioms unpadBit_singleton_true
#print axioms unpadBit_true_false
#print axioms padBit_false
#print axioms unpadBit_pullback_bitD_zero_true
#print axioms unpadBit_pullback_bitD_zero_false
#print axioms padBit_pullback_bitD_one_nil
#print axioms padBit_pullback_bitD_one_false
#print axioms not_InP_CBTM_unpadBit_bitD
#print axioms not_InP_CBTM_padBit_bitD
#print axioms not_InPUniform_unpadBit_bitD
#print axioms not_InPUniform_padBit_bitD
#print axioms not_simulates_unpadBit_CBTM
#print axioms not_simulates_padBit_CBTM
#print axioms not_simulates_unpadBit_Uniform
#print axioms not_simulates_padBit_Uniform
#print axioms padding_invariance_fails_in_framework

end PadBridge
end QC
