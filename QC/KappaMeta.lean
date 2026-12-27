/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaEncoding
import QC.BitKappa
import QC.PTime

/-!
# QC：κ⃗ 下界不能**等价于** P 成员性（编码相对性的元定理）

本模块把"$\vec\kappa$ 下界不能等价于 P 成员性"从论述变成一条机检的**逻辑定理**。
核心想法只有一句话：

> **编码相关的谓词不可能是编码无关谓词的回拉。**

`QC.KappaEncoding.encoding_relativity` 已机检：同一个有限判定问题（`firstBit`）在
token 前缀编码 `e1` 与纯数据编码 `e2` 下的**相对**最小 $\vec\kappa$ 分别为 `1` 与 `0`。
于是"该编码下 $\vec\kappa$ 下界为真"是一个**依赖编码**的谓词 `KLB`，而"抽象问题在 P 中"
（或任何只依赖抽象问题的性质）是**编码无关**的。两者不可能对一切编码等价。

## 分级内容

**第 1 级（抽象逻辑定理，`no_equiv_of_encoding_dependent`）**

对任意类型 `Enc`（编码）、`Prob`（抽象问题）、`lift : Enc → Prob`（编码 ↦ 它承载的
抽象问题）、`Pabs : Prob → Prop`（编码无关的抽象性质）、`Q : Enc → Prop`（编码相关的
谓词）：若 `lift e₁ = lift e₂`（两种编码承载同一抽象问题）而 `Q e₁` 成立、`Q e₂` 不成立，
则**不可能**有 `∀ e, Q e ↔ Pabs (lift e)`。

**第 2 级（实例化，`kappa_lb_not_equivalent_to_P`）**

* `KLB (e) := KappaEncoding.MinKappaRelative e 1`：该编码下的相对 $\vec\kappa$ 下界
  （相对最小 $\vec\kappa$ 为 `1`；在 `e2` 上最小值为 `0`，故下界不成立）；
* `Problem := Bool → Prop`；`problemOf e`：编码 `e` 承载的抽象判定问题
  （`b ↦ (e b = e true)`；对 `e1`、`e2` 机检等于 `firstBit`，见 `problemOf_e1`、
  `problemOf_e2`）；
* `Pabs p`：抽象问题 `p` 的 P 成员性——把 `p` 按首位延拓成语言后要求
  `QC.PTime.InPUniform`；
* **`kappa_lb_not_equivalent_to_P`**：`¬ ∀ e, KLB e ↔ Pabs (problemOf e)`。
  其 `e₁`、`e₂`、`h`、`hQ₁`、`hQ₂` 全部由 `encoding_relativity`（以及 `problemOf` 的
  同一性 `problemOf_e1_eq_problemOf_e2`）提供。

**第 3 级（结论定理）**

* `no_encoding_independent_characterization`：对**任意**抽象性质 `Pabs'`，
  `¬ ∀ e, KLB e ↔ Pabs' (problemOf e)`；
* `kappa_lower_bound_cannot_imply_P_membership`：不存在编码无关的命题 `c` 使
  `∀ e, KLB e ↔ c`——特别地，不存在把"$\vec\kappa$ 下界"等价地翻译成"（某个固定的）
  抽象问题在 P 中"的编码无关推断；
* `kappa_lb_equiv_P_contradicts_encoding_invariance`：显式的矛盾形式——`encoding_relativity`
  加上"抽象性质是编码不变量"一起矛盾于"κ 下界 ⟺ 抽象性质"。

**第 4 级（对照）**

* `kappaB_collapse_citation`：引用 `BitKappa.kappaB_eq_zero`——Boolean 层的 $\kappa_B$
  恒为 `0`（比"下界不可证"更强的塌缩：不存在 $\kappa_B \ge 1$ 的语言）；
* `P_membership_encoding_invariant`：引用 `PTime.InPUniform`——P 的成员性定义在**语言**
  （`Decision.Word → Prop`）上，类型里不出现编码，因此是编码无关的。

## 内容与局限（重要）

1. **本文件证明的是"不能等价"**：编码相关的 $\vec\kappa$ 下界谓词 `KLB` 不可能与任何
   编码无关的抽象性质（特别地 P 成员性）在所有编码上等价。
2. **本文件不证明 `P ≠ BQP`**。`QC.PTime.InPUniform` 与 `QC.Decision.InP_CBTM` 都只是
   本框架内的语言类（CBTM 的 `next` 是任意关系，没有模拟/编译定理），不能直接传递为
   经典复杂性类的分离结论；本文件也没有证明任何分离。
3. **不排除"某个特定编码下的 $\vec\kappa$ 下界 + 额外论证"给出经典结论**：那条额外论证
   正是公开问题——它必须说明所选编码为什么是"自然的"，以及下界为什么与编码选择无关。
   本文件只证明"仅凭与编码无关的等价/推断"做不到。
4. `KLB` 用的是**相对**最小 $\vec\kappa$（`KappaEncoding.MinKappaRelative`）而非全局
   `KappaLe`：`KappaEncoding.not_kappaLe_zero` 已机检全局 `KappaLe M 0` 不可满足，故
   相对版本是现有公理下最强为真的陈述（详见 `KappaEncoding` 文件头的说明）。
5. `problemOf` 对任意编码的技术性定义（"`e b` 与 `e true` 的代码是否相同"）只是为了让
   `∀ e` 能对整族编码陈述；对正确的 `e1`、`e2` 它恰好是 `firstBit`。`Pabs` 的真值
   （延拓出的语言是否真的在 P 中）不影响本文件的任何结论：元定理与"P 是否平凡"无关。
6. 不使用 `sorry`/`admit`/自造 axiom/`native_decide`；文件末有 `#print axioms` 审计。

## 实现说明

* 依赖：`QC.KappaEncoding`（`encoding_relativity`、`e1`、`e2`、`Encoding`、
  `firstBit`、`MinKappaRelative`、`tape1`、`tape2`、`rat_zero_ne_one`）、
  `QC.BitKappa`（`kappaB_eq_zero`）、`QC.PTime`（`InPUniform`）。
* 全部证明只用 Lean 核心公理（`propext` 等，见文件末审计），无新公理。
-/

set_option autoImplicit false

namespace QC
namespace KappaMeta

/-! ## 第 1 级：抽象逻辑定理（编码相关谓词 ≠ 编码无关谓词） -/

section Abstract

variable {Enc Prob : Type}

/-- **第 1 级（抽象逻辑定理：编码相关的谓词不是编码无关谓词的回拉）**。

设：

* `Enc` 为编码类型，`Prob` 为抽象问题的类型；
* `lift : Enc → Prob` 把编码送到它承载的抽象问题（"同一问题的不同编码"）；
* `Pabs : Prob → Prop` 是编码无关的抽象性质（例如"该抽象问题在 P 中"）；
* `Q : Enc → Prop` 是编码相关的谓词（例如"该编码下 $\vec\kappa$ 下界成立"）；
* `h : lift e₁ = lift e₂`：编码 `e₁`、`e₂` 承载**同一个**抽象问题；
* `hQ₁ : Q e₁`、`hQ₂ : ¬ Q e₂`：`Q` 在这两种编码上取值不同。

则 `Q` 不可能对一切编码等同于 `Pabs ∘ lift`。

证明：若 `∀ e, Q e ↔ Pabs (lift e)`，则由 `hQ₁` 得 `Pabs (lift e₁)`，由 `h` 得
`Pabs (lift e₂)`，再由第二条等价得 `Q e₂`，与 `hQ₂` 矛盾。 -/
theorem no_equiv_of_encoding_dependent
    (lift : Enc → Prob) (Pabs : Prob → Prop) (Q : Enc → Prop)
    {e₁ e₂ : Enc} (h : lift e₁ = lift e₂)
    (hQ₁ : Q e₁) (hQ₂ : ¬ Q e₂) :
    ¬ ∀ e, Q e ↔ Pabs (lift e) := by
  intro hall
  exact hQ₂ ((hall e₂).mpr (h ▸ (hall e₁).mp hQ₁))

end Abstract

/-! ## 第 2 级：实例化到 $\vec\kappa$ 下界 -/

open KappaEncoding

/-- 编码相关的 κ 下界谓词：**该编码下**的相对最小 $\vec\kappa$ 恰为 `1`。

`KappaEncoding.encoding_relativity` 机检了：同一判定问题（`firstBit`）在 token 前缀编码
`e1` 下的相对最小 $\vec\kappa$ 为 `1`，在纯数据编码 `e2` 下为 `0`。因此 `KLB e1` 成立
而 `KLB e2` 不成立——`KLB` 是**编码相关**的（第 1 级模板中的 `Q`）。 -/
def KLB (e : Encoding) : Prop := MinKappaRelative e 1

/-- 抽象问题空间：`Bool` 上的判定问题（`true` 表示该输入位属于问题）。 -/
abbrev Problem := Bool → Prop

/-- 编码 `e` 承载的抽象判定问题：输入位 `b` 的真假由"`e b` 是否与 `e true` 的代码相同"
给出。

对正确的编码（`e1`、`e2`）它恰好就是判定问题 `firstBit`（见 `problemOf_e1`、
`problemOf_e2`）；这里对**任意**编码给出技术性延拓，只是为了能对整族编码陈述 `∀ e`，
而不必先证明 `e` 是正确的编码。 -/
def problemOf (e : Encoding) : Problem := fun b => e b = e true

/-- 抽象问题的 P 成员性：把 `Bool` 上的判定问题 `p` 按"首位"延拓成语言
`w ↦ p (w.headD false)`，再要求它在 `QC.PTime.InPUniform` 中。

`Pabs` 的类型是 `Problem → Prop`，**不出现编码**——这正是"P 成员性是语言层的、编码无关
的"（对照第 4 级 `P_membership_encoding_invariant`）。它的真值（延拓出的语言是否真的在
P 中）不影响本文件的任何结论。 -/
def Pabs (p : Problem) : Prop :=
  PTime.InPUniform (fun w : Decision.Word => p (w.headD false))

/-! ### 两个编码承载同一抽象问题 -/

/-- `tape1 false ≠ tape1 true`：token 前缀编码下两个输入位的数据位不同（1 号格位）。 -/
theorem tape1_false_ne_true : tape1 false ≠ tape1 true := by
  intro h
  have h1 : tape1 false 1 = tape1 true 1 := congrFun h 1
  have hre : (0 : Q) = 1 := by
    have h' := congrArg Symbol.re h1
    show (tape1 false 1).re = (tape1 true 1).re
    exact h'
  exact rat_zero_ne_one hre

/-- `tape2 false ≠ tape2 true`：纯数据编码下两个输入位的数据位不同（0 号格位）。 -/
theorem tape2_false_ne_true : tape2 false ≠ tape2 true := by
  intro h
  have h0 : tape2 false 0 = tape2 true 0 := congrFun h 0
  have hre : (0 : Q) = 1 := by
    have h' := congrArg Symbol.re h0
    show (tape2 false 0).re = (tape2 true 0).re
    exact h'
  exact rat_zero_ne_one hre

/-- `e1` 承载的抽象问题恰好是 `firstBit`。 -/
theorem problemOf_e1 : problemOf e1 = KappaEncoding.firstBit := by
  funext b
  cases b
  · apply propext
    show (e1 false = e1 true) ↔ (false = true)
    constructor
    · intro h
      exact absurd h tape1_false_ne_true
    · intro h
      exact absurd h (by simp)
  · apply propext
    show (e1 true = e1 true) ↔ (true = true)
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- `e2` 承载的抽象问题恰好是 `firstBit`。 -/
theorem problemOf_e2 : problemOf e2 = KappaEncoding.firstBit := by
  funext b
  cases b
  · apply propext
    show (e2 false = e2 true) ↔ (false = true)
    constructor
    · intro h
      exact absurd h tape2_false_ne_true
    · intro h
      exact absurd h (by simp)
  · apply propext
    show (e2 true = e2 true) ↔ (true = true)
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **两种编码承载同一抽象问题**：`problemOf e1 = problemOf e2`（都等于 `firstBit`）。 -/
theorem problemOf_e1_eq_problemOf_e2 : problemOf e1 = problemOf e2 := by
  rw [problemOf_e1, problemOf_e2]

/-! ### 由 `encoding_relativity` 提供的两个事实 -/

/-- **`e1` 满足 κ 下界**：`encoding_relativity` 的第一分量
（`MinKappaRelative e1 1`）。 -/
theorem KLB_e1 : KLB e1 := KappaEncoding.encoding_relativity.1

/-- **`e2` 不满足 κ 下界**：`encoding_relativity` 的第二分量说 `e2` 的相对最小
$\vec\kappa$ 为 `0`，故不可能同时为 `1`（取该分量存在性见证的机器、`j = 0`，最小性给出
`1 ≤ 0`）。 -/
theorem not_KLB_e2 : ¬ KLB e2 := by
  intro h
  have h0 : MinKappaRelative e2 0 := KappaEncoding.encoding_relativity.2.1
  unfold KLB MinKappaRelative at h
  unfold MinKappaRelative at h0
  obtain ⟨_, hmin⟩ := h
  obtain ⟨⟨M, hdec, hκ⟩, _⟩ := h0
  exact absurd (hmin M 0 hdec hκ) (by omega)

/-- **编码相对性的核心数据**：同一判定问题的两种编码，其一满足 κ 下界、另一不满足。 -/
theorem encoding_relativity_core :
    problemOf e1 = problemOf e2 ∧ KLB e1 ∧ ¬ KLB e2 :=
  ⟨problemOf_e1_eq_problemOf_e2, KLB_e1, not_KLB_e2⟩

/-! ### 第 2 级主定理 -/

/-- **第 2 级（实例化）：编码相关的 κ 下界不能等价于编码无关的 P 成员性。**

同一判定问题的两种编码（`e1`、`e2`）满足 `KLB e1` 与 `¬ KLB e2`，而抽象问题相同
（`problemOf e1 = problemOf e2`）；把第 1 级的抽象定理实例化即得
`¬ ∀ e, KLB e ↔ Pabs (problemOf e)`。 -/
theorem kappa_lb_not_equivalent_to_P :
    ¬ ∀ e : Encoding, KLB e ↔ Pabs (problemOf e) :=
  no_equiv_of_encoding_dependent problemOf Pabs KLB
    problemOf_e1_eq_problemOf_e2 KLB_e1 not_KLB_e2

/-! ## 第 3 级：结论定理（不存在编码无关的刻画/推断） -/

/-- **第 3 级（任意抽象性质）**：对**任意**只依赖抽象问题的性质 `Pabs'`
（P 成员性 `Pabs` 只是其中一例），都不存在编码无关的等价刻画：
`¬ ∀ e, KLB e ↔ Pabs' (problemOf e)`。 -/
theorem no_encoding_independent_characterization
    (Pabs' : Problem → Prop) :
    ¬ ∀ e : Encoding, KLB e ↔ Pabs' (problemOf e) :=
  no_equiv_of_encoding_dependent problemOf Pabs' KLB
    problemOf_e1_eq_problemOf_e2 KLB_e1 not_KLB_e2

/-- **第 3 级（结论定理，一句话形式）**：不存在编码无关的命题 `c` 使 $\vec\kappa$ 下界
与 `c` 对一切编码等价。

`c : Prop` 不可能提及编码，因此它正是"编码无关的推断"的结论；例如"（某个固定的）抽象
问题在 P 中"就是这样一个命题。把 `Pabs' := fun _ => c` 代入
`no_encoding_independent_characterization` 即得。 -/
theorem kappa_lower_bound_cannot_imply_P_membership :
    ¬ ∃ c : Prop, ∀ e : Encoding, KLB e ↔ c := by
  rintro ⟨c, h⟩
  exact no_encoding_independent_characterization (fun _ : Problem => c) h

/-- **第 3 级（矛盾形式）**：`encoding_relativity` 与"抽象性质是编码不变量"一起矛盾于
"κ 下界 ⟺ 抽象性质"。

这里"编码不变量"形式化为：该抽象性质在同问题的两种编码上取值相同（`hPinv`；由
`problemOf e1 = problemOf e2` 自动成立，这里作为显式假设列出以突出逻辑结构）。 -/
theorem kappa_lb_equiv_P_contradicts_encoding_invariance
    (Pabs' : Problem → Prop)
    (hPinv : Pabs' (problemOf e1) ↔ Pabs' (problemOf e2))
    (heq : ∀ e : Encoding, KLB e ↔ Pabs' (problemOf e)) : False := by
  have h₁ : Pabs' (problemOf e1) := (heq e1).mp KLB_e1
  exact not_KLB_e2 ((heq e2).mpr (hPinv.mp h₁))

/-! ## 第 4 级：对照（Boolean 层塌缩；P 是语言层的） -/

/-- **第 4 级（引用 `BitKappa.kappaB_eq_zero`）**：Boolean 层的 $\kappa_B$ **恒为 `0`**
——比"$\vec\kappa$ 下界不可证"更强的塌缩：任何语言的 `kappaB` 都是 `0`，故不存在
$\kappa_B \ge 1$ 的语言。 -/
theorem kappaB_collapse_citation (L : List Bool → Prop) : BitKappa.kappaB L = 0 :=
  BitKappa.kappaB_eq_zero L

/-- 由 `kappaB_eq_zero` 得：Boolean 层不存在 $\kappa_B$ 下界。 -/
theorem no_kappaB_lower_bound (L : List Bool → Prop) : ¬ 0 < BitKappa.kappaB L := by
  rw [kappaB_collapse_citation L]
  exact Nat.lt_irrefl 0

/-- **第 4 级（引用 `PTime.InPUniform`）**：P 的成员性 `(Decision.Word → Prop) → Prop`
作用在**语言**上、类型里不出现编码；因此同一抽象问题的两种编码给出同一个 P 成员性结论。
这与 `KLB` 的编码相关性形成对照。 -/
theorem P_membership_encoding_invariant :
    Pabs (problemOf e1) ↔ Pabs (problemOf e2) :=
  iff_of_eq (congrArg Pabs problemOf_e1_eq_problemOf_e2)

/-- P 的成员性只依赖语言：若两个语言相同，则 `PTime.InPUniform` 成员性相同。
（`PTime.InPUniform` 的类型中不出现编码。） -/
theorem inPUniform_language_level {L L' : Decision.Word → Prop} (h : L = L') :
    PTime.InPUniform L ↔ PTime.InPUniform L' :=
  iff_of_eq (congrArg PTime.InPUniform h)

/-! ## 公理审计 -/

#print axioms no_equiv_of_encoding_dependent
#print axioms tape1_false_ne_true
#print axioms tape2_false_ne_true
#print axioms problemOf_e1
#print axioms problemOf_e2
#print axioms problemOf_e1_eq_problemOf_e2
#print axioms KLB_e1
#print axioms not_KLB_e2
#print axioms encoding_relativity_core
#print axioms kappa_lb_not_equivalent_to_P
#print axioms no_encoding_independent_characterization
#print axioms kappa_lower_bound_cannot_imply_P_membership
#print axioms kappa_lb_equiv_P_contradicts_encoding_invariance
#print axioms kappaB_collapse_citation
#print axioms no_kappaB_lower_bound
#print axioms P_membership_encoding_invariant
#print axioms inPUniform_language_level

end KappaMeta
end QC
