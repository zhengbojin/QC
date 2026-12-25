/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Choice
import QC.SelectionNondet
import QC.TokenChoice
import QC.SingleParam
import QC.Padding
import QC.BQPDegeneracy
import QC.Separation

/-!
# QC.InputFormat：四字符输入表 `0, 1, ▽, #` 与 F₄ 的对应

本文件形式化一个**面向语法的输入格式**：

```
0, 1, ▽, #   ≡   F₄ = Bool × Bool = {zero, one, alpha, beta}
```

其中

* `0 ↦ F4.zero = (false, false)`，`1 ↦ F4.one = (true, false)`：经典数据位，`im = false`；
* `▽ ↦ F4.alpha = (false, true)`，`# ↦ F4.beta = (true, true)`：**都带 `im = true`**，
  读到即满足 CBTM 的分支公理（`h_branch_rule`：字母表内 `im = true` 的符号转移集恰有
  两个结果），故读到 token 必然分支/选择。

一个数 `N` 的输入串是 `bitsOfNat N ++ [separator]`，其中 `bitsOfNat N` 是 `N` 的
**无前导零二进制展开（最低位在前，LSB-first，取 `Nat.digits 2 N`）**，`separator = #`。
即：**读完数据位后读到 token `#`，再分支**。`#` 不是经典分隔符：它 `im = true`，会触发
分支；若需要一个"经典"分隔符/终止符，须用 `0/1` 块编码（对照 `QC.SingleParam.termSym`
与 `QC.Padding.pad`：那里终止符 `im = false`，不触发分支）。

本文件只解决**输入语法**：它把 `0,1,▽,#` 与 F₄ 对齐，并给出 `bitsOfNat #` 的编码、
单射性、尾部 token 位置与分支触发的机检。它**不**解决**语义**：

* 一次分支在存在量词读法下是 NP 型（存在一条成功路径）；
* BQP 型通过语义需要**概率层**（Born 概率/成功概率门槛），不是存在量词；
* 当前框架的 `IsBQP_aligned` 与 `BQPClass.InBQP` 都是 top（`QC.BQPDegeneracy.bqp_aligned_top`、
  `QC.Separation.inBQP_any`），更说明"分支 = 选择"本身不携带概率语义；
* 经典 `P ≠ BQP` 仍是公开问题：`QC/Separation` 的归约骨架 `factoring_search_not_FP_imp_P_ne_BQP`
  的唯一未证前提是搜索版分解不在 FP（`¬ SearchFP FactorSearch polyComp`）；框架内
  `bqp_ne_P_F` 的见证是含 `im = true` 的符号对齐串，其 `P_F` 侧不可读性来自受限字母表，
  不是经典分离证据（见 `QC/Padding.markerLang_in_P_0` 与 `QC/BQPDegeneracy`）。

## 分级内容

**第 1 级（4 字符表 = F₄）**
* `C4`、`toF4`、`ofF4`；双射 `toF4_ofF4`、`ofF4_toF4`、`toF4_injective`、`toF4_surjective`；
* `im_toF4_zero`、`im_toF4_one`（`false`）；`im_toF4_tri`、`im_toF4_hash`（`true`）；
* `tri_is_alpha : toF4 .tri = F4.alpha`、`hash_is_beta : toF4 .hash = F4.beta`；
* `im_toF4_eq_true_iff`：`im = true ↔ c = .tri ∨ c = .hash`（即"存在下三角/井号即分支"）。

**第 2 级（编码单射与输入格式）**
* `encodeC4`、`bitsOfNat`（LSB-first、无前导零，`N = 0 ↦ []`）、`separator = .hash`、
  `factorInput N = bitsOfNat N ++ [separator]`；
* `bitsOfNat_injective`（经恢复函数 `bitsToNat`）、`encodeC4_injective`、
  `factorInput_injective`（`bitsOfNat` 单射 + 末位终止符唯一）；
* `factorInput_token_at_end`：`#` 恰在数据位之后（`im = true`），其余位（含数据位之外的
  默认值）为 `zero/one`（`im = false`）；`factorInput_getD_im`、`factorInput_hash_iff`
  给出逐位精确形式；`encodeC4_factorInput` 给出 F₄ 串分解。

**第 3 级（`#` 是 token：读到即分支）**
* `hash_forces_branch`：若 `F4.beta ∈ M.alphabet`，则 `(M.transition (q, F4.beta, i)).card = 2`；
  `tri_forces_branch` 同理；`hash_card_two_iff` / `tri_card_two_iff` 给出**充要条件**；
* `hash_two_results` / `tri_two_results`：两个相异转移结果（真正的分叉）；
* `hash_not_classical`：`F4.im F4.beta = true`；
* `p_cannot_read_hash`：`M.IsRestricted → F4.beta ∉ M.alphabet`（引 `h_alphabet_subset`）；
  另有 `restricted_transition_hash_empty`、`p_cannot_read_hash_no_branch`、
  `restricted_no_accepts_hash`（引 `Mp.QChoice.no_restricted_accepts_im_true`）；
* `appendToken_eq_encodeC4`：把 `encodeC4 (factorInput N)` 解释为 QC 磁带
  （`tapeOfF4`）后，恰等于 `TokenChoice.appendToken (formatWord N)`；并给出
  `appendToken_token_iff_format`（token 尾从数据长度开始）。

**第 4 级（与分离的关系，诚实）**
* `witness_trivial_on_format`：格式上"含 `im = true`"恒真（`ContainsImTrue` 版本）；
* **重要更正**：任务字面要求的 `Mp.QChoice.ContainsImTrueAligned (encodeC4 (factorInput N))`
  对任意 `N` **并不成立**——`ContainsImTrueAligned` 还要求 `IsSymbolAligned`（4F4 符号块
  对齐），而本格式的 F₄ 串一般不是 `flat4F4` 的像（如 `N = 1` 时长度为 2）。
  文件给出条件版 `witness_trivial_on_format_aligned_iff` /
  `witness_trivial_on_format_of_aligned` 与反例 `factorInput_one_not_aligned`、
  `witness_not_aligned_one`；详见"诚实边界"。
* `formatTokenLang_eq_image`、`dataInput_not_containsImTrue`：**在该格式像上"含 token"
  恒真**（等于格式像），去掉 `#` 的数据串则恒假——故它不能作分离见证，框架分离需要
  token 模式的变化；`no_separation_from_format_alone` 打包这一点并引用
  `QC.Padding.markerLang_in_P_0`；
* `hash_branch_is_selection`：引 `QC.SelectionNondet.selection_iff_multiple` 说明
  "读到 im = true = 选择 = 分支"；`selection_iff_multiple_citation` 为重述；
* `bqp_needs_probability`：当前 `IsBQP_aligned` 与 `InBQP` 均为 top，一次选择的存在语义
  是 NP 型；BQP 需要概率层（`BQPClass.acceptProb`、`Shor.successProb`、`ShorEnd.mass`）。

**第 5 级（文档）** 见文件头与各节说明。

## 诚实边界

1. **`hash_forces_branch` / `tri_forces_branch` 的条件性。** `Mp.CBTM` 中分支公理的实际
   字段名是 **`h_branch_rule`**（不是 `h_trigger`）：它只在读符号**属于 `M.alphabet`** 时
   给出 `card = 2`。对受限机（`IsRestricted`），`F4.beta ∉ M.alphabet`，此时转移为空、
   `card = 0`（`p_cannot_read_hash_no_branch`）。因此"对任意机器、任意状态、任意位置
   `card = 2`"的字面无条件版为**假**；本文件给出最强真版本：
   `hash_card_two_iff : card = 2 ↔ F4.beta ∈ M.alphabet`，并以
   `toCBTM_hash_forces_branch` 说明条件版非空（任意 `NTM2.toCBTM A` 满足前提）。
2. **`ContainsImTrueAligned` 的字面命题为假。** 见上；本文件给出 `ContainsImTrue`（不带对齐
   条件）的恒真版、对齐条件版与反例，不使用 `sorry`，也不把假命题伪装成公理。
3. **`appendToken` 的 token 实部差异。** `QC.TokenChoice.appendToken` 的 token 是
   `⟨0, true⟩`，在 `(re, im)` 编码下等于 `F4.alpha`；本文件的 `#` 是 `F4.beta = (true, true)`。
   二者 `im` 均为 `true`（都触发分支），但实部不同。`f4ToSymbol` 把两个分支符号都折叠为
   标准 token `⟨0, true⟩`（保持 `im` 与经典位，合并 token 的实部），因此
   `appendToken_eq_encodeC4` 是**token 结构/分支位置**层面的等式，不是`beta` 与
   `⟨0, true⟩` 的实部等式。逐位实部对应见 `appendToken_prefix_encodeC4`。
4. **`bitsOfNat` 采用 LSB-first。** 用 `Nat.digits 2 N`（无前导零；`N = 0 ↦ []`）经
   `digitToC4` 映射到 `0/1`。这是单射的二进制表示；MSB-first 也可，但本文件沿用 Mathlib
   `Nat.digits` 的 LSB-first 约定并在此明示。`factorInput 0 = [#]`（数据位为空，只有 token）。
5. **`P ≠ BQP` 仍是公开问题。** 本文件不证明它。`QC/Separation` 给出的归约骨架把
   `P ≠ BQP` 归到"搜索版分解 ∉ FP"（`¬ SearchFP FactorSearch polyComp`），该前提未证；
   `QC/Separation.not_P_eq_BQP` 是当前框架（`InBQP` 为 top）内的退化事实，不能当作经典分离。
6. **无 `sorry` / `admit` / 自造 `axiom` / `native_decide`。** 文件末 `#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace InputFormat

open Mp

/-! ## 第 1 级：四字符表 `0, 1, ▽, #` 与 F₄ 的双射 -/

/-- 四字符输入表：`0, 1, ▽, #`。 -/
inductive C4 : Type
  | zero
  | one
  | tri
  | hash
  deriving DecidableEq, Repr

/-- 四字符表到 F₄ 的解释：`0 ↦ zero`、`1 ↦ one`、`▽ ↦ alpha`、`# ↦ beta`。 -/
def toF4 : C4 → F4
  | .zero => F4.zero
  | .one => F4.one
  | .tri => F4.alpha
  | .hash => F4.beta

/-- F₄ 到四字符表的逆解释（按 `(re, im)` 两比特读出）。 -/
def ofF4 : F4 → C4
  | (false, false) => .zero
  | (true, false) => .one
  | (false, true) => .tri
  | (true, true) => .hash

/-- `ofF4` 是 `toF4` 的左逆：`toF4 ∘ ofF4 = id`。 -/
theorem toF4_ofF4 (s : F4) : toF4 (ofF4 s) = s := by
  rcases s with ⟨r, im⟩
  cases r <;> cases im <;> rfl

/-- `ofF4` 是 `toF4` 的右逆：`ofF4 ∘ toF4 = id`。 -/
theorem ofF4_toF4 (c : C4) : ofF4 (toF4 c) = c := by
  cases c <;> rfl

/-- `toF4` 单射（由左逆 `ofF4`）。 -/
theorem toF4_injective : Function.Injective toF4 :=
  Function.LeftInverse.injective ofF4_toF4

/-- `toF4` 满射（由右逆 `ofF4`）。 -/
theorem toF4_surjective : Function.Surjective toF4 :=
  fun s => ⟨ofF4 s, toF4_ofF4 s⟩

/-- `toF4` 是双射。 -/
theorem toF4_bijective : Function.Bijective toF4 :=
  ⟨toF4_injective, toF4_surjective⟩

/-- **四字符表与 F₄ 的等价**（`0,1,▽,#` 与 `zero,one,alpha,beta` 一一对应）。 -/
def c4EquivF4 : C4 ≃ F4 where
  toFun := toF4
  invFun := ofF4
  left_inv := ofF4_toF4
  right_inv := toF4_ofF4

/-- `0` 是经典位：`im = false`。 -/
theorem im_toF4_zero : F4.im (toF4 .zero) = false := rfl

/-- `1` 是经典位：`im = false`。 -/
theorem im_toF4_one : F4.im (toF4 .one) = false := rfl

/-- `▽` 是分支标记：`im = true`。 -/
theorem im_toF4_tri : F4.im (toF4 .tri) = true := rfl

/-- `#` 是分支标记：`im = true`。 -/
theorem im_toF4_hash : F4.im (toF4 .hash) = true := rfl

/-- **存在下三角即 alpha**：`▽` 就是 `F4.alpha`。 -/
theorem tri_is_alpha : toF4 .tri = F4.alpha := rfl

/-- **`#` 是 beta**：`#` 就是 `F4.beta`。 -/
theorem hash_is_beta : toF4 .hash = F4.beta := rfl

/-- `im = true` 的精确刻画：恰为 `▽` 与 `#`（两个 token 型符号）。 -/
theorem im_toF4_eq_true_iff (c : C4) :
    F4.im (toF4 c) = true ↔ c = .tri ∨ c = .hash := by
  cases c <;> simp [toF4, F4.im]

/-- `im = false` 的精确刻画：恰为 `0` 与 `1`（两个经典位）。 -/
theorem im_toF4_eq_false_iff (c : C4) :
    F4.im (toF4 c) = false ↔ c = .zero ∨ c = .one := by
  cases c <;> simp [toF4, F4.im]

/-! ## 第 2 级：编码单射与输入格式 -/

/-- 把四字符串逐符号解释为 F₄ 串。 -/
def encodeC4 : List C4 → List F4 := List.map toF4

/-- 十进制数字 `d` 映射到 `0/1` 字符：`0 ↦ .zero`，其余（对二进制 digit 即 `1`）`↦ .one`。 -/
def digitToC4 (d : ℕ) : C4 := if d = 0 then .zero else .one

/-- **二进制展开（LSB-first，无前导零）**：`N` 的 `Nat.digits 2 N` 经 `digitToC4` 映射。
`N = 0 ↦ []`。 -/
def bitsOfNat (N : ℕ) : List C4 := (Nat.digits 2 N).map digitToC4

/-- 反向读回：把 C4 串按 `0 ↦ 0`、`1 ↦ 1`（token 视为 0）还原为自然数。 -/
def digitOfC4 : C4 → ℕ
  | .zero => 0
  | .one => 1
  | .tri => 0
  | .hash => 0

/-- 二进制位串还原为自然数（`Nat.ofDigits 2`）。 -/
def bitsToNat (l : List C4) : ℕ := Nat.ofDigits 2 (l.map digitOfC4)

/-- 在二进制 digit 上，`digitOfC4 ∘ digitToC4` 还原原 digit。 -/
theorem digitOfC4_digitToC4 (d : ℕ) (hd : d < 2) : digitOfC4 (digitToC4 d) = d := by
  have h : d = 0 ∨ d = 1 := by omega
  rcases h with rfl | rfl <;> rfl

/-- `bitsOfNat` 逐位映射后再 `digitOfC4` 读回，就是原来的 `Nat.digits 2 N`。 -/
theorem map_digitOfC4_bitsOfNat (N : ℕ) :
    (bitsOfNat N).map digitOfC4 = Nat.digits 2 N := by
  unfold bitsOfNat
  rw [List.map_map]
  change List.map (fun a => digitOfC4 (digitToC4 a)) (Nat.digits 2 N) = Nat.digits 2 N
  have h : ∀ d ∈ Nat.digits 2 N, digitOfC4 (digitToC4 d) = id d := by
    intro d hd
    exact digitOfC4_digitToC4 d (Nat.digits_lt_base (by decide : 1 < 2) hd)
  rw [List.map_congr_left h]
  simp

/-- `bitsToNat` 是 `bitsOfNat` 的左逆。 -/
theorem bitsToNat_bitsOfNat (N : ℕ) : bitsToNat (bitsOfNat N) = N := by
  unfold bitsToNat
  rw [map_digitOfC4_bitsOfNat, Nat.ofDigits_digits]

/-- **`bitsOfNat` 单射**：二进制编码无损（无前导零、LSB-first 约定下）。 -/
theorem bitsOfNat_injective : Function.Injective bitsOfNat := by
  intro N M h
  have h' := congrArg bitsToNat h
  rwa [bitsToNat_bitsOfNat N, bitsToNat_bitsOfNat M] at h'

/-- `bitsOfNat` 的每个字符都是经典位（`0` 或 `1`）。 -/
theorem mem_bitsOfNat {N : ℕ} {c : C4} (hc : c ∈ bitsOfNat N) :
    c = .zero ∨ c = .one := by
  rcases List.mem_map.mp hc with ⟨d, _hd, rfl⟩
  by_cases h0 : d = 0
  · left; simp [digitToC4, h0]
  · right; simp [digitToC4, h0]

/-- `0` 的二进制展开为空串。 -/
theorem bitsOfNat_zero : bitsOfNat 0 = [] := by
  simp [bitsOfNat]

/-- `1` 的二进制展开是单个 `1`（LSB-first）。 -/
theorem bitsOfNat_one : bitsOfNat 1 = [.one] := by
  decide

/-- 输入的分隔/token 符：`#`（`F4.beta`，`im = true`）。 -/
def separator : C4 := .hash

/-- **输入格式**：`N` 的二进制位后接一个 `#` token，即"读完数据后读到 token"。 -/
def factorInput (N : ℕ) : List C4 := bitsOfNat N ++ [separator]

/-- `0` 的输入格式只有 token：`factorInput 0 = [#]`。 -/
theorem factorInput_zero : factorInput 0 = [separator] := by
  simp [factorInput, bitsOfNat_zero]

/-- `1` 的输入格式是 `1 #`（LSB-first）。 -/
theorem factorInput_one : factorInput 1 = [.one, separator] := by
  simp [factorInput, bitsOfNat_one]

/-- `factorInput N` 的末位恰是 `#`。 -/
theorem factorInput_last (N : ℕ) : (factorInput N).getLast? = some separator := by
  simp [factorInput, List.getLast?_append]

/-- 成员层面的"恰在末位"：`factorInput N` 中含 `im = true` 的字符只有 `#`。 -/
theorem factorInput_mem_im_true_iff (N : ℕ) {c : C4} (hc : c ∈ factorInput N) :
    F4.im (toF4 c) = true ↔ c = separator := by
  unfold factorInput at hc
  rcases List.mem_append.mp hc with hc | hc
  · rcases mem_bitsOfNat hc with rfl | rfl <;> simp [toF4, F4.im, separator]
  · have hc' : c = separator := by simpa using hc
    subst hc'
    simp [separator, toF4, F4.im]

/-- **`encodeC4` 单射**：逐符号 F₄ 解释无损。 -/
theorem encodeC4_injective : Function.Injective encodeC4 := by
  intro l₁ l₂ h
  exact List.map_injective_iff.mpr toF4_injective h

/-- **`factorInput` 单射**：由 `bitsOfNat` 单射与共同尾终止符唯一性（`List.append_cancel_right`）。 -/
theorem factorInput_injective : Function.Injective factorInput := by
  intro N M h
  unfold factorInput at h
  exact bitsOfNat_injective (List.append_cancel_right h)

/-- `encodeC4` 在 `factorInput` 上的分解：数据位 F₄ 串后接一个 `F4.beta`。 -/
theorem encodeC4_factorInput (N : ℕ) :
    encodeC4 (factorInput N) = encodeC4 (bitsOfNat N) ++ [F4.beta] := by
  unfold encodeC4 factorInput
  rw [List.map_append]
  simp [separator, toF4]

/-- 逐位判断：`factorInput N` 的第 `i` 位是 `#` 当且仅当 `i` 等于数据长度。 -/
theorem factorInput_hash_iff (N i : ℕ) :
    (factorInput N).getD i .zero = separator ↔ i = (bitsOfNat N).length := by
  unfold factorInput
  constructor
  · intro h
    by_cases hlt : i < (bitsOfNat N).length
    · have hget : (bitsOfNat N ++ [separator]).getD i .zero =
          (bitsOfNat N).getD i .zero := List.getD_append _ _ _ _ hlt
      rw [hget] at h
      have hmem : (bitsOfNat N).getD i .zero ∈ bitsOfNat N := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      rcases mem_bitsOfNat hmem with hz | ho
      · rw [hz] at h; exact absurd h (by decide)
      · rw [ho] at h; exact absurd h (by decide)
    · by_contra hne
      have hgt : (bitsOfNat N).length < i := by
        have hge : (bitsOfNat N).length ≤ i := Nat.le_of_not_lt hlt
        omega
      have hnone : (bitsOfNat N ++ [separator])[i]? = none := by
        rw [List.getElem?_eq_none]
        simp
        omega
      have hd : (bitsOfNat N ++ [separator]).getD i .zero = .zero := by
        rw [List.getD_eq_getElem?_getD, hnone]
        rfl
      rw [hd] at h
      exact absurd h (by decide)
  · intro hi
    subst hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
    simp

/-- **尾部 token 的逐位虚部**：`factorInput N` 的第 `i` 位虚部为 `true` 当且仅当
`i` 恰为数据长度（即 `#` 恰在末尾，其余位——包括越界默认值——虚部为 `false`）。 -/
theorem factorInput_getD_im (N i : ℕ) :
    F4.im (toF4 ((factorInput N).getD i .zero)) =
      if i = (bitsOfNat N).length then true else false := by
  by_cases hi : i = (bitsOfNat N).length
  · rw [if_pos hi]
    have hhash : (factorInput N).getD i .zero = separator :=
      (factorInput_hash_iff N i).mpr hi
    rw [hhash]
    rfl
  · rw [if_neg hi]
    by_cases hlt : i < (bitsOfNat N).length
    · have hget : (factorInput N).getD i .zero = (bitsOfNat N).getD i .zero := by
        unfold factorInput
        exact List.getD_append _ _ _ _ hlt
      rw [hget]
      have hmem : (bitsOfNat N).getD i .zero ∈ bitsOfNat N := by
        rw [List.getD_eq_getElem _ _ hlt]
        exact List.getElem_mem hlt
      rcases mem_bitsOfNat hmem with hz | ho
      · rw [hz]; rfl
      · rw [ho]; rfl
    · have hgt : (bitsOfNat N).length < i := by
        have hge : (bitsOfNat N).length ≤ i := Nat.le_of_not_lt hlt
        omega
      have hnone : (factorInput N)[i]? = none := by
        unfold factorInput
        rw [List.getElem?_eq_none]
        simp
        omega
      have hd : (factorInput N).getD i .zero = .zero := by
        rw [List.getD_eq_getElem?_getD, hnone]
        rfl
      rw [hd]
      simp [toF4, F4.im]

/-- **`factorInput_token_at_end`**：`#` 恰在最后一位（数据长度处），且它是唯一 `im = true`
的位；其余位（数据位与越界默认）的 `im = false`。 -/
theorem factorInput_token_at_end (N : ℕ) :
    (factorInput N).getD ((bitsOfNat N).length) .zero = separator ∧
      (∀ i, F4.im (toF4 ((factorInput N).getD i .zero)) = true ↔
        i = (bitsOfNat N).length) := by
  constructor
  · exact (factorInput_hash_iff N _).mpr rfl
  · intro i
    rw [factorInput_getD_im]
    by_cases hi : i = (bitsOfNat N).length <;> simp [hi]

/-! ## 第 3 级：`#` 是 token —— 读到即分支 -/

/-- **`#` 必分支（条件版）**：若 `#`（`F4.beta`）在机器字母表中，则读到它的转移结果集恰有
两个元素。这是 `Mp.CBTM.h_branch_rule` 在 `im = true` 分支上的直接实例。

注意：`h_branch_rule` 需要成员假设 `F4.beta ∈ M.alphabet`；对受限机该假设不成立
（`p_cannot_read_hash`），此时 `card = 0`。无条件版见 `hash_card_two_iff`。 -/
theorem hash_forces_branch (M : CBTM) (q : ℕ) (i : ℤ) (hβ : F4.beta ∈ M.alphabet) :
    (M.transition (q, F4.beta, i)).card = 2 := by
  simpa using M.h_branch_rule q F4.beta i hβ

/-- **`▽` 必分支（条件版）**：若 `▽`（`F4.alpha`）在机器字母表中，则读到它的转移结果集
恰有两个元素。 -/
theorem tri_forces_branch (M : CBTM) (q : ℕ) (i : ℤ) (hα : F4.alpha ∈ M.alphabet) :
    (M.transition (q, F4.alpha, i)).card = 2 := by
  simpa using M.h_branch_rule q F4.alpha i hα

/-- **`#` 分支的充要条件**：`card = 2` 当且仅当 `#` 在字母表中。 -/
theorem hash_card_two_iff (M : CBTM) (q : ℕ) (i : ℤ) :
    (M.transition (q, F4.beta, i)).card = 2 ↔ F4.beta ∈ M.alphabet := by
  constructor
  · intro h
    by_contra hβ
    rw [M.h_transition_outside q F4.beta i hβ] at h
    simp at h
  · exact hash_forces_branch M q i

/-- **`▽` 分支的充要条件**：`card = 2` 当且仅当 `▽` 在字母表中。 -/
theorem tri_card_two_iff (M : CBTM) (q : ℕ) (i : ℤ) :
    (M.transition (q, F4.alpha, i)).card = 2 ↔ F4.alpha ∈ M.alphabet := by
  constructor
  · intro h
    by_contra hα
    rw [M.h_transition_outside q F4.alpha i hα] at h
    simp at h
  · exact tri_forces_branch M q i

/-- **读到 `#` 必有两个相异转移结果**（真正的分叉）：`card = 2` 展开为两个相异元素。 -/
theorem hash_two_results (M : CBTM) (q : ℕ) (i : ℤ) (hβ : F4.beta ∈ M.alphabet) :
    ∃ r₁ r₂ : CBTMTransResult,
      r₁ ∈ M.transition (q, F4.beta, i) ∧
        r₂ ∈ M.transition (q, F4.beta, i) ∧ r₁ ≠ r₂ := by
  rcases Finset.card_eq_two.mp (hash_forces_branch M q i hβ) with ⟨r₁, r₂, hne, hset⟩
  refine ⟨r₁, r₂, ?_, ?_, hne⟩
  · rw [hset]; simp
  · rw [hset]; simp

/-- **读到 `▽` 必有两个相异转移结果**。 -/
theorem tri_two_results (M : CBTM) (q : ℕ) (i : ℤ) (hα : F4.alpha ∈ M.alphabet) :
    ∃ r₁ r₂ : CBTMTransResult,
      r₁ ∈ M.transition (q, F4.alpha, i) ∧
        r₂ ∈ M.transition (q, F4.alpha, i) ∧ r₁ ≠ r₂ := by
  rcases Finset.card_eq_two.mp (tri_forces_branch M q i hα) with ⟨r₁, r₂, hne, hset⟩
  refine ⟨r₁, r₂, ?_, ?_, hne⟩
  · rw [hset]; simp
  · rw [hset]; simp

/-- **非空性**：任意 `NTM2` 的 CBTM 像都有全字母表 `{zero, one, alpha, beta}`，因此
`hash_forces_branch` 的前提确实可满足（不是空真命题）。 -/
theorem toCBTM_hash_forces_branch (A : NTM2) (q : ℕ) (i : ℤ) :
    ((NTM2.toCBTM A).transition (q, F4.beta, i)).card = 2 := by
  refine hash_forces_branch (NTM2.toCBTM A) q i ?_
  show F4.beta ∈ ({F4.zero, F4.one, F4.alpha, F4.beta} : Finset F4)
  simp

/-- 非空性（`▽` 版本）：任意 `NTM2` 的 CBTM 像上 `▽` 也必分支。 -/
theorem toCBTM_tri_forces_branch (A : NTM2) (q : ℕ) (i : ℤ) :
    ((NTM2.toCBTM A).transition (q, F4.alpha, i)).card = 2 := by
  refine tri_forces_branch (NTM2.toCBTM A) q i ?_
  show F4.alpha ∈ ({F4.zero, F4.one, F4.alpha, F4.beta} : Finset F4)
  simp

/-- **`#` 不是经典分隔符**：`#` 的虚部为 `true`（读到即触发分支）。 -/
theorem hash_not_classical : F4.im F4.beta = true := rfl

/-- `▽` 也不是经典分隔符：虚部为 `true`。 -/
theorem tri_not_classical : F4.im F4.alpha = true := rfl

/-- **P 机器不能读 `#`**：受限机的字母表 `⊆ {zero, one}`（引 `h_alphabet_subset`），
故 `F4.beta ∉ M.alphabet`。 -/
theorem p_cannot_read_hash (M : CBTM) (hM : M.IsRestricted) : F4.beta ∉ M.alphabet := by
  intro hβ
  have hmem : F4.beta = F4.zero ∨ F4.beta = F4.one := by
    simpa [F4.zero, F4.one] using hM.h_alphabet_subset hβ
  rcases hmem with h | h <;> exact absurd h (by decide)

/-- **P 机器不能读 `▽`**：受限机字母表同理不含 `F4.alpha`。 -/
theorem p_cannot_read_tri (M : CBTM) (hM : M.IsRestricted) : F4.alpha ∉ M.alphabet := by
  intro hα
  have hmem : F4.alpha = F4.zero ∨ F4.alpha = F4.one := by
    simpa [F4.zero, F4.one] using hM.h_alphabet_subset hα
  rcases hmem with h | h <;> exact absurd h (by decide)

/-- 受限机在读到 `#` 时的转移集为空（`h_transition_outside` 的实例）。 -/
theorem restricted_transition_hash_empty (M : CBTM) (hM : M.IsRestricted) (q : ℕ) (i : ℤ) :
    M.transition (q, F4.beta, i) = ∅ :=
  M.h_transition_outside q F4.beta i (p_cannot_read_hash M hM)

/-- 受限机读 `#` 时不会分支：`card ≠ 2`（实际为 `0`）。 -/
theorem p_cannot_read_hash_no_branch (M : CBTM) (hM : M.IsRestricted) (q : ℕ) (i : ℤ) :
    (M.transition (q, F4.beta, i)).card ≠ 2 := by
  rw [restricted_transition_hash_empty M hM q i]
  simp

/-- 受限机（路径接受语义）不接受任何含 `#` 的串：引 `Mp.QChoice.no_restricted_accepts_im_true`。 -/
theorem restricted_no_accepts_hash (M : CBTM) (hM : M.IsRestricted) (w : List F4)
    (hβ : F4.beta ∈ w) : ¬ M.accepts w :=
  Mp.QChoice.no_restricted_accepts_im_true M hM w ⟨F4.beta, hβ, F4.im_beta⟩

/-! ### 与 `TokenChoice.appendToken` 的对应

`TokenChoice.appendToken w` 是 QC 磁带（`Nat → QC.Symbol`）：前 `w.length` 格是经典位
`bitSym`，从 `w.length` 起是 token `⟨0,true⟩`。本文件的输入是有限 F₄/C4 串，尾部 token 是
`# ↦ F4.beta = (true,true)`。二者的 token 实部不同（`appendToken` 的 token 对应 `alpha`），
所以下面的对应在**分支位/尾部结构**层面给出：`f4ToSymbol` 把 `im = true` 的符号都折叠为
标准 token `⟨0,true⟩`，保持 `im` 与经典位。逐位实部对应另见 `appendToken_prefix_encodeC4`。 -/

/-- C4 → QC.Symbol 的带翻译：`0 ↦ ⟨0,false⟩`、`1 ↦ ⟨1,false⟩`，
`▽` 与 `#` 都 ↦ 标准 token `⟨0,true⟩`。 -/
def c4ToSymbol : C4 → QC.Symbol
  | .zero => ⟨0, false⟩
  | .one => ⟨1, false⟩
  | .tri => ⟨0, true⟩
  | .hash => ⟨0, true⟩

/-- F4 → QC.Symbol 的带翻译：`im = true` 的符号（`alpha`/`beta`）都映射为标准 token
`⟨0,true⟩`；`im = false` 的符号按实部映射为经典位。 -/
def f4ToSymbol (s : F4) : QC.Symbol :=
  if F4.im s then ⟨0, true⟩ else ⟨if F4.re s then 1 else 0, false⟩

/-- `f4ToSymbol` 与 `c4ToSymbol` 在 `toF4` 下相容。 -/
theorem f4ToSymbol_toF4 (c : C4) : f4ToSymbol (toF4 c) = c4ToSymbol c := by
  cases c <;> rfl

/-- `f4ToSymbol` 保持虚部（分支位）。 -/
theorem f4ToSymbol_im (s : F4) : (f4ToSymbol s).im = F4.im s := by
  rcases s with ⟨r, im⟩
  cases im <;> cases r <;> rfl

/-- C4 的经典位值：`1 ↦ true`，其余（数据位只有 `0/1`）`↦ false`。 -/
def c4Bit : C4 → Bool
  | .one => true
  | _ => false

/-- 把 `bitsOfNat N` 的 C4 位串解释为 QC 的 Boolean 词（供 `appendToken` 使用）。 -/
def formatWord (N : ℕ) : QC.Decision.Word := (bitsOfNat N).map c4Bit

/-- 在数据位上，`c4ToSymbol` 就是 `Decision.bitSym ∘ c4Bit`。 -/
theorem c4ToSymbol_eq_bitSym {c : C4} (hc : c = .zero ∨ c = .one) :
    c4ToSymbol c = QC.Decision.bitSym (c4Bit c) := by
  rcases hc with rfl | rfl <;> rfl

/-- 把有限 F4 串铺成 QC 磁带：串内逐符号用 `f4ToSymbol`，串后（以及空串）恒为标准 token
`⟨0,true⟩`（与 `TokenChoice.appendToken` 的尾部 token 一致）。 -/
def tapeOfF4 : List F4 → QC.Tape
  | [] => fun _ => ⟨0, true⟩
  | s :: rest => fun n => match n with
      | 0 => f4ToSymbol s
      | k + 1 => tapeOfF4 rest k

/-- 把有限 C4 串铺成 QC 磁带（逐符号 `c4ToSymbol`，串后为标准 token）。 -/
def tapeOfC4 : List C4 → QC.Tape
  | [] => fun _ => ⟨0, true⟩
  | c :: rest => fun n => match n with
      | 0 => c4ToSymbol c
      | k + 1 => tapeOfC4 rest k

/-- `tapeOfF4` 与 `tapeOfC4` 在 `encodeC4` 下相容。 -/
theorem tapeOfF4_encodeC4 (l : List C4) :
    tapeOfF4 (encodeC4 l) = tapeOfC4 l := by
  induction l with
  | nil => rfl
  | cons c rest ih =>
      funext n
      cases n with
      | zero =>
          change f4ToSymbol (toF4 c) = c4ToSymbol c
          exact f4ToSymbol_toF4 c
      | succ k =>
          change tapeOfF4 (encodeC4 rest) k = tapeOfC4 rest k
          exact congrFun ih k

/-- 在串内位置，`tapeOfC4` 就是逐符号的 `c4ToSymbol`。 -/
theorem tapeOfC4_getD (l : List C4) (i : ℕ) (hi : i < l.length) :
    tapeOfC4 l i = c4ToSymbol (l.getD i .zero) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons c rest ih =>
      cases i with
      | zero => simp [tapeOfC4]
      | succ k =>
          simp only [tapeOfC4, List.getD_cons_succ]
          exact ih k (by simpa using hi)

/-- 追加 `#` 不改变磁带：`#` 与串外 token 都映射为标准 token。 -/
theorem tapeOfC4_append_hash (l : List C4) :
    tapeOfC4 (l ++ [.hash]) = tapeOfC4 l := by
  induction l with
  | nil =>
      funext n
      cases n <;> rfl
  | cons c rest ih =>
      funext n
      cases n with
      | zero => rfl
      | succ k => exact congrFun ih k

/-- **仅含 `0/1` 的 C4 串与 `appendToken` 的精确对应**：逐位经典位相同，串后 token 尾相同。 -/
theorem tapeOfC4_eq_appendToken (l : List C4)
    (hl : ∀ c ∈ l, c = .zero ∨ c = .one) :
    tapeOfC4 l = QC.TokenChoice.appendToken (l.map c4Bit) := by
  induction l with
  | nil =>
      funext n
      simp [tapeOfC4, QC.TokenChoice.appendToken]
  | cons c rest ih =>
      have hc : c = .zero ∨ c = .one := hl c (by simp)
      have hrest : ∀ d ∈ rest, d = .zero ∨ d = .one := fun d hd => hl d (by simp [hd])
      funext n
      cases n with
      | zero =>
          simp [tapeOfC4, QC.TokenChoice.appendToken, c4ToSymbol_eq_bitSym hc]
      | succ k =>
          simp only [tapeOfC4, QC.TokenChoice.appendToken, List.map_cons, List.length_cons,
            List.getD_cons_succ]
          rw [ih hrest]
          simp [QC.TokenChoice.appendToken]

/-- **`#` 尾部 token 结构 = `appendToken`**：`encodeC4 (factorInput N)` 铺成的 QC 磁带
（`tapeOfF4`）恰等于 `appendToken (formatWord N)`。 -/
theorem appendToken_eq_encodeC4 (N : ℕ) :
    tapeOfF4 (encodeC4 (factorInput N)) =
      QC.TokenChoice.appendToken (formatWord N) := by
  rw [tapeOfF4_encodeC4]
  unfold factorInput formatWord separator
  rw [tapeOfC4_append_hash]
  exact tapeOfC4_eq_appendToken (bitsOfNat N) (fun c hc => mem_bitsOfNat hc)

/-- **数据位上的逐位对应**：`appendToken` 的前 `|bitsOfNat N|` 格与 `#` 之前的数据位
逐位一致（`c4ToSymbol` 的实部/虚部对应）；`#` 所在格是 token。 -/
theorem appendToken_prefix_encodeC4 (N i : ℕ) (hi : i < (bitsOfNat N).length) :
    QC.TokenChoice.appendToken (formatWord N) i =
      c4ToSymbol ((bitsOfNat N).getD i .zero) := by
  change QC.TokenChoice.appendToken ((bitsOfNat N).map c4Bit) i = _
  rw [← tapeOfC4_eq_appendToken (bitsOfNat N) (fun c hc => mem_bitsOfNat hc)]
  exact tapeOfC4_getD (bitsOfNat N) i hi

/-- **token 尾的位置**：`appendToken (formatWord N)` 的 token 位恰是 `|bitsOfNat N| ≤ n`，
与 `factorInput` 中 `#` 位于数据位之后（`factorInput_token_at_end`）一致。 -/
theorem appendToken_token_iff_format (N n : ℕ) :
    (QC.TokenChoice.appendToken (formatWord N) n).im = true ↔
      (bitsOfNat N).length ≤ n := by
  have h := QC.TokenChoice.appendToken_token_iff (formatWord N) n
  simpa [formatWord, List.length_map] using h

/-- 对照：`TokenChoice.appendToken` 的 token 就是 QC.Symbol 的 `⟨0,true⟩`，在 `(re,im)`
编码下等于 `F4.alpha`（`re = false, im = true`）；而本文件 `#` 是 `F4.beta = (true,true)`。
二者虚部同为 `true`（都触发分支），实部不同。 -/
theorem appendToken_token_eq_alpha :
    QC.TokenChoice.appendToken (formatWord 0) 0 = (⟨0, true⟩ : QC.Symbol) :=
  QC.TokenChoice.appendToken_token_eq (formatWord 0) 0 (by simp [formatWord, bitsOfNat_zero])

/-! ### "读 token = 选择"：引 `SelectionNondet.selection_iff_multiple` -/

/-- 重述 `QC.SelectionNondet.selection_iff_multiple`：在 QC 四公理模型中，"读到
`im = true` 的符号（选择点）"与"后继分叉（多个相异后继）"等价。 -/
theorem selection_iff_multiple_citation (M : QC.Machine) (c : QC.Config) :
    QC.SelectionNondet.SelectionStep M c ↔ QC.SelectionNondet.HasMultipleSucc M c :=
  QC.SelectionNondet.selection_iff_multiple M c

/-- **读 token ⇒ 选择 = 分支**：在 QC 模型中，若当前格局读到 `im = true` 的符号，
则它既是选择点又必有多个相异后继。本文件的 `#` 满足 `im = true`（`hash_not_classical`），
且在 `Mp.CBTM` 中 `hash_two_results` 给出两个相异转移结果（真实分叉）。 -/
theorem hash_branch_is_selection (M : QC.Machine) (c : QC.Config)
    (h : (QC.Read c).im = true) :
    QC.SelectionNondet.SelectionStep M c ∧ QC.SelectionNondet.HasMultipleSucc M c :=
  ⟨h, (QC.SelectionNondet.selection_iff_multiple M c).mp h⟩

/-! ## 第 4 级：与分离的关系（诚实） -/

/-- **格式上的"含 token"恒真（`ContainsImTrue` 版本）**：`factorInput N` 的末位 `#` 即
`F4.beta`，其 `im = true`。 -/
theorem witness_trivial_on_format (N : ℕ) :
    Mp.QChoice.ContainsImTrue (encodeC4 (factorInput N)) := by
  refine ⟨F4.beta, ?_, F4.im_beta⟩
  rw [encodeC4_factorInput]
  simp

/-- **任务字面命题的更正（条件版）**：`ContainsImTrueAligned` 还要求 `IsSymbolAligned`
（4F4 符号块对齐）；在本格式上二者等价。 -/
theorem witness_trivial_on_format_aligned_iff (N : ℕ) :
    Mp.QChoice.ContainsImTrueAligned (encodeC4 (factorInput N)) ↔
      Mp.IsSymbolAligned (encodeC4 (factorInput N)) := by
  constructor
  · intro h; exact h.1
  · intro hal; exact ⟨hal, witness_trivial_on_format N⟩

/-- 对齐条件下，`ContainsImTrueAligned` 版本成立。 -/
theorem witness_trivial_on_format_of_aligned (N : ℕ)
    (hal : Mp.IsSymbolAligned (encodeC4 (factorInput N))) :
    Mp.QChoice.ContainsImTrueAligned (encodeC4 (factorInput N)) :=
  (witness_trivial_on_format_aligned_iff N).mpr hal

/-- **反例**：`N = 1` 时 `encodeC4 (factorInput 1) = [F4.one, F4.beta]`，长度为 2，而
`flat4F4` 的像长度恒为 `4` 的倍数，故它不是符号对齐串。 -/
theorem factorInput_one_not_aligned :
    ¬ Mp.IsSymbolAligned (encodeC4 (factorInput 1)) := by
  rintro ⟨wS, hwS⟩
  have hlen := congrArg List.length hwS
  rw [Mp.flat4F4_length] at hlen
  have h1 : (encodeC4 (factorInput 1)).length = 2 := by
    simp [encodeC4, factorInput, bitsOfNat_one, separator, toF4]
  rw [h1] at hlen
  omega

/-- **字面无条件版为假**：`ContainsImTrueAligned (encodeC4 (factorInput 1))` 不成立。
因此任务规格中"对任意 `N` 恒成立"的 `ContainsImTrueAligned` 版本不能用本格式证明；
本文件以 `witness_trivial_on_format`（`ContainsImTrue` 版）+ 对齐条件版 + 反例替代。 -/
theorem witness_not_aligned_one :
    ¬ Mp.QChoice.ContainsImTrueAligned (encodeC4 (factorInput 1)) := by
  rw [witness_trivial_on_format_aligned_iff]
  exact factorInput_one_not_aligned

/-- **去掉 `#` 的数据串不含任何 `im = true` 符号**：`encodeC4 (bitsOfNat N)` 的符号全为
`0/1`（`im = false`）。 -/
theorem dataInput_im_false (N : ℕ) :
    ∀ s ∈ encodeC4 (bitsOfNat N), F4.im s = false := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨c, hc, rfl⟩
  rcases mem_bitsOfNat hc with rfl | rfl <;> rfl

/-- 去掉 `#` 后，"含 token"恒假。 -/
theorem dataInput_not_containsImTrue (N : ℕ) :
    ¬ Mp.QChoice.ContainsImTrue (encodeC4 (bitsOfNat N)) := by
  rintro ⟨s, hs, him⟩
  have hf := dataInput_im_false N s hs
  rw [hf] at him
  exact Bool.false_ne_true him

/-- 本输入格式的像：`{ encodeC4 (factorInput N) | N : ℕ }`。 -/
def FormatImage : Set (List F4) := { w | ∃ N : ℕ, w = encodeC4 (factorInput N) }

/-- 本格式像上的"含 token"语言（`im = true` 至少出现一次）。 -/
def FormatTokenLang : Set (List F4) :=
  { w | w ∈ FormatImage ∧ ∃ s ∈ w, F4.im s = true }

/-- **在格式像上"含 token"恒真**：`FormatTokenLang = FormatImage`——该谓词在格式像上
没有区分力（不随 `N` 变化）。 -/
theorem formatTokenLang_eq_image : FormatTokenLang = FormatImage := by
  ext w
  constructor
  · intro hw; exact hw.1
  · rintro ⟨N, rfl⟩
    exact ⟨⟨N, rfl⟩, witness_trivial_on_format N⟩

/-- **非平凡性对照**：格式像上"含 token"恒真，而把 `#` 去掉的数据串恒假——"含 token"
的真值完全由 `#` 是否出现（token 模式）决定，不由数据位 `N` 决定。 -/
theorem token_witness_only_depends_on_hash (N : ℕ) :
    Mp.QChoice.ContainsImTrue (encodeC4 (factorInput N)) ∧
      ¬ Mp.QChoice.ContainsImTrue (encodeC4 (bitsOfNat N)) :=
  ⟨witness_trivial_on_format N, dataInput_not_containsImTrue N⟩

/-- **仅凭该输入格式不能得到分离见证**（诚实的框架内说明）：

1. 格式像上"含 token"恒真（`FormatTokenLang = FormatImage`），不能作为随 `N` 变化的见证；
2. 去掉 `#` 的数据串"含 token"恒假，故"含 token"只反映 token 模式，不含计算内容；
3. 受限域上的标记语言没有计算内容（引 `QC.Padding.markerLang_in_P_0`）。

框架分离（`Mp.QChoice.bqp_ne_P_F` / `containsImTrueAligned_not_in_P_F`）依赖受限机
**不能读 `im = true`** 这一字母表限制，而不是本格式的真值模式；其字面见证语言
`ContainsImTrueAligned` 在本格式像上甚至不恒成立（`N = 1` 即反例，见
`witness_not_aligned_one`）。 -/
theorem no_separation_from_format_alone :
    FormatTokenLang = FormatImage ∧
      (∀ w, w ∈ FormatImage → w ∈ Mp.QChoice.ContainsImTrue) ∧
      (∀ N, encodeC4 (bitsOfNat N) ∉ Mp.QChoice.ContainsImTrue) ∧
      QC.Padding.IsP_0 QC.Padding.MarkerLang := by
  refine ⟨formatTokenLang_eq_image, ?_, ?_, QC.Padding.markerLang_in_P_0⟩
  · intro w hw
    rcases hw with ⟨N, rfl⟩
    exact witness_trivial_on_format N
  · intro N
    exact dataInput_not_containsImTrue N

/-- 引用：框架内见证语言 `ContainsImTrueAligned` 不在 `P_F` 中（`Mp.QChoice`）。 -/
theorem framework_containsImTrueAligned_not_in_P_F :
    ¬ Mp.IsP_F Mp.QChoice.ContainsImTrueAligned :=
  Mp.QChoice.containsImTrueAligned_not_in_P_F

/-- **BQP 需要概率层（诚实标注）**：当前框架中 `IsBQP_aligned` 与 `InBQP` 都是 top
（`QC.BQPDegeneracy.bqp_aligned_top`、`QC.Separation.inBQP_any`），`BQP_F_aligned = univ`，
`P_F ⊊ univ` 且 `P_F ≠ univ`。这说明一次选择 + 存在量词的"BQP"语义退化为 NP 型/全集，
并不携带概率信息；真正的 BQP 语义需要概率层——见 `QC.BQPClass.acceptProb`、
`QC.Shor.successProb`、`QC.ShorEnd.mass` / `end_to_end`，以及
`QC.SelectionNondet.kappa_one_not_enough`（同一 κ = 1 下 NP 型与 BQP 型通过语义不同）。 -/
theorem bqp_needs_probability :
    (∀ L : Set (List F4), Mp.QChoice.IsBQP_aligned L) ∧
      (∀ L : QC.Decision.Word → Prop, QC.BQPClass.InBQP L) ∧
      (Mp.QChoice.BQP_F_aligned = Set.univ) ∧
      (Mp.P_F ⊆ Mp.QChoice.BQP_F_aligned ∧
        ¬ (Mp.QChoice.BQP_F_aligned ⊆ Mp.P_F)) ∧
      (Mp.P_F ≠ Set.univ) := by
  refine ⟨QC.BQPDegeneracy.bqp_aligned_top, QC.Separation.inBQP_any,
    QC.BQPDegeneracy.bqp_F_aligned_eq_univ, QC.BQPDegeneracy.p_F_lt_top,
    QC.BQPDegeneracy.p_F_ne_top⟩

/-- **P ≠ BQP 的归约骨架（引用 `QC/Separation`）**：若搜索版分解 ∉ FP
（`¬ SearchFP FactorSearch polyComp`，公开问题）且二分归约与 `SearchBQP FactorSearch`
成立，则 `P ≠ BQP`。本文件不证明前提 `hnot`。 -/
theorem p_ne_bqp_reduction_citation
    {M : ℕ → ℕ} {polyComp : (ℕ → ℕ) → Prop}
    (hred : QC.Separation.BinarySearchReduction QC.Separation.FactorSearch M polyComp)
    (hSearch : QC.Separation.SearchBQP QC.Separation.FactorSearch)
    (hnot : ¬ QC.Separation.SearchFP QC.Separation.FactorSearch polyComp) :
    ¬ QC.Separation.P_eq_BQP :=
  QC.Separation.factoring_search_not_FP_imp_P_ne_BQP hred hSearch hnot

/-! ## 公理审计 -/

#print axioms toF4_ofF4
#print axioms ofF4_toF4
#print axioms toF4_injective
#print axioms toF4_surjective
#print axioms c4EquivF4
#print axioms im_toF4_zero
#print axioms im_toF4_one
#print axioms im_toF4_tri
#print axioms im_toF4_hash
#print axioms tri_is_alpha
#print axioms hash_is_beta
#print axioms bitsOfNat_injective
#print axioms encodeC4_injective
#print axioms factorInput_injective
#print axioms factorInput_token_at_end
#print axioms factorInput_mem_im_true_iff
#print axioms hash_forces_branch
#print axioms tri_forces_branch
#print axioms hash_card_two_iff
#print axioms tri_card_two_iff
#print axioms hash_two_results
#print axioms tri_two_results
#print axioms toCBTM_hash_forces_branch
#print axioms toCBTM_tri_forces_branch
#print axioms hash_not_classical
#print axioms p_cannot_read_hash
#print axioms p_cannot_read_tri
#print axioms restricted_transition_hash_empty
#print axioms p_cannot_read_hash_no_branch
#print axioms restricted_no_accepts_hash
#print axioms appendToken_eq_encodeC4
#print axioms appendToken_prefix_encodeC4
#print axioms appendToken_token_iff_format
#print axioms selection_iff_multiple_citation
#print axioms hash_branch_is_selection
#print axioms witness_trivial_on_format
#print axioms witness_trivial_on_format_aligned_iff
#print axioms witness_trivial_on_format_of_aligned
#print axioms factorInput_one_not_aligned
#print axioms witness_not_aligned_one
#print axioms formatTokenLang_eq_image
#print axioms token_witness_only_depends_on_hash
#print axioms no_separation_from_format_alone
#print axioms bqp_needs_probability
#print axioms p_ne_bqp_reduction_citation

end InputFormat
end QC
