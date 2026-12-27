/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFTCompile

/-!
# QC.QFTUniformBits：位长度均匀性接口与 QFT 族的无条件均匀性

本文件是路线图 E1 的收尾步骤（只新增本文件；不改 `lakefile.toml`、`QC.lean`、
`Main.lean`；不 commit）。

## 动机：旧界字段的形状问题

`QC/UniformInterface.lean` 的旧接口是

    structure UniformWitness ... where
      desc : ℕ → ℕ
      poly : ℕ → ℕ
      isPoly : CBTMPoly.IsPolynomial poly
      correct : ∀ n, D n (desc n) = F n
      bounded : ∀ n, desc n ≤ poly n

它把“描述大小”写成**自然数值**被多项式控制。对**逐门表编码**这个形状不可能满足：
`QC/QFTCompile.lean` 已给出 `compileQFT n` 门表（门数 `Θ(n²)`）、
`eval_compile : evalList n (compile n) = qftMatrix n`、`compile_length_le`、编码/解码与
`decodeQFT_descQFT`，但单射门表编码的自然数值随 `n` 指数增长（`QC/QFTCompile.lean`
文件头诚实标注 1 记录的张力），故旧 `bounded` 只能作为
`qft_uniform_witness_conditional` 的假设。本文件把界改为**位长度界**

    boundedBits : ∀ n, desc n < 2 ^ (poly n)

（等价于 `bitLen (desc n) ≤ poly n`），并给出一个多项式位长度的门表编码 + 解码器，
使 QFT 族的均匀性**无条件**成立。

## 分级内容与主定理名

### 第 1 级：位长度接口

* `bitLen m := if m = 0 then 0 else Nat.log2 m + 1`；基本引理
  `bitLen_zero`、`bitLen_eq_zero_iff`、`bitLen_pos_of_ne_zero`、
  **`lt_two_pow_iff_bitLen_le`**、`bitLen_le_iff_lt_pow`。
  选该约定使 `m < 2^k ↔ bitLen m ≤ k` 对 `m = 0, k = 0` 也成立
  （若用 `Nat.log2 m + 1`，则 `m = 0, k = 0` 时两边分别真、假）。
* `UniformWitnessBits D F`（字段 `desc`、`poly`、`isPoly`、`correct`、`boundedBits`），
  以及 `UniformWitnessBits.desc_lt_pow`、`bitLen_desc_le_poly`、`decode_eq`、
  `poly_isPolynomial`。
* **`boundedBits_iff_bitLen`**：两种写法逐点等价。
* **`uniformWitness_to_bits`**：旧见证 ⇒ 位长度见证（取 `poly' n = W.poly n + 1`；
  `desc n ≤ poly n < 2^(poly n) ≤ 2^(poly n+1)`）；以及
  `uniformWitness_nonempty_to_bits`、`uniformCircuitFamily_to_bits`。
  注意：旧接口仍可由“从 `n` 重算”的解码器满足（`QC/QFTDecoder.lean`）；本文件证明的是
  旧界与本文件的门表编码不相容（`bounded_value_not_bits`、第 5 级）。

### 第 2 级：紧凑门表编码与解码

门表 `List (QOp n)`。块宽度 `w n = 5n+10`，基数 `base n = 2^(w n)`。

* `encOp`：`identity↦0`、`hadamardTop↦1`、`bitRev↦2`、
  `ctrlPhase m j k↦3+8(j+m*k)`、`lift m op↦4+8*encOp m op`。
* `decOpFromRaw?`：原始数值解码（非法回退 `none`）；**`decOpFromRaw?_encOp`**：
  对任意 `QOp n`（包括相位指数 `k` 任意大）互逆。
* `OpSmall`：`ctrlPhase` 的相位指数 `k ≤ n`，`lift` 递归保持；编译器门表均满足
  （`compileQFT_opSmall`）。小门数字 `smallDigit n op = 2(encOp+1)` 为偶数且小于
  `base n`（`smallDigit_lt_base`）。
* **`baseEnc`**：全小门列表按 `base n` 逐位编码（最低位是第一门，末尾补 0）。
  小门数字均为偶数，故 `baseEnc` 为偶数（`baseEnc_even`）。
* **`encList`**：若全小门，用 `baseEnc`（偶数）；否则用
  `2 * QFTCompile.encodeList n l + 1`（奇数）回退。奇偶性使解码器无歧义分派。
* **`decList`**：偶数分支用 `baseDec`（块解码）并做往返校验；奇数分支用
  `QFTCompile.decodeList` 并做往返校验；校验失败返回 `[]`。
* 机检：
  - **`decList_encList : decList n (encList n l) = l`，对全部 `l` 成立**；
  - **`encList_injective`**；
  - **`encList_lt_pow`**：对全小门列表 `l`，
    `encList n l < 2 ^ (w n * (l.length + 1))`（更强形式 `encList_lt_pow_length`：
    `< 2 ^ (w n * l.length)`）；
  - `decList_nonempty_implies_encList`、`decList_eq_nil_of_not_mem_range`：
    “垃圾输入返回 `[]`”的精确形式（非空解码结果必为合法编码）；
  - `baseDec_baseEnc`：块解码是块编码的左逆。

**关于 `encList_lt_pow` 的假设（诚实说明）**：`ctrlPhase` 的 `k : ℕ` 无界，故 `QOp n`
在 `n ≥ 2` 时无限；对任意门表不存在统一位长度界。本编码对“小门列表”（编译器产生的
门表全部是小门）给出多项式位长度界；含无界 `k` 的列表走回退编码，仅保证
`decList_encList` 与可判定性，不保证位长度界。这不是技术遗漏，而是信息量所迫。

### 第 3 级：QFT 族的无条件均匀性

* `gateDecoder n c := evalList n (decList n c)`：固定的门表解释器（不随族选择）。
* **`gateDecoder_encList`**：`gateDecoder n (encList n l) = evalList n l`。
* `qftDescBits n := encList n (compileQFT n)`；
  `qftPolyBits n := w n * ((compileQFT n).length + 1)`。
* **`qftDescBits_lt_pow`**：`qftDescBits n < 2^(qftPolyBits n)`（无条件）。
* **`gateDecoder_desc`**：`gateDecoder n (qftDescBits n) = qftFamily n`
  （引 `eval_compileQFT`）。
* **`qftPolyBits_le_cubic`**：显式立方界 `qftPolyBits n ≤ 15(n+1)^3`（直接由
  `compile_length_le` 得）；**`qftPolyBits_isPolynomial`** 由它立得（取 `d=3, C=15`）。
* **`qftUniformWitnessBits : UniformWitnessBits gateDecoder qftFamily`**（四字段填满）。
* **`qftUniformityObligationBits`**：`Nonempty (UniformWitnessBits gateDecoder qftFamily)`；
  另有显式 `Prop` 定义 `QFTUniformityObligationBits` 与
  `qftUniformityObligationBits_discharged`。

### 第 4 级：诚实边界与对照

**`bounded_value_not_bits`** 机检三条：

1. `qftPolyBits` 是多项式；
2. 存在 `n`（`n = 2` 即反例）使 `qftPolyBits n < qftDescBits n`
   （`qftPolyBits_lt_qftDescBits_two`：`qftPolyBits 2 ≤ 140 < 2^16 ≤ qftDescBits 2`）；
3. 更强地，没有任何多项式控制 `qftDescBits` 的自然数值
   （`qftDescBits_not_isPolynomial`、`not_exists_polynomial_bound_qftDescBits`）。

支撑下界：`compileQFT_length_ge`（门数 `n+1 ≤ L`）、`baseEnc_ge_base_pow_pred` 与
**`qftDescBits_ge_pow`**（`n ≥ 1` 时 `2^(4n²) ≤ qftDescBits n`；实际数值量级为
`2^{Θ(n³)}`，这里只取易证下界）。

## 文件头要求的五点诚实标注

1. **位长度界是描述“大小”的正确形状。** 旧 `UniformWitness.bounded : desc n ≤ poly n`
   约束自然数值；门表编码的数值随门数指数增长，故旧形状与门表编码不符（v1.41 记录的
   张力；`QC/QFTCompile.lean` 诚实标注 1）。位长度界 `desc n < 2^(poly n)` 才是
   “描述占多少位被多项式控制”的正确形式；`uniformWitness_to_bits` 说明旧界严格更强。
2. **“多项式时间”仍未形式化。** 位长度多项式 ≠ 编译/解码/求值的运行时间多项式；
   本工程没有时间模型（`CBTMPoly` 的时间界只用于抽象 P 类比，未与 `compileQFT`、
   `decList`、`evalList` 连接）。本文件没有证明：编码、解码、求值可由统一图灵机在
   多项式时间内完成；`gateDecoder` 也没有被证明是多项式时间可计算的。
3. **编码/解码器是 QFT 族的门表解释器。** `gateDecoder = fun n c => evalList n (decList n c)`
   是固定函数，不随电路族选择；`encList`/`decList` 是固定编码/解码方案。这与
   `UniformInterface.selfDecoder_vacuous` 的“随族自选解码器”平凡构造不同。但它仍只是
   **函数层**的固定，不是“编译器运行时间”的证明。
4. **`bitLen` 的选择与 `boundedBits` 的等价性。** 取
   `bitLen m = if m = 0 then 0 else Nat.log2 m + 1`；`lt_two_pow_iff_bitLen_le` 与
   `boundedBits_iff_bitLen` 机检 `m < 2^k ↔ bitLen m ≤ k` 的逐点等价（`m = 0` 也成立）。
5. **基本门分解仍待办。** 本文件的 `QOp` 把 `bitRev`（比特反序）作为**原始门**；
   `QC/QFTGates.lean` 只机检了 `n=1,2` 的分解。把 `bitRev` 分解为 SWAP 网络、把
   `ctrlPhase`/`lift` 等接到标准基本门集并证明门数多项式界，仍是 E1 的未完成工程。
   （这与均匀性接口是两件事：`bitRev` 作为语法操作不阻碍本文件的均匀性证明。）

## 额外诚实边界（本文件新增）

6. **紧凑编码只覆盖小门列表。** `encList_lt_pow` 需要 `∀ op ∈ l, OpSmall n op`；
   编译器门表满足（`compileQFT_opSmall`），但含任意大相位指数 `k` 的列表无统一位长度界。
   回退分支借用 `QFTCompile.encodeList` 的 pair 编码；`decList` 的往返校验保证垃圾返回 `[]`。
7. **`qftDescBits` 的下界不等于“最小编码”。** 它说明**本编码**的自然数值指数增长；
   不排除存在其他描述方案（例如 `QC/QFTDecoder.lean` 的“从 `n` 重算”投影解码器，旧接口下
   `desc n = n`）满足旧界。旧接口本身不是矛盾；矛盾的是“门表解释器 + 门表编码 +
   自然数值界”这一组合。因此 `no_old_witness_with_qftDescBits` 的结论限定在
   `W.desc = qftDescBits`。
8. **没有证明 `gateDecoder` 的“最短性”或唯一性**：`decList` 的往返校验使每个非空输出
   对应合法编码，但解码出的门表不保证是唯一/最短门表，也不保证运行时间。
9. **没有使用 `sorry`/`admit`/自造 axiom/`native_decide`**；文末附 `#print axioms`。

## 第 5 级：与旧条件定理的对照

* **`encList_compileQFT_not_polynomial_bounded`**：
  `¬ ∃ poly, IsPolynomial poly ∧ ∀ n, encList n (compileQFT n) ≤ poly n`。
  即 `QC/QFTCompile.lean` 的 `qft_uniform_witness_conditional` 的 `hbounded` 假设
  在本编码下不可满足。（该条件定理本身使用的是 `QFTCompile.decodeQFT`/`descQFT`；
  本文件不声称对那一对 pair 编码证明了同样的否定，只对本文件的新编码证明。）
* `no_old_witness_with_qftDescBits`：若旧 `UniformWitness` 的描述恰为 `qftDescBits`，
  则 `bounded` 与 `not_exists_polynomial_bound_qftDescBits` 矛盾。
* 替代关系：`qftUniformWitnessBits` 以**无条件**的位长度见证取代旧条件定理；
  旧 `qft_uniform_witness_conditional` 中唯一未证的 `bounded` 假设在旧形状下对本编码
  不可能成立，而在新形状下由 `qftDescBits_lt_pow` 无条件给出。

## 机检状态

全部定理机检通过，无 `sorry`/`admit`/自造公理/`native_decide`；exit 0；
本文件只新增 `QC/QFTUniformBits.lean`，不改 `lakefile.toml`、`QC.lean`、`Main.lean`
或其他模块；不 commit。文末附 `#print axioms` 审计（均只依赖
`propext`、`Classical.choice`、`Quot.sound`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false

namespace QC
namespace QFTUniformBits

open QC.QFTCompile
open QC.QFTRec
open QC.UniformIface

noncomputable section

/-! ## 第 1 级：位长度界与 `UniformWitnessBits` -/

/-- **位长度**：非零自然数的二进制位数；`bitLen 0 = 0`。

选这个约定是为了让 `m < 2 ^ k ↔ bitLen m ≤ k` 对 `m = 0` 与 `k = 0` 也成立
（若用 `Nat.log2 m + 1`，则 `m = 0, k = 0` 时两边分别真、假）。 -/
def bitLen (m : ℕ) : ℕ := if m = 0 then 0 else Nat.log2 m + 1

/-- `bitLen 0 = 0`。 -/
theorem bitLen_zero : bitLen 0 = 0 := rfl

/-- `bitLen m = 0` 当且仅当 `m = 0`。 -/
theorem bitLen_eq_zero_iff {m : ℕ} : bitLen m = 0 ↔ m = 0 := by
  by_cases hm : m = 0
  · subst hm
    simp [bitLen]
  · simp [bitLen, hm]

/-- 非零自然数的位长度为正。 -/
theorem bitLen_pos_of_ne_zero {m : ℕ} (hm : m ≠ 0) : 0 < bitLen m := by
  simp [bitLen, hm]

/-- **位长度界的基本等价**：`m < 2 ^ k` 当且仅当 `m` 的位长度不超过 `k`。 -/
theorem lt_two_pow_iff_bitLen_le {m k : ℕ} : m < 2 ^ k ↔ bitLen m ≤ k := by
  by_cases hm : m = 0
  · subst hm
    simp [bitLen]
  · have hlog : Nat.log2 m < k ↔ m < 2 ^ k := Nat.log2_lt hm
    simp only [bitLen, if_neg hm]
    rw [← hlog]
    exact Nat.lt_iff_add_one_le

/-- 上述等价的改写：`bitLen m ≤ k` 当且仅当 `m < 2 ^ k`。 -/
theorem bitLen_le_iff_lt_pow {m k : ℕ} : bitLen m ≤ k ↔ m < 2 ^ k :=
  lt_two_pow_iff_bitLen_le.symm

/-- **位长度版均匀性见证**：与 `UniformWitness` 相同，但界字段是位长度界
`desc n < 2 ^ (poly n)`（等价于 `bitLen (desc n) ≤ poly n`）。 -/
structure UniformWitnessBits {idx : ℕ → Type} (D : Decoder idx) (F : GenCircuitFamily idx) where
  /-- 第 `n` 个电路的编码（自然数）。 -/
  desc : ℕ → ℕ
  /-- 位长度多项式界。 -/
  poly : ℕ → ℕ
  /-- 界函数是多项式的（`CBTMPoly.IsPolynomial`）。 -/
  isPoly : CBTMPoly.IsPolynomial poly
  /-- **描述正确性**：固定解码器把第 `n` 个编码解回第 `n` 个电路。 -/
  correct : ∀ n : ℕ, D n (desc n) = F n
  /-- **位长度界**：`desc n < 2 ^ (poly n)`。 -/
  boundedBits : ∀ n : ℕ, desc n < 2 ^ (poly n)

namespace UniformWitnessBits

/-- 见证的位长度界：`desc n < 2 ^ (poly n)`。 -/
theorem desc_lt_pow {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitnessBits D F) (n : ℕ) : W.desc n < 2 ^ (W.poly n) :=
  W.boundedBits n

/-- 位长度界写成 `bitLen` 形式：`bitLen (desc n) ≤ poly n`。 -/
theorem bitLen_desc_le_poly {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitnessBits D F) (n : ℕ) : bitLen (W.desc n) ≤ W.poly n :=
  lt_two_pow_iff_bitLen_le.mp (W.boundedBits n)

/-- 见证的正确性：解码 `desc n` 得到 `F n`。 -/
theorem decode_eq {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitnessBits D F) (n : ℕ) : D n (W.desc n) = F n :=
  W.correct n

/-- 见证的界函数是多项式的。 -/
theorem poly_isPolynomial {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitnessBits D F) : CBTMPoly.IsPolynomial W.poly :=
  W.isPoly

end UniformWitnessBits

/-- **两个界形状的逐点等价**：`desc n < 2 ^ (poly n)` 对所有 `n` 成立，当且仅当
`bitLen (desc n) ≤ poly n` 对所有 `n` 成立。 -/
theorem boundedBits_iff_bitLen {f g : ℕ → ℕ} :
    (∀ n : ℕ, f n < 2 ^ (g n)) ↔ (∀ n : ℕ, bitLen (f n) ≤ g n) := by
  constructor
  · intro h n
    exact lt_two_pow_iff_bitLen_le.mp (h n)
  · intro h n
    exact lt_two_pow_iff_bitLen_le.mpr (h n)

/-- **旧接口蕴含位长度接口**：取 `poly' n = poly n + 1`。

由 `desc n ≤ poly n < 2 ^ (poly n) ≤ 2 ^ (poly n + 1)` 即得位长度界。
这说明旧的自然数值界比位长度界更强；第 4 级将机检：对门表编码，旧界**不可满足**。 -/
def uniformWitness_to_bits {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitness D F) : UniformWitnessBits D F where
  desc := W.desc
  poly := fun n => W.poly n + 1
  isPoly := by
    simpa using CBTMPoly.isPolynomial_add W.isPoly (CBTMPoly.isPolynomial_const 1)
  correct := W.correct
  boundedBits := by
    intro n
    have hle : W.desc n ≤ W.poly n := W.bounded n
    calc W.desc n ≤ W.poly n := hle
      _ < 2 ^ (W.poly n) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (W.poly n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)

/-- `Nonempty` 形式的旧接口 ⇒ 位长度接口。 -/
theorem uniformWitness_nonempty_to_bits {idx : ℕ → Type} {D : Decoder idx}
    {F : GenCircuitFamily idx} (h : Nonempty (UniformWitness D F)) :
    Nonempty (UniformWitnessBits D F) := by
  obtain ⟨W⟩ := h
  exact ⟨uniformWitness_to_bits W⟩

/-- `UniformCircuitFamily`（旧接口的谓词形式）⇒ 位长度见证存在。 -/
theorem uniformCircuitFamily_to_bits {idx : ℕ → Type} {D : Decoder idx}
    {F : GenCircuitFamily idx} (h : UniformCircuitFamily D F) :
    Nonempty (UniformWitnessBits D F) :=
  uniformWitness_nonempty_to_bits h

end

/-! ## 第 2 级：紧凑门表编码与解码器 -/

/-- 块宽度（多项式）：`w n = 5n + 10`。每个“小门”在块编码中占一个 `w n` 位的块。 -/
def w (n : ℕ) : ℕ := 5 * n + 10

/-- 块基数：`base n = 2 ^ (w n)`。 -/
def base (n : ℕ) : ℕ := 2 ^ w n

/-- “小门”的判定（可计算布尔值）：`ctrlPhase` 的相位指数参数不超过当前比特数 `n`；
`lift` 递归保持；其余构造子总是小门。

`compileQFT n` 产生的门都是小门：`ctrlPhase m j (m - j.val)` 的参数不超过 `m < m+1`。 -/
def opSmall : (n : ℕ) → QOp n → Bool
  | 0, .identity _ => true
  | m + 1, .identity _ => true
  | m + 1, .hadamardTop _ => true
  | m + 1, .bitRev _ => true
  | m + 1, .ctrlPhase _ _ k => decide (k ≤ m + 1)
  | m + 1, .lift _ op => opSmall m op

/-- 命题形式的小门判定：`OpSmall n op := opSmall n op = true`。 -/
def OpSmall (n : ℕ) (op : QOp n) : Prop := opSmall n op = true

/-- 整数列表的“全体成员都是小门”判定。 -/
def fitsBase (n : ℕ) (l : List (QOp n)) : Bool :=
  l.all (opSmall n)

/-- **门编码（原始数值）**：标签加参数，**不依赖**块宽度。

* `identity ↦ 0`、`hadamardTop ↦ 1`、`bitRev ↦ 2`；
* `ctrlPhase m j k ↦ 3 + 8 * (j + m * k)`（载荷 `j + m*k` 唯一可逆，`j : Fin m`）；
* `lift m op ↦ 4 + 8 * encOp m op`。

这个编码对**所有** `QOp n`（包括任意大的相位指数 `k`）单射；对小门其值远小于 `base n`
（见 `encOp_add_two_le_half_base`）。 -/
def encOp : (n : ℕ) → QOp n → ℕ
  | _, .identity _ => 0
  | _, .hadamardTop _ => 1
  | _, .bitRev _ => 2
  | m + 1, .ctrlPhase _ j k => 3 + 8 * (j.val + m * k)
  | m + 1, .lift _ op => 4 + 8 * encOp m op

/-- **从原始数值解码门**：对非法编码安全回退到 `none`；对任意大参数也有效。 -/
def decOpFromRaw? : (n : ℕ) → ℕ → Option (QOp n)
  | 0, c => if c = 0 then some (QOp.identity 0) else none
  | m + 1, c =>
      if c = 0 then some (QOp.identity (m + 1))
      else if c = 1 then some (QOp.hadamardTop m)
      else if c = 2 then some (QOp.bitRev m)
      else
        match c % 8 with
        | 3 =>
            let p := c / 8
            if h : 0 < m then
              some (QOp.ctrlPhase m ⟨p % m, Nat.mod_lt p h⟩ (p / m))
            else none
        | 4 => Option.map (QOp.lift m) (decOpFromRaw? m (c / 8))
        | _ => none

/-- 小门在块编码中的数字：`2 * (encOp + 1)`，**偶数且非零**。

偶数性保证小门列表的块编码值为偶数（`base n` 也是偶数），从而可用奇偶性区分
“紧凑块编码”与“回退编码”。 -/
def smallDigit (n : ℕ) (op : QOp n) : ℕ :=
  2 * (encOp n op + 1)

/-- **紧凑块编码**：小门列表按 `base n` 逐位编码（最低位是第一个门），末尾自然补零。
所有数字都是偶数且小于 `base n`（在 `OpSmall` 假设下）。 -/
def baseEnc (n : ℕ) : List (QOp n) → ℕ
  | [] => 0
  | op :: rest => smallDigit n op + base n * baseEnc n rest

/-- **门表编码**：若所有门都是小门，用紧凑块编码 `baseEnc`（偶数）；
否则用 `QFTCompile.encodeList` 的 pair 编码加上奇偶标签 `2 * _ + 1`（奇数）。

奇偶性使解码器能无歧义地区分两个分支；`compileQFT n` 的列表全由小门组成，故走紧凑分支，
其编码值有第 2 级的位长度多项式界。 -/
def encList (n : ℕ) (l : List (QOp n)) : ℕ :=
  if fitsBase n l then baseEnc n l
  else 2 * QFTCompile.encodeList n l + 1

/-- 块编码的列表解码（燃料版本）：每次读一个 `base n` 进制数字。 -/
def baseDecAux (n : ℕ) : ℕ → ℕ → List (QOp n)
  | 0, _ => []
  | fuel + 1, c =>
      let d := c % base n
      if d = 0 then []
      else if d % 2 = 1 then []
      else
        match decOpFromRaw? n (d / 2 - 1) with
        | some op => op :: baseDecAux n fuel (c / base n)
        | none => []

/-- 块编码的列表解码（以编码值为燃料）。 -/
def baseDec (n : ℕ) (c : ℕ) : List (QOp n) :=
  baseDecAux n c c

/-- **门表解码器**（对任意 `ℕ` 安全）：

* 偶数编码：先按块编码解码，再做往返校验 `encList n l = c`，校验失败返回 `[]`；
* 奇数编码：按 `QFTCompile.decodeList` 解码回退分支，再做同样校验，失败返回 `[]`。

因此 `decList n c` 非空时 `c` 必是某个门表的编码；垃圾输入返回 `[]`
（见 `decList_eq_nil_of_not_mem_range`）。 -/
def decList (n : ℕ) (c : ℕ) : List (QOp n) :=
  if c % 2 = 0 then
    let l := baseDec n c
    if encList n l = c then l else []
  else
    let l := QFTCompile.decodeList n (c / 2)
    if encList n l = c then l else []

/-! ### 基本算术与门编码/解码的互逆 -/

/-- `(3 + 8p) % 8 = 3`。 -/
private theorem mod_eight_tag3 (p : ℕ) : (3 + 8 * p) % 8 = 3 := by
  simpa using Nat.add_mul_mod_self_left 3 8 p

/-- `(3 + 8p) / 8 = p`。 -/
private theorem div_eight_tag3 (p : ℕ) : (3 + 8 * p) / 8 = p := by
  have h := Nat.add_mul_div_left 3 p (by decide : 0 < 8)
  simpa using h

/-- `(4 + 8p) % 8 = 4`。 -/
private theorem mod_eight_tag4 (p : ℕ) : (4 + 8 * p) % 8 = 4 := by
  simpa using Nat.add_mul_mod_self_left 4 8 p

/-- `(4 + 8p) / 8 = p`。 -/
private theorem div_eight_tag4 (p : ℕ) : (4 + 8 * p) / 8 = p := by
  have h := Nat.add_mul_div_left 4 p (by decide : 0 < 8)
  simpa using h

/-- **门编码与原始解码互逆**：`decOpFromRaw? n (encOp n op) = some op`，对任意门
（包括相位指数任意大的 `ctrlPhase`）成立。 -/
theorem decOpFromRaw?_encOp : ∀ (n : ℕ) (op : QOp n),
    decOpFromRaw? n (encOp n op) = some op := by
  intro n
  induction n with
  | zero =>
      intro op
      cases op with
      | identity _ => rfl
  | succ m ih =>
      intro op
      cases op with
      | identity _ => rfl
      | hadamardTop _ => rfl
      | bitRev _ => rfl
      | ctrlPhase _ j k =>
          by_cases hm : m = 0
          · subst hm
            have hj := j.isLt
            omega
          · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
            have hmod : (j.val + m * k) % m = j.val := by
              have h := Nat.add_mul_mod_self_left j.val m k
              rw [h, Nat.mod_eq_of_lt j.isLt]
            have hdiv : (j.val + m * k) / m = k := by
              have h := Nat.add_mul_div_left j.val k hmpos
              rw [h, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
            have hfin : (⟨(j.val + m * k) % m, Nat.mod_lt _ hmpos⟩ : Fin m) = j := by
              apply Fin.ext
              simp [hmod]
            simp only [encOp, decOpFromRaw?, if_neg (by omega : ¬ (3 + 8 * (j.val + m * k)) = 0),
              if_neg (by omega : ¬ (3 + 8 * (j.val + m * k)) = 1),
              if_neg (by omega : ¬ (3 + 8 * (j.val + m * k)) = 2),
              mod_eight_tag3, div_eight_tag3, dif_pos hmpos, hfin, hdiv]
      | lift _ op =>
          have hc0 : (4 + 8 * encOp m op) ≠ 0 := by omega
          have hc1 : (4 + 8 * encOp m op) ≠ 1 := by omega
          have hc2 : (4 + 8 * encOp m op) ≠ 2 := by omega
          simp only [encOp, decOpFromRaw?, if_neg hc0, if_neg hc1, if_neg hc2,
            mod_eight_tag4, div_eight_tag4, ih op, Option.map_some]

/-- **门编码单射**（固定尺寸）：由 `decOpFromRaw?_encOp` 直接得到。 -/
theorem encOp_injective (n : ℕ) : Function.Injective (encOp n) := by
  intro op₁ op₂ h
  have h1 := decOpFromRaw?_encOp n op₁
  have h2 := decOpFromRaw?_encOp n op₂
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-! ### 块宽度、基与小门的参数界 -/

/-- `base n / 2 = 2 ^ (5n + 9)`。 -/
theorem half_base_eq (n : ℕ) : base n / 2 = 2 ^ (5 * n + 9) := by
  have hbase : base n = 2 * 2 ^ (5 * n + 9) := by
    rw [base, w]
    have h : 5 * n + 10 = (5 * n + 9) + 1 := by omega
    rw [h, Nat.pow_succ]
    ring
  rw [hbase]
  exact Nat.mul_div_right (2 ^ (5 * n + 9)) (by decide)

/-- 半个基至少为 `5`（用于三个零参构造子的界）。 -/
theorem half_base_ge_five (n : ℕ) : 5 ≤ base n / 2 := by
  rw [half_base_eq]
  calc 5 ≤ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ (5 * n + 9) := Nat.pow_le_pow_right (by decide) (by omega)

/-- 控制相位参数界的辅助估计：`8m² + 16m + 5 ≤ 2^(5m+14)`。 -/
private theorem ctrl_bound (m : ℕ) : 8 * m * m + 16 * m + 5 ≤ 2 ^ (5 * m + 14) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have hstep : 8 * (m + 1) * (m + 1) + 16 * (m + 1) + 5
          ≤ 32 * (8 * m * m + 16 * m + 5) := by nlinarith
      calc 8 * (m + 1) * (m + 1) + 16 * (m + 1) + 5
          ≤ 32 * (8 * m * m + 16 * m + 5) := hstep
        _ ≤ 32 * 2 ^ (5 * m + 14) := Nat.mul_le_mul_left 32 ih
        _ = 2 ^ (5 * (m + 1) + 14) := by
            rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← Nat.pow_add]
            congr 1
            omega

/-- **小门的参数界**：对 `OpSmall` 的门，`encOp n op + 2 ≤ base n / 2`。

证法：对门结构归纳。零参构造子由 `half_base_ge_five`；`ctrlPhase` 由
`j < m`、`k ≤ m+1` 与 `ctrl_bound`；`lift` 由归纳假设与 `base (m+1) = 32 * base m`。 -/
theorem encOp_add_two_le_half_base : ∀ (n : ℕ) (op : QOp n), OpSmall n op →
    encOp n op + 2 ≤ base n / 2
  | n, .identity _, _ => by
      have h := half_base_ge_five n
      simp only [encOp]
      omega
  | m + 1, .hadamardTop _, _ => by
      have h := half_base_ge_five (m + 1)
      simp only [encOp]
      omega
  | m + 1, .bitRev _, _ => by
      have h := half_base_ge_five (m + 1)
      simp only [encOp]
      omega
  | m + 1, .ctrlPhase _ j k, h => by
      have hk : k ≤ m + 1 := by simpa [OpSmall, opSmall] using h
      have hj1 : j.val + 1 ≤ m := Nat.succ_le_of_lt j.isLt
      have hq1 : (j.val + m * k) + 1 ≤ m * m + 2 * m := by
        calc (j.val + m * k) + 1 = (j.val + 1) + m * k := by ring
          _ ≤ m + m * (m + 1) := Nat.add_le_add hj1 (Nat.mul_le_mul_left m hk)
          _ = m * m + 2 * m := by ring
      have hq : j.val + m * k ≤ m * m + 2 * m := by omega
      have henc : encOp (m + 1) (QOp.ctrlPhase m j k) + 2 = 5 + 8 * (j.val + m * k) := by
        simp [encOp]
        ring
      rw [henc, half_base_eq (m + 1)]
      have hq8 : 5 + 8 * (j.val + m * k) ≤ 8 * m * m + 16 * m + 5 := by nlinarith
      have hcb : 8 * m * m + 16 * m + 5 ≤ 2 ^ (5 * (m + 1) + 9) := by
        simpa [show 5 * (m + 1) + 9 = 5 * m + 14 by omega] using ctrl_bound m
      exact le_trans hq8 hcb
  | m + 1, .lift _ op, h => by
      have ih : encOp m op + 2 ≤ base m / 2 := encOp_add_two_le_half_base m op h
      have henc : encOp (m + 1) (QOp.lift m op) + 2 = 6 + 8 * encOp m op := by
        simp [encOp]
        ring
      rw [henc, half_base_eq (m + 1)]
      have h1 : 6 + 8 * encOp m op ≤ 8 * (encOp m op + 2) := by omega
      have h2 : 8 * (encOp m op + 2) ≤ 8 * (base m / 2) := Nat.mul_le_mul_left 8 ih
      have h3 : 8 * (base m / 2) ≤ 2 ^ (5 * (m + 1) + 9) := by
        rw [half_base_eq m]
        have hpow : 2 ^ (5 * (m + 1) + 9) = 32 * 2 ^ (5 * m + 9) := by
          have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
          have hexp : 5 * (m + 1) + 9 = 5 + (5 * m + 9) := by omega
          rw [h32, hexp, Nat.pow_add]
        rw [hpow]
        exact Nat.mul_le_mul_right _ (by decide : 8 ≤ 32)
      exact le_trans (le_trans h1 h2) h3

/-- **小门数字小于基**：`smallDigit n op = 2 * (encOp n op + 1) < base n`（对 `OpSmall`）。 -/
theorem smallDigit_lt_base (n : ℕ) (op : QOp n) (h : OpSmall n op) :
    smallDigit n op < base n := by
  have hb := encOp_add_two_le_half_base n op h
  have heven : base n % 2 = 0 := by
    have hbase : base n = 2 * 2 ^ (5 * n + 9) := by
      rw [base, w]
      have h' : 5 * n + 10 = (5 * n + 9) + 1 := by omega
      rw [h', Nat.pow_succ]
      ring
    rw [hbase, Nat.mul_mod_right]
  have hhalf : base n = 2 * (base n / 2) := by
    have hd := Nat.div_add_mod (base n) 2
    rw [heven, Nat.add_zero] at hd
    exact hd.symm
  unfold smallDigit
  omega

/-- `compileU n` 中的门都是小门。 -/
theorem compileU_opSmall : ∀ (n : ℕ) (op : QOp n), op ∈ compileU n → OpSmall n op := by
  intro n
  induction n with
  | zero =>
      intro op hop
      simp [compileU] at hop
  | succ m ih =>
      intro op hop
      simp only [compileU, liftList, List.mem_append, List.mem_map, List.mem_singleton] at hop
      rcases hop with (⟨op0, hop0, rfl⟩ | hphase) | hH
      · simpa [OpSmall, opSmall] using ih op0 hop0
      · simp only [compilePhase, List.mem_map, List.mem_finRange] at hphase
        obtain ⟨j, _, rfl⟩ := hphase
        simp [OpSmall, opSmall]
        omega
      · rw [hH]
        simp [OpSmall, opSmall]

/-- **`compileQFT n` 中的门都是小门**。 -/
theorem compileQFT_opSmall : ∀ (n : ℕ) (op : QOp n), op ∈ compileQFT n → OpSmall n op := by
  intro n
  cases n with
  | zero =>
      intro op hop
      simp [compileQFT] at hop
  | succ m =>
      intro op hop
      simp only [compileQFT, List.mem_cons] at hop
      rcases hop with rfl | hopU
      · simp [OpSmall, opSmall]
      · exact compileU_opSmall (m + 1) op hopU

/-- `fitsBase n l = true` 当且仅当 `l` 的每个门都是小门。 -/
theorem fitsBase_eq_true {n : ℕ} {l : List (QOp n)} :
    fitsBase n l = true ↔ ∀ op ∈ l, OpSmall n op := by
  simp [fitsBase, OpSmall, List.all_eq_true]

/-! ### 基的偶性、块编码的数值界与数字提取 -/

/-- `base n = 2 * (base n / 2)`（`base n` 是偶数）。 -/
theorem base_eq_two_mul_half (n : ℕ) : base n = 2 * (base n / 2) := by
  rw [half_base_eq]
  rw [base, w]
  have h : 5 * n + 10 = (5 * n + 9) + 1 := by omega
  rw [h, Nat.pow_succ]
  ring

/-- `base n` 是偶数。 -/
theorem base_even (n : ℕ) : base n % 2 = 0 := by
  rw [base_eq_two_mul_half]
  exact Nat.mul_mod_right 2 (base n / 2)

/-- `base n ≥ 10`（故至少为 `2`）。 -/
theorem base_ge_ten (n : ℕ) : 10 ≤ base n := by
  rw [base_eq_two_mul_half]
  have h := half_base_ge_five n
  omega

/-- `2 ≤ base n`。 -/
theorem base_ge_two (n : ℕ) : 2 ≤ base n :=
  le_trans (by norm_num) (base_ge_ten n)

/-- `0 < base n`。 -/
theorem base_pos (n : ℕ) : 0 < base n :=
  Nat.two_pow_pos (w n)

/-- 小门数字是偶数。 -/
theorem smallDigit_even (n : ℕ) (op : QOp n) : smallDigit n op % 2 = 0 := by
  unfold smallDigit
  exact Nat.mul_mod_right 2 (encOp n op + 1)

/-- 块编码的列表中，每个数字都小于基时，编码值小于 `base n ^ 列表长度`。 -/
theorem baseEnc_lt_base_pow (n : ℕ) :
    ∀ (l : List (QOp n)), (∀ op ∈ l, OpSmall n op) →
      baseEnc n l < base n ^ l.length
  | [], _ => by simp [baseEnc]
  | op :: rest, h => by
      have hop : OpSmall n op := h op (by simp)
      have hrest : ∀ x ∈ rest, OpSmall n x := fun x hx => h x (by simp [hx])
      have hd : smallDigit n op < base n := smallDigit_lt_base n op hop
      have hrec : baseEnc n rest < base n ^ rest.length :=
        baseEnc_lt_base_pow n rest hrest
      have hd1 : smallDigit n op + 1 ≤ base n := Nat.succ_le_of_lt hd
      have hrec1 : baseEnc n rest + 1 ≤ base n ^ rest.length :=
        Nat.lt_iff_add_one_le.mp hrec
      have hmul : base n * (baseEnc n rest + 1)
          ≤ base n * base n ^ rest.length :=
        Nat.mul_le_mul_left (base n) hrec1
      have hpow : base n * base n ^ rest.length = base n ^ (rest.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hstep : baseEnc n (op :: rest) + 1 ≤ base n * (baseEnc n rest + 1) := by
        have h1 : smallDigit n op + base n * baseEnc n rest + 1
            ≤ base n + base n * baseEnc n rest := by
          calc smallDigit n op + base n * baseEnc n rest + 1
              = (smallDigit n op + 1) + base n * baseEnc n rest := by ring
            _ ≤ base n + base n * baseEnc n rest := Nat.add_le_add_right hd1 _
        have h2 : base n + base n * baseEnc n rest
            = base n * (baseEnc n rest + 1) := by ring
        rw [h2] at h1
        exact h1
      have hfinal : baseEnc n (op :: rest) + 1 ≤ base n ^ (rest.length + 1) := by
        rw [← hpow]
        exact le_trans hstep hmul
      simpa only [List.length_cons] using Nat.lt_iff_add_one_le.mpr hfinal

/-- 块编码的余数：`baseEnc n (op :: rest) % base n = smallDigit n op`。 -/
theorem baseEnc_mod (n : ℕ) (op : QOp n) (rest : List (QOp n))
    (hd : smallDigit n op < base n) :
    baseEnc n (op :: rest) % base n = smallDigit n op := by
  simp only [baseEnc]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]

/-- 块编码的商：`baseEnc n (op :: rest) / base n = baseEnc n rest`。 -/
theorem baseEnc_div (n : ℕ) (op : QOp n) (rest : List (QOp n))
    (hd : smallDigit n op < base n) :
    baseEnc n (op :: rest) / base n = baseEnc n rest := by
  simp only [baseEnc]
  rw [Nat.add_mul_div_left _ _ (base_pos n), Nat.div_eq_of_lt hd, Nat.zero_add]

/-- 非空列表的块编码为正。 -/
theorem baseEnc_pos_of_ne_nil (n : ℕ) : ∀ (l : List (QOp n)), l ≠ [] → 0 < baseEnc n l
  | [], h => absurd rfl h
  | op :: rest, _ => by
      have hsd : 0 < smallDigit n op := by
        unfold smallDigit
        omega
      calc 0 < smallDigit n op := hsd
        _ ≤ smallDigit n op + base n * baseEnc n rest := Nat.le_add_right _ _
        _ = baseEnc n (op :: rest) := rfl

/-- 块编码为零当且仅当列表为空。 -/
theorem baseEnc_eq_zero_iff (n : ℕ) (l : List (QOp n)) :
    baseEnc n l = 0 ↔ l = [] := by
  constructor
  · intro h
    cases l with
    | nil => rfl
    | cons op rest =>
        have hpos := baseEnc_pos_of_ne_nil n (op :: rest) (by simp)
        omega
  · intro h
    subst h
    rfl

/-- 追加一个门后块编码严格增大：`baseEnc n rest < baseEnc n (op :: rest)`。 -/
theorem baseEnc_rest_lt (n : ℕ) (op : QOp n) (rest : List (QOp n)) :
    baseEnc n rest < baseEnc n (op :: rest) := by
  have hsd : 0 < smallDigit n op := by
    unfold smallDigit
    omega
  by_cases hr : rest = []
  · subst hr
    simp only [baseEnc, Nat.mul_zero, Nat.add_zero]
    exact hsd
  · have hrpos : 0 < baseEnc n rest := baseEnc_pos_of_ne_nil n rest hr
    have hB : baseEnc n rest < base n * baseEnc n rest := by
      calc baseEnc n rest = 1 * baseEnc n rest := by rw [Nat.one_mul]
        _ < base n * baseEnc n rest :=
            Nat.mul_lt_mul_of_pos_right (base_ge_two n) hrpos
    calc baseEnc n rest < base n * baseEnc n rest := hB
      _ ≤ smallDigit n op + base n * baseEnc n rest := Nat.le_add_left _ _
      _ = baseEnc n (op :: rest) := rfl

/-- 块编码的值是偶数。 -/
theorem baseEnc_even (n : ℕ) : ∀ (l : List (QOp n)), baseEnc n l % 2 = 0
  | [] => rfl
  | op :: rest => by
      have ih := baseEnc_even n rest
      have hs := smallDigit_even n op
      have hb := base_even n
      simp only [baseEnc]
      rw [Nat.add_mod, Nat.mul_mod, hs, hb, ih]

/-! ### 块解码正确性 -/

/-- **块解码在块编码上是左逆**（燃料足够时）：若 `l` 的门都是小门且
`baseEnc n l ≤ fuel`，则 `baseDecAux n fuel (baseEnc n l) = l`。 -/
theorem baseDecAux_baseEnc (n : ℕ) :
    ∀ (fuel : ℕ) (l : List (QOp n)),
      (∀ op ∈ l, OpSmall n op) → baseEnc n l ≤ fuel →
        baseDecAux n fuel (baseEnc n l) = l := by
  intro fuel
  induction fuel with
  | zero =>
      intro l hsmall hle
      have h0 : baseEnc n l = 0 := Nat.eq_zero_of_le_zero hle
      have hl : l = [] := (baseEnc_eq_zero_iff n l).mp h0
      subst hl
      rfl
  | succ fuel ih =>
      intro l hsmall hle
      cases l with
      | nil => rfl
      | cons op rest =>
          have hop : OpSmall n op := hsmall op (by simp)
          have hrest_small : ∀ x ∈ rest, OpSmall n x := fun x hx => hsmall x (by simp [hx])
          have hd : smallDigit n op < base n := smallDigit_lt_base n op hop
          have hrest_lt := baseEnc_rest_lt n op rest
          have hrest_le : baseEnc n rest ≤ fuel := by omega
          have ih' := ih rest hrest_small hrest_le
          have hsd_pos : 0 < smallDigit n op := by
            unfold smallDigit
            omega
          have hsd_even : smallDigit n op % 2 = 0 := smallDigit_even n op
          have hsd_half : smallDigit n op / 2 - 1 = encOp n op := by
            unfold smallDigit
            rw [Nat.mul_div_right _ (by decide : 0 < 2)]
            omega
          have hmod := baseEnc_mod n op rest hd
          have hdiv := baseEnc_div n op rest hd
          have hdec := decOpFromRaw?_encOp n op
          simp only [baseDecAux]
          rw [hmod, if_neg (by omega : ¬ smallDigit n op = 0),
            if_neg (by rw [hsd_even]; decide : ¬ smallDigit n op % 2 = 1),
            hsd_half, hdec, hdiv, ih']

/-- **块解码是块编码的左逆**。 -/
theorem baseDec_baseEnc (n : ℕ) (l : List (QOp n))
    (h : ∀ op ∈ l, OpSmall n op) : baseDec n (baseEnc n l) = l :=
  baseDecAux_baseEnc n (baseEnc n l) l h (le_refl _)

/-! ### 编码的奇偶性、分支与解码正确性 -/

/-- 全小门列表的编码就是块编码。 -/
theorem encList_eq_baseEnc_of_fitsBase {n : ℕ} {l : List (QOp n)}
    (h : fitsBase n l = true) : encList n l = baseEnc n l := by
  simp [encList, h]

/-- 非全小门列表的编码是奇数回退编码。 -/
theorem encList_eq_fallback_of_fitsBase_false {n : ℕ} {l : List (QOp n)}
    (h : fitsBase n l = false) :
    encList n l = 2 * QFTCompile.encodeList n l + 1 := by
  simp [encList, h]

/-- 全小门列表的编码值为偶数。 -/
theorem encList_even_of_fitsBase {n : ℕ} {l : List (QOp n)}
    (h : fitsBase n l = true) : encList n l % 2 = 0 := by
  rw [encList_eq_baseEnc_of_fitsBase h]
  exact baseEnc_even n l

/-- 非全小门列表的编码值为奇数。 -/
theorem encList_odd_of_fitsBase_false {n : ℕ} {l : List (QOp n)}
    (h : fitsBase n l = false) : encList n l % 2 = 1 := by
  rw [encList_eq_fallback_of_fitsBase_false h]
  have h' : 2 * QFTCompile.encodeList n l + 1
      = 1 + 2 * QFTCompile.encodeList n l := by ring
  rw [h', Nat.add_mul_mod_self_left]

/-- 非全小门列表的编码除以 `2` 恰为 `QFTCompile.encodeList`。 -/
theorem encList_div_two_of_fitsBase_false {n : ℕ} {l : List (QOp n)}
    (h : fitsBase n l = false) :
    encList n l / 2 = QFTCompile.encodeList n l := by
  rw [encList_eq_fallback_of_fitsBase_false h]
  have h' : 2 * QFTCompile.encodeList n l + 1
      = 1 + 2 * QFTCompile.encodeList n l := by ring
  rw [h', Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  norm_num

/-- **门表解码是门表编码的左逆**：`decList n (encList n l) = l`，对**所有**门表 `l` 成立。

* 全小门：走偶数块编码分支，由 `baseDec_baseEnc` 还原；
* 否则：走奇数回退分支，由 `QFTCompile.decodeList_encodeList` 还原。 -/
theorem decList_encList (n : ℕ) (l : List (QOp n)) :
    decList n (encList n l) = l := by
  by_cases hf : fitsBase n l = true
  · have hc : encList n l = baseEnc n l := encList_eq_baseEnc_of_fitsBase hf
    have heven : encList n l % 2 = 0 := encList_even_of_fitsBase hf
    have hsmall : ∀ op ∈ l, OpSmall n op := fitsBase_eq_true.mp hf
    have hdec : baseDec n (encList n l) = l := by
      rw [hc]
      exact baseDec_baseEnc n l hsmall
    unfold decList
    rw [if_pos heven]
    simp only [hdec]
    simp
  · have hff : fitsBase n l = false := by
      cases hfb : fitsBase n l with
      | true => exact absurd hfb hf
      | false => rfl
    have hodd : encList n l % 2 = 1 := encList_odd_of_fitsBase_false hff
    have hdiv : encList n l / 2 = QFTCompile.encodeList n l :=
      encList_div_two_of_fitsBase_false hff
    have hdec : QFTCompile.decodeList n (encList n l / 2) = l := by
      rw [hdiv]
      exact QFTCompile.decodeList_encodeList n l
    unfold decList
    rw [if_neg (by rw [hodd]; decide : ¬ encList n l % 2 = 0)]
    simp only [hdec]
    simp

/-- **门表编码单射**：同尺寸的两个门表编码相等则门表相等。 -/
theorem encList_injective (n : ℕ) : Function.Injective (encList n) := by
  intro l₁ l₂ h
  calc l₁ = decList n (encList n l₁) := (decList_encList n l₁).symm
    _ = decList n (encList n l₂) := by rw [h]
    _ = l₂ := decList_encList n l₂

/-- **非空输出必来自合法编码**：若 `decList n c` 非空，则 `encList n (decList n c) = c`。

这是“垃圾输入返回 `[]`”的精确形式：任何非空解码结果都是某个门表的合法编码。 -/
theorem decList_nonempty_implies_encList (n : ℕ) (c : ℕ) (h : decList n c ≠ []) :
    encList n (decList n c) = c := by
  unfold decList at h ⊢
  by_cases heven : c % 2 = 0
  · rw [if_pos heven] at h ⊢
    dsimp only at h ⊢
    by_cases hchk : encList n (baseDec n c) = c
    · rw [if_pos hchk] at h ⊢
      exact hchk
    · rw [if_neg hchk] at h
      exact absurd rfl h
  · rw [if_neg heven] at h ⊢
    dsimp only at h ⊢
    by_cases hchk : encList n (QFTCompile.decodeList n (c / 2)) = c
    · rw [if_pos hchk] at h ⊢
      exact hchk
    · rw [if_neg hchk] at h
      exact absurd rfl h

/-- **垃圾输入返回 `[]`**：若 `c` 不是任何门表的编码，则 `decList n c = []`。 -/
theorem decList_eq_nil_of_not_mem_range (n : ℕ) (c : ℕ)
    (h : ∀ l : List (QOp n), encList n l ≠ c) : decList n c = [] := by
  by_contra hne
  exact h (decList n c) (decList_nonempty_implies_encList n c hne)

/-! ### 位长度多项式界与数值下界 -/

/-- **位长度界（第 2 级核心）**：若 `l` 的门都是小门（`compileQFT n` 满足），则
`encList n l < 2 ^ (w n * (l.length + 1))`。

注意：这是对“小门列表”的界；含任意大相位指数的门表没有统一位长度界
（`ctrlPhase` 的 `k` 无界，信息量本身无界）。 -/
theorem encList_lt_pow (n : ℕ) (l : List (QOp n))
    (h : ∀ op ∈ l, OpSmall n op) :
    encList n l < 2 ^ (w n * (l.length + 1)) := by
  have hf : fitsBase n l = true := fitsBase_eq_true.mpr h
  have hc : encList n l = baseEnc n l := encList_eq_baseEnc_of_fitsBase hf
  rw [hc]
  have hlt : baseEnc n l < base n ^ l.length := baseEnc_lt_base_pow n l h
  have hle : base n ^ l.length ≤ 2 ^ (w n * (l.length + 1)) := by
    have hbase : base n ^ l.length = 2 ^ (w n * l.length) := by
      rw [base, ← Nat.pow_mul]
    rw [hbase]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (w n) (Nat.le_succ _))
  exact lt_of_lt_of_le hlt hle

/-- 位长度界的更强形式（少一个 `+1`）：`encList n l < 2 ^ (w n * l.length)`。 -/
theorem encList_lt_pow_length (n : ℕ) (l : List (QOp n))
    (h : ∀ op ∈ l, OpSmall n op) :
    encList n l < 2 ^ (w n * l.length) := by
  have hf : fitsBase n l = true := fitsBase_eq_true.mpr h
  have hc : encList n l = baseEnc n l := encList_eq_baseEnc_of_fitsBase hf
  rw [hc]
  have hlt : baseEnc n l < base n ^ l.length := baseEnc_lt_base_pow n l h
  have hbase : base n ^ l.length = 2 ^ (w n * l.length) := by
    rw [base, ← Nat.pow_mul]
  rwa [hbase] at hlt

/-- **块编码的数值下界**：非空列表的块编码至少为 `base n ^ (l.length - 1)`。

因此一块编码的数值随列表长度指数增长，而位长度只线性增长；这正是第 4 级
“自然数值界 ≠ 位长度界”的来源。 -/
theorem baseEnc_ge_base_pow_pred (n : ℕ) :
    ∀ (l : List (QOp n)), l ≠ [] → base n ^ (l.length - 1) ≤ baseEnc n l
  | [], h => absurd rfl h
  | [op], _ => by
      have hsd : 1 ≤ smallDigit n op := by
        unfold smallDigit
        omega
      simpa [baseEnc] using hsd
  | op :: x :: xs, _ => by
      have ih := baseEnc_ge_base_pow_pred n (x :: xs) (by simp)
      have hlen : (op :: x :: xs).length - 1 = (x :: xs).length := by simp
      have hpow : base n ^ (x :: xs).length
          = base n * base n ^ ((x :: xs).length - 1) := by
        have hpos : (x :: xs).length = ((x :: xs).length - 1) + 1 := by
          have : 0 < (x :: xs).length := by simp
          omega
        conv_lhs => rw [hpos]
        rw [Nat.pow_succ, Nat.mul_comm]
      calc base n ^ ((op :: x :: xs).length - 1)
          = base n ^ (x :: xs).length := by rw [hlen]
        _ = base n * base n ^ ((x :: xs).length - 1) := hpow
        _ ≤ base n * baseEnc n (x :: xs) := Nat.mul_le_mul_left _ ih
        _ ≤ baseEnc n (op :: x :: xs) := by
            simp only [baseEnc]
            exact Nat.le_add_left _ _

/-! ## 第 3 级：QFT 族的无条件均匀性 -/

/-- **门表解码器**：把自然数编码解码成门表再求值。它是固定函数（不随族选择），
由 `decList` 与 `evalList` 组合而成。 -/
noncomputable def gateDecoder : Decoder (fun n : ℕ => Fin (2 ^ n)) :=
  fun n c => evalList n (decList n c)

/-- 门表解码器在编码上的行为：`gateDecoder n (encList n l) = evalList n l`。 -/
theorem gateDecoder_encList (n : ℕ) (l : List (QOp n)) :
    gateDecoder n (encList n l) = evalList n l := by
  simp [gateDecoder, decList_encList]

/-- QFT 族第 `n` 项的门表编码：`descQFTBits n := encList n (compileQFT n)`。 -/
def qftDescBits (n : ℕ) : ℕ :=
  encList n (compileQFT n)

/-- QFT 族编码的位长度多项式界：`qftPolyBits n := w n * (门数 + 1)`。 -/
def qftPolyBits (n : ℕ) : ℕ :=
  w n * ((compileQFT n).length + 1)

/-- **QFT 族的位长度界（无条件）**：`qftDescBits n < 2 ^ (qftPolyBits n)`。 -/
theorem qftDescBits_lt_pow (n : ℕ) :
    qftDescBits n < 2 ^ (qftPolyBits n) := by
  unfold qftDescBits qftPolyBits
  exact encList_lt_pow n (compileQFT n) (fun op hop => compileQFT_opSmall n op hop)

/-- **解码正确性**：`gateDecoder n (qftDescBits n) = qftFamily n`。 -/
theorem gateDecoder_desc (n : ℕ) :
    gateDecoder n (qftDescBits n) = qftFamily n := by
  unfold gateDecoder qftDescBits
  rw [decList_encList, eval_compileQFT]
  rfl

/-- `w` 是多项式。 -/
theorem isPolynomial_w : CBTMPoly.IsPolynomial w := by
  refine ⟨1, 15, ?_⟩
  intro n
  simp only [w, Nat.pow_one]
  omega

/-- 显式立方上界：`qftPolyBits n ≤ 15 * (n+1)^3`，**直接由 `compile_length_le`** 得
（`w n ≤ 15(n+1)`、`L+1 ≤ n²+n+1 ≤ (n+1)²`）。 -/
theorem qftPolyBits_le_cubic (n : ℕ) :
    qftPolyBits n ≤ 15 * (n + 1) ^ 3 := by
  unfold qftPolyBits
  have hlen : (compileQFT n).length ≤ n * n + n := compile_length_le n
  have hw : w n ≤ 15 * (n + 1) := by
    simp only [w]
    omega
  have hL : (compileQFT n).length + 1 ≤ n * n + n + 1 := by omega
  have h1 : w n * ((compileQFT n).length + 1) ≤ (15 * (n + 1)) * (n * n + n + 1) :=
    Nat.mul_le_mul hw hL
  have hnn : n * n + n + 1 ≤ (n + 1) * (n + 1) := by nlinarith
  have h2 : (15 * (n + 1)) * (n * n + n + 1) ≤ 15 * (n + 1) ^ 3 := by
    calc (15 * (n + 1)) * (n * n + n + 1)
        ≤ (15 * (n + 1)) * ((n + 1) * (n + 1)) := Nat.mul_le_mul_left _ hnn
      _ = 15 * (n + 1) ^ 3 := by ring
  exact le_trans h1 h2

/-- `qftPolyBits` 是多项式：由显式立方界 `qftPolyBits_le_cubic`（取 `d = 3, C = 15`）。 -/
theorem qftPolyBits_isPolynomial : CBTMPoly.IsPolynomial qftPolyBits :=
  CBTMPoly.isPolynomial_of_le qftPolyBits_le_cubic ⟨3, 15, fun _ => le_refl _⟩

/-- **QFT 族的位长度均匀性见证（第 3 级主结果，无条件）**：

* `desc := qftDescBits`（门表编码）；
* `poly := qftPolyBits`（多项式位长度界）；
* `correct := gateDecoder_desc`；
* `boundedBits := qftDescBits_lt_pow`。 -/
def qftUniformWitnessBits : UniformWitnessBits gateDecoder qftFamily where
  desc := qftDescBits
  poly := qftPolyBits
  isPoly := qftPolyBits_isPolynomial
  correct := gateDecoder_desc
  boundedBits := qftDescBits_lt_pow

/-- **QFT 均匀性义务（位长度版）**：存在针对固定门表解码器的位长度均匀性见证。 -/
def QFTUniformityObligationBits : Prop :=
  Nonempty (UniformWitnessBits gateDecoder qftFamily)

/-- **QFT 均匀性义务（位长度版）被无条件消去**。 -/
theorem qftUniformityObligationBits :
    Nonempty (UniformWitnessBits gateDecoder qftFamily) :=
  ⟨qftUniformWitnessBits⟩

/-- 同上，作为显式 `Prop` 定义的形式。 -/
theorem qftUniformityObligationBits_discharged : QFTUniformityObligationBits :=
  qftUniformityObligationBits

/-! ## 第 4 级：诚实边界与对照——“自然数值界”为何不同于“位长度界” -/

/-- 门数的下界：`n ≥ 1` 时 `(compileQFT n).length ≥ n + 1`。

由精确公式 `2 * L = n(n+1) + 2`（`two_mul_length_compileQFT_succ`）与 `n² ≥ n` 得。 -/
theorem compileQFT_length_ge (n : ℕ) (hn : 1 ≤ n) :
    n + 1 ≤ (compileQFT n).length := by
  cases n with
  | zero => omega
  | succ m =>
      have h := two_mul_length_compileQFT_succ m
      have hL : 2 * (compileQFT (m + 1)).length
          = (m + 1) * (m + 1) + (m + 1) + 2 := by
        rw [h]
        ring
      have hsq : m + 1 ≤ (m + 1) * (m + 1) := by nlinarith
      omega

/-- **QFT 门表编码的指数下界**：`n ≥ 1` 时 `2 ^ (4n²) ≤ qftDescBits n`。

即编码的**自然数值**至少指数增长（事实上门数 `Θ(n²)`，块编码按 `base n = 2^(5n+10)`
逐位，故数值是 `2^{Θ(n³)}` 量级；这里只取易证的 `2^(4n²)` 下界）。 -/
theorem qftDescBits_ge_pow (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (4 * n * n) ≤ qftDescBits n := by
  have hlen : n ≤ (compileQFT n).length - 1 := by
    have hge := compileQFT_length_ge n hn
    omega
  have hne : (compileQFT n) ≠ [] := by
    intro hnil
    have hlen0 : (compileQFT n).length = 0 := by simp [hnil]
    omega
  have hlow := baseEnc_ge_base_pow_pred n (compileQFT n) hne
  have hf : fitsBase n (compileQFT n) = true :=
    fitsBase_eq_true.mpr (fun op hop => compileQFT_opSmall n op hop)
  have hc : qftDescBits n = baseEnc n (compileQFT n) :=
    encList_eq_baseEnc_of_fitsBase hf
  rw [hc]
  have hexp : 4 * n * n ≤ w n * ((compileQFT n).length - 1) := by
    have hw : 4 * n ≤ w n := by
      simp only [w]
      omega
    exact le_trans (Nat.mul_le_mul_right n hw) (Nat.mul_le_mul_left (w n) hlen)
  have hpow : 2 ^ (4 * n * n) ≤ base n ^ ((compileQFT n).length - 1) := by
    have hbase : base n ^ ((compileQFT n).length - 1)
        = 2 ^ (w n * ((compileQFT n).length - 1)) := by
      rw [base, ← Nat.pow_mul]
    rw [hbase]
    exact Nat.pow_le_pow_right (by decide) hexp
  exact le_trans hpow hlow

/-- **`qftDescBits` 不是多项式有界的**（自然数值界）：对任何 `d, C`，
取 `n = C + d + 1`，则 `C * (n+1)^d < 2^(4n²) ≤ qftDescBits n`，与多项式界矛盾。 -/
theorem qftDescBits_not_isPolynomial : ¬ CBTMPoly.IsPolynomial qftDescBits := by
  rintro ⟨d, C, hbound⟩
  let n := C + d + 1
  have hn : 1 ≤ n := by omega
  have hlow := qftDescBits_ge_pow n hn
  have hC : C ≤ 2 ^ C := le_of_lt Nat.lt_two_pow_self
  have hpow : (n + 1) ^ d ≤ 2 ^ (n * d) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_iff_add_one_le.mp Nat.lt_two_pow_self) d
  have hprod : C * (n + 1) ^ d ≤ 2 ^ (C + n * d) := by
    calc C * (n + 1) ^ d ≤ 2 ^ C * 2 ^ (n * d) := Nat.mul_le_mul hC hpow
      _ = 2 ^ (C + n * d) := by rw [← Nat.pow_add]
  have hC_lt : C < n := by omega
  have hd_lt : d < n := by omega
  have hnd : n * d < n * n := Nat.mul_lt_mul_of_pos_left hd_lt (by omega : 0 < n)
  have hgoal : C + n * d < 4 * n * n := by nlinarith
  have hstrict : C * (n + 1) ^ d < 2 ^ (4 * n * n) := by
    calc C * (n + 1) ^ d ≤ 2 ^ (C + n * d) := hprod
      _ < 2 ^ (4 * n * n) := Nat.pow_lt_pow_right (by decide : 1 < 2) hgoal
  have hlt : C * (n + 1) ^ d < qftDescBits n := lt_of_lt_of_le hstrict hlow
  have hle : qftDescBits n ≤ C * (n + 1) ^ d := hbound n
  omega

/-- **旧界假设对本编码不可满足**：不存在多项式 `poly` 控制 `qftDescBits` 的自然数值。 -/
theorem not_exists_polynomial_bound_qftDescBits :
    ¬ ∃ poly : ℕ → ℕ, CBTMPoly.IsPolynomial poly ∧
      ∀ n : ℕ, qftDescBits n ≤ poly n := by
  rintro ⟨poly, hpoly, hle⟩
  exact qftDescBits_not_isPolynomial (CBTMPoly.isPolynomial_of_le hle hpoly)

/-- 与 `QC/QFTCompile.lean` 的 `qft_uniform_witness_conditional` 对照：
其 `hbounded` 假设（对门表编码的**自然数值**多项式界）在本编码下**不可满足**：

`¬ ∃ poly, IsPolynomial poly ∧ ∀ n, encList n (compileQFT n) ≤ poly n`。 -/
theorem encList_compileQFT_not_polynomial_bounded :
    ¬ ∃ poly : ℕ → ℕ, CBTMPoly.IsPolynomial poly ∧
      ∀ n : ℕ, encList n (compileQFT n) ≤ poly n := by
  simpa [qftDescBits] using not_exists_polynomial_bound_qftDescBits

/-- **具体反例（`n = 2`）**：位长度界 `qftPolyBits 2 ≤ 140`，但编码的自然数值
`qftDescBits 2 ≥ 2^16 = 65536`。故用位长度多项式 `qftPolyBits` 控制自然数值必然失败。 -/
theorem qftPolyBits_lt_qftDescBits_two : qftPolyBits 2 < qftDescBits 2 := by
  have hlow := qftDescBits_ge_pow 2 (by decide)
  have hlow' : 2 ^ 16 ≤ qftDescBits 2 := by
    simpa [show 4 * 2 * 2 = 16 by norm_num] using hlow
  have hlen : (compileQFT 2).length ≤ 6 := by
    simpa [compile] using compile_length_le 2
  have hpoly : qftPolyBits 2 ≤ 140 := by
    unfold qftPolyBits
    simp only [w]
    omega
  have hnum : (140 : ℕ) < 2 ^ 16 := by norm_num
  omega

/-- **`bounded_value_not_bits`（第 4 级对照主定理）**：

1. 位长度界函数 `qftPolyBits` 是多项式；
2. 存在 `n` 使自然数值 `qftDescBits n` 大于该多项式（`n = 2` 即反例）；
3. 更强地，没有任何多项式控制 `qftDescBits` 的自然数值。

因此旧接口的“自然数值界”不能由门表编码满足，而位长度界可以（第 3 级）。 -/
theorem bounded_value_not_bits :
    CBTMPoly.IsPolynomial qftPolyBits ∧
      (∃ n : ℕ, qftPolyBits n < qftDescBits n) ∧
      ¬ ∃ poly : ℕ → ℕ, CBTMPoly.IsPolynomial poly ∧
          ∀ n : ℕ, qftDescBits n ≤ poly n :=
  ⟨qftPolyBits_isPolynomial, ⟨2, qftPolyBits_lt_qftDescBits_two⟩,
    not_exists_polynomial_bound_qftDescBits⟩

/-- 旧接口（`UniformWitness`）若强行取本门表描述 `qftDescBits`，则 `bounded` 字段
不可能被填满。

注意：这**不是**说旧接口本身不可满足——`QC/QFTDecoder.lean` 用“从 `n` 重算”的
投影解码器给出过旧见证（`desc n = n`）。这里说明的是：**门表解释器 + 门表编码**
与自然人数值界不相容。 -/
theorem no_old_witness_with_qftDescBits
    (W : UniformWitness gateDecoder qftFamily) (hdesc : W.desc = qftDescBits) : False := by
  apply not_exists_polynomial_bound_qftDescBits
  refine ⟨W.poly, W.isPoly, ?_⟩
  intro n
  rw [← hdesc]
  exact W.bounded n

/-- 第 5 级别名：旧条件定理 `qft_uniform_witness_conditional` 的 `hbounded` 假设
（门表编码的自然数值多项式界）在本编码下不可满足。 -/
theorem qft_uniform_witness_conditional_old_bound_unsat :
    ¬ ∃ poly : ℕ → ℕ, CBTMPoly.IsPolynomial poly ∧
      ∀ n : ℕ, encList n (compileQFT n) ≤ poly n :=
  encList_compileQFT_not_polynomial_bounded

end QFTUniformBits
end QC

/-! ## 公理审计：全部公开定理只依赖标准公理 -/

#print axioms QC.QFTUniformBits.uniformWitness_to_bits
#print axioms QC.QFTUniformBits.qftUniformWitnessBits
#print axioms QC.QFTUniformBits.bitLen_zero
#print axioms QC.QFTUniformBits.bitLen_eq_zero_iff
#print axioms QC.QFTUniformBits.bitLen_pos_of_ne_zero
#print axioms QC.QFTUniformBits.lt_two_pow_iff_bitLen_le
#print axioms QC.QFTUniformBits.bitLen_le_iff_lt_pow
#print axioms QC.QFTUniformBits.boundedBits_iff_bitLen
#print axioms QC.QFTUniformBits.uniformWitness_nonempty_to_bits
#print axioms QC.QFTUniformBits.uniformCircuitFamily_to_bits
#print axioms QC.QFTUniformBits.decOpFromRaw?_encOp
#print axioms QC.QFTUniformBits.encOp_injective
#print axioms QC.QFTUniformBits.half_base_eq
#print axioms QC.QFTUniformBits.half_base_ge_five
#print axioms QC.QFTUniformBits.encOp_add_two_le_half_base
#print axioms QC.QFTUniformBits.smallDigit_lt_base
#print axioms QC.QFTUniformBits.compileU_opSmall
#print axioms QC.QFTUniformBits.compileQFT_opSmall
#print axioms QC.QFTUniformBits.fitsBase_eq_true
#print axioms QC.QFTUniformBits.base_eq_two_mul_half
#print axioms QC.QFTUniformBits.base_even
#print axioms QC.QFTUniformBits.base_ge_ten
#print axioms QC.QFTUniformBits.base_ge_two
#print axioms QC.QFTUniformBits.base_pos
#print axioms QC.QFTUniformBits.smallDigit_even
#print axioms QC.QFTUniformBits.baseEnc_lt_base_pow
#print axioms QC.QFTUniformBits.baseEnc_mod
#print axioms QC.QFTUniformBits.baseEnc_div
#print axioms QC.QFTUniformBits.baseEnc_pos_of_ne_nil
#print axioms QC.QFTUniformBits.baseEnc_eq_zero_iff
#print axioms QC.QFTUniformBits.baseEnc_rest_lt
#print axioms QC.QFTUniformBits.baseEnc_even
#print axioms QC.QFTUniformBits.baseDecAux_baseEnc
#print axioms QC.QFTUniformBits.baseDec_baseEnc
#print axioms QC.QFTUniformBits.encList_eq_baseEnc_of_fitsBase
#print axioms QC.QFTUniformBits.encList_eq_fallback_of_fitsBase_false
#print axioms QC.QFTUniformBits.encList_even_of_fitsBase
#print axioms QC.QFTUniformBits.encList_odd_of_fitsBase_false
#print axioms QC.QFTUniformBits.encList_div_two_of_fitsBase_false
#print axioms QC.QFTUniformBits.decList_encList
#print axioms QC.QFTUniformBits.encList_injective
#print axioms QC.QFTUniformBits.decList_nonempty_implies_encList
#print axioms QC.QFTUniformBits.decList_eq_nil_of_not_mem_range
#print axioms QC.QFTUniformBits.encList_lt_pow
#print axioms QC.QFTUniformBits.encList_lt_pow_length
#print axioms QC.QFTUniformBits.baseEnc_ge_base_pow_pred
#print axioms QC.QFTUniformBits.gateDecoder_encList
#print axioms QC.QFTUniformBits.qftDescBits_lt_pow
#print axioms QC.QFTUniformBits.gateDecoder_desc
#print axioms QC.QFTUniformBits.isPolynomial_w
#print axioms QC.QFTUniformBits.qftPolyBits_le_cubic
#print axioms QC.QFTUniformBits.qftPolyBits_isPolynomial
#print axioms QC.QFTUniformBits.qftUniformityObligationBits
#print axioms QC.QFTUniformBits.qftUniformityObligationBits_discharged
#print axioms QC.QFTUniformBits.compileQFT_length_ge
#print axioms QC.QFTUniformBits.qftDescBits_ge_pow
#print axioms QC.QFTUniformBits.qftDescBits_not_isPolynomial
#print axioms QC.QFTUniformBits.not_exists_polynomial_bound_qftDescBits
#print axioms QC.QFTUniformBits.encList_compileQFT_not_polynomial_bounded
#print axioms QC.QFTUniformBits.qftPolyBits_lt_qftDescBits_two
#print axioms QC.QFTUniformBits.bounded_value_not_bits
#print axioms QC.QFTUniformBits.no_old_witness_with_qftDescBits
#print axioms QC.QFTUniformBits.qft_uniform_witness_conditional_old_bound_unsat
