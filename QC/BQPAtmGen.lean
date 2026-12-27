/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtmAncCompile
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Size
import Mathlib.SetTheory.Cardinal.Basic

/-!
# QC.BQPAtmGen：通用显式电路码格式与 OR 分离的转移

本文件只新建 `QC/BQPAtmGen.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无 `sorry`/`admit`/自造 axiom/`native_decide`。内容在 namespace `QC.BQPAtmGen`。

## 0. 本文件补的是什么

`QC/BQPAtmAnc.lean`（v1.48）的 `CompilerCodeA` 只有两种格式：

* `.legacy`：`QC/BQPAtm` 的旧 `decodeList`（`Nat.pair` 编码）。旧编码把列表嵌套进自然数，
  解码时每步把数值降到平方根量级；因此**由多项式长度磁带解出的指令数只有 `O(log n)`**
  （本文件第 7 级给出机检上界 `(rawFamily T e steps m).length ≤ Nat.size steps + 1`）。
* `.structured`：`decodeBitsA` 是 **OR 专用模板解码器**（循环前缀 + 固定 16 位块），
  不能表示任意电路列表。

所以现有两种格式都不能表示“任意多项式大小的均匀电路族”。本文件补一个**通用显式格式**：
头部标记后按固定宽度块编码任意指令列表；并保留旧格式分支，使 `BQP_atm_wide ⊆ BQP_atm_gen`。

## 1. 码格式（与任务建议的差异及原因）

* 任务建议用 `[false,false]`（`00`）作显式码头。但 `compiledFamilyA` 的编译族先取
  `bitsToNat (tapeBits ...)`，再经 `bitsOfNatA` 还原规范二进制串；`bitsOfNatA` 会丢掉所有
  前导 `false`，所以 `00` 头**不可能**在整数层被观察到。本文件改用**规范且不与 orCode 冲突**
  的 3 位头 `explicitHeader = [true,false,false]`（`100`）：
  - 首位为 `true`，故 `bitsOfNatA (bitsToNat (encodeExplicit l)) = encodeExplicit l`（可往返）；
  - 任意 `orCode m` 都不以 `100` 开头（`m=0` 以 `110` 开头，`m=1` 以 `111` 开头，
    `m=2` 以 `101` 开头，`m≥3` 的第 2、3 位为 `false,true`），见 `hasExplicitHeader_orCode`。
  因此 `decodeGen` 对显式码走显式分支、对其余（含 `orCode` 与全部结构化码）走 `decodeBitsA`。
* 指令块：`3` 位门码（`0..6 = H,X,Z,T,CNOT,SWAP,TOFFOLI`，`7` 保留并解码为 `TOFFOLI`）
  + 三个位置字段各 `w = posWidth nq = Nat.size (nq+1)` 位；块宽 `W = 3 + 3*w`。
  位置字段用 `Mp.QChoice.bitsOf`（高位在前）编码，解码取 `% (nq+1)`。
* `decodeGen m nq n`：`bs := bitsOfNatA n`；若 `bs` 以 `100` 开头用显式解码，
  否则复用 `QC.BQPAtmAnc.decodeBitsA m nq n`（保留 `.structured` 语义与 `orCode`）。

## 2. 类定义的关键取舍

`CompilerCodeG` 用 `GenFmt = legacy | structured | explicit` 显式区分格式：
`.explicit` 走通用解码 `decodeGen`；`.legacy` / `.structured` 复用 `compiledFamilyA` 的旧分支。
这样 `BQP_atm_wide ⊆ BQP_atm_gen` 可无条件机检，而 OR 族用 `.explicit` 码
`orCodeG`（其 `orCode` 不以 `100` 开头，故 `decodeGen = decodeBitsA`）直接转移。

（详细文档、诚实边界与公理审计见文件末尾。）
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open QC QC.BQPAtm QC.BQPAtmAnc QC.BQPAtmAncCompile QC.LocP Mp
open scoped Matrix Kronecker BigOperators Classical

namespace QC.BQPAtmGen

noncomputable section

/-! ## 第 1 级：通用显式码格式 -/

/-! ### 头标记、门码、位置字段与块编码 -/

/-- 显式码头部标记：`100`（3 位）。
不用任务建议的 `00`：`bitsOfNatA` 会丢弃前导 `false`，`00` 在整数层不可见；
`100` 首位为 `true`（规范二进制）且不与任何 `orCode` 前缀冲突。 -/
def explicitHeader : List Bool := [true, false, false]

lemma explicitHeader_length : explicitHeader.length = 3 := rfl

/-- 比特串是否以显式码头 `100` 开头。 -/
def hasExplicitHeader : List Bool → Bool
  | true :: false :: false :: _ => true
  | _ => false

/-- 位置字段宽度：`w = Nat.size (nq+1)`，足以表示所有 `< nq+1` 的位置。 -/
def posWidth (nq : ℕ) : ℕ := Nat.size (nq + 1)

/-- 一条指令块的宽度：3 位门码 + 三个 `w` 位位置字段，`W = 3 + 3w`。 -/
def blockWidth (nq : ℕ) : ℕ := 3 + 3 * posWidth nq

/-- 门码：`0..6` 对应 `H,X,Z,T,CNOT,SWAP,TOFFOLI`（`7` 保留，解码为 `TOFFOLI`）。 -/
def gateCodeG : QGateA → ℕ
  | .H => 0
  | .X => 1
  | .Z => 2
  | .T => 3
  | .CNOT => 4
  | .SWAP => 5
  | .TOFFOLI => 6

lemma gateCodeG_lt (g : QGateA) : gateCodeG g < 8 := by cases g <;> decide

lemma gateOfCodeA_gateCodeG (g : QGateA) : gateOfCodeA (gateCodeG g) = g := by
  cases g <;> rfl

/-- 门编码：3 位（高位在前）。 -/
def encodeGate (g : QGateA) : List Bool :=
  Mp.QChoice.bitsOf 3 ⟨gateCodeG g, gateCodeG_lt g⟩

lemma encodeGate_length (g : QGateA) : (encodeGate g).length = 3 :=
  QC.BQPRepair.bitsOf_length 3 _

/-- 位置编码：`posWidth nq` 位（高位在前）。 -/
def encodePos (nq : ℕ) (p : Fin (nq + 1)) : List Bool :=
  Mp.QChoice.bitsOf (posWidth nq)
    ⟨p.val, lt_trans p.isLt (Nat.lt_size_self (nq + 1))⟩

lemma encodePos_length (nq : ℕ) (p : Fin (nq + 1)) :
    (encodePos nq p).length = posWidth nq :=
  QC.BQPRepair.bitsOf_length _ _

/-- 编码一条指令为 `W` 位块：门码 ++ 位置 `a` ++ 位置 `b` ++ 位置 `c`。 -/
def encodeBlock (nq : ℕ) (i : InstrA (nq + 1)) : List Bool :=
  match i with
  | .gate g a b c =>
      encodeGate g ++ encodePos nq a ++ encodePos nq b ++ encodePos nq c

lemma encodeBlock_length (nq : ℕ) (i : InstrA (nq + 1)) :
    (encodeBlock nq i).length = blockWidth nq := by
  cases i with
  | gate g a b c =>
      simp only [encodeBlock, blockWidth, List.length_append, encodeGate_length,
        encodePos_length]
      omega

/-! ### 块解码 -/

/-- 位置解码：取 `% (nq+1)`。 -/
def decodePos (nq : ℕ) (bs : List Bool) : Fin (nq + 1) :=
  ⟨bitsToNat bs % (nq + 1), Nat.mod_lt _ (Nat.succ_pos nq)⟩

/-- 门解码。 -/
def decodeGate (bs : List Bool) : QGateA := gateOfCodeA (bitsToNat bs)

/-- 从 `W` 位块解出一条指令：门 3 位，随后三个位置字段各 `w` 位。 -/
def decodeBlock (nq : ℕ) (blk : List Bool) : InstrA (nq + 1) :=
  let w := posWidth nq
  let g := decodeGate (blk.take 3)
  let a := decodePos nq ((blk.drop 3).take w)
  let b := decodePos nq ((blk.drop (3 + w)).take w)
  let c := decodePos nq ((blk.drop (3 + 2 * w)).take w)
  InstrA.gate g a b c

lemma decodeGate_encodeGate (g : QGateA) : decodeGate (encodeGate g) = g := by
  unfold decodeGate encodeGate
  rw [bitsToNat_bitsOf_bqp]
  exact gateOfCodeA_gateCodeG g

lemma decodePos_encodePos (nq : ℕ) (p : Fin (nq + 1)) :
    decodePos nq (encodePos nq p) = p := by
  apply Fin.ext
  simp only [decodePos, encodePos]
  rw [bitsToNat_bitsOf_bqp]
  exact Nat.mod_eq_of_lt p.isLt

/-! ### 块的字段投影（左逆的算术基础） -/

lemma encBlock_eq (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    encodeBlock nq (InstrA.gate g a b c) =
      encodeGate g ++ encodePos nq a ++ encodePos nq b ++ encodePos nq c := rfl

lemma gate_take (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    (encodeBlock nq (InstrA.gate g a b c)).take 3 = encodeGate g := by
  rw [encBlock_eq]
  rw [List.take_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.take_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.take_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.take_of_length_le (by simp [encodeGate_length])]

lemma after_gate (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    (encodeBlock nq (InstrA.gate g a b c)).drop 3 =
      encodePos nq a ++ encodePos nq b ++ encodePos nq c := by
  rw [encBlock_eq]
  rw [List.drop_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.drop_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.drop_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.drop_eq_nil_of_le (by simp [encodeGate_length])]
  simp

lemma pos_a_take (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    ((encodeBlock nq (InstrA.gate g a b c)).drop 3).take (posWidth nq) =
      encodePos nq a := by
  rw [after_gate]
  rw [List.take_append_of_le_length (by simp [encodePos_length] <;> omega)]
  rw [List.take_append_of_le_length (by simp [encodePos_length] <;> omega)]
  rw [List.take_of_length_le (by simp [encodePos_length])]

lemma after_pos_a (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    (encodeBlock nq (InstrA.gate g a b c)).drop (3 + posWidth nq) =
      encodePos nq b ++ encodePos nq c := by
  rw [encBlock_eq]
  rw [List.drop_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.drop_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.drop_eq_nil_of_le (by simp [encodeGate_length, encodePos_length])]
  simp

lemma pos_b_take (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    ((encodeBlock nq (InstrA.gate g a b c)).drop (3 + posWidth nq)).take (posWidth nq) =
      encodePos nq b := by
  rw [after_pos_a]
  rw [List.take_append_of_le_length (by simp [encodePos_length] <;> omega)]
  rw [List.take_of_length_le (by simp [encodePos_length])]

lemma after_pos_b (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    (encodeBlock nq (InstrA.gate g a b c)).drop (3 + 2 * posWidth nq) =
      encodePos nq c := by
  rw [encBlock_eq]
  rw [List.drop_append_of_le_length
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  rw [List.drop_eq_nil_of_le
    (by simp [encodeGate_length, encodePos_length] <;> omega)]
  simp

lemma pos_c_take (nq : ℕ) (g : QGateA) (a b c : Fin (nq + 1)) :
    ((encodeBlock nq (InstrA.gate g a b c)).drop (3 + 2 * posWidth nq)).take
      (posWidth nq) = encodePos nq c := by
  rw [after_pos_b]
  exact List.take_of_length_le (by simp [encodePos_length])

/-- **块级左逆**：`decodeBlock nq (encodeBlock nq i) = i`。 -/
lemma decodeBlock_encodeBlock (nq : ℕ) (i : InstrA (nq + 1)) :
    decodeBlock nq (encodeBlock nq i) = i := by
  cases i with
  | gate g a b c =>
      simp only [decodeBlock]
      rw [gate_take, pos_a_take, pos_b_take, pos_c_take]
      simp [decodeGate_encodeGate, decodePos_encodePos]

/-! ### 列表级编解码、`decodeGen` 与 OR 兼容性 -/

/-- 按块宽 `W` 递归切块并解码；`k` 为块数（燃料）。 -/
def decodeBlocks (nq : ℕ) : ℕ → List Bool → List (InstrA (nq + 1))
  | 0, _ => []
  | k + 1, bs =>
      decodeBlock nq (bs.take (blockWidth nq)) ::
        decodeBlocks nq k (bs.drop (blockWidth nq))

/-- 显式码解码：跳过 3 位码头，按 `W` 切块，块数取 `⌊|payload|/W⌋`。 -/
def decodeExplicit (m nq : ℕ) (bs : List Bool) : List (InstrA (nq + 1)) :=
  decodeBlocks nq ((bs.drop explicitHeader.length).length / blockWidth nq)
    (bs.drop explicitHeader.length)

/-- 指令列表的块拼接编码。 -/
def encodeBlocks (nq : ℕ) (l : List (InstrA (nq + 1))) : List Bool :=
  l.flatMap (encodeBlock nq)

/-- 显式码编码：`100` 头 ++ 各指令块。 -/
def encodeExplicit (nq : ℕ) (l : List (InstrA (nq + 1))) : List Bool :=
  explicitHeader ++ encodeBlocks nq l

/-- **通用解码器**：规范比特串以 `100` 开头走显式解码，否则沿用 `decodeBitsA`
（保留 `.structured` 语义与 `orCode`）。 -/
def decodeGen (m nq : ℕ) (n : ℕ) : List (InstrA (nq + 1)) :=
  if hasExplicitHeader (bitsOfNatA n) then decodeExplicit m nq (bitsOfNatA n)
  else decodeBitsA m nq n

lemma encodeBlocks_length (nq : ℕ) (l : List (InstrA (nq + 1))) :
    (encodeBlocks nq l).length = blockWidth nq * l.length := by
  induction l with
  | nil => simp [encodeBlocks]
  | cons i rest ih =>
      rw [encodeBlocks, List.flatMap_cons]
      change (encodeBlock nq i ++ encodeBlocks nq rest).length =
        blockWidth nq * (rest.length + 1)
      rw [List.length_append, encodeBlock_length, ih]
      ring

/-- 编码长度界：`|encodeExplicit l| = 3 + W |l| ≤ 3 + W |l|`。 -/
lemma encodeExplicit_length (nq : ℕ) (l : List (InstrA (nq + 1))) :
    (encodeExplicit nq l).length = 3 + blockWidth nq * l.length := by
  simp [encodeExplicit, explicitHeader, encodeBlocks_length]
  omega

lemma blockWidth_pos (nq : ℕ) : 0 < blockWidth nq := by
  unfold blockWidth; omega

lemma decodeBlocks_cons (nq : ℕ) (k : ℕ) (blk rest : List Bool)
    (hblk : blk.length = blockWidth nq) :
    decodeBlocks nq (k + 1) (blk ++ rest) =
      decodeBlock nq blk :: decodeBlocks nq k rest := by
  simp only [decodeBlocks]
  congr 1
  · rw [List.take_append_of_le_length (le_of_eq hblk.symm),
      List.take_of_length_le (le_of_eq hblk)]
  · rw [List.drop_append_of_le_length (le_of_eq hblk.symm),
      List.drop_eq_nil_of_le (le_of_eq hblk)]
    simp

lemma decodeBlocks_encodeBlocks (nq : ℕ) (l : List (InstrA (nq + 1))) :
    decodeBlocks nq l.length (encodeBlocks nq l) = l := by
  induction l with
  | nil => rfl
  | cons i rest ih =>
      show decodeBlocks nq (rest.length + 1)
          (encodeBlock nq i ++ encodeBlocks nq rest) = i :: rest
      rw [decodeBlocks_cons nq rest.length (encodeBlock nq i) (encodeBlocks nq rest)
        (encodeBlock_length nq i)]
      rw [decodeBlock_encodeBlock, ih]

/-- **列表级左逆（显式解码）**：`decodeExplicit m nq (encodeExplicit nq l) = l`。 -/
lemma decodeExplicit_encodeExplicit (m nq : ℕ) (l : List (InstrA (nq + 1))) :
    decodeExplicit m nq (encodeExplicit nq l) = l := by
  unfold decodeExplicit encodeExplicit
  rw [List.drop_left]
  have hlen : (encodeBlocks nq l).length = blockWidth nq * l.length :=
    encodeBlocks_length nq l
  rw [hlen, Nat.mul_div_right l.length (blockWidth_pos nq)]
  exact decodeBlocks_encodeBlocks nq l

lemma hasExplicitHeader_encodeExplicit (nq : ℕ) (l : List (InstrA (nq + 1))) :
    hasExplicitHeader (encodeExplicit nq l) = true := by
  unfold encodeExplicit explicitHeader hasExplicitHeader
  rfl

lemma encodeExplicit_canonical (nq : ℕ) (l : List (InstrA (nq + 1))) :
    encodeExplicit nq l = [] ∨ ∃ t, encodeExplicit nq l = true :: t := by
  refine Or.inr ⟨false :: false :: encodeBlocks nq l, ?_⟩
  unfold encodeExplicit explicitHeader
  rfl

/-- **`decodeGen` 左逆**：显式编码经 `bitsToNat`/`bitsOfNatA` 往返后仍被还原。 -/
lemma decodeGen_encodeExplicit (m nq : ℕ) (l : List (InstrA (nq + 1))) :
    decodeGen m nq (bitsToNat (encodeExplicit nq l)) = l := by
  have hbs : bitsOfNatA (bitsToNat (encodeExplicit nq l)) = encodeExplicit nq l :=
    bitsOfNatA_bitsToNat _ (encodeExplicit_canonical nq l)
  have hh : hasExplicitHeader (encodeExplicit nq l) = true :=
    hasExplicitHeader_encodeExplicit nq l
  unfold decodeGen
  rw [hbs, hh]
  simp only [if_true]
  exact decodeExplicit_encodeExplicit m nq l

/-! ### 与旧解码器在 `orCode` 上的一致性 -/

lemma hasExplicitHeader_getD_two {bs : List Bool} (h : hasExplicitHeader bs = true) :
    bs.getD 2 false = false := by
  unfold hasExplicitHeader at h
  split at h
  · rename_i rest; simp
  · simp at h

/-- 任意 `orCode m` 都不以显式码头 `100` 开头。
（`m=0,1,2` 逐项判定；`m≥3` 时第 3 位为 `true`，与码头第 3 位 `false` 冲突。） -/
lemma hasExplicitHeader_orCode (m : ℕ) : hasExplicitHeader (orCode m) = false := by
  by_cases hm0 : m = 0
  · subst hm0; decide
  · by_cases hm1 : m = 1
    · subst hm1; decide
    · by_cases hm2 : m = 2
      · subst hm2; decide
      · have h2 : (orCode m).getD 2 false = true := by
          rw [orCode_getD_lt m 2 (by omega)]
          decide
        cases hb : hasExplicitHeader (orCode m) with
        | false => rfl
        | true =>
            have hf := hasExplicitHeader_getD_two hb
            rw [h2] at hf
            cases hf

/-- **`decodeGen` 在 `orCode` 上与结构化 `decodeBitsA` 一致**：
`decodeGen m (orNq m) (bitsToNat (orCode m)) = orFamily m`。 -/
lemma decodeGen_orCode (m : ℕ) :
    decodeGen m (orNq m) (bitsToNat (orCode m)) = orFamily m := by
  have hbs : bitsOfNatA (bitsToNat (orCode m)) = orCode m :=
    bitsOfNatA_bitsToNat (orCode m) (Or.inr (orCode_canonical m))
  have hh : hasExplicitHeader (orCode m) = false := hasExplicitHeader_orCode m
  unfold decodeGen
  rw [hbs, hh]
  simp only [Bool.false_eq_true, if_false]
  exact decodeBitsA_orCode m

/-- 若规范比特串不以显式码头 `100` 开头，则 `decodeGen` 退化为 `decodeBitsA`。 -/
lemma decodeGen_eq_decodeBitsA_of_header_false (m nq n : ℕ)
    (h : hasExplicitHeader (bitsOfNatA n) = false) :
    decodeGen m nq n = decodeBitsA m nq n := by
  unfold decodeGen
  rw [h]
  simp

/-- 对任意 `m,nq`，`decodeGen` 在 `orCode m` 上与 `decodeBitsA` 一致
（`orCode` 不以 `100` 开头）。 -/
lemma decodeGen_orCode_eq_decodeBitsA (m nq : ℕ) :
    decodeGen m nq (bitsToNat (orCode m)) =
      decodeBitsA m nq (bitsToNat (orCode m)) := by
  apply decodeGen_eq_decodeBitsA_of_header_false
  rw [bitsOfNatA_bitsToNat (orCode m) (Or.inr (orCode_canonical m))]
  exact hasExplicitHeader_orCode m

/-! ## 第 2 级：通用编译码、`BQP_atm_gen` 与基本性质 -/

/-! ### 编译码与通用编译族 -/

/-- 编译码格式：旧两种（保持 `BQP_atm_wide` 可嵌入）+ 新的通用显式格式。 -/
inductive GenFmt : Type
  | legacy
  | structured
  | explicit
  deriving DecidableEq, Fintype

/-- 旧码格式到新格式标签的嵌入（`legacy`/`structured` 保留原语义）。 -/
def codeFmtToGen : CodeFmt → GenFmt
  | .legacy => .legacy
  | .structured => .structured

/-- **通用编译码**：`T,e` 为经典编译器与输入编码；`timeDeg/timeCoeff` 为时间多项式，
`ancDeg/ancCoeff` 为辅助位多项式；`fmt` 选择解码格式；`post` 是固定后处理门。 -/
structure CompilerCodeG where
  T : ClassicalLocTM
  e : CInit T
  timeDeg : ℕ
  timeCoeff : ℕ
  ancDeg : ℕ
  ancCoeff : ℕ
  fmt : GenFmt
  post : List QGate

namespace CompilerCodeG

/-- 时间多项式 `timeCoeff * (m+1)^timeDeg`。 -/
abbrev timePoly (c : CompilerCodeG) (m : ℕ) : ℕ :=
  c.timeCoeff * (m + 1) ^ c.timeDeg

/-- 辅助位数多项式 `ancCoeff * (m+1)^ancDeg`。 -/
abbrev anc (c : CompilerCodeG) (m : ℕ) : ℕ :=
  c.ancCoeff * (m + 1) ^ c.ancDeg

/-- 量子位数 `N = m + anc m + 1`。 -/
abbrev nQ (c : CompilerCodeG) (m : ℕ) : ℕ := m + c.anc m + 1

/-- 时间界：在输入 `false^m` 上，`T` 的所有 run 长度 ≤ `timePoly c m`。 -/
def TimeBounded (c : CompilerCodeG) : Prop :=
  ∀ m : ℕ, CTimeBoundedFrom c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m)

end CompilerCodeG

/-- 旧码到通用码的嵌入（`legacy`/`structured` 标签保留，交接旧解码分支）。 -/
def toGen (c : CompilerCodeA) : CompilerCodeG :=
  { T := c.T, e := c.e, timeDeg := c.timeDeg, timeCoeff := c.timeCoeff,
    ancDeg := c.ancDeg, ancCoeff := c.ancCoeff,
    fmt := codeFmtToGen c.fmt, post := c.post }

/-- **通用编译族**：
* `.legacy` / `.structured`：与 `compiledFamilyA` 相同（保持旧类包含）；
* `.explicit`：取时间界上的停机磁带串数值，交给通用解码器 `decodeGen`。 -/
def compiledFamilyG (c : CompilerCodeG) (m : ℕ) : List (InstrA (m + c.anc m + 1)) :=
  match c.fmt with
  | .legacy =>
      let N := m + c.anc m + 1
      let hle : m + 1 ≤ N := by dsimp only [N]; omega
      let oldOut : Fin N := ⟨m, by dsimp only [N]; omega⟩
      let newOut : Fin N := topPos (m + c.anc m)
      (c.post.map (fun g => InstrA.gate (ofOldGate g) newOut newOut newOut)) ++
        (InstrA.gate .CNOT oldOut newOut newOut ::
          (rawFamily c.T c.e (c.timePoly m) m).map (liftInstr hle))
  | .structured =>
      let out : Fin (m + c.anc m + 1) := topPos (m + c.anc m)
      (c.post.map (fun g => InstrA.gate (ofOldGate g) out out out)) ++
        decodeBitsA m (m + c.anc m)
          (bitsToNat (tapeBits c.T c.e
            (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m))))
  | .explicit =>
      let out : Fin (m + c.anc m + 1) := topPos (m + c.anc m)
      (c.post.map (fun g => InstrA.gate (ofOldGate g) out out out)) ++
        decodeGen m (m + c.anc m)
          (bitsToNat (tapeBits c.T c.e
            (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m))))

/-- 嵌入旧码不改变编译族（`.legacy`/`.structured` 分支一致）。 -/
lemma compiledFamilyG_toGen (c : CompilerCodeA) (m : ℕ) :
    compiledFamilyG (toGen c) m = compiledFamilyA c m := by
  cases c with
  | mk T e td tc ad ac fmt post =>
      cases fmt with
      | legacy => rfl
      | structured => rfl

/-- 一个通用编译码对应的族类型：`m` 个输入位、`anc m` 个辅助位、1 个输出位。 -/
abbrev FamilyG (c : CompilerCodeG) := ∀ m : ℕ, List (InstrA (m + c.anc m + 1))

/-- `PCompilesG c F`：码 `c` 时间有界且其通用编译族恰为 `F`。 -/
def PCompilesG (c : CompilerCodeG) (F : FamilyG c) : Prop :=
  c.TimeBounded ∧ F = compiledFamilyG c

/-- 通用类的 Born 接受概率。 -/
def bornAcceptGen (c : CompilerCodeG) (F : FamilyG c) (w : List F4) : ℝ :=
  bornAcceptA w (c.anc (2 * w.length)) (F (2 * w.length))

/-- `bornAcceptG` 为 `bornAcceptGen` 的别名（任务建议命名）。 -/
abbrev bornAcceptG (c : CompilerCodeG) (F : FamilyG c) (w : List F4) : ℝ :=
  bornAcceptGen c F w

/-- **通用电路码的忠实 BQP 类**（gap 在符号对齐域上断言）。
`.explicit` 码可承载任意多项式大小的显式指令列表（长度界由外部 size 多项式给出）。 -/
def BQP_atm_gen (L : Set (List F4)) : Prop :=
  ∃ (c : CompilerCodeG) (F : FamilyG c),
    PCompilesG c F ∧
      (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
        (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
      ∀ w : List F4, IsSymbolAligned w →
        (L w → (2 / 3 : ℝ) ≤ bornAcceptGen c F w) ∧
        (¬ L w → bornAcceptGen c F w ≤ (1 / 3 : ℝ))

/-! ### 旧类嵌入与基本性质 -/

lemma toGen_timeBounded (c : CompilerCodeA) (h : c.TimeBounded) :
    (toGen c).TimeBounded := by
  simpa [CompilerCodeG.TimeBounded, CompilerCodeG.timePoly, CompilerCodeA.TimeBounded,
    CompilerCodeA.timePoly, toGen] using h

/-- **旧带辅助位类包含于通用类**：`.legacy`/`.structured` 分支原样保留。 -/
theorem BQP_atm_wide_subset_BQP_atm_gen {L : Set (List F4)} (hL : BQP_atm_wide L) :
    BQP_atm_gen L := by
  obtain ⟨c, F, hcomp, hsize, hgap⟩ := hL
  have hF : F = compiledFamilyA c := hcomp.2
  subst hF
  refine ⟨toGen c, compiledFamilyG (toGen c), ⟨toGen_timeBounded c hcomp.1, rfl⟩, ?_, ?_⟩
  · obtain ⟨sizeDeg, sizeCoeff, hb⟩ := hsize
    refine ⟨sizeDeg, sizeCoeff, fun m => ?_⟩
    rw [compiledFamilyG_toGen]
    exact hb m
  · intro w hal
    have hprob : bornAcceptGen (toGen c) (compiledFamilyG (toGen c)) w =
        bornAcceptWide c (compiledFamilyA c) w := by
      unfold bornAcceptGen bornAcceptWide
      rw [compiledFamilyG_toGen]
      rfl
    rw [hprob]
    exact hgap w hal

/-- 旧忠实类（`BQP_atm`）包含于通用类。 -/
theorem BQP_atm_subset_BQP_atm_gen {L : Set (List F4)} (hL : QC.BQPAtm.BQP_atm L) :
    BQP_atm_gen L :=
  BQP_atm_wide_subset_BQP_atm_gen (BQP_atm_subset_BQP_atm_wide L hL)

theorem empty_mem_BQP_atm_gen : BQP_atm_gen (∅ : Set (List F4)) :=
  BQP_atm_wide_subset_BQP_atm_gen empty_mem_BQP_atm_wide

theorem univ_mem_BQP_atm_gen : BQP_atm_gen (Set.univ : Set (List F4)) :=
  BQP_atm_wide_subset_BQP_atm_gen univ_mem_BQP_atm_wide

theorem BQP_atm_gen_empty : BQP_atm_gen (∅ : Set (List F4)) := empty_mem_BQP_atm_gen
theorem BQP_atm_gen_univ : BQP_atm_gen (Set.univ : Set (List F4)) := univ_mem_BQP_atm_gen

theorem BQP_atm_gen_nonempty : ∃ L : Set (List F4), BQP_atm_gen L :=
  ⟨∅, empty_mem_BQP_atm_gen⟩

/-! ### 补封闭 -/

/-- 后处理加一个门时编译族的首项变化（对三种格式统一）。 -/
lemma compiledFamilyG_cons_post (c : CompilerCodeG) (g : QGate) (m : ℕ) :
    compiledFamilyG { c with post := g :: c.post } m =
      InstrA.gate (ofOldGate g) (topPos (m + c.anc m)) (topPos (m + c.anc m))
        (topPos (m + c.anc m)) :: compiledFamilyG c m := by
  cases hfmt : c.fmt with
  | legacy =>
      simp only [compiledFamilyG, hfmt, List.map_cons]
      rfl
  | structured =>
      simp only [compiledFamilyG, hfmt, List.map_cons]
      rfl
  | explicit =>
      simp only [compiledFamilyG, hfmt, List.map_cons]
      rfl

/-- 通用类对补封闭（固定输出位前加 `X`）。 -/
theorem BQP_atm_gen_complement {L : Set (List F4)} (hL : BQP_atm_gen L) :
    BQP_atm_gen { w | ¬ L w } := by
  obtain ⟨c, F, hcomp, ⟨sizeDeg, sizeCoeff, hsize⟩, hgap⟩ := hL
  have hF : F = compiledFamilyG c := hcomp.2
  subst hF
  let c' : CompilerCodeG := { c with post := QGate.X :: c.post }
  let F' : FamilyG c' := fun m => xInstrAt (m + c'.anc m) :: compiledFamilyG c m
  have hF' : F' = compiledFamilyG c' := by
    funext m
    have h := compiledFamilyG_cons_post c QGate.X m
    rw [h]
    rfl
  have htime' : c'.TimeBounded := by
    simpa [CompilerCodeG.TimeBounded, CompilerCodeG.timePoly, c'] using hcomp.1
  refine ⟨c', F', ⟨htime', hF'⟩, ?_, ?_⟩
  · refine ⟨sizeDeg, sizeCoeff + 1, fun m => ?_⟩
    have hlen : (F' m).length = (compiledFamilyG c m).length + 1 := by
      simp [F', xInstrAt]
    rw [hlen]
    have hb := hsize m
    have hpow : 0 < (m + 1) ^ sizeDeg := by positivity
    have hpow1 : 1 ≤ (m + 1) ^ sizeDeg := by omega
    calc
      (compiledFamilyG c m).length + 1
          ≤ sizeCoeff * (m + 1) ^ sizeDeg + 1 := Nat.add_le_add_right hb 1
      _ ≤ sizeCoeff * (m + 1) ^ sizeDeg + (m + 1) ^ sizeDeg :=
            Nat.add_le_add_left hpow1 _
      _ = (sizeCoeff + 1) * (m + 1) ^ sizeDeg := by
            rw [Nat.add_mul, Nat.one_mul]
  · intro w _hal
    have hprob : bornAcceptGen c' F' w =
        1 - bornAcceptGen c (compiledFamilyG c) w := by
      unfold bornAcceptGen
      have hF'm : F' (2 * w.length) =
          xInstrAt (2 * w.length + c'.anc (2 * w.length)) ::
            compiledFamilyG c (2 * w.length) := rfl
      rw [hF'm]
      exact bornAcceptA_prepend_X w (c'.anc (2 * w.length))
        (compiledFamilyG c (2 * w.length))
    constructor
    · intro hnot
      have hle := (hgap w _hal).2 hnot
      show (2 / 3 : ℝ) ≤ bornAcceptGen c' F' w
      rw [hprob]
      linarith
    · intro hnotnot
      have hLw : L w := by
        by_contra hn
        exact hnotnot hn
      have hge := (hgap w _hal).1 hLw
      show bornAcceptGen c' F' w ≤ (1 / 3 : ℝ)
      rw [hprob]
      linarith

/-! ### 可数性与非退化 -/

/-- 通用编译码到五元组的单射（用于可数性）。 -/
def CompilerCodeG.toTuple (c : CompilerCodeG) :
    Σ T : ClassicalLocTM,
      CInit T × List QGate × ℕ × ℕ × ℕ × ℕ × GenFmt :=
  ⟨c.T, (c.e, c.post, c.timeDeg, c.timeCoeff, c.ancDeg, c.ancCoeff, c.fmt)⟩

lemma CompilerCodeG.toTuple_injective : Function.Injective CompilerCodeG.toTuple := by
  intro a b h
  cases a with | mk T1 e1 td1 tc1 ad1 ac1 f1 p1 =>
  cases b with | mk T2 e2 td2 tc2 ad2 ac2 f2 p2 =>
  simp only [CompilerCodeG.toTuple, Sigma.mk.injEq] at h
  obtain ⟨hT, hrest⟩ := h
  subst hT
  have hrest' : (e1, p1, td1, tc1, ad1, ac1, f1) =
      (e2, p2, td2, tc2, ad2, ac2, f2) := eq_of_heq hrest
  simp only [Prod.mk.injEq] at hrest'
  obtain ⟨he, hp, htd, htc, had, hac, hf⟩ := hrest'
  subst he; subst hp; subst htd; subst htc; subst had; subst hac; subst hf
  rfl

instance : Countable CompilerCodeG :=
  Function.Injective.countable CompilerCodeG.toTuple_injective

/-- 每个通用编译码在对齐域上诱导的阈值语言。 -/
noncomputable def threshGen (c : CompilerCodeG) :
    Set { w : List F4 // IsSymbolAligned w } :=
  { x | (2 / 3 : ℝ) ≤ bornAcceptGen c (compiledFamilyG c) x.1 }

/-- 若通用类为 top，则对齐域的每个子集都是某个通用阈值语言。 -/
lemma range_threshGen_eq_univ_of_top
    (htop : ∀ L : Set (List F4), BQP_atm_gen L) :
    Set.range threshGen = Set.univ := by
  apply Set.eq_univ_of_forall
  intro S
  let L : Set (List F4) :=
    { w | ∃ h : IsSymbolAligned w,
      (⟨w, h⟩ : { w : List F4 // IsSymbolAligned w }) ∈ S }
  obtain ⟨c, F, hcomp, _hsize, hgap⟩ := htop L
  have hF : F = compiledFamilyG c := hcomp.2
  subst hF
  refine ⟨c, ?_⟩
  ext x
  have hLS : L x.1 ↔ x ∈ S := by
    constructor
    · rintro ⟨h, hmem⟩
      have hx : (⟨x.1, h⟩ : { w : List F4 // IsSymbolAligned w }) = x := Subtype.ext rfl
      rwa [hx] at hmem
    · intro hmem
      exact ⟨x.2, hmem⟩
  have hp : (2 / 3 : ℝ) ≤ bornAcceptGen c (compiledFamilyG c) x.1 ↔ L x.1 := by
    constructor
    · intro hge
      by_contra hn
      have hle := (hgap x.1 x.2).2 hn
      linarith
    · intro hLw
      exact (hgap x.1 x.2).1 hLw
  simp only [threshGen, Set.mem_setOf_eq]
  exact hp.trans hLS

/-- **非退化性**：通用类不是 top（编译码可数 vs 对齐域幂集不可数）。 -/
theorem BQP_atm_gen_ne_top : ∃ L : Set (List F4), ¬ BQP_atm_gen L := by
  by_contra h
  have htop : ∀ L : Set (List F4), BQP_atm_gen L := by
    intro L
    by_contra hL
    exact h ⟨L, hL⟩
  have hrange := range_threshGen_eq_univ_of_top htop
  have hcrange : (Set.range threshGen).Countable := Set.countable_range threshGen
  have huniv : (Set.univ : Set (Set { w : List F4 // IsSymbolAligned w })).Countable := by
    rw [← hrange]
    exact hcrange
  have hc : Countable (Set { w : List F4 // IsSymbolAligned w }) :=
    Set.countable_univ_iff.mp huniv
  exact QC.BQPAtmFixed.uncountable_alignedDomain_power.not_countable hc

theorem BQP_atm_gen_neq_univ : BQP_atm_gen ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := BQP_atm_gen_ne_top
  have hmem : BQP_atm_gen L := by
    rw [h]
    exact Set.mem_univ L
  exact hL hmem

/-! ## 第 3 级：OR 分离转移到通用类（无条件） -/

/-- OR 族的通用显式码：`T = orTM, e = orInit`，`timeDeg=1,timeCoeff=67`，
`ancDeg=1,ancCoeff=1`（`anc m = m+1`），无后处理门。
注意 `fmt = .explicit` 走 `decodeGen`；`orCode` 不以 `100` 开头，故退化为 `decodeBitsA`。 -/
def orCodeG : CompilerCodeG where
  T := orTM
  e := orInit
  timeDeg := 1
  timeCoeff := 67
  ancDeg := 1
  ancCoeff := 1
  fmt := .explicit
  post := []

lemma orCodeG_timeBounded : orCodeG.TimeBounded := by
  intro m
  exact orTM_timeBounded m

/-- **OR 族在通用码下解码正确**：`compiledFamilyG orCodeG m = orFamily m`。 -/
lemma compiledFamilyG_orCodeG (m : ℕ) :
    compiledFamilyG orCodeG m = orFamily m := by
  have hstable : runStepsFn orTM (cStart orTM orInit (compilerInput m)) (67 * (m + 1) ^ 1) =
      orCfg m (m + 66) :=
    orTM_runStepsFn_stable m (67 * (m + 1) ^ 1) (by rw [pow_one]; omega)
  have htape : tapeBits orTM orInit
      (runStepsFn orTM (cStart orTM orInit (compilerInput m)) (67 * (m + 1) ^ 1)) =
        orCode m := by
    rw [hstable]
    exact tapeBits_orCfg m
  have hstep : compiledFamilyG orCodeG m =
      decodeGen m (m + orCodeG.anc m)
        (bitsToNat (tapeBits orTM orInit
          (runStepsFn orTM (cStart orTM orInit (compilerInput m))
            (67 * (m + 1) ^ 1)))) := by
    simp only [compiledFamilyG, orCodeG, List.map_nil, List.nil_append,
      CompilerCodeG.anc, CompilerCodeG.timePoly]
    exact List.nil_append _
  rw [hstep, htape]
  exact decodeGen_orCode m

/-- 任务要求的等式：`compiledFamilyG orCodeG m = compiledFamilyA (orCodeWith orTM orInit 1 67) m`。 -/
theorem compiledFamilyG_orCodeG_eq_compiledFamilyA (m : ℕ) :
    compiledFamilyG orCodeG m =
      compiledFamilyA (orCodeWith orTM orInit 1 67) m := by
  rw [compiledFamilyG_orCodeG, compiledFamilyA_orCodeWith]

/-- **OR 族被通用编译器编译**：`PCompilesG orCodeG orFamily`。 -/
theorem orFamily_compilesG : PCompilesG orCodeG orFamily := by
  refine ⟨orCodeG_timeBounded, ?_⟩
  funext m
  exact (compiledFamilyG_orCodeG m).symm

/-- **无条件包含**：α-见证 `ContainsImTrueAligned` 属于通用类。 -/
theorem containsImTrueAligned_in_BQP_atm_gen :
    BQP_atm_gen Mp.QChoice.ContainsImTrueAligned := by
  refine ⟨orCodeG, compiledFamilyG orCodeG, ⟨orCodeG_timeBounded, rfl⟩, ?_, ?_⟩
  · refine ⟨1, 4, fun m => ?_⟩
    rw [compiledFamilyG_orCodeG, pow_one]
    exact orFamily_length_le m
  · intro w hal
    have hprob : bornAcceptGen orCodeG (compiledFamilyG orCodeG) w =
        bornAcceptA w (orAnc (2 * w.length)) (orFamily (2 * w.length)) := by
      unfold bornAcceptGen
      rw [compiledFamilyG_orCodeG]
      rfl
    rw [hprob, bornAcceptA_orFamily_aligned w hal]
    constructor
    · intro hL
      rw [if_pos hL]
      norm_num
    · intro hnot
      rw [if_neg hnot]
      norm_num

/-- **无条件分离**：`P_atm ≠ BQP_atm_gen`（用 `ContainsImTrueAligned ∉ P_F` 与
`isP_sym0_iff_isP_F`）。 -/
theorem P_atm_neq_BQP_atm_gen : Mp.IsP_atm ≠ BQP_atm_gen := by
  intro hEq
  have hmem := containsImTrueAligned_in_BQP_atm_gen
  have hP : Mp.IsP_atm Mp.QChoice.ContainsImTrueAligned := by
    rw [hEq]
    exact hmem
  exact Mp.QChoice.containsImTrueAligned_not_in_P_F ((Mp.isP_sym0_iff_isP_F _).mp hP)

/-! ## 第 4 级：通用性展示：显式非 OR 电路（parity） -/

/-- `m` 个输入位、1 个输出位（最高位）的奇偶校验电路：
对每个输入位 `i < m` 做 `CNOT(i, top)`。它不是 OR 模板的固定循环块格式。 -/
def parityFamily (m : ℕ) : List (InstrA (m + 1)) :=
  (List.finRange m).map
    (fun i : Fin m =>
      InstrA.gate .CNOT ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (topPos m) (topPos m))

lemma parityFamily_length (m : ℕ) : (parityFamily m).length = m := by
  simp [parityFamily]

/-- 奇偶校验电路的通用显式码。 -/
def parityCode (m : ℕ) : List Bool := encodeExplicit m (parityFamily m)

lemma parityCode_length (m : ℕ) :
    (parityCode m).length = 3 + blockWidth m * m := by
  rw [parityCode, encodeExplicit_length, parityFamily_length]

/-- **非 OR 显式码可解码**：`decodeGen` 从 `parityCode m` 还原出奇偶校验电路。 -/
theorem parityCode_decodes (m : ℕ) :
    decodeGen m m (bitsToNat (parityCode m)) = parityFamily m := by
  rw [parityCode]
  exact decodeGen_encodeExplicit m m (parityFamily m)

/-- 编码长度界：`|parityCode m| ≤ 3 + W * m`（线性于电路长度）。 -/
theorem parityCode_length_le (m : ℕ) :
    (parityCode m).length ≤ 3 + blockWidth m * m := by
  rw [parityCode_length]

/-- 一般显式列表的编码长度界（任务要求的 `≤ 3 + W * |l|` 形式）。 -/
theorem encodeExplicit_length_le (nq : ℕ) (l : List (InstrA (nq + 1))) :
    (encodeExplicit nq l).length ≤ 3 + blockWidth nq * l.length := by
  rw [encodeExplicit_length]

/-- **接口定理（通用编译器的待证接口）**：若 `.explicit` 码 `c` 的编译器在时间界内停机，
且停机磁带恰为显式编码 `encodeExplicit (m + c.anc m) l`，则其通用编译族在 `m` 处就是
`post` 后处理门 ++ `l`。这把“TM 输出显式码 ⇒ 均匀族”归约到一条磁带等式；
一般 TM 的写入器/模拟器仍未构造（见诚实边界）。 -/
theorem compiledFamilyG_explicit_of_tape (c : CompilerCodeG) (hc : c.fmt = .explicit)
    (m : ℕ) (l : List (InstrA (m + c.anc m + 1)))
    (htape : tapeBits c.T c.e
        (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m)) =
      encodeExplicit (m + c.anc m) l) :
    compiledFamilyG c m =
      (c.post.map (fun g => InstrA.gate (ofOldGate g) (topPos (m + c.anc m))
        (topPos (m + c.anc m)) (topPos (m + c.anc m)))) ++ l := by
  have hgen : compiledFamilyG c m =
      (c.post.map (fun g => InstrA.gate (ofOldGate g) (topPos (m + c.anc m))
        (topPos (m + c.anc m)) (topPos (m + c.anc m)))) ++
        decodeGen m (m + c.anc m)
          (bitsToNat (tapeBits c.T c.e
            (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m)))) := by
    simp only [compiledFamilyG, hc]
  rw [hgen, htape, decodeGen_encodeExplicit]

/-! ## 第 5 级：旧 `.legacy` 格式（`Nat.pair`）的长度限制 -/

/-! ### 步进性质：第二分量满足平方根下降 -/

/-- 配对函数第二分量满足 `b^2 ≤ Nat.pair a b`。 -/
lemma sq_right_le_pair (a b : ℕ) : b * b ≤ Nat.pair a b := by
  unfold Nat.pair
  split_ifs with h
  · exact Nat.le_add_right _ _
  · have hba : b ≤ a := le_of_not_gt h
    have hbb : b * b ≤ a * a := Nat.mul_self_le_mul_self hba
    omega

/-- 旧 `Nat.pair` 列表解码一步：`c - 1 = pair a b`，新数值 `b` 满足 `b^2 ≤ c - 1`。 -/
lemma legacy_step_sq (c : ℕ) :
    (Nat.unpair (c - 1)).2 * (Nat.unpair (c - 1)).2 ≤ c - 1 := by
  have hp := Nat.pair_unpair (c - 1)
  calc (Nat.unpair (c - 1)).2 * (Nat.unpair (c - 1)).2
      ≤ Nat.pair (Nat.unpair (c - 1)).1 (Nat.unpair (c - 1)).2 :=
        sq_right_le_pair _ _
    _ = c - 1 := hp

/-- 旧列表解码一步的新数值 `b` 不超过旧数值减一：`b ≤ c - 1`（从而 `b < c`）。 -/
lemma legacy_step_right_le (c : ℕ) :
    (Nat.unpair (c - 1)).2 ≤ c - 1 := by
  have hsq := legacy_step_sq c
  by_cases hb : (Nat.unpair (c - 1)).2 = 0
  · omega
  · have hb1 : 1 ≤ (Nat.unpair (c - 1)).2 := Nat.one_le_iff_ne_zero.mpr hb
    have hle : (Nat.unpair (c - 1)).2 ≤ (Nat.unpair (c - 1)).2 * (Nat.unpair (c - 1)).2 :=
      Nat.le_mul_self _
    omega

/-- 旧解码的对数上界函数：`F 0 = 0`, `F 1 = 1`, `F L = 1 + F ((L+1)/2)`（`L ≥ 2`）。 -/
def legacyLenF : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | L + 2 => 1 + legacyLenF ((L + 3) / 2)

lemma legacyLenF_eq_of_ge_two {L : ℕ} (h : 2 ≤ L) :
    legacyLenF L = 1 + legacyLenF ((L + 1) / 2) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 2 := ⟨L - 2, by omega⟩
  simp only [legacyLenF]

lemma size_two : Nat.size (2 : ℕ) = 2 := by decide

/-- `legacyLenF` 单调不减。 -/
lemma legacyLenF_le_succ : ∀ L, legacyLenF L ≤ legacyLenF (L + 1) := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    match L with
    | 0 => norm_num [legacyLenF]
    | 1 => norm_num [legacyLenF]
    | 2 => norm_num [legacyLenF]
    | 3 => norm_num [legacyLenF]
    | L + 4 =>
        have hFa : legacyLenF (L + 4) = 1 + legacyLenF ((L + 5) / 2) := by
          rw [legacyLenF_eq_of_ge_two (by omega : 2 ≤ L + 4)]
        have hFb : legacyLenF (L + 4 + 1) = 1 + legacyLenF ((L + 6) / 2) := by
          rw [legacyLenF_eq_of_ge_two (by omega : 2 ≤ L + 4 + 1)]
        rw [hFa, hFb]
        have hb_lt : (L + 6) / 2 < L + 4 := by omega
        have hle : legacyLenF ((L + 5) / 2) ≤ legacyLenF ((L + 6) / 2) := by
          by_cases heq : (L + 5) / 2 = (L + 6) / 2
          · rw [heq]
          · have hsucc : (L + 6) / 2 = (L + 5) / 2 + 1 := by omega
            rw [hsucc]
            exact ih ((L + 5) / 2) (by omega)
        exact Nat.add_le_add_left hle 1

lemma legacyLenF_mono : Monotone legacyLenF :=
  monotone_nat_of_le_succ legacyLenF_le_succ

/-- `F` 的两个上界：(A) `F L ≤ size L + 1`；(B) 若 `L` 是 2 的幂则 `F L ≤ size L`。 -/
lemma legacyLenF_bound (L : ℕ) :
    legacyLenF L ≤ Nat.size L + 1 ∧
      (∀ k : ℕ, L = 2 ^ k → legacyLenF L ≤ k + 1) := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    match L with
    | 0 =>
        refine ⟨by norm_num [legacyLenF], ?_⟩
        intro k hk
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
    | 1 =>
        refine ⟨by norm_num [legacyLenF], ?_⟩
        intro k hk
        have hk0 : k = 0 := by
          rcases (Nat.pow_eq_one.mp hk.symm) with h | h
          · norm_num at h
          · exact h
        rw [hk0]
        norm_num [legacyLenF]
    | L + 2 =>
        set s := (L + 3) / 2 with hsdef
        have hs_lt : s < L + 2 := by omega
        have hF : legacyLenF (L + 2) = 1 + legacyLenF s := by
          rw [legacyLenF_eq_of_ge_two (by omega : 2 ≤ L + 2), hsdef]
        have hA : legacyLenF (L + 2) ≤ Nat.size (L + 2) + 1 := by
          set k := Nat.size (L + 2) with hk
          have hk2 : 2 ≤ k := by
            have h := Nat.size_le_size (by omega : 2 ≤ L + 2)
            simpa [k, size_two] using h
          have hLlt : L + 2 < 2 ^ k := by
            rw [hk]
            exact Nat.lt_size_self (L + 2)
          have hs_le : s ≤ 2 ^ (k - 1) := by
            have hL1 : L + 2 + 1 ≤ 2 ^ k := by omega
            have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega]
              rw [Nat.pow_succ, Nat.mul_comm]
            rw [hpow] at hL1
            exact Nat.div_le_of_le_mul hL1
          by_cases hpow : ∃ j, s = 2 ^ j
          · obtain ⟨j, hj⟩ := hpow
            have hFs : legacyLenF s ≤ Nat.size s := by
              have h := (ih s hs_lt).2 j hj
              rw [hj] at h ⊢
              rwa [Nat.size_pow]
            have hsize_le : Nat.size s ≤ k := by
              have h := Nat.size_le_size hs_le
              rw [Nat.size_pow] at h
              omega
            calc legacyLenF (L + 2) = 1 + legacyLenF s := hF
              _ ≤ 1 + Nat.size s := Nat.add_le_add_left hFs 1
              _ ≤ 1 + k := Nat.add_le_add_left hsize_le 1
              _ = Nat.size (L + 2) + 1 := by rw [hk]; omega
          · have hs_lt_pow : s < 2 ^ (k - 1) := by
              have hne : s ≠ 2 ^ (k - 1) := by
                intro h
                exact hpow ⟨k - 1, h⟩
              exact lt_of_le_of_ne hs_le hne
            have hsize_s : Nat.size s ≤ k - 1 := Nat.size_le.mpr hs_lt_pow
            have hFs := (ih s hs_lt).1
            calc legacyLenF (L + 2) = 1 + legacyLenF s := hF
              _ ≤ 1 + (Nat.size s + 1) := Nat.add_le_add_left hFs 1
              _ ≤ 1 + ((k - 1) + 1) := by omega
              _ = Nat.size (L + 2) + 1 := by rw [hk]; omega
        refine ⟨hA, ?_⟩
        intro m hm
        have hmpos : 1 ≤ m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          rw [hm0, pow_zero] at hm
          omega
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hs_eq : s = 2 ^ m' := by
          rw [hsdef, show L + 3 = (L + 2) + 1 by omega, hm, hm']
          have h1 : 2 ^ (m' + 1) = 2 * 2 ^ m' := by
            rw [Nat.pow_succ, Nat.mul_comm]
          have h2 : (2 * 2 ^ m' + 1) / 2 = 2 ^ m' := by
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
            simp
          rw [h1, h2]
        have hFs := (ih s hs_lt).2 m' hs_eq
        calc legacyLenF (L + 2) = 1 + legacyLenF s := hF
          _ ≤ 1 + (m' + 1) := Nat.add_le_add_left hFs 1
          _ = m + 1 := by omega

/-- 若 `b^2 < 2^L`，则 `b` 的位宽至多 `(L+1)/2`。 -/
lemma size_le_half_of_sq_lt {b L : ℕ} (h : b * b < 2 ^ L) :
    Nat.size b ≤ (L + 1) / 2 := by
  rw [Nat.size_le]
  by_contra hlt
  have hle : 2 ^ ((L + 1) / 2) ≤ b := le_of_not_gt hlt
  have h1 : 2 ^ (2 * ((L + 1) / 2)) ≤ b * b := by
    have h2 : (2 ^ ((L + 1) / 2)) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hle 2
    calc 2 ^ (2 * ((L + 1) / 2)) = (2 ^ ((L + 1) / 2)) ^ 2 := by
          rw [← Nat.pow_mul]
          congr 1
          omega
      _ ≤ b ^ 2 := h2
      _ = b * b := by rw [Nat.pow_two]
  have h2 : 2 ^ L ≤ 2 ^ (2 * ((L + 1) / 2)) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

/-! ### 旧解码器长度上界 -/

lemma decodeCodeListAux_succ (k c : ℕ) (hc : c ≠ 0) :
    decodeCodeListAux (k + 1) c =
      let p := Nat.unpair (c - 1)
      decodeInstrCode (p.1 - 1) :: decodeCodeListAux k p.2 := by
  simp [decodeCodeListAux, hc]

lemma decodeCodeList_succ (c : ℕ) :
    decodeCodeList (c + 1) =
      let p := Nat.unpair c
      decodeInstrCode (p.1 - 1) :: decodeCodeListAux c p.2 := by
  rw [decodeCodeList]
  have h := decodeCodeListAux_succ c (c + 1) (by omega)
  simpa using h

/-- 燃料足够时，`decodeCodeListAux` 与 `decodeCodeList` 相同。 -/
lemma decodeCodeListAux_eq_of_le_fuel {c : ℕ} : ∀ {k : ℕ}, c ≤ k →
    decodeCodeListAux k c = decodeCodeList c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro k hk
    rcases c with _ | c
    · cases k with
      | zero => simp [decodeCodeList, decodeCodeListAux]
      | succ k => simp [decodeCodeList, decodeCodeListAux]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hb_le : (Nat.unpair c).2 ≤ c := Nat.unpair_right_le c
      have hb_lt : (Nat.unpair c).2 < c + 1 := by omega
      rw [decodeCodeListAux_succ k' (c + 1) (by omega), decodeCodeList_succ c]
      simp only [Nat.add_sub_cancel, List.cons.injEq, true_and]
      have h1 := ih (Nat.unpair c).2 hb_lt (k := k') (by omega)
      have h2 := ih (Nat.unpair c).2 hb_lt (k := c) hb_le
      rw [h1, h2]

/-- 旧解码长度 ≤ `F (size c)`。 -/
lemma decodeCodeList_length_le_legacyLenF (c : ℕ) :
    (decodeCodeList c).length ≤ legacyLenF (Nat.size c) := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    rcases c with _ | c
    · simp [decodeCodeList, decodeCodeListAux, legacyLenF]
    · by_cases hc0 : c = 0
      · subst hc0
        simp [decodeCodeList, decodeCodeListAux, legacyLenF]
      · have hcpos : 1 ≤ c := by omega
        set b := (Nat.unpair c).2 with hbdef
        have hb_le : b ≤ c := Nat.unpair_right_le c
        have hb_lt : b < c + 1 := by omega
        have hlen : (decodeCodeList (c + 1)).length = 1 + (decodeCodeList b).length := by
          rw [decodeCodeList_succ c, List.length_cons, decodeCodeListAux_eq_of_le_fuel hb_le]
          omega
        have hsq : b * b ≤ c := by
          rw [hbdef]
          simpa using legacy_step_sq (c + 1)
        set L := Nat.size (c + 1) with hL
        have hL2 : 2 ≤ L := by
          have h := Nat.size_le_size (by omega : 2 ≤ c + 1)
          simpa [L, size_two] using h
        have hb_sq_lt : b * b < 2 ^ L := by
          have h1 : c < c + 1 := by omega
          have h2 : c + 1 < 2 ^ L := by
            rw [hL]
            exact Nat.lt_size_self (c + 1)
          omega
        have hsize_b : Nat.size b ≤ (L + 1) / 2 := size_le_half_of_sq_lt hb_sq_lt
        have hFL : legacyLenF L = 1 + legacyLenF ((L + 1) / 2) :=
          legacyLenF_eq_of_ge_two hL2
        rw [hlen, hFL]
        have ihb := ih b hb_lt
        have hmono := legacyLenF_mono hsize_b
        calc 1 + (decodeCodeList b).length
            ≤ 1 + legacyLenF (Nat.size b) := Nat.add_le_add_left ihb 1
          _ ≤ 1 + legacyLenF ((L + 1) / 2) := Nat.add_le_add_left hmono 1

/-- 旧解码长度 ≤ `size (size c) + 1`（`O(log log c)`）。 -/
lemma decodeCodeList_length_le_size_size (c : ℕ) :
    (decodeCodeList c).length ≤ Nat.size (Nat.size c) + 1 := by
  have h1 := decodeCodeList_length_le_legacyLenF c
  have h2 := (legacyLenF_bound (Nat.size c)).1
  omega

/-- 若码值 `c < 2^L`（例如磁带长度为 `L`），旧解码至多 `size L + 1 = O(log L)` 条指令。
这就是“多项式长磁带只能解出 `O(log n)` 条指令”的机检形式。 -/
lemma decodeCodeList_length_le_of_lt_two_pow {c L : ℕ} (h : c < 2 ^ L) :
    (decodeCodeList c).length ≤ Nat.size L + 1 := by
  have h1 := decodeCodeList_length_le_size_size c
  have hsize_c : Nat.size c ≤ L := Nat.size_le.mpr h
  have h2 : Nat.size (Nat.size c) ≤ Nat.size L := Nat.size_le_size hsize_c
  omega

/-! ### `rawFamily` 与 `compiledFamily` 的长度界 -/

lemma cStepFn_head_le (T : ClassicalLocTM) (c : Cfg T) :
    (cStepFn T c).2.1 ≤ c.2.1 + 1 := by
  unfold cStepFn
  cases hd : T.delta c.2.2 (c.1 c.2.1) with
  | none => simp
  | some r =>
      rcases r with ⟨sym, mv, st⟩
      cases mv <;> simp [cStepTarget, moveHead] <;> omega

/-- 运行 `k` 步后读写头位置至多为 `k`（头从 0 出发，每步至多右移一格）。 -/
lemma head_runStepsFn_le (T : ClassicalLocTM) (e : CInit T) (w : List Bool) (k : ℕ) :
    (runStepsFn T (cStart T e w) k).2.1 ≤ k := by
  induction k with
  | zero => simp [runStepsFn, cStart]
  | succ k ih =>
      rw [runStepsFn_succ]
      have h := cStepFn_head_le T (runStepsFn T (cStart T e w) k)
      omega

lemma tapeBits_length (T : ClassicalLocTM) (e : CInit T) (c : Cfg T) :
    (tapeBits T e c).length = c.2.1 := by
  unfold tapeBits
  simp [List.length_map]

/-- **旧格式长度限制（机检）**：`.legacy` 的原始电路族长度 ≤ `Nat.size steps + 1`。
这里 `steps` 是 `rawFamily` 的步数（`compiledFamily` 中取 `timePoly m`）。 -/
theorem rawFamily_length_le (T : ClassicalLocTM) (e : CInit T) (steps m : ℕ) :
    (rawFamily T e steps m).length ≤ Nat.size steps + 1 := by
  unfold rawFamily decodeList
  rw [List.length_map]
  set c := runStepsFn T (cStart T e (compilerInput m)) steps with hc
  have hhead : c.2.1 ≤ steps := head_runStepsFn_le T e (compilerInput m) steps
  have htape_len : (tapeBits T e c).length = c.2.1 := tapeBits_length T e c
  have hbits : bitsToNat (tapeBits T e c) < 2 ^ c.2.1 := by
    rw [← htape_len]
    exact bitsToNat_lt (tapeBits T e c)
  have hsize_c : Nat.size (bitsToNat (tapeBits T e c)) ≤ c.2.1 := Nat.size_le.mpr hbits
  have h1 := decodeCodeList_length_le_size_size (bitsToNat (tapeBits T e c))
  have h2 : Nat.size (Nat.size (bitsToNat (tapeBits T e c))) ≤ Nat.size steps :=
    Nat.size_le_size (hsize_c.trans hhead)
  omega

/-- 旧编译族的长度界：`≤ |post| + Nat.size (timePoly m) + 1`。 -/
theorem compiledFamily_length_le (c : QC.BQPAtm.CompilerCode) (m : ℕ) :
    (compiledFamily c m).length ≤ c.post.length + Nat.size (c.timePoly m) + 1 := by
  unfold compiledFamily
  rw [List.length_append, List.length_map]
  have h := rawFamily_length_le c.T c.e (c.timePoly m) m
  omega

lemma size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le]
  calc a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (Nat.size a + Nat.size b) := by rw [← Nat.pow_add]

lemma size_pow_le (a n : ℕ) : Nat.size (a ^ n) ≤ n * Nat.size a + 1 := by
  rcases n with _ | n
  · simp
  · rw [Nat.size_le]
    calc a ^ (n + 1) ≤ (2 ^ Nat.size a) ^ (n + 1) :=
          Nat.pow_le_pow_left (Nat.lt_size_self a).le (n + 1)
      _ = 2 ^ (Nat.size a * (n + 1)) := by rw [← Nat.pow_mul]
      _ = 2 ^ ((n + 1) * Nat.size a) := by rw [Nat.mul_comm]
      _ < 2 ^ ((n + 1) * Nat.size a + 1) := by
          apply Nat.pow_lt_pow_right (by decide : 1 < 2)
          omega

lemma size_timePoly_le (c : QC.BQPAtm.CompilerCode) (m : ℕ) :
    Nat.size (c.timePoly m) ≤
      Nat.size c.timeCoeff + c.timeDeg * Nat.size (m + 1) + 1 := by
  unfold QC.BQPAtm.CompilerCode.timePoly
  have hmul := size_mul_le c.timeCoeff ((m + 1) ^ c.timeDeg)
  have hpow := size_pow_le (m + 1) c.timeDeg
  omega

/-- **旧格式长度限制的显式形式**：对固定旧编译码 `c`，
`|compiledFamily c m| ≤ |post| + size(timeCoeff) + timeDeg * size(m+1) + 2`，
即关于输入长度 `m` 只有 `O(log m)` 条指令，与时间多项式的次数无关。
因此旧格式不能表示任意多项式大小（如长度 `m`）的电路族。 -/
theorem legacy_compiledFamily_length_le (c : QC.BQPAtm.CompilerCode) (m : ℕ) :
    (compiledFamily c m).length ≤ c.post.length + Nat.size c.timeCoeff
      + c.timeDeg * Nat.size (m + 1) + 2 := by
  have h := compiledFamily_length_le c m
  have h2 := size_timePoly_le c m
  omega

/-! ## 第 6 级：文档、结果清单与诚实边界

### 0. 命名与文件

* 本文件只新建 `QC/BQPAtmGen.lean`（未改 `lakefile.toml`、`QC.lean`、`Main.lean`，未 commit），
  namespace `QC.BQPAtmGen`。
* 新类名 `BQP_atm_gen`；通用编译码 `CompilerCodeG`、格式标签 `GenFmt`。
* 本文件无 `sorry`/`admit`/自造 axiom/`native_decide`；文末 `#print axioms` 覆盖主要结果。

### 1. 显式码格式

* 码头 `explicitHeader = [true,false,false]`（`100`，3 位）。
  **为什么不用任务建议的 `[false,false]`（`00`）**：`compiledFamilyA`/`compiledFamilyG` 的
  `.structured`/`.explicit` 分支都先取 `bitsToNat (tapeBits ...)`，再经 `bitsOfNatA` 还原规范
  二进制串；`bitsOfNatA` 丢弃全部前导 `false`，`00` 头在整数层不可见。`100` 首位为 `true`，
  可经 `bitsOfNatA∘bitsToNat` 原样往返（`bitsOfNatA_bitsToNat`），且不与任何 `orCode` 冲突
  （`hasExplicitHeader_orCode`）。长度界相应为 `3 + W|l|`（任务建议为 `2 + W|l|`；
  2 位首位为 `true` 的前缀只有 `10`/`11`，分别与 `m≥2` 和 `m∈{0,1}` 的 `orCode` 冲突，
  故 3 位是保持 `orCode` 兼容的最短规范前缀）。
* 位置宽度 `w = posWidth nq = Nat.size (nq+1)`；块宽 `W = blockWidth nq = 3 + 3w`；
  门码 `0..6 = H,X,Z,T,CNOT,SWAP,TOFFOLI`（`7` 保留，解码为 `TOFFOLI`）。
* `encodeBlock`/`decodeBlock`：`decodeBlock_encodeBlock` 给出块级左逆；
  `decodeBlocks`/`decodeExplicit` 按 `W` 切块；`encodeBlocks`/`encodeExplicit` 为编码。
* `decodeGen m nq n`：`bs := bitsOfNatA n`；以 `100` 开头走显式解码，否则走
  `decodeBitsA m nq n`（保留 `.structured` 语义与 `orCode`）。
* 机检：`decodeExplicit_encodeExplicit`、`decodeGen_encodeExplicit`、
  `encodeExplicit_length`（精确 `3 + W|l|`）、`encodeExplicit_length_le`、
  `decodeGen_orCode`（在 `orCode` 上与 `decodeBitsA` 一致）。

### 2. 类与基本结果（全部机检）

* `GenFmt`（`legacy | structured | explicit`）、`CompilerCodeG`（含 `timeDeg/timeCoeff/
  ancDeg/ancCoeff/fmt/post`）、`toGen`（旧码嵌入）、`compiledFamilyG`（三种格式分支；
  `.explicit` 走 `decodeGen`）、`FamilyG`、`PCompilesG`、`bornAcceptGen`、`BQP_atm_gen`。
* `compiledFamilyG_toGen`；`BQP_atm_wide_subset_BQP_atm_gen`（旧带辅助位类包含于通用类）；
  `BQP_atm_subset_BQP_atm_gen`（旧 v1.47 类也包含）。
* `BQP_atm_gen_empty`、`BQP_atm_gen_univ`、`BQP_atm_gen_nonempty`、
  `BQP_atm_gen_complement`（输出位前加 `X`；`compiledFamilyG_cons_post`）、
  `BQP_atm_gen_ne_top`（`CompilerCodeG.toTuple_injective` + 可数性 vs 对齐域幂集不可数，
  经 `threshGen`）、`BQP_atm_gen_neq_univ`。

### 3. OR 分离转移（无条件，全部机检）

* `orCodeG : CompilerCodeG`：`T=orTM, e=orInit, timeDeg=1, timeCoeff=67, ancDeg=1,
  ancCoeff=1, fmt=.explicit, post=[]`。
* `orCodeG_timeBounded`（复用 `orTM_timeBounded`）。
* `compiledFamilyG_orCodeG : compiledFamilyG orCodeG m = orFamily m`（关键：`orCode` 不以 `100`
  开头，故 `decodeGen = decodeBitsA`，再用 `decodeBitsA_orCode` 与 `orTM` 停机磁带）。
* `compiledFamilyG_orCodeG_eq_compiledFamilyA`：
  `compiledFamilyG orCodeG m = compiledFamilyA (orCodeWith orTM orInit 1 67) m`（任务要求）。
* `orFamily_compilesG : PCompilesG orCodeG orFamily`。
* `containsImTrueAligned_in_BQP_atm_gen : BQP_atm_gen ContainsImTrueAligned`（无条件）。
* `P_atm_neq_BQP_atm_gen : Mp.IsP_atm ≠ BQP_atm_gen`（无条件；用
  `containsImTrueAligned_not_in_P_F` 与 `isP_sym0_iff_isP_F`）。
* 这补齐了 v1.48 第 3 级的条件缺口（在通用类上）；v1.49 的具体 `orTM` 现在同时服务于通用类。

### 4. 通用性展示（全部机检）

* 一般左逆与长度界见上。
* `parityFamily m`：`m` 个输入位、1 个输出位（最高位）的奇偶校验电路（对所有 `i<m` 做
  `CNOT(i, top)`；不是 OR 模板的固定循环块格式）；`parityCode m := encodeExplicit m
  (parityFamily m)`；`parityCode_decodes` 证 `decodeGen m m (bitsToNat (parityCode m)) =
  parityFamily m`；`parityCode_length` 证长度 `3 + blockWidth m * m`。
* 注意：这里只证“码可编可解”；**没有**为 `parityFamily` 构造编译器 TM，也没有证其计算奇偶性。
* **接口定理 `compiledFamilyG_explicit_of_tape`**：对 `.explicit` 码 `c`，若编译器的停机磁带
  恰为 `encodeExplicit (m + c.anc m) l`，则 `compiledFamilyG c m = post 门 ++ l`。
  这把“TM 输出显式码 ⇒ 均匀族”归约到一条磁带等式；一般 TM 的写入器仍未构造。

### 5. 旧格式限制（机检）

* 旧 `.legacy` 的 `decodeList` 用 `Nat.pair` 嵌套编码：一步 `c ↦ (Nat.unpair (c-1)).2`，
  且 `b² ≤ c-1`（`legacy_step_sq`）、`b ≤ c-1`（`legacy_step_right_le`）。
* 定义 `legacyLenF`（`F 0=0, F 1=1, F L=1+F((L+1)/2)`，`L≥2`）；机检：
  `decodeCodeList_length_le_legacyLenF : |decodeCodeList c| ≤ F (size c)`；
  `legacyLenF_bound : F L ≤ size L + 1` 且 `L=2^k → F L ≤ size L`；
  `decodeCodeList_length_le_size_size : |decodeCodeList c| ≤ size (size c) + 1`
  （即 `O(log log c)`）；`decodeCodeList_length_le_of_lt_two_pow`：若 `c < 2^L`，
  则 `|decodeCodeList c| ≤ size L + 1 = O(log L)`（多项式长磁带只能解出 `O(log n)` 条指令）。
* 磁带长度 `≤ steps`（`head_runStepsFn_le`），故
  `rawFamily_length_le : |rawFamily T e steps m| ≤ Nat.size steps + 1`。
* `compiledFamily_length_le : |compiledFamily c m| ≤ |post| + size(timePoly m) + 1`；
  `legacy_compiledFamily_length_le` 进一步给出
  `≤ |post| + size(timeCoeff) + timeDeg * size(m+1) + 2`。
  对固定旧编译码，这是关于输入长度 `m` 的 **`O(log m)`** 条指令，与时间多项式次数无关。
  因此旧 `.legacy` 格式**不能**表示任意多项式大小（例如长度 `m` 的 parity）的电路族。
* `.structured` 的 `decodeBitsA` 是 OR 专用模板（循环前缀 + 固定 16 位块 + `evalMode` 模式），
  按构造只覆盖该模板；本文件未把它当作任意列表编码器。**唯一通用格式是 `.explicit`**。

### 6. 诚实边界（必读）

1. **“任意多项式大小均匀电路族可被表示”的准确范围**：本文件的 `.explicit` 格式对**给定
   指令列表**是通用的：任意 `l : List (InstrA (nq+1))` 都可编码，且
   `decodeExplicit (encodeExplicit l) = l`、`decodeGen (bitsToNat (encodeExplicit l)) = l`；
   长度 `3 + W|l|`。`BQP_atm_gen` 仍由 `PCompilesG` 定义：需要一个具体 `CompilerCodeG`
   （其 `T` 在时间界内停机并写出该码）。**未完成**的是一般性的“均匀编译器定理”：
   给定任意多项式大小均匀电路族（由某 TM 生成），构造一个 `CompilerCodeG` 使其编译族等于它。
   `.explicit` 码的 TM 写入器/通用模拟器未实现；目前只机检了 OR 族（`orCodeG`）与显式码可解码。
   因此本文件**不声称** `BQP_atm_gen` 等于“所有多项式大小均匀电路族对应的类”；
   它给出的是能承载任意显式列表的格式、旧类包含、OR 分离与旧格式限制。
2. **`.structured` 的负向表达力未机检**：`decodeBitsA` 按其定义是 OR 模板解码器，本文件只
   通过其实现（循环计数、16 位块、`evalMode` 0..6）说明它不支持任意列表；没有证明
   “不存在 TM 使 `decodeBitsA` 输出任意给定族”这种元定理（也不需要）。
3. **`orCodeG` 的分支语义**：`fmt=.explicit` 的 `orCodeG` 实际走 `decodeGen`；由于 `orCode`
   不以 `100` 开头，退化为 `decodeBitsA`。若把 `.explicit` 码写成以 `100` 开头，则必须按
   显式格式编码（`encodeExplicit`），`decodeGen_encodeExplicit` 保证还原。
4. **Toffoli 为原语**：`QGateA.TOFFOLI` 视为扩展有限门集的原始门（未分解为 H/T/CNOT）。
5. **Shor 未接入**：`QC/Shor*` 的 Born 质量与电路未接入 `BQP_atm_gen`；α-见证不是 Shor 的
   非平凡量子优势。
6. **P/BPP ⊆ BQP 未证**：经典到可逆量子电路的模拟未形式化；本文件不声称 `P_atm ⊆ BQP_atm_gen`。
7. **误差放大未证**：类定义本身带 2/3–1/3 gap；未证重复/放大等价。
8. **经典 `{0,1}*` 与 `EncodingFaithful` 未证**：语言域是 `List F4`，无经典比特串桥接。
9. **gap 只在符号对齐域 `IsSymbolAligned` 上断言**：未构造对齐检查电路；对非对齐输入
   `BQP_atm_gen` 的 gap 不作断言。`BQP_atm`（v1.47，全输入域 gap）仍包含于 `BQP_atm_gen`
   （`BQP_atm_subset_BQP_atm_gen`），但反向不声称。
10. **`BQP_atm_gen_ne_top` 只是计数/对角化非退化**：用 `CompilerCodeG` 可数 vs 对齐域幂集
    不可数；不涉及停机问题，也不构造显式分离语言。
11. **`BQP_atm_gen` 的 `fmt` 标签**：为无条件包含旧类，`CompilerCodeG` 保留 `legacy`/
    `structured` 分支并让 `.explicit` 才走通用解码；这不是“单一解码器对所有码”的强形式。
    若强行要求所有码都经 `decodeGen`，则旧 `.structured` 码的任意磁带输出可能以 `100` 开头，
    与显式码头冲突，`BQP_atm_wide ⊆ BQP_atm_gen` 只能给条件形式。本文件选择保留标签以
    换取无条件包含与清晰的诚实边界。
12. **`decodeGen` 的 `m` 参数**：显式分支不需要 `m`（位置字段只依赖 `nq`）；保留 `m` 以对齐
    旧接口。`decodeExplicit` 的 `m` 亦同。
13. **旧格式长度界的常数**：`O(log m)` 中的常数依赖旧编译码 `c`（`|post|, timeCoeff,
    timeDeg`）；这是“固定编译码”的渐近陈述，不是对所有码的一致常数。
-/

#print axioms decodeBlock_encodeBlock
#print axioms decodeExplicit_encodeExplicit
#print axioms decodeGen_encodeExplicit
#print axioms decodeGen_orCode
#print axioms decodeGen_orCode_eq_decodeBitsA
#print axioms compiledFamilyG_toGen
#print axioms BQP_atm_wide_subset_BQP_atm_gen
#print axioms BQP_atm_subset_BQP_atm_gen
#print axioms BQP_atm_gen_empty
#print axioms BQP_atm_gen_univ
#print axioms BQP_atm_gen_complement
#print axioms BQP_atm_gen_ne_top
#print axioms BQP_atm_gen_neq_univ
#print axioms compiledFamilyG_orCodeG
#print axioms compiledFamilyG_orCodeG_eq_compiledFamilyA
#print axioms orFamily_compilesG
#print axioms containsImTrueAligned_in_BQP_atm_gen
#print axioms P_atm_neq_BQP_atm_gen
#print axioms parityCode_decodes
#print axioms encodeExplicit_length_le
#print axioms compiledFamilyG_explicit_of_tape
#print axioms rawFamily_length_le
#print axioms legacy_compiledFamily_length_le
#print axioms decodeCodeList_length_le_size_size
#print axioms decodeCodeList_length_le_of_lt_two_pow

end

end QC.BQPAtmGen
