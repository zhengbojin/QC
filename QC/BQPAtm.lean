/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.SwapDecomp
import QC.QFTGates
import QC.LocPEquality
import QC.BQPDegeneracy
import Mathlib.Data.Countable.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# QC.BQPAtm：忠实 BQP 类 `BQP_atm`（有限门集 + Born 振幅 + 固定输出位 + 均匀有效族）

本文件只新建 `QC/BQPAtm.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无 `sorry`/`admit`/自造 axiom/`native_decide`。内容在 namespace `QC.BQPAtm`。

本文件是路线图 **E2 的忠实版**：把 BQP 形式化为
**有限门集 + 门级电路 + Born 振幅 + 固定输出位测量 + 均匀有效电路族**。
它与 v1.45 的概率语义类 `BQP_atm_prob`（v1.46 已更名为 `BQPAtmFixed.BPP_atm_prob`）不同：
后者是 **P 函数 check + 均匀一次选择概率**（BPP 型、阈值版），没有门级电路、没有 Born 振幅、
没有固定的测量输出位。本文件不 import `BQPAtmFixed`/`BPPAtm`，也不声称与它们的包含或分离关系。

## 0. 忠实三要素与落点（全部机检）

### (1) 门级电路：固定有限门集、任意位置、矩阵语义、酉性

* `QGate`：6 个门 `H, X, Z, T, CNOT, SWAP`，`card_QGate : Fintype.card QGate = 6`。
  单比特门的 2×2 矩阵由 `singleMat` 给出：`H ↦ QFTGates.H2`（`H2 = Quantum.H`）、
  `X ↦ Quantum.X`、`Z ↦ Quantum.Z`、`T ↦ Quantum.T`；`singleMat_unitary` 机检其酉性
  （`CNOT`/`SWAP` 在 `singleMat` 中占位为 `1`，真正的两比特语义在 `evalInstr`）。
* `Instr n`：指令是 `gate (g : QGate) (a b : Fin n)`。单比特门用位置 `a`（忽略 `b`），
  CNOT/SWAP 用位置对 `(a,b)`；CNOT 的退化情形 `a = b` 在语义中取恒等（酉性保持），
  SWAP 的 `a = b` 由 `swapMat_self` 也是恒等。
* 任意位置单比特门：`singleAt n i M` 用 `swapMat` 把位置 `i` 换到最高位，
  作用 `topGate (n-1) M`（`nextEquiv` 重排的 `M ⊗ₖ 1`），再换回。
  `singleAt_succ`、`singleAt_unitary`、`singleAt_H_unitary`、`singleAt_X_unitary`、
  `singleAt_Z_unitary`、`singleAt_T_unitary` 机检。
* 任意位置对 CNOT：`cnotEquiv n i j hij` 是 `Fin (2^n)` 上的对合置换：
  控制位 `i` 为 `1` 时翻转目标位 `j`（`cnotMap`）；`cnot_unitary` 机检其置换矩阵酉性。
  `cnotMap_lt`、`cnotMap_control`、`cnotMap_involutive` 机检位运算。
* 任意位置 SWAP：`swap_unitary` 机检 `swapMat` 酉性。
* 电路语义：`evalInstr n : Instr n → Matrix (Fin (2^n)) (Fin (2^n)) ℂ`，
  `evalCircuit n : List (Instr n) → Matrix (Fin (2^n)) (Fin (2^n)) ℂ`。
  **列表按矩阵乘积顺序求值**：`evalCircuit (g :: rest) = evalInstr g * evalCircuit rest`
  （首项在最左端；与 `QC.QFTCompile`/`QC.SwapDecomp` 约定一致；物理时间顺序为列表逆序）。
  机检 `evalCircuit_append`、`evalInstr_unitary`、`evalCircuit_unitary`。
* 酉性采用 `star U * U = 1`（有限维矩阵；`bornAccept_le_one` 的归一化只需这一侧）。

### (2) Born 接受：固定输出位，没有自由 `check`

* 输入 `w : List F4`，令 `m = 2 * |w|` 为输入比特数；量子寄存器有 `n = m + 1` 位：
  低 `m` 位是 `toBits w` 的基态，最高位 `outBit m` 是**输出/辅助位**，初态为 `|0⟩`。
  `initWordIndex w : Fin (2^(2|w|+1))` 是 `|toBits w⟩` 的下标（`bitsToNat (toBits w)`，
  其值 `< 2^(2|w|)`，故最高位为 0；`initWordIndex_val_lt`）。
* 接受区域**固定**为输出位 = 1：`acceptSet m = {y | 2^m ≤ y.val}`，
  `rejectSet m = {y | y.val < 2^m}`。没有任何 `check`/接受区域参数。
* `bornAccept w C = ∑ y ∈ acceptSet (2|w|), ‖ (evalCircuit (2|w|+1) C) y (initWordIndex w) ‖²`。
  这是标准 Born 概率 `∑_{y: 输出位 = 1} |U_{y,init}|²`。
* 机检：
  - `bornAccept_nonneg : 0 ≤ bornAccept w C`；
  - `bornAccept_le_one : bornAccept w C ≤ 1`（由 `evalCircuit_unitary`）；
    `bornAccept_le_one_of_unitary` 为任意酉矩阵的版本；
  - `bornAccept_mem_unit_interval : 0 ≤ bornAccept w C ∧ bornAccept w C ≤ 1`；
  - `col_normSq_eq_one`：酉矩阵任意一列的模平方和为 1（Born 归一化）；
  - `bornAccept_nil : bornAccept w [] = 0`（空电路，输出位初态 0）；
  - `bornAccept_xInstr : bornAccept w [xInstr (2|w|)] = 1`（只在输出位作用 `X`）；
  - `bornAccept_prepend_X`：在任意电路前加输出位 `X` 恰好把接受概率变为 `1 - p`。
  注意本文件的"输出位"约定是**最高位**（`outBit m`），不是"位 0"；它是固定且公开定义的。

### (3) 均匀电路族：有效编译器、可数性

* 编译器码 `CompilerCode`：
  - `T : ClassicalLocTM`（有限字母表/状态、有限转移表 `delta`、初始状态 `q0`）；
  - `e : CInit T`（输入编码：bitFalse/bitTrue/endSym）；
  - `timeDeg, timeCoeff : ℕ`，时间多项式 `timePoly c m = timeCoeff * (m+1)^timeDeg`；
  - `post : List QGate`：固定输出位后处理列表（在解码出的电路前拼接；用于例如输出位 `X`）。
* 编译输入：`compilerInput m = replicate m false`（只由 `m` 决定的长度编码）。
  `cStepFn` / `runStepsFn` 是确定性模拟；`rawFamily` 从 `cStart` 跑
  `timePoly c m` 步，读磁带头下（位置 `< head`）的位 `tapeBits`，用 `bitsToNat` 转成数，
  再用固定解码器 `decodeCodeList`（显式结构递归，`decodeCodeList_encode` 机检其为
  `encodeCodeList` 的左逆）解成 `InstrCode` 列表，`decodeList`/`decodeInstr` 取位置模
  `m+1` 得到 `List (Instr (m+1))`。`compiledFamily c m` 再把固定 `post` 拼在前面。
* `TimeBounded c`：对所有 `m`，从 `cStart` 出发的所有 `CRunSteps` 长度 ≤ `timePoly c m`。
  `rawFamily_reads_halting` 机检：时间有界的码在 `timePoly c m` 步处的格局是**停机格局**，
  故 `rawFamily` 读的确实是停机格局磁带上的编码（`rawFamily` 在停机后保持稳定）。
* `UniformCircuitFamily := ∀ m, List (Instr (m+1))`；
  `PCompiles F := ∃ c : CompilerCode, c.TimeBounded ∧ F = compiledFamily c`。
  `PCompiles` 只包含时间界；`BQP_atm` 另外要求一个多项式大小界
  `∃ sizeDeg sizeCoeff, ∀ m, |F m| ≤ sizeCoeff * (m+1)^sizeDeg`（在 `BQP_atm` 内单独量化）。
* `BQP_atm L` =
  `∃ F : UniformCircuitFamily, PCompiles F ∧ (存在多项式大小界) ∧`
  `(∀ w, L w → 2/3 ≤ bornAccept w (F (2|w|))) ∧ (∀ w, ¬L w → bornAccept w (F (2|w|)) ≤ 1/3)`。
  输入参数 `m = 2|w|`；`m` 的多项式即 `|w|` 的多项式。
* 可数性来源：`ClassicalLocTM` 的有限转移表可数（`Countable ClassicalLocTM`，
  `ClassicalLocTM.toTuple_injective`）；`CInit T` 可数（`CInit.toTuple_injective`）；
  `CompilerCode` 单射到 `Σ T, CInit T × List QGate × ℕ × ℕ`（`CompilerCode.toTuple_injective`），
  故 `Countable CompilerCode`。`post` 是固定有限列表，不是任意函数。于是
  `threshCode : CompilerCode → Set (List F4)` 的值域可数，`BQP_atm_ne_top`
  用 `Set (List F4)` 的不可数性（Cantor）导出矛盾；**没有**使用停机问题或不可判定语言。
* `post` 说明：把固定输出位后处理写成码的一部分，是为了让 `BQP_atm_complement`
  在语法层显式构造（`X :: post`）；它仍是有限、固定、可数的编译数据。
  `compiledFamily_cons_post` 机检其作用。

## 1. 与旧模型及其他类的关系

* **v1.45 概率语义类**：原 `BQP_atm_prob` 已在 `QC/BQPAtmFixed.lean` 更名为
  **`BPP_atm_prob`**；`QC/BPPAtm.lean` 又引入 gap 版 `BPP_atm_uni`。它们都是
  **P 函数 check + 均匀一次选择概率**（BPP 型），不是 Born 振幅/门级电路。
  本文件不 import 这些文件；`BQP_atm` 与 `BPP_atm_prob`/`BPP_atm_uni` 的包含/分离在本文件
  **未证明**，不能把二者混同。
* **旧 `Mp.QChoice.IsBQP_aligned`**：`check` 任意 + `∃` 接受语义 + 无概率层，
  已由 `QC.BQPDegeneracy.bqp_aligned_top` 机检为 top（`BQP_F_aligned = Set.univ`）。
  `BQP_atm_neq_old_IsBQP_aligned` 与 `BQP_atm_neq_old_BQP_F_aligned`
  机检本忠实类不是 top、故不等于旧类。
* 与 `QC/BQPRepair.lean` 的 `AmpVerifier`/`AmpAcceptSpec` 的区别：后者是 schema，
  `amp`/`accept` 仍是任意函数；本文件把 `amp` 具体化为门级电路矩阵、把 `accept`
  固定为输出位，并补上均匀有效族。`AmpAcceptSpec` 本文件不 import。
* `BQP_atm` 是一个**非退化**类（`BQP_atm_ne_top`、`BQP_atm_neq_univ`），
  且对补封闭（`BQP_atm_complement`），含 ∅ 与全语言（`BQP_atm_empty`/`BQP_atm_univ`），
  故非空（`BQP_atm_nonempty`）。

## 2. 主要定义与定理一览

* 门/电路：`QGate`、`Instr`、`evalInstr`、`evalCircuit`、`singleAt`、`topGate`、
  `cnotEquiv`、`swap_unitary`、`evalCircuit_append`、`evalCircuit_unitary`。
* Born：`acceptSet`、`rejectSet`、`initWordIndex`、`bornAccept`、`bornAccept_nonneg`、
  `bornAccept_le_one`、`bornAccept_mem_unit_interval`、`bornAccept_nil`、
  `bornAccept_xInstr`、`bornAccept_prepend_X`、`col_normSq_eq_one`。
* 均匀性：`compilerInput`、`cStepFn`、`runStepsFn`、`tapeBits`、`encodeCodeList`、
  `decodeCodeList`、`decodeInstr`、`decodeList`、`rawFamily`、`CompilerCode`、
  `compiledFamily`、`CompilerCode.TimeBounded`、`PCompiles`、`UniformCircuitFamily`、
  `decodeCodeList_encode`、`rawFamily_reads_halting`、`compiledFamily_cons_post`。
* 类与定理：`BQP_atm`、`BQP_atm_empty`、`BQP_atm_univ`、`BQP_atm_nonempty`、
  `BQP_atm_complement`、`BQP_atm_ne_top`、`BQP_atm_neq_univ`、
  `BQP_atm_neq_old_IsBQP_aligned`、`BQP_atm_neq_old_BQP_F_aligned`、
  `BQP_atm_eq_thresh`、`uncountable_set_listF4`、`infinite_listF4`。
* 见证：`trivialTM`、`trivialInit`、`trivialCode`，`compiledFamily_trivialCode`。

## 3. 诚实边界（Level 5，必读）

1. **辅助位固定为 1 个（输出位）**：本文件只形式化 `n = 2|w| + 1` 位（输入位 + 1 个输出/辅助位）。
   标准 BQP 中多项式多个辅助位的版本**未参数化**；把辅助位数取为多项式并并入
   `nQubits`/编译器输出是自然的加强，但本文件未做。因此 `BQP_atm` 是"单输出位"
   这一忠实模型的类，不声称与任意辅助位的标准 BQP 类逐字等价。
2. **有效性的模型口径**：`ClassicalLocTM.delta` 是有限类型上的 Lean 函数；本文件用有限性
   得到可数性，**没有**把转移表编码为位串，也没有证明 `Primrec`/`Computable`
   （Mathlib 意义）或 `ClassicalLocTM` 的通用模拟。`decodeCodeList`/`decodeInstr` 是显式
   结构递归（`decodeCodeList_encode` 机检左逆），但没有 Lean `Primrec` 证明。
   `rawFamily` 读的是"跑满 `timePoly` 步后的磁带"；`rawFamily_reads_halting` 说明时间有界时
   它确实是停机格局。未证明编译器的输出编码与某个通用图灵机编码逐字一致。
3. **`BQP_atm` 的非平凡成员未构造**：本文件只给出 ∅ 与全语言（`post=[]` 与 `post=[X]`）
   作为见证；`ContainsImTrueAligned` 等 Shor/α-见证语言**未**接入该均匀族。
4. **Shor 链未接**：`QC/ShorEnd.lean`/`QC/ShorProb.lean`/`QC/ShorCircuit.lean` 的 Born
   质量与电路未接到本文件的 `UniformCircuitFamily`；把 Shor 归入 `BQP_atm` 需要显式
   多项时间编译器与误差放大，本文件未做。
5. **P ⊆ BQP、BPP ⊆ BQP 未证**：经典确定性/随机计算到可逆量子电路（Toffoli/Hadamard/
   相位估计等）的模拟未形式化；`BPP_atm_uni`/`BPP_atm_prob` 与 `BQP_atm` 的关系未证。
6. **放大未证**：`BQP_atm` 定义本身已带 2/3–1/3 gap；本文件证明了补封闭，但未证明
   误差放大/重复测量版等价。`BQP_atm_complement` 只用输出位 `X` 和 `bornAccept_prepend_X`。
7. **经典 `{0,1}*` 与 `EncodingFaithful` 未证**：语言域是 `List F4`（ATM 符号字），
   没有 `IsSymbolAligned` 限制，也没有把它与经典 `{0,1}*` 对应；`EncodingFaithful` 未证。
   `P_atm`/`CBTM` 的机器非有效（转移任意），本文件不使用 `Mp.IsP_atm`，也不声称
   `P_atm ⊆ BQP_atm`。
8. **非退化证明是计数/对角化**：`BQP_atm_ne_top` 只用 `CompilerCode` 的可数性与
   `Set (List F4)` 的不可数性，不构造显式不可判定语言，也不依赖机器有效；它证明存在
   `L` 不在类中。`BQP_atm_ne_top` 的"可数"对象包含所有 `CompilerCode`（含任意时间界），
   故不依赖 `PCompiles` 的时间界细节。
9. **`post` 的设计**：`compiledFamily` 允许一个固定有限输出位后处理列表（码的一部分）。
   这是为了补封闭的语法实现；它是统一的有效族（固定有限数据），但本文件没有证明
   "可吸收进机器输出"的等价性，故在诚实边界中明示。
10. **未 import 异步文件**：`QC/BQPAtmFixed.lean`（已改名 `BPP_atm_prob`）与
    `QC/BPPAtm.lean` 是另一条链；本文件不依赖它们，也不声称与它们的关系定理。
11. **无 `sorry`/`admit`/自造 axiom/`native_decide`**；文末 `#print axioms` 审计。

## 4. 未完成项与下一步建议

* **任意多项式辅助位**：把 `n = 2|w| + 1` 推广到 `n = 2|w| + a(|w|)`，把 `a` 的
  多项式系数并入 `CompilerCode`，并相应推广 `bornAccept`/`bornAccept_prepend_X`/
  `compiledFamily`；卡点是 `bornAccept` 的初态下标与输出位随 `n` 变化需要重新索引。
* **Shor 接入**：把 `QC/ShorCircuit`/`QC/ShorEnd` 的门序列翻译为 `List (Instr n)`，
  构造显式 `ClassicalLocTM` 编译器并证明 `TimeBounded`/大小界/误差放大；当前卡点是
  Shor 链的电路语法与 `Instr` 尚未对接、Born 质量尚未提升为带 gap 的放大版本。
* **P/BPP 包含**：把经典 `ClassicalLocTM`/BPP check 编译为可逆量子电路（Toffoli 等），
  并与 `BPP_atm_uni`/`BPP_atm_prob` 建立编码桥；当前卡点是经典-量子模拟与 `pairWord`
  编码的机器级实现未形式化。本文件不对该包含作任何断言。
* **与 `BPP_atm_uni`/`BPP_atm_prob` 的关系**：先建立 `List F4` 与 `BPPAtm` 语言域/编码的
  接口，再证明或反驳包含；当前未 import 两者，故无定理。
* **经典 `{0,1}*` 与 `EncodingFaithful`**：把 `List F4` 语言通过显式编码对应到比特串，
  证明多对一/一对一编码保持接受概率与多项式时间；当前未做。
* **一般编译器输出语义**：目前 `rawFamily` 的"输出编码"由 `bitsToNat` 与固定
  `decodeCodeList` 定义，未证明与某个通用图灵机输出约定的逐字对应；下一步可给出
  通用编码/解码的 `Primrec` 证明与机器级输出唯一性。
-/ 

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open QC QC.QFTCompile QC.QFTGates QC.SwapDecomp QC.Quantum Mp
open scoped Matrix Kronecker BigOperators

namespace QC.BQPAtm


noncomputable section
lemma nextEquiv_val (m : ℕ) (b : Fin 2) (r : Fin (2 ^ m)) :
    (QC.QFTCompile.nextEquiv m (b, r)).val = r.val + 2 ^ m * b.val := by
  unfold QC.QFTCompile.nextEquiv QC.QFTGates.eStep
  simp [finProdFinEquiv, finCongr]

lemma nextEquiv_symm_fst_val (m : ℕ) (y : Fin (2 ^ (m + 1))) :
    ((QC.QFTCompile.nextEquiv m).symm y).1.val = y.val / 2 ^ m := by
  unfold QC.QFTCompile.nextEquiv QC.QFTGates.eStep
  simp [finProdFinEquiv, finCongr, Fin.divNat, Fin.modNat]

lemma nextEquiv_symm_snd_val (m : ℕ) (y : Fin (2 ^ (m + 1))) :
    ((QC.QFTCompile.nextEquiv m).symm y).2.val = y.val % 2 ^ m := by
  unfold QC.QFTCompile.nextEquiv QC.QFTGates.eStep
  simp [finProdFinEquiv, finCongr, Fin.divNat, Fin.modNat]

def flipBit (j x : ℕ) : ℕ := x ^^^ 2 ^ j

lemma flipBit_lt {n j x : ℕ} (hx : x < 2 ^ n) (hj : j < n) : flipBit j x < 2 ^ n := by
  apply Nat.lt_of_testBit n
  · rw [flipBit, Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega : j ≠ n),
      Nat.testBit_eq_false_of_lt hx]
    simp
  · rw [Nat.testBit_two_pow]
    simp
  · intro k hk
    rw [flipBit, Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega : j ≠ k),
      Nat.testBit_two_pow_of_ne (by omega : n ≠ k),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp

lemma flipBit_involutive (j x : ℕ) : flipBit j (flipBit j x) = x := by
  unfold flipBit
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma testBit_flipBit_of_ne {i j x : ℕ} (hij : i ≠ j) :
    (flipBit j x).testBit i = x.testBit i := by
  simp [flipBit, Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega : j ≠ i)]

def cnotMap (i j x : ℕ) : ℕ := if x.testBit i then flipBit j x else x

lemma cnotMap_lt {n i j x : ℕ} (hx : x < 2 ^ n) (hi : i < n) (hj : j < n) :
    cnotMap i j x < 2 ^ n := by
  unfold cnotMap
  by_cases h : x.testBit i = true
  · simp only [h, if_true]; exact flipBit_lt hx hj
  · simp only [h, if_false]; exact hx

lemma cnotMap_control {i j x : ℕ} (hij : i ≠ j) :
    (cnotMap i j x).testBit i = x.testBit i := by
  unfold cnotMap
  cases h : x.testBit i
  · simp [h]
  · simp only [h, if_true]
    rw [testBit_flipBit_of_ne hij]
    exact h

lemma cnotMap_involutive {i j : ℕ} (hij : i ≠ j) (x : ℕ) :
    cnotMap i j (cnotMap i j x) = x := by
  unfold cnotMap
  cases h : x.testBit i
  · simp [h]
  · simp only [h, if_true]
    have h' : (flipBit j x).testBit i = true := by
      rw [testBit_flipBit_of_ne hij]; exact h
    simp only [h', if_true]
    exact flipBit_involutive j x

def topPos (m : ℕ) : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩

def topGate (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ :=
  Matrix.reindex (nextEquiv m) (nextEquiv m)
    (M ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))

def singleAt : (n : ℕ) → Fin n → Matrix (Fin 2) (Fin 2) ℂ →
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, M => swapMat (m + 1) i (topPos m) * topGate m M * swapMat (m + 1) i (topPos m)

lemma swapMat_self (n : ℕ) (i : Fin n) : swapMat n i i = 1 := by
  ext a b
  simp only [swapMat, swapBits_self, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · have h' : a.val ≠ b.val := fun e => h (Fin.ext e)
    simp [h, h']

lemma star_reindex {m l : Type} [Fintype m] [Fintype l] (e : m ≃ l)
    (A : Matrix m m ℂ) :
    star (Matrix.reindex e e A) = Matrix.reindex e e (star A) := by
  ext i j
  simp [Matrix.star_eq_conjTranspose, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply]

lemma reindex_one {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (e : m ≃ l) : Matrix.reindex e e (1 : Matrix m m ℂ) = 1 := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]

lemma reindex_unitary {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
    (e : m ≃ l) (A : Matrix m m ℂ) (hA : star A * A = 1) :
    star (Matrix.reindex e e A) * Matrix.reindex e e A = 1 := by
  rw [star_reindex]
  have h : Matrix.reindex e e (star A) * Matrix.reindex e e A
      = Matrix.reindex e e (star A * A) := by
    exact ((Matrix.reindexRingEquiv ℂ e).map_mul (star A) A).symm
  rw [h, hA, reindex_one]

lemma kronecker_one_unitary (m : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : star M * M = 1) :
    star (M ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) *
      (M ⊗ₖ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)) = 1 := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rw [← Matrix.star_eq_conjTranspose (M := M),
    ← Matrix.star_eq_conjTranspose (M := (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))]
  have hmul := Matrix.mul_kronecker_mul (star M) M
    (star (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ))
    (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
  rw [← hmul, hM, star_one, Matrix.one_mul, Matrix.one_kronecker_one]

lemma topGate_unitary (m : ℕ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : star M * M = 1) : star (topGate m M) * topGate m M = 1 := by
  unfold topGate
  apply reindex_unitary
  exact kronecker_one_unitary m hM

lemma swap_conj_unitary {n : ℕ} (i j : Fin n) {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : star A * A = 1) :
    star (swapMat n i j * A * swapMat n i j) *
      (swapMat n i j * A * swapMat n i j) = 1 := by
  have hS : star (swapMat n i j) = swapMat n i j := star_swapMat n i j
  have hSS : swapMat n i j * swapMat n i j = 1 := swapMat_involutive n i j
  have e1 : star (swapMat n i j * A * swapMat n i j)
      = swapMat n i j * star A * swapMat n i j := by
    rw [star_mul, star_mul, hS]
    noncomm_ring
  rw [e1]
  calc
    (swapMat n i j * star A * swapMat n i j) *
        (swapMat n i j * A * swapMat n i j)
        = swapMat n i j * star A * (swapMat n i j * swapMat n i j) * A *
            swapMat n i j := by noncomm_ring
    _ = swapMat n i j * star A * A * swapMat n i j := by rw [hSS, Matrix.mul_one]
    _ = swapMat n i j * (star A * A) * swapMat n i j := by noncomm_ring
    _ = swapMat n i j * 1 * swapMat n i j := by rw [hA]
    _ = 1 := by rw [Matrix.mul_one, hSS]

lemma singleAt_succ (m : ℕ) (i : Fin (m + 1)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    singleAt (m + 1) i M = swapMat (m + 1) i (topPos m) * topGate m M * swapMat (m + 1) i (topPos m) := rfl
lemma singleAt_unitary {n : ℕ} (i : Fin n) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : star M * M = 1) : star (singleAt n i M) * singleAt n i M = 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      rw [singleAt_succ]
      exact swap_conj_unitary i (topPos m) (topGate_unitary m hM)


def cnotEquiv (n : ℕ) (i j : Fin n) (hij : i ≠ j) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun a := ⟨cnotMap i.val j.val a.val, cnotMap_lt a.isLt i.isLt j.isLt⟩
  invFun a := ⟨cnotMap i.val j.val a.val, cnotMap_lt a.isLt i.isLt j.isLt⟩
  left_inv a := Fin.ext (cnotMap_involutive (fun h => hij (Fin.ext h)) a.val)
  right_inv a := Fin.ext (cnotMap_involutive (fun h => hij (Fin.ext h)) a.val)

lemma cnot_unitary (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    star (QC.Perm.permMatrix (cnotEquiv n i j hij)) *
      QC.Perm.permMatrix (cnotEquiv n i j hij) = 1 :=
  QC.Perm.permMatrix_unitary _

lemma swap_unitary (n : ℕ) (i j : Fin n) :
    star (swapMat n i j) * swapMat n i j = 1 := by
  rw [star_swapMat]
  exact swapMat_involutive n i j


/-! ### permutation algebra -/

def flip2 : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

lemma flip2_val (b : Fin 2) : (flip2 b).val = 1 - b.val := by
  fin_cases b <;> decide

lemma flip2_involutive (b : Fin 2) : flip2 (flip2 b) = b := by
  fin_cases b <;> decide

lemma X_eq_permMatrix_flip2 : Quantum.X = QC.Perm.permMatrix flip2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Quantum.X, QC.Perm.permMatrix, flip2]

lemma permMatrix_refl {m : Type} [Fintype m] [DecidableEq m] :
    QC.Perm.permMatrix (Equiv.refl m) = 1 := by
  ext i j
  simp [QC.Perm.permMatrix, Matrix.one_apply]

lemma permMatrix_prod {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (σ : m ≃ m) (τ : n ≃ n) :
    (QC.Perm.permMatrix σ) ⊗ₖ (QC.Perm.permMatrix τ) =
      QC.Perm.permMatrix (Equiv.prodCongr σ τ) := by
  ext i j
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  change (QC.Perm.permMatrix σ ⊗ₖ QC.Perm.permMatrix τ) (i1, i2) (j1, j2)
      = QC.Perm.permMatrix (Equiv.prodCongr σ τ) (i1, i2) (j1, j2)
  rw [Matrix.kronecker_apply]
  simp only [QC.Perm.permMatrix, Equiv.prodCongr_apply]
  by_cases h1 : i1 = σ j1 <;> by_cases h2 : i2 = τ j2 <;>
    simp [h1, h2, Prod.ext_iff]

lemma permMatrix_reindex {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (e : m ≃ n) (σ : m ≃ m) :
    Matrix.reindex e e (QC.Perm.permMatrix σ) =
      QC.Perm.permMatrix (e.symm.trans (σ.trans e)) := by
  ext y z
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, QC.Perm.permMatrix, Equiv.trans_apply]
  by_cases h : e.symm y = σ (e.symm z)
  · have h' : y = e (σ (e.symm z)) := by rw [← h, Equiv.apply_symm_apply]
    simp [h, h']
  · have h' : y ≠ e (σ (e.symm z)) := by
      intro hy; apply h; rw [hy, Equiv.symm_apply_apply]
    simp [h, h']

def flipTopEquiv (m : ℕ) : Fin (2 ^ (m + 1)) ≃ Fin (2 ^ (m + 1)) :=
  (nextEquiv m).symm.trans
    ((Equiv.prodCongr flip2 (Equiv.refl (Fin (2 ^ m)))).trans (nextEquiv m))

lemma topGate_X_eq_permMatrix (m : ℕ) :
    topGate m Quantum.X = QC.Perm.permMatrix (flipTopEquiv m) := by
  unfold topGate flipTopEquiv
  rw [X_eq_permMatrix_flip2]
  rw [← permMatrix_refl (m := Fin (2 ^ m))]
  rw [permMatrix_prod]
  rw [permMatrix_reindex]

lemma flipTopEquiv_val (m : ℕ) (y : Fin (2 ^ (m + 1))) :
    (flipTopEquiv m y).val = y.val % 2 ^ m + 2 ^ m * (1 - y.val / 2 ^ m) := by
  unfold flipTopEquiv
  rw [Equiv.trans_apply, Equiv.trans_apply]
  rw [nextEquiv_val]
  have hb := nextEquiv_symm_fst_val m y
  have hr := nextEquiv_symm_snd_val m y
  simp [Equiv.prodCongr_apply, flip2_val, hb, hr]

lemma flipTopEquiv_involutive (m : ℕ) (y : Fin (2 ^ (m + 1))) :
    flipTopEquiv m (flipTopEquiv m y) = y := by
  unfold flipTopEquiv
  simp only [Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  have hσ : ∀ z : Fin 2 × Fin (2 ^ m),
      (Equiv.prodCongr flip2 (Equiv.refl (Fin (2 ^ m))))
        ((Equiv.prodCongr flip2 (Equiv.refl (Fin (2 ^ m)))) z) = z := by
    intro z
    rcases z with ⟨b, r⟩
    simp [Equiv.prodCongr_apply, flip2_involutive]
  rw [hσ, Equiv.apply_symm_apply]

lemma flipTopEquiv_symm (m : ℕ) : (flipTopEquiv m).symm = flipTopEquiv m := by
  have h : ∀ y, (flipTopEquiv m).symm y = flipTopEquiv m y := by
    intro y
    apply (flipTopEquiv m).injective
    rw [Equiv.apply_symm_apply, flipTopEquiv_involutive]
  ext y
  exact congrArg Fin.val (h y)

lemma val_eq_mod_add_div (m y : ℕ) : y = y % 2 ^ m + 2 ^ m * (y / 2 ^ m) := by
  have h := Nat.div_add_mod y (2 ^ m)
  rw [Nat.add_comm] at h
  exact h.symm

lemma flipTopEquiv_lt_iff (m : ℕ) (y : Fin (2 ^ (m + 1))) :
    (flipTopEquiv m y).val < 2 ^ m ↔ 2 ^ m ≤ y.val := by
  rw [flipTopEquiv_val]
  have hpos : 0 < 2 ^ m := by positivity
  have hdecomp : y.val = y.val % 2 ^ m + 2 ^ m * (y.val / 2 ^ m) := val_eq_mod_add_div m y.val
  have hr : y.val % 2 ^ m < 2 ^ m := Nat.mod_lt _ hpos
  have hb : y.val / 2 ^ m < 2 := by
    have hy := y.isLt
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    have hy' : y.val < 2 ^ m * 2 := by rw [← h2]; exact hy
    rw [Nat.mul_comm (2 ^ m) 2] at hy'
    rw [Nat.div_lt_iff_lt_mul hpos]
    omega
  have hb01 : y.val / 2 ^ m = 0 ∨ y.val / 2 ^ m = 1 := by
    have hd0 : 0 ≤ y.val / 2 ^ m := Nat.zero_le _
    omega
  rcases hb01 with h0 | h1
  · rw [h0] at hdecomp ⊢
    simp only [Nat.mul_zero, _root_.add_zero, Nat.sub_zero, Nat.mul_one] at hdecomp ⊢
    omega
  · rw [h1] at hdecomp ⊢
    simp only [Nat.mul_one, Nat.sub_self, Nat.mul_zero, _root_.add_zero] at hdecomp ⊢
    omega

/-! ### instructions and circuits -/

inductive QGate : Type
  | H | X | Z | T | CNOT | SWAP
  deriving DecidableEq, Fintype

lemma card_QGate : Fintype.card QGate = 6 := by decide

def singleMat : QGate → Matrix (Fin 2) (Fin 2) ℂ
  | .H => QFTGates.H2
  | .X => Quantum.X
  | .Z => Quantum.Z
  | .T => Quantum.T
  | .CNOT => 1
  | .SWAP => 1

lemma singleMat_unitary (g : QGate) : star (singleMat g) * singleMat g = 1 := by
  cases g with
  | H => exact QFTGates.H2_unitary
  | X => exact Quantum.X_unitary
  | Z => exact Quantum.Z_unitary
  | T => exact Quantum.T_unitary
  | CNOT => simp [singleMat]
  | SWAP => simp [singleMat]
lemma singleAt_H_unitary (n : ℕ) (i : Fin n) :
    star (singleAt n i (singleMat .H)) * singleAt n i (singleMat .H) = 1 :=
  singleAt_unitary i (singleMat_unitary .H)

lemma singleAt_X_unitary (n : ℕ) (i : Fin n) :
    star (singleAt n i (singleMat .X)) * singleAt n i (singleMat .X) = 1 :=
  singleAt_unitary i (singleMat_unitary .X)

lemma singleAt_Z_unitary (n : ℕ) (i : Fin n) :
    star (singleAt n i (singleMat .Z)) * singleAt n i (singleMat .Z) = 1 :=
  singleAt_unitary i (singleMat_unitary .Z)

lemma singleAt_T_unitary (n : ℕ) (i : Fin n) :
    star (singleAt n i (singleMat .T)) * singleAt n i (singleMat .T) = 1 :=
  singleAt_unitary i (singleMat_unitary .T)

inductive Instr (n : ℕ) : Type
  | gate (g : QGate) (a b : Fin n) : Instr n

def outBit (m : ℕ) : Fin (m + 1) := topPos m

def xInstr (m : ℕ) : Instr (m + 1) := .gate .X (outBit m) (outBit m)

def evalInstr : (n : ℕ) → Instr n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | n, .gate g a b =>
      match g with
      | .H => singleAt n a (singleMat .H)
      | .X => singleAt n a (singleMat .X)
      | .Z => singleAt n a (singleMat .Z)
      | .T => singleAt n a (singleMat .T)
      | .CNOT => if h : a = b then 1 else QC.Perm.permMatrix (cnotEquiv n a b h)
      | .SWAP => swapMat n a b

lemma evalInstr_unitary {n : ℕ} (g : Instr n) :
    star (evalInstr n g) * evalInstr n g = 1 := by
  cases g with
  | gate q a b =>
      cases q with
      | H => simpa [evalInstr] using singleAt_unitary a (singleMat_unitary .H)
      | X => simpa [evalInstr] using singleAt_unitary a (singleMat_unitary .X)
      | Z => simpa [evalInstr] using singleAt_unitary a (singleMat_unitary .Z)
      | T => simpa [evalInstr] using singleAt_unitary a (singleMat_unitary .T)
      | CNOT =>
          by_cases h : a = b
          · simp [evalInstr, h]
          · simp only [evalInstr, h, dif_neg, not_false_eq_true]
            exact QC.Perm.permMatrix_unitary (cnotEquiv n a b h)
      | SWAP =>
          simp only [evalInstr]
          rw [star_swapMat]
          exact swapMat_involutive n a b

def evalCircuit (n : ℕ) : List (Instr n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | g :: rest => evalInstr n g * evalCircuit n rest

lemma evalCircuit_nil (n : ℕ) : evalCircuit n [] = 1 := rfl

lemma evalCircuit_cons (n : ℕ) (g : Instr n) (rest : List (Instr n)) :
    evalCircuit n (g :: rest) = evalInstr n g * evalCircuit n rest := rfl

lemma evalCircuit_append (n : ℕ) (l₁ l₂ : List (Instr n)) :
    evalCircuit n (l₁ ++ l₂) = evalCircuit n l₁ * evalCircuit n l₂ := by
  induction l₁ with
  | nil => simp [evalCircuit]
  | cons g rest ih => simp [evalCircuit, ih, Matrix.mul_assoc]

lemma unitary_mul {n : ℕ} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : star A * A = 1) (hB : star B * B = 1) :
    star (A * B) * (A * B) = 1 := by
  rw [star_mul]
  calc
    (star B * star A) * (A * B) = star B * (star A * A) * B := by noncomm_ring
    _ = star B * B := by rw [hA, Matrix.mul_one]
    _ = 1 := hB

lemma evalCircuit_unitary (n : ℕ) (C : List (Instr n)) :
    star (evalCircuit n C) * evalCircuit n C = 1 := by
  induction C with
  | nil => simp [evalCircuit]
  | cons g rest ih =>
      exact unitary_mul (evalInstr_unitary g) ih

lemma singleAt_top_X (m : ℕ) :
    singleAt (m + 1) (topPos m) Quantum.X = topGate m Quantum.X := by
  rw [singleAt_succ, swapMat_self, Matrix.one_mul, Matrix.mul_one]

lemma evalInstr_xInstr (m : ℕ) :
    evalInstr (m + 1) (xInstr m) = topGate m Quantum.X := by
  simp only [evalInstr, xInstr, singleMat]
  exact singleAt_top_X m

lemma evalInstr_xInstr_eq_perm (m : ℕ) :
    evalInstr (m + 1) (xInstr m) = QC.Perm.permMatrix (flipTopEquiv m) := by
  rw [evalInstr_xInstr, topGate_X_eq_permMatrix]


/-! ### Born acceptance -/

def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToNat bs

lemma bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      cases b
      · simp [bitsToNat]
        have hle : 2 ^ bs.length ≤ 2 ^ (bs.length + 1) :=
          Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
        omega
      · simp [bitsToNat]
        have h2 : 2 ^ (bs.length + 1) = 2 ^ bs.length + 2 ^ bs.length := by
          rw [Nat.pow_succ]; omega
        omega

lemma toBits_length (w : List F4) : (Mp.QChoice.toBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons s t ih =>
      simp only [Mp.QChoice.toBits, List.length_append, List.length_cons, List.length_nil]
      rw [ih]
      omega

def initWordIndex (w : List F4) : Fin (2 ^ (2 * w.length + 1)) :=
  ⟨bitsToNat (Mp.QChoice.toBits w), by
    have h := bitsToNat_lt (Mp.QChoice.toBits w)
    rw [toBits_length] at h
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma initWordIndex_val_lt (w : List F4) : (initWordIndex w).val < 2 ^ (2 * w.length) := by
  have h := bitsToNat_lt (Mp.QChoice.toBits w)
  rw [toBits_length] at h
  exact h

def acceptSet (m : ℕ) : Finset (Fin (2 ^ (m + 1))) :=
  Finset.univ.filter (fun y => 2 ^ m ≤ y.val)

def rejectSet (m : ℕ) : Finset (Fin (2 ^ (m + 1))) :=
  Finset.univ.filter (fun y => y.val < 2 ^ m)

noncomputable def bornAccept (w : List F4) (C : List (Instr (2 * w.length + 1))) : ℝ :=
  ∑ y ∈ acceptSet (2 * w.length),
    Complex.normSq (evalCircuit (2 * w.length + 1) C y (initWordIndex w))

lemma col_normSq_eq_one {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : star U * U = 1) (j : Fin N) :
    ∑ i : Fin N, Complex.normSq (U i j) = 1 := by
  have h := congrFun (congrFun hU j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
  have hterm : ∀ i : Fin N, star (U i j) * U i j = ((Complex.normSq (U i j) : ℝ) : ℂ) := by
    intro i
    rw [mul_comm]
    simpa using Complex.mul_conj (U i j)
  have hsum : ∑ i : Fin N, star (U i j) * U i j
      = ((∑ i : Fin N, Complex.normSq (U i j) : ℝ) : ℂ) := by
    calc
      ∑ i : Fin N, star (U i j) * U i j
          = ∑ i : Fin N, ((Complex.normSq (U i j) : ℝ) : ℂ) :=
              Finset.sum_congr rfl (fun i _ => hterm i)
      _ = ((∑ i : Fin N, Complex.normSq (U i j) : ℝ) : ℂ) := by
              push_cast
              rfl
  have hC : ((∑ i : Fin N, Complex.normSq (U i j) : ℝ) : ℂ) = 1 := by
    rw [← hsum]
    exact h
  exact Complex.ofReal_injective hC

lemma bornAccept_nonneg (w : List F4) (C : List (Instr (2 * w.length + 1))) :
    0 ≤ bornAccept w C := by
  unfold bornAccept
  exact Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _)

lemma bornAccept_le_one_of_unitary (w : List F4) (C : List (Instr (2 * w.length + 1)))
    (hU : star (evalCircuit (2 * w.length + 1) C) *
      evalCircuit (2 * w.length + 1) C = 1) :
    bornAccept w C ≤ 1 := by
  rw [← col_normSq_eq_one (evalCircuit (2 * w.length + 1) C) hU (initWordIndex w)]
  unfold bornAccept acceptSet
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun y _ _ => Complex.normSq_nonneg _)

lemma bornAccept_le_one (w : List F4) (C : List (Instr (2 * w.length + 1))) :
    bornAccept w C ≤ 1 :=
  bornAccept_le_one_of_unitary w C (evalCircuit_unitary _ C)

theorem bornAccept_mem_unit_interval (w : List F4) (C : List (Instr (2 * w.length + 1))) :
    0 ≤ bornAccept w C ∧ bornAccept w C ≤ 1 :=
  ⟨bornAccept_nonneg w C, bornAccept_le_one w C⟩

lemma bornAccept_nil (w : List F4) : bornAccept w [] = 0 := by
  unfold bornAccept acceptSet
  apply Finset.sum_eq_zero
  intro y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
  have hlt := initWordIndex_val_lt w
  have hne : y ≠ initWordIndex w := by
    intro h
    rw [h] at hy
    omega
  simp [evalCircuit, Matrix.one_apply, hne]

lemma permMatrix_mul_apply {N : Type} [Fintype N] [DecidableEq N] (σ : N ≃ N)
    (U : Matrix N N ℂ) (y j : N) :
    (QC.Perm.permMatrix σ * U) y j = U (σ.symm y) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm y)]
  · simp [QC.Perm.permMatrix]
  · intro z _ hz
    have h : y ≠ σ z := by
      intro h
      apply hz
      calc z = σ.symm (σ z) := (Equiv.symm_apply_apply σ z).symm
        _ = σ.symm y := by rw [h]
    simp [QC.Perm.permMatrix, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma sum_accept_flipTop (m : ℕ) (f : Fin (2 ^ (m + 1)) → ℝ) :
    ∑ y ∈ acceptSet m, f (flipTopEquiv m y) = ∑ z ∈ rejectSet m, f z := by
  classical
  refine Finset.sum_bij (fun y _ => flipTopEquiv m y) ?_ ?_ ?_ ?_
  · intro y hy
    simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [rejectSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (flipTopEquiv_lt_iff m y).mpr hy
  · intro a _ b _ h
    exact (flipTopEquiv m).injective h
  · intro z hz
    simp only [rejectSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨flipTopEquiv m z, ?_, ?_⟩
    · simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have h := (flipTopEquiv_lt_iff m (flipTopEquiv m z)).mp (by
        rw [flipTopEquiv_involutive]; exact hz)
      exact h
    · rw [flipTopEquiv_involutive]
  · intro y _; rfl

lemma bornAccept_prepend_X (w : List F4) (C : List (Instr (2 * w.length + 1))) :
    bornAccept w (xInstr (2 * w.length) :: C) = 1 - bornAccept w C := by
  let m := 2 * w.length
  let n := m + 1
  let U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := evalCircuit n C
  have hU : star U * U = 1 := evalCircuit_unitary n C
  have hval : ∀ y : Fin (2 ^ n),
      (evalCircuit n (xInstr m :: C)) y (initWordIndex w)
        = U (flipTopEquiv m y) (initWordIndex w) := by
    intro y
    rw [evalCircuit_cons, evalInstr_xInstr_eq_perm, permMatrix_mul_apply, flipTopEquiv_symm]
  have hnew : bornAccept w (xInstr m :: C)
      = ∑ y ∈ acceptSet m, Complex.normSq (U (flipTopEquiv m y) (initWordIndex w)) := by
    unfold bornAccept
    exact Finset.sum_congr rfl (fun y _ => by rw [hval y])
  have hreindex : ∑ y ∈ acceptSet m,
        Complex.normSq (U (flipTopEquiv m y) (initWordIndex w))
      = ∑ z ∈ rejectSet m, Complex.normSq (U z (initWordIndex w)) :=
    sum_accept_flipTop m (fun z => Complex.normSq (U z (initWordIndex w)))
  have hrejectEq : (Finset.univ.filter
        (fun y : Fin (2 ^ n) => ¬ 2 ^ m ≤ y.val)) = rejectSet m := by
    ext y
    simp [rejectSet, Nat.not_le]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Fin (2 ^ n))) (fun y => 2 ^ m ≤ y.val)
    (fun y => Complex.normSq (U y (initWordIndex w)))
  rw [hrejectEq, col_normSq_eq_one U hU (initWordIndex w)] at hpart
  have hpart' : (∑ y ∈ acceptSet m, Complex.normSq (U y (initWordIndex w)))
      + (∑ z ∈ rejectSet m, Complex.normSq (U z (initWordIndex w))) = 1 := by
    simpa [acceptSet] using hpart
  have hold : bornAccept w C
      = ∑ y ∈ acceptSet m, Complex.normSq (U y (initWordIndex w)) := by
    unfold bornAccept
    apply Finset.sum_congr rfl
    intro y _
    simp only [U, n, m]
  rw [hnew, hreindex, hold]
  linarith

lemma bornAccept_xInstr (w : List F4) :
    bornAccept w [xInstr (2 * w.length)] = 1 := by
  rw [show [xInstr (2 * w.length)] = xInstr (2 * w.length) :: [] from rfl,
    bornAccept_prepend_X, bornAccept_nil]
  norm_num

/-! ### effective compilers -/

def compilerInput (m : ℕ) : List Bool := List.replicate m false

def cStepFn (T : QC.LocP.ClassicalLocTM) (c : QC.LocP.Cfg T) : QC.LocP.Cfg T :=
  match T.delta c.2.2 (c.1 c.2.1) with
  | none => c
  | some r => QC.LocP.cStepTarget T c r

def runStepsFn (T : QC.LocP.ClassicalLocTM) : QC.LocP.Cfg T → ℕ → QC.LocP.Cfg T
  | c, 0 => c
  | c, k + 1 => runStepsFn T (cStepFn T c) k

def tapeBits (T : QC.LocP.ClassicalLocTM) (e : QC.LocP.CInit T) (c : QC.LocP.Cfg T) : List Bool :=
  (List.range c.2.1).map (fun i => decide (c.1 i = e.bitTrue))

def qgateCode : QGate → ℕ
  | .H => 0
  | .X => 1
  | .Z => 2
  | .T => 3
  | .CNOT => 4
  | .SWAP => 5

def qgateOfCode (n : ℕ) : QGate :=
  match n % 6 with
  | 0 => .H
  | 1 => .X
  | 2 => .Z
  | 3 => .T
  | 4 => .CNOT
  | _ => .SWAP

lemma qgateOfCode_code (g : QGate) : qgateOfCode (qgateCode g) = g := by
  cases g <;> decide

structure InstrCode where
  g : QGate
  a : ℕ
  b : ℕ

def encodeInstrCode (c : InstrCode) : ℕ :=
  Nat.pair (qgateCode c.g) (Nat.pair c.a c.b)

def decodeInstrCode (n : ℕ) : InstrCode :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  { g := qgateOfCode p.1, a := q.1, b := q.2 }

def encodeCodeList : List InstrCode → ℕ
  | [] => 0
  | c :: rest => Nat.pair (encodeInstrCode c + 1) (encodeCodeList rest) + 1

def decodeCodeListAux : ℕ → ℕ → List InstrCode
  | 0, _ => []
  | k + 1, c =>
      if c = 0 then []
      else
        let p := Nat.unpair (c - 1)
        decodeInstrCode (p.1 - 1) :: decodeCodeListAux k p.2

def decodeCodeList (c : ℕ) : List InstrCode :=
  decodeCodeListAux c c

lemma decodeCodeList_zero : decodeCodeList 0 = [] := rfl

def decodeInstr (m : ℕ) (c : InstrCode) : Instr (m + 1) :=
  let p : Fin (m + 1) := ⟨c.a % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  let q : Fin (m + 1) := ⟨c.b % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  .gate c.g p q

def decodeList (m : ℕ) (c : ℕ) : List (Instr (m + 1)) :=
  (decodeCodeList c).map (decodeInstr m)

lemma decodeList_zero (m : ℕ) : decodeList m 0 = [] := rfl

def rawFamily (T : QC.LocP.ClassicalLocTM) (e : QC.LocP.CInit T) (steps m : ℕ) :
    List (Instr (m + 1)) :=
  let c := runStepsFn T (QC.LocP.cStart T e (compilerInput m)) steps
  decodeList m (bitsToNat (tapeBits T e c))

structure CompilerCode where
  T : QC.LocP.ClassicalLocTM
  e : QC.LocP.CInit T
  timeDeg : ℕ
  timeCoeff : ℕ
  post : List QGate

namespace CompilerCode

def timePoly (c : CompilerCode) (m : ℕ) : ℕ :=
  c.timeCoeff * (m + 1) ^ c.timeDeg

end CompilerCode

def compiledFamily (c : CompilerCode) (m : ℕ) : List (Instr (m + 1)) :=
  let out : Fin (m + 1) := outBit m
  (c.post.map (fun g => Instr.gate g out out)) ++
    rawFamily c.T c.e (CompilerCode.timePoly c m) m

namespace CompilerCode

def TimeBounded (c : CompilerCode) : Prop :=
  ∀ m : ℕ, QC.LocP.CTimeBoundedFrom c.T
    (QC.LocP.cStart c.T c.e (compilerInput m)) (timePoly c m)

end CompilerCode

/-- 均匀电路族：第 `m` 项是作用在 `m + 1` 个量子位上的电路。 -/
abbrev UniformCircuitFamily := ∀ m : ℕ, List (Instr (m + 1))

/-- `PCompiles F`：存在一个 `ClassicalLocTM` 编译码（有限转移表、显式多项式时间界、
固定输出位后处理），在输入 `false^m` 上于多项式步内生成 `F m`。 -/
def PCompiles (F : UniformCircuitFamily) : Prop :=
  ∃ c : CompilerCode, c.TimeBounded ∧ F = compiledFamily c

noncomputable def threshCode (c : CompilerCode) : Set (List F4) :=
  { w | (2 / 3 : ℝ) ≤ bornAccept w (compiledFamily c (2 * w.length)) }

/-! ### countability of code objects -/

instance : Countable QC.LocP.Move := by
  refine Function.Injective.countable (f := fun m : QC.LocP.Move => match m with
    | QC.LocP.Move.left => (0 : Fin 3)
    | QC.LocP.Move.stay => 1
    | QC.LocP.Move.right => 2) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

def ClassicalLocTM.toTuple (T : QC.LocP.ClassicalLocTM) :
    Σ k m : ℕ, (Fin m → Fin k → Option (Fin k × QC.LocP.Move × Fin m)) × Fin m :=
  ⟨T.k, T.m, (T.delta, T.q0)⟩

lemma ClassicalLocTM.toTuple_injective :
    Function.Injective ClassicalLocTM.toTuple := by
  rintro ⟨k₁, m₁, hk₁, hm₁, d₁, q₁⟩ ⟨k₂, m₂, hk₂, hm₂, d₂, q₂⟩ h
  simp only [ClassicalLocTM.toTuple, Sigma.mk.injEq] at h
  obtain ⟨hk, h⟩ := h
  subst hk
  have h' : (⟨m₁, (d₁, q₁)⟩ :
      Σ m : ℕ, (Fin m → Fin k₁ → Option (Fin k₁ × QC.LocP.Move × Fin m)) × Fin m) =
      ⟨m₂, (d₂, q₂)⟩ := eq_of_heq h
  simp only [Sigma.mk.injEq] at h'
  obtain ⟨hm, hd⟩ := h'
  subst hm
  have hd' : (d₁, q₁) = (d₂, q₂) := eq_of_heq hd
  simp only [Prod.mk.injEq] at hd'
  obtain ⟨hd, hq⟩ := hd'
  subst hd
  subst hq
  rfl

instance : Countable QC.LocP.ClassicalLocTM :=
  Function.Injective.countable ClassicalLocTM.toTuple_injective

def CInit.toTuple {T : QC.LocP.ClassicalLocTM} (e : QC.LocP.CInit T) :
    Fin T.k × Fin T.k × Fin T.k :=
  (e.bitFalse, e.bitTrue, e.endSym)

lemma CInit.toTuple_injective {T : QC.LocP.ClassicalLocTM} :
    Function.Injective (@CInit.toTuple T) := by
  intro e₁ e₂ h
  simp only [CInit.toTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  cases e₁; cases e₂
  simp_all

instance {T : QC.LocP.ClassicalLocTM} : Countable (QC.LocP.CInit T) :=
  Function.Injective.countable (@CInit.toTuple_injective T)

def CompilerCode.toTuple (c : CompilerCode) :
    Σ T : QC.LocP.ClassicalLocTM,
      QC.LocP.CInit T × List QGate × ℕ × ℕ :=
  ⟨c.T, (c.e, c.post, c.timeDeg, c.timeCoeff)⟩

lemma CompilerCode.toTuple_injective : Function.Injective CompilerCode.toTuple := by
  intro a b h
  cases a with | mk T1 e1 d1 c1 p1 =>
  cases b with | mk T2 e2 d2 c2 p2 =>
  simp only [CompilerCode.toTuple, Sigma.mk.injEq] at h
  obtain ⟨hT, hrest⟩ := h
  subst hT
  have hrest' : (e1, p1, d1, c1) = (e2, p2, d2, c2) := eq_of_heq hrest
  simp only [Prod.mk.injEq] at hrest'
  obtain ⟨he, hp, hd, hc⟩ := hrest'
  subst he; subst hp; subst hd; subst hc
  rfl

instance : Countable CompilerCode :=
  Function.Injective.countable CompilerCode.toTuple_injective

/-! ### the trivial (empty-output) compiler -/

def trivialTM : QC.LocP.ClassicalLocTM where
  k := 3
  m := 1
  hk := by decide
  hm := by decide
  delta := fun _ _ => none
  q0 := ⟨0, by decide⟩

def trivialInit : QC.LocP.CInit trivialTM where
  bitFalse := ⟨0, by decide⟩
  bitTrue := ⟨1, by decide⟩
  endSym := ⟨2, by decide⟩
  hFT := by decide
  hFE := by decide
  hTE := by decide

def trivialCode : CompilerCode where
  T := trivialTM
  e := trivialInit
  timeDeg := 0
  timeCoeff := 0
  post := []

lemma trivialTM_timeBounded (w : List Bool) :
    QC.LocP.CTimeBoundedFrom trivialTM
      (QC.LocP.cStart trivialTM trivialInit w) 0 := by
  intro c k hk
  cases k with
  | zero => exact Nat.le_refl 0
  | succ k =>
      obtain ⟨c', hs, _⟩ := QC.LocP.cRunSteps_succ_cases hk
      exact absurd hs (by
        have hhalt : QC.LocP.CHalting trivialTM
            (QC.LocP.cStart trivialTM trivialInit w) := rfl
        exact (QC.LocP.cHalting_iff_no_step _ _).mp hhalt c')

lemma trivialCode_timeBounded : trivialCode.TimeBounded := by
  intro m
  have h := trivialTM_timeBounded (compilerInput m)
  simpa [CompilerCode.TimeBounded, trivialCode, CompilerCode.timePoly] using h

lemma rawFamily_trivial (m : ℕ) : rawFamily trivialTM trivialInit 0 m = [] := by
  simp [rawFamily, runStepsFn, tapeBits, bitsToNat, decodeList, decodeCodeList,
    decodeCodeListAux, QC.LocP.cStart]

lemma compiledFamily_trivialCode (m : ℕ) : compiledFamily trivialCode m = [] := by
  change (trivialCode.post.map (fun g => Instr.gate g (outBit m) (outBit m))) ++
    rawFamily trivialCode.T trivialCode.e (CompilerCode.timePoly trivialCode m) m = []
  simp [trivialCode, CompilerCode.timePoly, rawFamily_trivial]


/-! ### the faithful class -/

def BQP_atm (L : Set (List F4)) : Prop :=
  ∃ F : UniformCircuitFamily,
    PCompiles F ∧
      (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
        (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
      ∀ w : List F4,
        (L w → (2 / 3 : ℝ) ≤ bornAccept w (F (2 * w.length))) ∧
        (¬ L w → bornAccept w (F (2 * w.length)) ≤ (1 / 3 : ℝ))

lemma compiledFamily_cons_post (c : CompilerCode) (g : QGate) (m : ℕ) :
    compiledFamily { c with post := g :: c.post } m =
      Instr.gate g (outBit m) (outBit m) :: compiledFamily c m := by
  change ((g :: c.post).map (fun g => Instr.gate g (outBit m) (outBit m))) ++
      rawFamily c.T c.e (c.timePoly m) m =
    Instr.gate g (outBit m) (outBit m) ::
      ((c.post.map (fun g => Instr.gate g (outBit m) (outBit m))) ++
        rawFamily c.T c.e (c.timePoly m) m)
  simp [List.map_cons, List.cons_append]

theorem empty_mem_BQP_atm : BQP_atm (∅ : Set (List F4)) := by
  refine ⟨compiledFamily trivialCode,
    ⟨trivialCode, trivialCode_timeBounded, rfl⟩, ⟨0, 0, ?_⟩, ?_⟩
  · intro m
    rw [compiledFamily_trivialCode]
    simp
  · intro w
    constructor
    · intro h
      exact False.elim ((Set.mem_empty_iff_false w).mp h)
    · intro _
      rw [compiledFamily_trivialCode, bornAccept_nil]
      norm_num

theorem BQP_atm_nonempty : ∃ L : Set (List F4), BQP_atm L :=
  ⟨∅, empty_mem_BQP_atm⟩

theorem BQP_atm_complement {L : Set (List F4)} (hL : BQP_atm L) :
    BQP_atm { w | ¬ L w } := by
  obtain ⟨F, ⟨c, htime, hFeq⟩, ⟨sizeDeg, sizeCoeff, hsize⟩, hgap⟩ := hL
  subst hFeq
  let F' : ∀ m : ℕ, List (Instr (m + 1)) := fun m => xInstr m :: compiledFamily c m
  have hF' : F' = compiledFamily { c with post := QGate.X :: c.post } := by
    funext m
    unfold F'
    rw [compiledFamily_cons_post]
    rfl
  have htime' : ({ c with post := QGate.X :: c.post } : CompilerCode).TimeBounded := by
    simpa [CompilerCode.TimeBounded, CompilerCode.timePoly] using htime
  have hsize' : ∀ m : ℕ,
      (F' m).length ≤ (sizeCoeff + 1) * (m + 1) ^ sizeDeg := by
    intro m
    have hlen : (F' m).length = (compiledFamily c m).length + 1 := by
      simp [F', xInstr]
    rw [hlen]
    have hb := hsize m
    have hpow : 0 < (m + 1) ^ sizeDeg := by positivity
    have hpow1 : 1 ≤ (m + 1) ^ sizeDeg := by omega
    calc
      (compiledFamily c m).length + 1
          ≤ sizeCoeff * (m + 1) ^ sizeDeg + 1 := Nat.add_le_add_right hb 1
      _ ≤ sizeCoeff * (m + 1) ^ sizeDeg + (m + 1) ^ sizeDeg :=
            Nat.add_le_add_left hpow1 _
      _ = (sizeCoeff + 1) * (m + 1) ^ sizeDeg := by
            rw [Nat.add_mul, Nat.one_mul]
  refine ⟨F', ⟨{ c with post := QGate.X :: c.post }, htime', hF'⟩,
    ⟨sizeDeg, sizeCoeff + 1, hsize'⟩, ?_⟩
  intro w
  have hb := bornAccept_prepend_X w (compiledFamily c (2 * w.length))
  have hF'w : F' (2 * w.length) =
      xInstr (2 * w.length) :: compiledFamily c (2 * w.length) := rfl
  constructor
  · intro hnot
    have hle := (hgap w).2 hnot
    show (2 / 3 : ℝ) ≤ bornAccept w (F' (2 * w.length))
    rw [hF'w, hb]
    linarith
  · intro hnotnot
    have hLw : L w := by
      by_contra hn
      exact hnotnot hn
    have hge := (hgap w).1 hLw
    show bornAccept w (F' (2 * w.length)) ≤ (1 / 3 : ℝ)
    rw [hF'w, hb]
    linarith

theorem univ_mem_BQP_atm : BQP_atm (Set.univ : Set (List F4)) := by
  have hset : { w : List F4 | ¬ (∅ : Set (List F4)) w } = Set.univ := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact Set.notMem_empty w
  have h := BQP_atm_complement (L := (∅ : Set (List F4))) empty_mem_BQP_atm
  rwa [hset] at h

theorem BQP_atm_empty : BQP_atm (∅ : Set (List F4)) := empty_mem_BQP_atm
theorem BQP_atm_univ : BQP_atm (Set.univ : Set (List F4)) := univ_mem_BQP_atm

lemma infinite_listF4 : Infinite (List F4) :=
  Infinite.of_injective (fun n : ℕ => List.replicate n ((false, false) : F4))
    (by
      intro n m h
      have hlen := congrArg List.length h
      simpa using hlen)

lemma uncountable_set_listF4 : Uncountable (Set (List F4)) := by
  rw [← not_countable_iff]
  intro hc
  haveI : Infinite (List F4) := infinite_listF4
  have hle : Cardinal.mk (Set (List F4)) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr hc
  have hge : Cardinal.aleph0 ≤ Cardinal.mk (List F4) := Cardinal.aleph0_le_mk _
  have hcantor : Cardinal.mk (List F4) < Cardinal.mk (Set (List F4)) := by
    rw [Cardinal.mk_set]
    exact Cardinal.cantor _
  have hlt : Cardinal.aleph0 < Cardinal.aleph0 :=
    lt_of_le_of_lt hge (lt_of_lt_of_le hcantor hle)
  exact lt_irrefl _ hlt

lemma BQP_atm_eq_thresh {L : Set (List F4)} (h : BQP_atm L) :
    ∃ c : CompilerCode, L = threshCode c := by
  obtain ⟨F, ⟨c, htime, hFeq⟩, hsize, hgap⟩ := h
  subst hFeq
  refine ⟨c, ?_⟩
  ext w
  constructor
  · intro hLw
    exact (hgap w).1 hLw
  · intro hge
    by_contra hn
    have hle := (hgap w).2 hn
    have hge' : (2 / 3 : ℝ) ≤ bornAccept w (compiledFamily c (2 * w.length)) := hge
    linarith

theorem BQP_atm_ne_top : ∃ L : Set (List F4), ¬ BQP_atm L := by
  by_contra h
  have htop : ∀ L : Set (List F4), BQP_atm L := by
    intro L
    by_contra hL
    exact h ⟨L, hL⟩
  have hrange : Set.range threshCode = Set.univ := by
    apply Set.eq_univ_of_forall
    intro L
    obtain ⟨c, hc⟩ := BQP_atm_eq_thresh (htop L)
    exact ⟨c, hc.symm⟩
  have hcrange : (Set.range threshCode).Countable := Set.countable_range threshCode
  have huniv : (Set.univ : Set (Set (List F4))).Countable := by
    rw [← hrange]
    exact hcrange
  have hc : Countable (Set (List F4)) := Set.countable_univ_iff.mp huniv
  exact uncountable_set_listF4.not_countable hc

theorem BQP_atm_neq_univ : BQP_atm ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := BQP_atm_ne_top
  exact hL (by rw [h]; exact Set.mem_univ L)

theorem BQP_atm_neq_old_IsBQP_aligned :
    BQP_atm ≠ Mp.QChoice.IsBQP_aligned := by
  intro h
  obtain ⟨L, hL⟩ := BQP_atm_ne_top
  have hOld : Mp.QChoice.IsBQP_aligned L := QC.BQPDegeneracy.bqp_aligned_top L
  rw [← h] at hOld
  exact hL hOld

theorem BQP_atm_neq_old_BQP_F_aligned :
    BQP_atm ≠ Mp.QChoice.BQP_F_aligned := by
  intro h
  apply BQP_atm_neq_univ
  rw [h, QC.BQPDegeneracy.bqp_F_aligned_eq_univ]

/-! ### output semantics: time-bounded runs halt; decoder left inverse -/

lemma decodeInstrCode_encode (c : InstrCode) :
    decodeInstrCode (encodeInstrCode c) = c := by
  cases c with | mk g a b =>
  simp [decodeInstrCode, encodeInstrCode, Nat.unpair_pair, qgateOfCode_code]

lemma encodeCodeList_length_le (l : List InstrCode) :
    l.length ≤ encodeCodeList l := by
  induction l with
  | nil => simp [encodeCodeList]
  | cons c rest ih =>
      simp only [List.length_cons, encodeCodeList]
      have hle := Nat.right_le_pair (encodeInstrCode c + 1) (encodeCodeList rest)
      omega

lemma decodeCodeListAux_encode (l : List InstrCode) :
    ∀ fuel : ℕ, l.length ≤ fuel → decodeCodeListAux fuel (encodeCodeList l) = l := by
  induction l with
  | nil =>
      intro fuel _
      cases fuel with
      | zero => rfl
      | succ fuel => simp [decodeCodeListAux, encodeCodeList]
  | cons c rest ih =>
      intro fuel hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel =>
          have hc : encodeCodeList (c :: rest) ≠ 0 := by simp [encodeCodeList]
          have hpred : encodeCodeList (c :: rest) - 1 =
              Nat.pair (encodeInstrCode c + 1) (encodeCodeList rest) := by
            simp [encodeCodeList]
          have hlen : rest.length ≤ fuel := by simp at hfuel; omega
          simp only [decodeCodeListAux, if_neg hc, hpred, Nat.unpair_pair]
          rw [Nat.add_sub_cancel, decodeInstrCode_encode]
          exact congrArg (List.cons c) (ih fuel hlen)

lemma decodeCodeList_encode (l : List InstrCode) :
    decodeCodeList (encodeCodeList l) = l :=
  decodeCodeListAux_encode l (encodeCodeList l) (encodeCodeList_length_le l)

lemma cStepFn_eq_of_halt {T : QC.LocP.ClassicalLocTM} {c : QC.LocP.Cfg T}
    (h : QC.LocP.CHalting T c) : cStepFn T c = c := by
  unfold cStepFn
  rw [show T.delta c.2.2 (c.1 c.2.1) = none from h]

lemma cStepFn_step_of_not_halt {T : QC.LocP.ClassicalLocTM} {c : QC.LocP.Cfg T}
    (h : ¬ QC.LocP.CHalting T c) : QC.LocP.CStep T c (cStepFn T c) := by
  unfold cStepFn
  cases hd : T.delta c.2.2 (c.1 c.2.1) with
  | none => exact absurd hd h
  | some r => exact ⟨r, hd, rfl⟩

lemma runStepsFn_succ (T : QC.LocP.ClassicalLocTM) (c : QC.LocP.Cfg T) (k : ℕ) :
    runStepsFn T c (k + 1) = cStepFn T (runStepsFn T c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
      rw [runStepsFn, ih (cStepFn T c)]
      rfl

lemma runStepsFn_eq_of_halt (T : QC.LocP.ClassicalLocTM) (c : QC.LocP.Cfg T)
    (h : QC.LocP.CHalting T c) : ∀ k : ℕ, runStepsFn T c k = c := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      have hc : cStepFn T c = c := cStepFn_eq_of_halt h
      show runStepsFn T (cStepFn T c) k = c
      rw [hc]
      exact ih

lemma runStepsFn_add (T : QC.LocP.ClassicalLocTM) (c : QC.LocP.Cfg T) (j d : ℕ) :
    runStepsFn T c (j + d) = runStepsFn T (runStepsFn T c j) d := by
  induction d with
  | zero => simp [runStepsFn]
  | succ d ih =>
      rw [Nat.add_succ, runStepsFn_succ, ih, runStepsFn_succ]

lemma runStepsFn_stable_of_halt (T : QC.LocP.ClassicalLocTM) (c : QC.LocP.Cfg T)
    {j k : ℕ} (hjk : j ≤ k) (h : QC.LocP.CHalting T (runStepsFn T c j)) :
    runStepsFn T c k = runStepsFn T c j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [runStepsFn_add]
  exact runStepsFn_eq_of_halt T (runStepsFn T c j) h d

lemma runStepsFn_cRunSteps_of_no_halt (T : QC.LocP.ClassicalLocTM) (c : QC.LocP.Cfg T)
    (k : ℕ) (hno : ∀ j < k, ¬ QC.LocP.CHalting T (runStepsFn T c j)) :
    QC.LocP.CRunSteps T c k (runStepsFn T c k) := by
  induction k with
  | zero => exact QC.LocP.CRunSteps.refl c
  | succ k ih =>
      have hk : ∀ j < k, ¬ QC.LocP.CHalting T (runStepsFn T c j) :=
        fun j hj => hno j (Nat.lt_succ_of_lt hj)
      have hrun := ih hk
      have hstep : QC.LocP.CStep T (runStepsFn T c k) (cStepFn T (runStepsFn T c k)) :=
        cStepFn_step_of_not_halt (hno k (Nat.lt_succ_self k))
      have hs : runStepsFn T c (k + 1) = cStepFn T (runStepsFn T c k) :=
        runStepsFn_succ T c k
      rw [hs]
      exact QC.LocP.cRunSteps_snoc hrun hstep

lemma runStepsFn_halts_of_timeBounded (T : QC.LocP.ClassicalLocTM) (c : QC.LocP.Cfg T)
    (T' : ℕ) (h : QC.LocP.CTimeBoundedFrom T c T') :
    QC.LocP.CHalting T (runStepsFn T c T') := by
  by_contra hnh
  have hno : ∀ j < T', ¬ QC.LocP.CHalting T (runStepsFn T c j) := by
    intro j hj hhalt
    have hstable := runStepsFn_stable_of_halt T c (Nat.le_of_lt hj) hhalt
    exact hnh (by rw [hstable]; exact hhalt)
  have hrun := runStepsFn_cRunSteps_of_no_halt T c T' hno
  have hstep : QC.LocP.CStep T (runStepsFn T c T') (cStepFn T (runStepsFn T c T')) :=
    cStepFn_step_of_not_halt hnh
  have hs : runStepsFn T c (T' + 1) = cStepFn T (runStepsFn T c T') :=
    runStepsFn_succ T c T'
  have hrun' : QC.LocP.CRunSteps T c (T' + 1) (runStepsFn T c (T' + 1)) := by
    rw [hs]
    exact QC.LocP.cRunSteps_snoc hrun hstep
  have hle := h (runStepsFn T c (T' + 1)) (T' + 1) hrun'
  omega

lemma rawFamily_reads_halting {c : CompilerCode} (h : c.TimeBounded) (m : ℕ) :
    QC.LocP.CHalting c.T
      (runStepsFn c.T (QC.LocP.cStart c.T c.e (compilerInput m)) (CompilerCode.timePoly c m)) :=
  runStepsFn_halts_of_timeBounded c.T _ (CompilerCode.timePoly c m) (h m)

/-! ## 公理审计（`#print axioms`） -/

#print axioms evalInstr_unitary
#print axioms evalCircuit_unitary
#print axioms singleAt_H_unitary
#print axioms singleAt_X_unitary
#print axioms singleAt_Z_unitary
#print axioms singleAt_T_unitary
#print axioms cnot_unitary
#print axioms swap_unitary
#print axioms bornAccept_nonneg
#print axioms bornAccept_le_one
#print axioms bornAccept_nil
#print axioms bornAccept_xInstr
#print axioms bornAccept_prepend_X
#print axioms decodeCodeList_encode
#print axioms rawFamily_reads_halting
#print axioms empty_mem_BQP_atm
#print axioms univ_mem_BQP_atm
#print axioms BQP_atm_complement
#print axioms BQP_atm_nonempty
#print axioms BQP_atm_empty
#print axioms BQP_atm_univ
#print axioms BQP_atm_ne_top
#print axioms BQP_atm_neq_univ
#print axioms BQP_atm_neq_old_IsBQP_aligned
#print axioms BQP_atm_neq_old_BQP_F_aligned

end

end QC.BQPAtm
