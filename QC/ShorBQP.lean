/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorEnd
import QC.ShorAssembly
import QC.ShorCircuit
import QC.BQPAtmAnc
import QC.BQPAtmGen
import Mathlib.Data.Fintype.EquivFin

/-!
# QC.ShorBQP：Shor 链到忠实 BQP 的条件桥

本文件只新建 `QC/ShorBQP.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无 `sorry`/`admit`/自造 axiom/`native_decide`，namespace `QC.ShorBQP`。

## 0. 本文件做什么

把已机检的 **Shor 链**（`QC.ShorEnd` / `QC.ShorAssembly`）接到**忠实 BQP**
（`QC.BQPAtmAnc.BQP_atm_wide` 的通用版 `QC.BQPAtmGen.BQP_atm_gen`）上：

* **Ring 1（完成，无条件机检）**：在 aligned F4 上定义分解判定语言 `factorLang`
  的规范编码 `encN`/解析器 `decN`；给出编码/解码/对齐/语言刻画引理；从 Shor 链
  得成功概率下界（`φ(r)/(4r)` 的一次选择界与 `φ(r)/(3π²r)` 的真实 Born 窗口质量界，
  以及 `ShorEnd.end_to_end` 的端到端形式）；给出**重复放大的显式算术**：
  `t = ⌈2/p⌉`、`t = ⌈8r/φ(r)⌉`、`t ≤ 8r`，以及关于输入长度的条件多项式界。
* **Ring 2（目标；条件桥，全部机检）**：把「门级 Shor 电路的 Born 接受」具体化为
  `BornWindowAligned`（接受列对齐）并机检 `bornAcceptA = ShorEnd.mass`；定义
  `ShorGateRealization`（逐实例门级实现）、`UniformCompiler`（均匀编译族，
  含 Born 转移、正例正接受与显式可靠性假设）、`AmpWrapper`（放大封装假设）；
  机检**条件桥主定理** `factorLang_mem_BQP_atm_gen`：
  `ShorGateRealization → UniformCompiler → AmpWrapper → factorLang ∈ BQP_atm_gen`。
  另给出 gap-`p` 参数化类 `BQP_atm_gen_gap`（与 `BQP_atm_gen` 在 `p = 2/3` 时等价）、
  单调性、半素数情形的 Shor 下界转移，以及无需放大的 `p ≥ 2/3` 特例。
* **Ring 3（部分）**：把 `QC/QFTCompile.lean` 的两类门落到 `InstrA`：
  `hadamardTop → H`（`hadamardTop_realized`）与 `bitRev → SWAP 链`
  （`bitRevInstr`、`evalCircuitA_bitRevInstr`、`bitRev_realized`）。**完整 QFT
  门级编译未完成**，卡点是 `ctrlPhase` 的任意角度相位（见诚实边界 6）。
* **Ring 4**：诚实边界见文末第 7 节。

## 1. 编码与分解语言（Ring 1）

* `encBit : Bool → List F4`：`false ↦ [0,0,0,0]`、`true ↦ [1,0,0,0]`；
  `encBits bs = bs.flatMap encBit`；`encN N = flat4F4 ((natToWord N).map symOfBit)`
  （`natToWord` 为 `QC.Separation` 的低位在前原生二进制），`encN_eq_encBits` 说明
  两种写法一致；
* `encN_aligned`：`encN N` 是 `IsSymbolAligned` 的（`flat4F4` 的像）；
* `decBits : List F4 → Option (List Bool)`、`decN : List F4 → Option ℕ`：
  `decBits_sound`、`decBits_encBits`、`decN_encN`、`encN_eq_iff_decBits`、
  `decN_eq_some_iff`；`encN_injective`；
* `factorLang : Set (List F4) := {w | ∃ N, w = encN N ∧ 1 < N ∧ HasNontrivialFactor N}`；
  `factorLang_encN : encN N ∈ factorLang ↔ HasNontrivialFactor N`；
  `factorLang_aligned`、`factorLang_encN_iff_restricted`
  （= `QC.Restricted.FactorLang (natToWord N)`）；非空洞例子
  `factorLang_encN_six`、`not_factorLang_encN_five`、`decN_encN_six`；
* 长度事实：`encN_length`、`encN_lt_two_pow_length`（`N < 2^{|encN N|}`），
  用于说明输入长度是 `O(log N)` 位、`r ≤ N < 2^{|encN N|}`。

## 2. Shor 链的概率下界与显式重复放大（Ring 1）

* `shor_mass_ge_phi`：`φ(r)/(3π²r) ≤ ShorEnd.mass n N a`（引用 `mass_ge_phi_over_r`）；
* `shor_choice_ge_phi` / `exists_shor_choice_ge_phi`：存在一次选择模型 `S`
  （验证集 = 连分数可恢复窗口的互素类）使 `successProb S ≥ φ(r)/(4r)`；
* `shor_choice_repeat_bound`：同一 `S` 满足 `∀ t, failProb (successProb S) t ≤ (1-φ/(4r))^t`；
* `shor_end_to_end_mass_factor`（`ShorEnd.end_to_end` 引用）、
  `exists_choice_with_repeat_of_shor`（`ShorAssembly.shor_end_to_end_phi` 引用）；
* **显式重复界**：
  * `failProb_ceil_two_div_le_third`：`0 < p ≤ 1` 时 `t = ⌈2/p⌉` 满足
    `failProb p t ≤ 1/3`（Bernoulli 界 `(1-p)^t(1+tp) ≤ 1`）；
  * `failProb_phi_div_explicit`：`t = ⌈8r/φ(r)⌉` 使 `(1-φ(r)/(4r))^t ≤ 1/3`；
  * `shor_choice_repeat_third`：`shorChoice` 在 `t = ⌈8r/φ(r)⌉ ≤ 8r` 次重复下
    全失败概率 ≤ 1/3；
  * `shor_mass_repeat_third`：真实 Born 质量 `mass` 在 `t = ⌈6π²r/φ(r)⌉ ≤ 96r`
    次重复下全失败概率 ≤ 1/3；
  * `amplification_phi_elementary`：只由 `φ(r) ≥ 1` 得 `t ≤ 8·2^n`（当 `r ≤ 2^n`）——
    **这是关于输入长度 `n` 的指数，不是多项式**；
  * `TotientRatioPolyBound r C d := r ≤ C·(|r|+1)^d·φ(r)`（`|r| = Nat.size r`）；
    `amplification_phi_poly_conditional`：在该数论型假设下
    `t ≤ 8C·(|r|+1)^d`；`amplification_phi_poly_in_n`：若 `r ≤ 2^n` 则
    `t ≤ 8C·(n+2)^d`（关于 `n` 的多项式）。
  * **诚实说明**：Shor 链只给 `φ(r) ≥ 1`，故本文件无条件得到的 `t = O(r)` 关于输入
    位长是指数级；多项式 `t` 需要 `φ(r)/r ≥ 1/poly(log r)` 型数论下界（本文件未证，
    只作为 `TotientRatioPolyBound` 显式假设）。标准结果（`φ(r)/r ≥ c/log log r`）
    可推出该校验，但其形式化不在本文件范围。
  * **两个不同概率量**：`ShorEnd.mass` 是**真实 Born 窗口质量**（`ψ3'` 的测量质量），
    而 `Shor.successProb` 是**均匀一次选择模型**的成功概率；两者一般不相等
    （见 `QC/CircuitEnd.lean` 的说明）。本文件的 Born 对齐桥
    `bornAcceptA_eq_mass_of_aligned` 对接 `mass`；`φ(r)/(4r)` 是一次选择模型的界。
    两者分别使用、不混同；`shor_chain_lower_bounds` 同时列出二者。

## 3. Born 对齐（Ring 2 的桥接引理）

* `card_acceptSet`：`|acceptSet m| = 2^m`；
* `exists_shorAcceptEmbed` / `shorAcceptEmbed`：单射
  `Fin (2^n) × ZMod N ↪ Fin (2^(2·shorM+1))`，像落在接受区；`shorM n N`
  是全零输入字 `List.replicate (n + Nat.size N) F4.zero` 的长度；
* `shorTarget`：在嵌影像上等于 `ψ3'`（仅当第一寄存器在 `cfWindow` 内），其余
  接受基态为 0；`shorTarget_embed`、`shorTarget_eq_zero_of_not_mem_range`；
* `BornWindowAligned n N a C`：`InstrA` 电路 `C` 从全零输入出发、在全部接受基态上
  的振幅列恰等于 `shorTarget`；
* **`bornAcceptA_eq_mass_of_aligned`**：`BornWindowAligned → bornAcceptA = ShorEnd.mass`；
  证明用 `CircuitEnd.windowMass_eq_sum_fin` 与 `ShorEnd.mass_eq_windowMass` 完成
  「接受区求和 → 全空间 → 嵌入像 → `ψ3'` 窗口求和」的重排。

## 4. 假设结构与条件桥（Ring 2）

* `ShorGateRealization`：逐实例（每个 `n,N,a`）存在 `BornWindowAligned` 的 `InstrA` 电路；
  `ShorGateRealization.bornAccept_eq_mass`、`ShorGateRealization.bornAccept_ge_phi`；
* `BQP_atm_gen_gap p L`：编译族的 gap-`p` 参数化类；`BQP_atm_gen_iff_gap_two_thirds`
  （`BQP_atm_gen` = gap-`2/3` 类）、`BQP_atm_gen_gap_mono`；
* `BQP_atm_gen_lowerGap p L`：单侧 gap（正例 `≥ p w`、反例 `≤ 1/3`），与 Shor 链
  只给正例下界的事实匹配；
* `AmpWrapper`：均匀编译器把任意逐点正下界 `p` 的编译族 `(c,F)` 放大为**另一个**
  编译族 `(c',F')`，其正例接受 `≥ 2/3`、反例 `≤ 1/3`（**未构造**的放大封装假设）；
* `UniformCompiler R`：编译码 `c`、族 `F`、`PCompilesG c F`、多项式长度界、
  `hrealize`（在规范规模 `shorN N` 上，编码输入上的 Born 接受 ≥ 逐实例 Shor 电路）、
  `hpos`（正例严格正接受）、`hsound`（反例 ≤ 1/3）；
* `UniformCompiler.mass_le_shorN`：`mass (shorN N) N a ≤ bornAcceptGen c F (encN N)`；
* `uniformCompiler_semiprime_lower`：`N = p·q`（不同奇素数）时存在好样本 `a`,
  使编码输入上 `≥ φ(r)/(3π²r)`（Shor 链 `exists_goodSample` + `mass_ge_phi_over_r`
  + `shorN`/`two_mul_sq_le_two_pow_shorN` 标度）；
* `shorPosLower`、`uniformCompiler_lowerGap`：由 `UniformCompiler` 读出单侧 gap 类；
* **`factorLang_mem_BQP_atm_gen`（条件桥主定理）**：
  `R → UniformCompiler R → AmpWrapper → BQP_atm_gen factorLang`；
* `BQP_atm_gen_of_lowerGap_ge_two_thirds`、`factorLang_mem_BQP_atm_gen_of_ge_two_thirds`：
  无需放大的 `p ≥ 2/3` 特例。

## 5. QFT 门级翻译（Ring 3，部分）

* `hadamardTop_realized`：`QFTCompile.QOp.hadamardTop m` 由最高位 `H` 实现；
* `bitRevInstr`、`evalCircuitA_bitRevInstr`、`bitRev_realized`：
  `QFTCompile` 的 `bitRev` 由 `SwapDecomp.revPairs` 的 SWAP 链实现；
* 未完成：`ctrlPhase` 的任意角度相位、`lift` 的显式展开、`QFTCompile.compileQFT`
  到 `InstrA` 的完整翻译（详见诚实边界 6）。

## 6. 公理依赖

文末 `#print axioms` 显示主要定理只依赖 `propext`、`Classical.choice`、`Quot.sound`；
无 `sorryAx`、无自造 axiom、无 `native_decide`。

## 7. 诚实边界（Ring 4，必读）

1. **模式幂门级未构造**：`QC/Modexp.lean` 只有矩阵级置换与酉性，没有 `InstrA`
   门级电路；本文件的完整 Shor 电路（模式幂 + QFT + 测量/窗口判定）未构造。
   `ShorGateRealization` 是显式假设（`BornWindowAligned` 是强形式）。
2. **均匀编译器未构造**：`UniformCompiler` 要求存在具体 `CompilerCodeG`（含
   `ClassicalLocTM`、时间/辅助位多项式、解码格式）使 `PCompilesG c F` 并把
   `R.circuit n N a` 的 Born 接受转移到 `encN N`；本文件**没有**构造该 TM，
   也未证明其 `TimeBounded`。依赖路线图其它项（如显式写入器/通用显式编译码）。
   注意 `N = 4, 9` 无 `GoodSample`（`ShorEnd` 的 `half_good` 域是 `N = p·q` 不同奇素数），
   故不能用「对所有正例存在好样本」作完备性假设（那会与 `N = 4` 冲突）；本文件把
   正例非零接受作为独立字段 `hpos`，只对好样本给出 `φ/(3π²r)` 下界。
3. **放大封装未构造**：`AmpWrapper` 把「重复 `t` 次 + 多数表决」的电路一致构造与
   编译隔离为假设；本文件只证了算术部分（`t` 的显式界）与 `p ≥ 2/3` 的无放大特例，
   **没有**构造重复/多数电路，也没有证明 `BQP_atm_gen` 在放大下封闭。
4. **可靠性（反例 ≤ 1/3）不由 Shor 链给出**：Shor 链只分析正例（好样本 + 窗口）；
   `UniformCompiler.hsound` 是显式假设。对非规范编码、非对齐输入、`N` 为素数/1
   等反例，需要电路拒绝；本文件未构造。
5. **没有无条件「分解 ∈ BQP」**：`factorLang_mem_BQP_atm_gen` 是条件定理；
   `AmpWrapper`、`UniformCompiler`、`ShorGateRealization` 均未证明（也不声称其为真）。
   本文件不声称 `BQP_atm`（1 辅助位版本）的结论，也不声称经典 `{0,1}*` 桥或
   `EncodingFaithful`；语言域是 `List F4`。
6. **QFT 门级不完整**：`QFTCompile.compileQFT` 的 `ctrlPhase` 需要
   `exp(iπ/2^k)`（`k = m - j`）；`QGateA` 只有 `H,X,Z,T,CNOT,SWAP,TOFFOLI`，
   其中 `T = e^{iπ/4}`（`k = 2`）、`Z = e^{iπ}`（`k = 1`）。`k ≥ 3`（如 4 比特 QFT
   的 `e^{iπ/8}`）**不在** Clifford+T 群中，故无法用现有门集精确实现；`k = 1,2`
   的受控相位（受控 S/T）的门级综合也未在本文完成。模式幂门级、测量/编码嵌入、
   `lift` 的显式展开同样未完成。已机检的只有 `hadamardTop` 与 `bitRev` 两片段。
7. **数论假设**：条件多项式放大依赖 `TotientRatioPolyBound r C d`；本文件未证明
   任何 `φ(r)/r` 的 `1/poly(log r)` 下界。无条件部分只有 `φ(r) ≥ 1` 推出的
   `t ≤ 8r`（关于输入位长指数级）。`shorN N = 2·|N| + 1` 的标度只用到
   `orderOf a ≤ N` 与 `N < 2^{|N|}`。
8. **编码限定**：`factorLang` 只取规范编码 `encN N`（`natToWord` 无尾随零）。
   非规范数据编码（例如尾部补零）可被 `decN` 解析为同一 `N`，但不属于 `factorLang`，
   在类 gap 中属于反例侧（`hsound` 覆盖）。`decBits` 对非法 4F4 块返回 `none`。
9. **`AmpWrapper` 不可由 `BQP_atm_gen` 反推**：条件桥只给
   `AmpWrapper → factorLang ∈ BQP_atm_gen`；没有声称反向等价。
10. **非退化性**：`factorLang` 非空且含显式正例（`factorLang_encN_six`）与反例
    （`not_factorLang_encN_five`）；但这些不构成 `ShorGateRealization` /
    `UniformCompiler` / `AmpWrapper` 的实例。假设的**可满足性**本文件未证。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QC
namespace ShorBQP

open scoped BigOperators
open Mp
open QC.BQPAtmAnc
open QC.BQPAtmGen
open QC.BQPAtm

attribute [local instance] Classical.propDecidable

noncomputable section

/-! ## 第 1 级：编码、解析与分解语言 -/

/-- 单个比特的 4F4 数据块：`false ↦ [0,0,0,0]`，`true ↦ [1,0,0,0]`（与 `flat4F4` 的
`data0`/`data1` 块一致：`kindBits` 的 `r₁` 位放第 1 格，其余为 0）。 -/
def encBit : Bool → List F4
  | false => [F4.zero, F4.zero, F4.zero, F4.zero]
  | true => [F4.one, F4.zero, F4.zero, F4.zero]

/-- 比特串的 4F4 数据块编码（每比特 4 格）。 -/
def encBits (bs : List Bool) : List F4 := bs.flatMap encBit

/-- 比特对应的逻辑符号：`data0`/`data1`（mark 取 `false`）。 -/
def symOfBit (b : Bool) : Sym := if b then Sym.data1 else Sym.data0

/-- 自然数的逻辑符号编码：原生低位在前二进制 `natToWord` 逐位映射到 `data0`/`data1`。 -/
def encSym (N : ℕ) : List Sym := (Separation.natToWord N).map symOfBit

/-- **`N` 在 aligned F4 上的规范编码**：`flat4F4 (encSym N)`。 -/
def encN (N : ℕ) : List F4 := SymToF4.flat4F4 (encSym N)

/-- 单比特数据块就是对应符号的 `symTo4F4` 像。 -/
theorem encBit_eq_symTo4F4 (b : Bool) : encBit b = SymToF4.symTo4F4 (symOfBit b) := by
  cases b <;> rfl

/-- 两种编码形式一致：`encBits bs = flat4F4 (bs.map symOfBit)`。 -/
theorem encBits_eq_flat4F4 (bs : List Bool) :
    encBits bs = SymToF4.flat4F4 (bs.map symOfBit) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      have h1 : encBits (b :: rest) = encBit b ++ encBits rest := rfl
      have h2 : SymToF4.flat4F4 (symOfBit b :: rest.map symOfBit) =
          SymToF4.symTo4F4 (symOfBit b) ++ SymToF4.flat4F4 (rest.map symOfBit) := rfl
      simp only [List.map_cons]
      rw [h1, encBit_eq_symTo4F4, ih, h2]

/-- `encN` 也可按数据块直接写出：`encBits (natToWord N)`。 -/
theorem encN_eq_encBits (N : ℕ) : encN N = encBits (Separation.natToWord N) := by
  unfold encN encSym
  rw [← encBits_eq_flat4F4]

/-- **编码对齐**：`encN N` 是符号对齐的（`flat4F4` 的像）。 -/
theorem encN_aligned (N : ℕ) : IsSymbolAligned (encN N) :=
  ⟨encSym N, rfl⟩

/-! ### 解码 -/

/-- 从 F4 串按 4 格一块解码出比特串；不是合法 data 块时返回 `none`。 -/
def decBits : List F4 → Option (List Bool)
  | [] => some []
  | a :: b :: c :: d :: rest =>
      if a = F4.zero ∧ b = F4.zero ∧ c = F4.zero ∧ d = F4.zero then
        (decBits rest).map (false :: ·)
      else if a = F4.one ∧ b = F4.zero ∧ c = F4.zero ∧ d = F4.zero then
        (decBits rest).map (true :: ·)
      else none
  | _ => none

/-- 低位在前比特串的数值（复用 `QC.Restricted.wordToNat`）。 -/
def bitsToN (bs : List Bool) : ℕ := Restricted.wordToNat bs

/-- 解析 F4 串为自然数（按 `natToWord` 的反向：低位在前二进制）。 -/
def decN (w : List F4) : Option ℕ := (decBits w).map bitsToN

/-- 在数据块编码前接一个比特块时的解码递推。 -/
theorem decBits_encBit_cons (b : Bool) (rest : List F4) :
    decBits (encBit b ++ rest) = (decBits rest).map (b :: ·) := by
  cases b
  · simp [encBit, decBits]
  · simp [encBit, decBits, F4.one, F4.zero]

/-- 数据块编码可被解码还原。 -/
theorem decBits_encBits : ∀ bs : List Bool, decBits (encBits bs) = some bs
  | [] => rfl
  | b :: bs => by
      have h : encBits (b :: bs) = encBit b ++ encBits bs := rfl
      rw [h, decBits_encBit_cons, decBits_encBits bs]
      cases b <;> rfl

/-- **解码可靠性**：`decBits` 返回 `some bs` 时，原串恰是 `bs` 的数据块编码。 -/
theorem decBits_sound : ∀ {w : List F4} {bs : List Bool},
    decBits w = some bs → w = encBits bs := by
  intro w
  induction w using decBits.induct with
  | case1 =>
      intro bs h
      simp [decBits] at h
      exact h ▸ rfl
  | case2 a b c d rest hc1 ih =>
      intro bs h
      cases hrest : decBits rest with
      | none => simp [decBits, if_pos hc1, hrest] at h
      | some bs' =>
          rw [decBits, if_pos hc1, hrest] at h
          simp only [Option.map_some, Option.some.injEq] at h
          obtain ⟨ha, hb, hc, hd⟩ := hc1
          subst ha; subst hb; subst hc; subst hd
          have ih' := ih hrest
          rw [← h, ih']
          rfl
  | case3 a b c d rest hc1 hc2 ih =>
      intro bs h
      cases hrest : decBits rest with
      | none => simp [decBits, if_neg hc1, if_pos hc2, hrest] at h
      | some bs' =>
          rw [decBits, if_neg hc1, if_pos hc2, hrest] at h
          simp only [Option.map_some, Option.some.injEq] at h
          obtain ⟨ha, hb, hc, hd⟩ := hc2
          subst ha; subst hb; subst hc; subst hd
          have ih' := ih hrest
          rw [← h, ih']
          rfl
  | case4 a b c d rest hc1 hc2 =>
      intro bs h
      simp [decBits, if_neg hc1, if_neg hc2] at h
  | case5 t ht0 ht4 =>
      intro bs h
      match t with
      | [] => exact absurd rfl ht0
      | [_] => simp [decBits] at h
      | [_, _] => simp [decBits] at h
      | [_, _, _] => simp [decBits] at h
      | a :: b :: c :: d :: rest => exact absurd rfl (ht4 a b c d rest)

/-- 规范编码的解码往返。 -/
theorem decN_encN (N : ℕ) : decN (encN N) = some N := by
  rw [encN_eq_encBits]
  unfold decN bitsToN
  rw [decBits_encBits, Option.map_some, Separation.wordToNat_natToWord]

/-- 规范编码的解析刻画：`w = encN N` 当且仅当数据块解码为 `natToWord N`。 -/
theorem encN_eq_iff_decBits (w : List F4) (N : ℕ) :
    w = encN N ↔ decBits w = some (Separation.natToWord N) := by
  constructor
  · intro h
    rw [h, encN_eq_encBits]
    exact decBits_encBits _
  · intro h
    rw [decBits_sound h, encN_eq_encBits]

/-- **编码单射**：`encN` 是单射（由可解码性）。 -/
theorem encN_injective : Function.Injective encN := by
  intro N N' h
  have h1 := congrArg decN h
  rw [decN_encN, decN_encN] at h1
  exact Option.some.inj h1

/-! ### 分解判定语言 -/

/-- **分解判定语言（aligned F4 编码）**：`w` 是某个 `N > 1` 的规范编码，
且 `N` 存在非平凡真因子。 -/
def factorLang : Set (List F4) :=
  { w | ∃ N : ℕ, w = encN N ∧ 1 < N ∧ ShorEnd.HasNontrivialFactor N }

/-- 语言成员的展开形式。 -/
theorem mem_factorLang_iff (w : List F4) :
    w ∈ factorLang ↔ ∃ N : ℕ, w = encN N ∧ 1 < N ∧ ShorEnd.HasNontrivialFactor N :=
  Iff.rfl

/-- **`factorLang` 在规范编码上的真值**：`encN N ∈ factorLang ↔ N` 有非平凡真因子
（`1 < N` 由非平凡因子的存在自动成立）。 -/
theorem factorLang_encN (N : ℕ) :
    encN N ∈ factorLang ↔ ShorEnd.HasNontrivialFactor N := by
  constructor
  · rintro ⟨N', h, _h1, hfac⟩
    have hN : N = N' := encN_injective h
    subst hN
    exact hfac
  · intro hfac
    obtain ⟨d, hd1, hd2, hd3⟩ := hfac
    exact ⟨N, rfl, by omega, ⟨d, hd1, hd2, hd3⟩⟩

/-- `factorLang` 中的每个词都是符号对齐的。 -/
theorem factorLang_aligned {w : List F4} (h : w ∈ factorLang) : IsSymbolAligned w := by
  obtain ⟨N, rfl, _, _⟩ := h
  exact encN_aligned N

/-- 与既有 `QC.Restricted.FactorLang` 的对接：规范编码上的 `factorLang` 就是
`Restricted.FactorLang (natToWord N)`。 -/
theorem factorLang_encN_iff_restricted (N : ℕ) :
    encN N ∈ factorLang ↔ Restricted.FactorLang (Separation.natToWord N) := by
  rw [factorLang_encN]
  unfold Restricted.FactorLang
  rw [Separation.wordToNat_natToWord]

/-- 语言中的词都可按 `decN` 解析回同一个 `N`。 -/
theorem factorLang_exists_decN {w : List F4} (h : w ∈ factorLang) :
    ∃ N : ℕ, decN w = some N ∧ 1 < N ∧ ShorEnd.HasNontrivialFactor N := by
  obtain ⟨N, rfl, h1, hfac⟩ := h
  exact ⟨N, decN_encN N, h1, hfac⟩

/-- 非空洞性例子：`6` 的编码属于 `factorLang`。 -/
theorem factorLang_encN_six : encN 6 ∈ factorLang := by
  rw [factorLang_encN]
  exact ⟨2, by norm_num, by norm_num, by norm_num⟩

/-- 非空洞性例子：`5`（素数）的编码不属于 `factorLang`。 -/
theorem not_factorLang_encN_five : encN 5 ∉ factorLang := by
  rw [factorLang_encN]
  rintro ⟨d, hd1, hd2, hdvd⟩
  interval_cases d <;> norm_num at hdvd

/-- 具体编码/解码往返例：`decN (encN 6) = some 6`。 -/
theorem decN_encN_six : decN (encN 6) = some 6 :=
  decN_encN 6

/-- 规范数据解码的语义：`decN w = some N` 时，`w` 是 `N` 的某个（可能带高位零的）数据编码。 -/
theorem decN_eq_some_iff (w : List F4) (N : ℕ) :
    decN w = some N ↔ ∃ bs : List Bool, decBits w = some bs ∧ Restricted.wordToNat bs = N := by
  unfold decN
  cases h : decBits w with
  | none => simp [h]
  | some bs =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro hN
        exact ⟨bs, rfl, by simpa [bitsToN] using hN⟩
      · rintro ⟨bs', hbs', hN⟩
        rw [hbs']
        simpa [bitsToN] using hN

/-- 低位在前二进制串的数值小于 `2^长度`。 -/
theorem wordToNat_lt_two_pow_length : ∀ bs : List Bool,
    Restricted.wordToNat bs < 2 ^ bs.length
  | [] => by simp [Restricted.wordToNat]
  | b :: bs => by
      have ih := wordToNat_lt_two_pow_length bs
      have hlen : (b :: bs).length = bs.length + 1 := rfl
      rw [hlen, Restricted.wordToNat]
      rcases b with _ | _
      · simp only [Bool.false_eq_true, if_false, zero_add]
        rw [Nat.pow_succ]
        have : 2 * Restricted.wordToNat bs + 1 ≤ 2 * 2 ^ bs.length := by omega
        omega
      · simp only [if_true]
        rw [Nat.pow_succ]
        have : 1 + 2 * Restricted.wordToNat bs < 2 * 2 ^ bs.length := by omega
        omega

/-- 数据块编码的长度：每比特 4 格。 -/
theorem encBits_length : ∀ bs : List Bool, (encBits bs).length = 4 * bs.length
  | [] => rfl
  | b :: bs => by
      have h : encBits (b :: bs) = encBit b ++ encBits bs := rfl
      rw [h, List.length_append, encBits_length bs]
      cases b <;> simp [encBit] <;> omega

/-- 规范编码的长度：`4 * (natToWord N).length`。 -/
theorem encN_length (N : ℕ) : (encN N).length = 4 * (Separation.natToWord N).length := by
  rw [encN_eq_encBits, encBits_length]

/-- **编码位数界**：`N < 2 ^ |encN N|`（故输入长度 `|encN N|` 是 `N` 的 `O(log N)` 位）。 -/
theorem encN_lt_two_pow_length (N : ℕ) : N < 2 ^ (encN N).length := by
  rw [encN_length]
  have h1 : N = Restricted.wordToNat (Separation.natToWord N) :=
    (Separation.wordToNat_natToWord N).symm
  have h2 := wordToNat_lt_two_pow_length (Separation.natToWord N)
  calc N = Restricted.wordToNat (Separation.natToWord N) := h1
    _ < 2 ^ (Separation.natToWord N).length := h2
    _ ≤ 2 ^ (4 * (Separation.natToWord N).length) :=
        Nat.pow_le_pow_right (by decide) (by omega)

/-! ## 第 2 级：Shor 链的成功概率下界与重复放大 -/

/-- Shor 链的真实 Born 窗口质量下界（`ShorEnd.mass_ge_phi_over_r` 的引用形式）：
`φ(r)/(3π²·r) ≤ mass`，`r = orderOf a`。 -/
theorem shor_mass_ge_phi (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) ≤ ShorEnd.mass n N a :=
  ShorEnd.mass_ge_phi_over_r n N a hr h2r2

/-- Shor 链的一次选择成功概率下界 `φ(r)/(4r)`（`ShorAssembly.shor_single_run_bound`）。 -/
theorem shor_choice_ge_phi {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    (r.totient : ℝ) / (4 * r) ≤
      Shor.successProb (ShorAssembly.shorChoice n r) :=
  ShorAssembly.shor_single_run_bound hr hn

/-- **存在一次选择模型** `S`（验证集 = 连分数可恢复窗口的互素类）使成功概率
`≥ φ(r)/(4r)`。 -/
theorem exists_shor_choice_ge_phi {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    ∃ S : Shor.ShorOneChoice n,
      (r.totient : ℝ) / (4 * r) ≤ Shor.successProb S :=
  ⟨ShorAssembly.shorChoice n r, shor_choice_ge_phi hr hn⟩

/-- **Shor 概率接口（含重复界）**：存在一次选择模型 `S`，其单次成功概率
`≥ φ(r)/(4r)`，且任意 `t` 次重复的全失败概率 `≤ (1 - φ(r)/(4r))^t`。 -/
theorem shor_choice_repeat_bound {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    ∃ S : Shor.ShorOneChoice n,
      (r.totient : ℝ) / (4 * r) ≤ Shor.successProb S ∧
      ∀ t : ℕ, Amplify.failProb (Shor.successProb S) t
        ≤ (1 - (r.totient : ℝ) / (4 * r)) ^ t := by
  refine ⟨ShorAssembly.shorChoice n r, shor_choice_ge_phi hr hn, fun t => ?_⟩
  exact (ShorAssembly.shor_success_with_repetition hr hn t).2.1

/-- **Shor 端到端（`N = p·q` 好样本版）**：质量下界 + 非平凡因子。
引用 `ShorEnd.end_to_end`。 -/
theorem shor_end_to_end_mass_factor {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
        ≤ ShorEnd.mass n (p * q) a ∧
      ShorEnd.HasNontrivialFactor (p * q) := by
  obtain ⟨hmass, k, hk, hrec, hfac⟩ := ShorEnd.end_to_end hp hq hp2 hq2 a hgood h2r2
  exact ⟨hmass, hfac⟩

/-- **Shor 端到端（`ShorAssembly.shor_end_to_end_phi` 的引用形式）**：概率部分
（存在一次选择 `S` 与重复界）+ 因子存在。 -/
theorem exists_choice_with_repeat_of_shor {n N x k s r : ℕ} (hN : 1 < N)
    (hsq : N ∣ x ^ 2 - 1) (hxm1 : ¬ N ∣ x - 1) (hxp1 : ¬ N ∣ x + 1)
    (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hscale : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (herr : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1))
    (hnr : 2 * r ≤ 2 ^ n) :
    ∃ S : Shor.ShorOneChoice n,
      (r.totient : ℝ) / (4 * r) ≤ Shor.successProb S ∧
      ∀ t : ℕ, Amplify.failProb (Shor.successProb S) t
        ≤ (1 - (r.totient : ℝ) / (4 * r)) ^ t :=
  (ShorAssembly.shor_end_to_end_phi hN hsq hxm1 hxp1 hr hcop hscale herr hnr).1

/-- **`ShorAssembly.shor_end_to_end_phi` 的直接引用形式**：在 (i) 求阶归约、
(ii) 峰值概率下界 `φ(r)/(4r)`、(iii) 连分数成功条件下，得到
`FactorInBQP n N (φ(r)/(4r))`。 -/
theorem factorInBQP_shor_end_to_end_phi {n N x k s r : ℕ} (hN : 1 < N)
    (hsq : N ∣ x ^ 2 - 1) (hxm1 : ¬ N ∣ x - 1) (hxp1 : ¬ N ∣ x + 1)
    (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hscale : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (herr : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1))
    (hnr : 2 * r ≤ 2 ^ n) :
    ShorAssembly.FactorInBQP n N ((r.totient : ℝ) / (4 * r)) :=
  ShorAssembly.shor_end_to_end_phi hN hsq hxm1 hxp1 hr hcop hscale herr hnr

/-! ### 重复放大：显式重复次数 -/

/-- **显式重复界**：`0 < p ≤ 1` 时，重复 `⌈2/p⌉` 次使全失败概率 `≤ 1/3`。

证明：`t = ⌈2/p⌉` 满足 `t·p ≥ 2`；配合 Bernoulli 型界
`(1-p)^t (1 + t·p) ≤ 1`（`BQPClass.errProb_mul_one_add_le_one`）得 `3(1-p)^t ≤ 1`。 -/
theorem failProb_ceil_two_div_le_third {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Amplify.failProb p (Nat.ceil (2 / p)) ≤ 1 / 3 := by
  rw [← BQPClass.errProb_eq_failProb]
  have hceil : 2 / p ≤ ((Nat.ceil (2 / p) : ℕ) : ℝ) :=
    Nat.gc_ceil_coe.le_u_l (2 / p)
  have htp : 2 ≤ ((Nat.ceil (2 / p) : ℕ) : ℝ) * p := by
    have h2 : (2 / p) * p = 2 := by field_simp
    calc (2 : ℝ) = (2 / p) * p := h2.symm
      _ ≤ ((Nat.ceil (2 / p) : ℕ) : ℝ) * p :=
          mul_le_mul_of_nonneg_right hceil (le_of_lt hp0)
  have hmul := BQPClass.errProb_mul_one_add_le_one (le_of_lt hp0) hp1 (Nat.ceil (2 / p))
  have h3 : (3 : ℝ) ≤ 1 + ((Nat.ceil (2 / p) : ℕ) : ℝ) * p := by linarith
  have hnn : 0 ≤ BQPClass.errProb p (Nat.ceil (2 / p)) :=
    BQPClass.errProb_nonneg (le_of_lt hp0) hp1 _
  have h4 : 3 * BQPClass.errProb p (Nat.ceil (2 / p))
      ≤ BQPClass.errProb p (Nat.ceil (2 / p))
        * (1 + ((Nat.ceil (2 / p) : ℕ) : ℝ) * p) := by
    have := mul_le_mul_of_nonneg_left h3 hnn
    linarith
  linarith

/-- 若单次成功概率 `p ≥ p₀ > 0`（且 `p, p₀ ≤ 1`），则同一个 `t = ⌈2/p₀⌉` 也把
`p` 的全失败概率压到 `1/3` 以下（单调性）。 -/
theorem failProb_le_third_of_ge {p p₀ : ℝ} (hp0 : 0 < p₀) (hp01 : p₀ ≤ 1)
    (hp : p₀ ≤ p) (hp1 : p ≤ 1) :
    Amplify.failProb p (Nat.ceil (2 / p₀)) ≤ 1 / 3 := by
  have hbase := failProb_ceil_two_div_le_third hp0 hp01
  have hmono : Amplify.failProb p (Nat.ceil (2 / p₀))
      ≤ Amplify.failProb p₀ (Nat.ceil (2 / p₀)) := by
    unfold Amplify.failProb
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  exact le_trans hmono hbase

/-- 任意正成功概率都可以重复到全失败概率 `≤ 1/3`（引用 `BQPClass.amplification_failProb`）。 -/
theorem exists_repetition_failProb_le_third {p : ℝ} (hp : 0 < p) :
    ∃ t : ℕ, Amplify.failProb p t ≤ 1 / 3 :=
  BQPClass.amplification_failProb hp

/-- 从单次下界 `p ≥ p₀ > 0` 得显式重复次数。 -/
theorem exists_repetition_of_lower {p p₀ : ℝ} (hp0 : 0 < p₀) (hp01 : p₀ ≤ 1)
    (hp : p₀ ≤ p) (hp1 : p ≤ 1) :
    ∃ t : ℕ, Amplify.failProb p t ≤ 1 / 3 :=
  ⟨Nat.ceil (2 / p₀), failProb_le_third_of_ge hp0 hp01 hp hp1⟩

/-- `φ(r)/(4r)` 的 `p ≤ 1` 界（`r > 0`）。 -/
theorem phi_div_four_mul_le_one {r : ℕ} (hr : 0 < r) :
    (r.totient : ℝ) / (4 * r) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have hle : (r.totient : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.totient_le r
  linarith

/-- **`φ(r)/(4r)` 的显式重复次数**：`t = ⌈8r/φ(r)⌉` 使
`(1 - φ(r)/(4r))^t ≤ 1/3`。 -/
theorem failProb_phi_div_explicit {r : ℕ} (hr : 0 < r) :
    Amplify.failProb ((r.totient : ℝ) / (4 * r))
        (Nat.ceil (8 * (r : ℝ) / (r.totient : ℝ))) ≤ 1 / 3 := by
  have hφ : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hp0 : (0 : ℝ) < (r.totient : ℝ) / (4 * r) := by positivity
  have hp1 : (r.totient : ℝ) / (4 * r) ≤ 1 := phi_div_four_mul_le_one hr
  have h2 : (2 : ℝ) / ((r.totient : ℝ) / (4 * r))
      = 8 * (r : ℝ) / (r.totient : ℝ) := by
    field_simp
    ring
  rw [← h2]
  exact failProb_ceil_two_div_le_third hp0 hp1

/-- **显式次数上界**：`⌈8r/φ(r)⌉ ≤ 8r`（用 `φ(r) ≥ 1`）。 -/
theorem ceil_eight_mul_div_totient_le {r : ℕ} (hr : 0 < r) :
    Nat.ceil (8 * (r : ℝ) / (r.totient : ℝ)) ≤ 8 * r := by
  have hφ1 : (1 : ℝ) ≤ (r.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hr)
  have hφpos : (0 : ℝ) < (r.totient : ℝ) := by linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hle : 8 * (r : ℝ) / (r.totient : ℝ) ≤ ((8 * r : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    have h1 : 8 * (r : ℝ) / (r.totient : ℝ) ≤ 8 * (r : ℝ) := by
      rw [div_le_iff₀ hφpos]
      nlinarith [hφ1, hrpos]
    linarith
  exact Nat.ceil_le.mpr hle

/-- **一次选择模型的显式放大界**：单次成功概率 `≥ φ(r)/(4r)` 的 Shor 一次选择模型
（`shorChoice`）重复 `⌈8r/φ(r)⌉` 次后，全失败概率 `≤ 1/3`，且重复次数 `≤ 8r`。 -/
theorem shor_choice_repeat_third {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    (r.totient : ℝ) / (4 * r) ≤ Shor.successProb (ShorAssembly.shorChoice n r) ∧
      Amplify.failProb (Shor.successProb (ShorAssembly.shorChoice n r))
        (Nat.ceil (8 * (r : ℝ) / (r.totient : ℝ))) ≤ 1 / 3 ∧
      Nat.ceil (8 * (r : ℝ) / (r.totient : ℝ)) ≤ 8 * r := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hφ : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hp0 : (0 : ℝ) < (r.totient : ℝ) / (4 * r) := by positivity
  have hp1 : (r.totient : ℝ) / (4 * r) ≤ 1 := phi_div_four_mul_le_one hr
  have hge := shor_choice_ge_phi (n := n) hr hn
  have hle1 : Shor.successProb (ShorAssembly.shorChoice n r) ≤ 1 :=
    ShorAssembly.successProb_le_one _
  have h2 : (2 : ℝ) / ((r.totient : ℝ) / (4 * r))
      = 8 * (r : ℝ) / (r.totient : ℝ) := by
    field_simp
    ring
  have hthird : Amplify.failProb (Shor.successProb (ShorAssembly.shorChoice n r))
      (Nat.ceil (8 * (r : ℝ) / (r.totient : ℝ))) ≤ 1 / 3 := by
    rw [← h2]
    exact failProb_le_third_of_ge hp0 hp1 hge hle1
  exact ⟨hge, hthird, ceil_eight_mul_div_totient_le hr⟩

/-- `φ(r)/(3π²r)` 的 `≤ 3π²r` 与 `≤ 1` 界。 -/
theorem phi_div_three_pi_sq_le_one {r : ℕ} (hr : 0 < r) :
    (r.totient : ℝ) / (3 * Real.pi ^ 2 * (r : ℝ)) ≤ 1 := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hle : ((r.totient : ℝ)) ≤ (r : ℝ) := by exact_mod_cast Nat.totient_le r
  have h3 : (1 : ℝ) ≤ 3 * Real.pi ^ 2 := by
    nlinarith [Real.pi_pos, Real.pi_gt_three]
  rw [div_le_one (by positivity)]
  nlinarith [hle, h3, hrR]

/-- **真实 Born 窗口质量的显式放大界**：`mass ≥ φ(r)/(3π²r)` 时，重复
`⌈6π²r/φ(r)⌉` 次使全失败概率 `≤ 1/3`，且次数 `≤ 96r`。 -/
theorem shor_mass_repeat_third {n N : ℕ} [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
        ≤ ShorEnd.mass n N a ∧
      Amplify.failProb (ShorEnd.mass n N a)
        (Nat.ceil (6 * Real.pi ^ 2 * (orderOf a : ℝ) / ((orderOf a).totient : ℝ)))
        ≤ 1 / 3 ∧
      Nat.ceil (6 * Real.pi ^ 2 * (orderOf a : ℝ) / ((orderOf a).totient : ℝ))
        ≤ 96 * orderOf a := by
  have hrR : (0 : ℝ) < (orderOf a : ℝ) := by exact_mod_cast hr
  have hφ : (0 : ℝ) < ((orderOf a).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hr
  have hp0 : (0 : ℝ) < ((orderOf a).totient : ℝ)
      / (3 * Real.pi ^ 2 * (orderOf a : ℝ)) := by positivity
  have hp1 := phi_div_three_pi_sq_le_one hr
  have hge := shor_mass_ge_phi (n := n) (N := N) a hr h2r2
  have hle1 := ShorEnd.mass_le_one (n := n) (N := N) a
  have h2 : (2 : ℝ) / (((orderOf a).totient : ℝ)
        / (3 * Real.pi ^ 2 * (orderOf a : ℝ)))
      = 6 * Real.pi ^ 2 * (orderOf a : ℝ) / ((orderOf a).totient : ℝ) := by
    field_simp
    ring
  have hthird : Amplify.failProb (ShorEnd.mass n N a)
      (Nat.ceil (6 * Real.pi ^ 2 * (orderOf a : ℝ) / ((orderOf a).totient : ℝ)))
      ≤ 1 / 3 := by
    rw [← h2]
    exact failProb_le_third_of_ge hp0 hp1 hge hle1
  have hπ : Real.pi ^ 2 ≤ 16 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hbound : Nat.ceil (6 * Real.pi ^ 2 * (orderOf a : ℝ)
      / ((orderOf a).totient : ℝ)) ≤ 96 * orderOf a := by
    apply Nat.ceil_le.mpr
    have hnonneg : (0 : ℝ) ≤ 6 * Real.pi ^ 2 * (orderOf a : ℝ) := by positivity
    have hφ1 : (1 : ℝ) ≤ ((orderOf a).totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr hr)
    have hdiv : 6 * Real.pi ^ 2 * (orderOf a : ℝ) / ((orderOf a).totient : ℝ)
        ≤ 6 * Real.pi ^ 2 * (orderOf a : ℝ) := by
      rw [div_le_iff₀ hφ]
      have := mul_le_mul_of_nonneg_left hφ1 hnonneg
      linarith
    have hnum : 6 * Real.pi ^ 2 * (orderOf a : ℝ) ≤ 96 * (orderOf a : ℝ) := by
      nlinarith [hπ, hrR]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  exact ⟨hge, hthird, hbound⟩

/-- **Shor 链概率下界总表**（`r = orderOf a`，标度 `2r² ≤ 2^n`）：
真实 Born 质量 `≥ φ(r)/(3π²r)`，一次选择成功概率 `≥ φ(r)/(4r)`，且 `shorChoice`
的任意 `t` 次重复全失败概率 `≤ (1-φ(r)/(4r))^t`。 -/
theorem shor_chain_lower_bounds {n N : ℕ} [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (4 * (orderOf a : ℝ))
        ≤ Shor.successProb (ShorAssembly.shorChoice n (orderOf a)) ∧
      ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
        ≤ ShorEnd.mass n N a ∧
      ∀ t : ℕ, Amplify.failProb
          (Shor.successProb (ShorAssembly.shorChoice n (orderOf a))) t
        ≤ (1 - (orderOf a).totient / (4 * orderOf a)) ^ t := by
  have h2r : 2 * orderOf a ≤ 2 ^ n := by
    have hrr : orderOf a ≤ orderOf a * orderOf a := by nlinarith [hr]
    omega
  exact ⟨shor_choice_ge_phi hr h2r, shor_mass_ge_phi (n := n) (N := N) a hr h2r2,
    fun t => (ShorAssembly.shor_success_with_repetition hr h2r t).2.1⟩

/-- **无条件（初等）多项式性结论**：由 `φ(r) ≥ 1` 得 `t ≤ 8r`；当 `r ≤ 2^n` 时
`t ≤ 8·2^n` 是输入长度 `n` 的指数，**不是**多项式。 -/
theorem amplification_phi_elementary {r n : ℕ} (hr : 0 < r) (hrn : r ≤ 2 ^ n) :
    ∃ t : ℕ, t ≤ 8 * 2 ^ n ∧
      Amplify.failProb ((r.totient : ℝ) / (4 * r)) t ≤ 1 / 3 :=
  ⟨Nat.ceil (8 * (r : ℝ) / (r.totient : ℝ)),
    le_trans (ceil_eight_mul_div_totient_le hr) (by omega),
    failProb_phi_div_explicit hr⟩

/-- 数论型假设（`φ(r)/r ≥ 1/(C·(|r|+1)^d)`，`|r|` 为二进制位长）：标准的
`φ(r)/r ≥ c/log log r` 型下界的一个显式多项式形式。 -/
def TotientRatioPolyBound (r C d : ℕ) : Prop :=
  (r : ℝ) ≤ (C : ℝ) * ((Nat.size r + 1 : ℕ) : ℝ) ^ d * (r.totient : ℝ)

/-- **条件多项式放大（关于 `r` 的位长）**：若 `φ(r) ≥ r/(C·(size r+1)^d)`，则
`t ≤ 8C·(size r+1)^d` 且 `t` 使全失败概率 `≤ 1/3`。 -/
theorem amplification_phi_poly_conditional {r C d : ℕ} (hr : 0 < r) (hC : 0 < C)
    (hphi : TotientRatioPolyBound r C d) :
    ∃ t : ℕ, t ≤ 8 * C * (Nat.size r + 1) ^ d ∧
      Amplify.failProb ((r.totient : ℝ) / (4 * r)) t ≤ 1 / 3 := by
  refine ⟨Nat.ceil (8 * (r : ℝ) / (r.totient : ℝ)), ?_, failProb_phi_div_explicit hr⟩
  have hφ : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hsize : (0 : ℝ) ≤ ((Nat.size r + 1 : ℕ) : ℝ) ^ d := by positivity
  have hle : 8 * (r : ℝ) / (r.totient : ℝ) ≤
      8 * (C : ℝ) * ((Nat.size r + 1 : ℕ) : ℝ) ^ d := by
    rw [div_le_iff₀ hφ]
    have hmul : (r : ℝ) ≤ (C : ℝ) * ((Nat.size r + 1 : ℕ) : ℝ) ^ d * (r.totient : ℝ) := hphi
    nlinarith [hmul, hφ, hCpos, hsize]
  have htarget : ((8 * C * (Nat.size r + 1) ^ d : ℕ) : ℝ)
      = 8 * (C : ℝ) * ((Nat.size r + 1 : ℕ) : ℝ) ^ d := by
    push_cast
    ring
  rw [← htarget] at hle
  exact Nat.ceil_le.mpr hle

/-- **条件多项式放大（关于输入长度 `n`）**：若 `r ≤ 2^n` 且
`φ(r) ≥ r/(C·(size r+1)^d)`，则重复次数 `t ≤ 8C·(n+2)^d`（关于 `n` 的多项式），
且全失败概率 `≤ 1/3`。 -/
theorem amplification_phi_poly_in_n {r C d n : ℕ} (hr : 0 < r) (hC : 0 < C)
    (hrn : r ≤ 2 ^ n) (hphi : TotientRatioPolyBound r C d) :
    ∃ t : ℕ, t ≤ 8 * C * (n + 2) ^ d ∧
      Amplify.failProb ((r.totient : ℝ) / (4 * r)) t ≤ 1 / 3 := by
  obtain ⟨t, ht, hthird⟩ := amplification_phi_poly_conditional hr hC hphi
  refine ⟨t, ?_, hthird⟩
  have hsize : Nat.size r ≤ n + 1 := by
    rw [Nat.size_le]
    calc r ≤ 2 ^ n := hrn
      _ < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
  have hpow : (Nat.size r + 1) ^ d ≤ (n + 2) ^ d :=
    Nat.pow_le_pow_left (by omega) d
  calc t ≤ 8 * C * (Nat.size r + 1) ^ d := ht
    _ ≤ 8 * C * (n + 2) ^ d := Nat.mul_le_mul_left _ hpow

/-! ## 第 3 级：Born 对齐（`bornAcceptA` = Shor 窗口质量） -/

/-- Shor 输入字长度：`n` 位 QFT 寄存器 + `Nat.size N` 位模寄存器，用全零符号补齐。
注意 `bornAcceptA` 的输入寄存器宽度是 `2*|w|`（每个 F4 符号占 2 位）。 -/
abbrev shorM (n N : ℕ) : ℕ := (List.replicate (n + Nat.size N) F4.zero).length

/-- `shorM` 的显式值。 -/
theorem shorM_eq (n N : ℕ) : shorM n N = n + Nat.size N := by
  simp [shorM]

/-- 接受区的大小：`|acceptSet m| = 2^m`（输出位为 1 的一半基态）。 -/
theorem card_acceptSet (m : ℕ) : (acceptSet m).card = 2 ^ m := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
    rw [Nat.pow_succ]; omega
  let f : Fin (2 ^ m) → Fin (2 ^ (m + 1)) :=
    fun z => ⟨2 ^ m + z.val, by rw [hpow]; omega⟩
  have hset : acceptSet m = Finset.univ.image f := by
    ext y
    simp only [acceptSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, true_and]
    constructor
    · intro hy
      refine ⟨⟨y.val - 2 ^ m, ?_⟩, ?_⟩
      · have hylt : y.val < 2 ^ m + 2 ^ m := by
          rw [← hpow]
          exact y.isLt
        omega
      · ext
        simp only [f, Fin.val_mk]
        omega
    · rintro ⟨z, hz⟩
      rw [← hz]
      simp only [f, Fin.val_mk]
      omega
  rw [hset, Finset.card_image_of_injective _ (fun z z' hz => by
    have hval := congrArg Fin.val hz
    simp only [f, Fin.val_mk] at hval
    exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]

/-- **Shor 联合态到接受区的单射**：`Fin (2^n) × ZMod N ↪ Fin (2^(2*shorM+1))`，
像落在接受区（最高输出位为 1）。 -/
theorem exists_shorAcceptEmbed (n N : ℕ) [NeZero N] :
    ∃ e : (Fin (2 ^ n) × ZMod N) ↪ Fin (2 ^ (2 * shorM n N + 1)),
      ∀ p, e p ∈ acceptSet (2 * shorM n N) := by
  classical
  have hm : shorM n N = n + Nat.size N := shorM_eq n N
  have hcard : Fintype.card (Fin (2 ^ n) × ZMod N)
      ≤ (acceptSet (2 * shorM n N)).card := by
    rw [card_acceptSet, hm, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    have hN : N < 2 ^ Nat.size N := Nat.lt_size_self N
    have hpow : 2 ^ (n + Nat.size N) = 2 ^ n * 2 ^ Nat.size N := Nat.pow_add _ _ _
    have hmul : 2 ^ n * N < 2 ^ n * 2 ^ Nat.size N :=
      Nat.mul_lt_mul_of_pos_left hN (pow_pos (by decide) n)
    have hle : 2 ^ (n + Nat.size N) ≤ 2 ^ (2 * (n + Nat.size N)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hcard
  exact ⟨e, fun p => he (Set.mem_range_self p)⟩

/-- 固定的 Shor 接受区单射。 -/
noncomputable def shorAcceptEmbed (n N : ℕ) [NeZero N] :
    (Fin (2 ^ n) × ZMod N) ↪ Fin (2 ^ (2 * shorM n N + 1)) :=
  (exists_shorAcceptEmbed n N).choose

/-- 固定单射的像落在接受区内。 -/
theorem shorAcceptEmbed_mem (n N : ℕ) [NeZero N] (p : Fin (2 ^ n) × ZMod N) :
    shorAcceptEmbed n N p ∈ acceptSet (2 * shorM n N) :=
  (exists_shorAcceptEmbed n N).choose_spec p

/-- 全零符号串的比特展开是全零。 -/
theorem toBits_replicate_zero (m : ℕ) :
    Mp.QChoice.toBits (List.replicate m F4.zero) = List.replicate (2 * m) false := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have h : List.replicate (m + 1) F4.zero = F4.zero :: List.replicate m F4.zero :=
        List.replicate_succ
      rw [h]
      have hbits : Mp.QChoice.toBits (F4.zero :: List.replicate m F4.zero)
          = false :: false :: Mp.QChoice.toBits (List.replicate m F4.zero) := by
        simp [Mp.QChoice.toBits, F4.zero]
      rw [hbits, ih]
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.replicate_succ,
        List.replicate_succ]

/-- 全零比特串的数值为 `0`。 -/
theorem bitsToNat_replicate_false : ∀ k : ℕ,
    QC.BQPAtm.bitsToNat (List.replicate k false) = 0
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ]
      show QC.BQPAtm.bitsToNat (false :: List.replicate k false) = 0
      simp only [QC.BQPAtm.bitsToNat, Bool.false_eq_true, if_false]
      rw [Nat.zero_add, bitsToNat_replicate_false k]

/-- 全零输入字对应的初态下标就是 `0`。 -/
theorem initIndexA_replicate_zero (m anc : ℕ) :
    initIndexA (List.replicate m F4.zero) anc
      = (0 : Fin (2 ^ (2 * (List.replicate m F4.zero).length + anc + 1))) := by
  apply Fin.ext
  simp only [initIndexA, Fin.val_mk]
  rw [toBits_replicate_zero, bitsToNat_replicate_false]
  simp

/-- **Shor 目标振幅函数**：在固定嵌入 `shorAcceptEmbed` 的像上为
`ψ3'`（仅当第一寄存器落在连分数窗口内），其余接受基态为 `0`。 -/
noncomputable def shorTarget (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (z : Fin (2 ^ (2 * shorM n N + 1))) : ℂ :=
  if h : ∃ p : Fin (2 ^ n) × ZMod N, shorAcceptEmbed n N p = z then
    let p := Classical.choose h
    if p.1.val ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a) then
      CircuitEnd.ψ3' n N a p
    else 0
  else 0

/-- `shorTarget` 在嵌入点上的取值。 -/
theorem shorTarget_embed (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (p : Fin (2 ^ n) × ZMod N) :
    shorTarget n N a (shorAcceptEmbed n N p) =
      if p.1.val ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a) then
        CircuitEnd.ψ3' n N a p
      else 0 := by
  unfold shorTarget
  have h : ∃ p' : Fin (2 ^ n) × ZMod N,
      shorAcceptEmbed n N p' = shorAcceptEmbed n N p := ⟨p, rfl⟩
  rw [dif_pos h]
  have hchoose : Classical.choose h = p :=
    (shorAcceptEmbed n N).injective (Classical.choose_spec h)
  rw [hchoose]

/-- `shorTarget` 在嵌入像之外为 `0`。 -/
theorem shorTarget_eq_zero_of_not_mem_range (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    {z : Fin (2 ^ (2 * shorM n N + 1))}
    (hz : z ∉ Set.range (shorAcceptEmbed n N)) : shorTarget n N a z = 0 := by
  unfold shorTarget
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact hz ⟨p, hp⟩

/-- **接受列对齐假设**：`InstrA` 电路 `C` 从全零输入出发，在全部接受基态上的
振幅列恰等于嵌入的 Shor 窗口目标态 `shorTarget`（即电路把 `ψ3'` 的窗口事件
实现到最高输出位上）。 -/
def BornWindowAligned (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (C : List (InstrA (2 * shorM n N + 1))) : Prop :=
  ∀ z ∈ acceptSet (2 * shorM n N),
    evalCircuitA (2 * shorM n N + 1) C z
        (initIndexA (List.replicate (n + Nat.size N) F4.zero) 0)
      = shorTarget n N a z

/-- **Born 对齐桥（核心引理）**：若电路 `C` 的接受列实现嵌入的 Shor 窗口目标态，
则 `C` 在全零输入字上的 Born 接受概率恰为 Shor 真实 Born 窗口质量
`ShorEnd.mass n N a`。

证明分五步：把 `bornAcceptA` 写成接受基态上的模平方和；用 `shorTarget` 在
接受区外为 `0` 把求和搬到全空间；再搬到嵌入像；在像上用 `shorTarget_embed`
化回 `ψ3'` 的窗口求和；最后由 `CircuitEnd.windowMass_eq_sum_fin` 与
`ShorEnd.mass_eq_windowMass` 收尾。 -/
theorem bornAcceptA_eq_mass_of_aligned (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (C : List (InstrA (2 * shorM n N + 1)))
    (hC : BornWindowAligned n N a C) :
    bornAcceptA (List.replicate (n + Nat.size N) F4.zero) 0 C = ShorEnd.mass n N a := by
  let m := shorM n N
  let e := shorAcceptEmbed n N
  let W := ShorBridge.cfWindow (2 ^ n) (orderOf a)
  have hinit : initIndexA (List.replicate (n + Nat.size N) F4.zero) 0
      = (0 : Fin (2 ^ (2 * m + 1))) := by
    simpa [m, shorM] using initIndexA_replicate_zero (n + Nat.size N) 0
  have hrange_subset : Set.range e ⊆ (acceptSet (2 * m) : Set (Fin (2 ^ (2 * m + 1)))) := by
    rintro z ⟨p, rfl⟩
    exact shorAcceptEmbed_mem n N p
  have hzero_out : ∀ z, z ∉ Set.range e → shorTarget n N a z = 0 :=
    fun z hz => shorTarget_eq_zero_of_not_mem_range n N a hz
  have h1 : bornAcceptA (List.replicate (n + Nat.size N) F4.zero) 0 C
      = ∑ z ∈ acceptSet (2 * m), Complex.normSq (shorTarget n N a z) := by
    unfold bornAcceptA
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hC z hz]
  have h2 : ∑ z ∈ acceptSet (2 * m), Complex.normSq (shorTarget n N a z)
      = ∑ z : Fin (2 ^ (2 * m + 1)), Complex.normSq (shorTarget n N a z) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hzr : z ∉ Set.range e := fun hmem => hz (hrange_subset hmem)
    rw [hzero_out z hzr, Complex.normSq_zero]
  have h3 : ∑ z : Fin (2 ^ (2 * m + 1)), Complex.normSq (shorTarget n N a z)
      = ∑ z ∈ Finset.univ.image e, Complex.normSq (shorTarget n N a z) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hzr : z ∉ Set.range e := by
      rintro ⟨p, rfl⟩
      exact hz (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    rw [hzero_out z hzr, Complex.normSq_zero]
  have h4 : ∑ z ∈ Finset.univ.image e, Complex.normSq (shorTarget n N a z)
      = ∑ p : Fin (2 ^ n) × ZMod N, Complex.normSq (shorTarget n N a (e p)) := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact e.injective hxy
  have h5 : ∑ p : Fin (2 ^ n) × ZMod N, Complex.normSq (shorTarget n N a (e p))
      = ∑ p : Fin (2 ^ n) × ZMod N,
          if p.1.val ∈ W then Complex.normSq (CircuitEnd.ψ3' n N a p) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [shorTarget_embed]
    split_ifs <;> simp
  have h6 : ∑ p : Fin (2 ^ n) × ZMod N,
        (if p.1.val ∈ W then Complex.normSq (CircuitEnd.ψ3' n N a p) else 0)
      = ShorEnd.mass n N a := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : Fin (2 ^ n),
        (∑ y : ZMod N,
            (if x.val ∈ W then Complex.normSq (CircuitEnd.ψ3' n N a (x, y)) else 0))
          = if x.val ∈ W then CircuitEnd.measProb n N (CircuitEnd.ψ3' n N a) x else 0 := by
      intro x
      by_cases hx : x.val ∈ W
      · simp [hx, CircuitEnd.measProb]
      · simp [hx]
    simp_rw [hinner]
    rw [← CircuitEnd.windowMass_eq_sum_fin]
    exact (ShorEnd.mass_eq_windowMass n N a).symm
  rw [h1, h2, h3, h4, h5, h6]

/-! ## 第 4 级：Shor 门级实现假设与均匀编译假设 -/

/-- **Shor 门级实现假设（强形式，逐实例）**：对每个 `(n,N,a)`，存在接受列对齐的
`InstrA` 电路 `C` 实现 Shor 窗口事件（`BornWindowAligned`）。由
`bornAcceptA_eq_mass_of_aligned` 立即得到其 Born 接受概率 = `ShorEnd.mass n N a`。 -/
structure ShorGateRealization where
  circuit : ∀ (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ),
      List (InstrA (2 * shorM n N + 1))
  aligned : ∀ (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ),
      BornWindowAligned n N a (circuit n N a)

/-- 逐实例 Shor 电路的 Born 接受概率等于 Shor 真实 Born 质量。 -/
theorem ShorGateRealization.bornAccept_eq_mass (R : ShorGateRealization)
    (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    bornAcceptA (List.replicate (n + Nat.size N) F4.zero) 0 (R.circuit n N a)
      = ShorEnd.mass n N a :=
  bornAcceptA_eq_mass_of_aligned n N a (R.circuit n N a) (R.aligned n N a)

/-- 逐实例 Shor 电路的 Born 接受概率满足 `φ(r)/(3π²r)` 下界（`r = orderOf a`）。 -/
theorem ShorGateRealization.bornAccept_ge_phi (R : ShorGateRealization)
    (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (hr : 0 < orderOf a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
      ≤ bornAcceptA (List.replicate (n + Nat.size N) F4.zero) 0 (R.circuit n N a) := by
  rw [R.bornAccept_eq_mass n N a]
  exact ShorEnd.mass_ge_phi_over_r n N a hr h2r2

/-! ## 第 5 级：gap 参数化类与条件桥 -/

/-- 规范 Shor 规模参数：`n = 2·|N| + 1`（`|N| = Nat.size N`）。 -/
def shorN (N : ℕ) : ℕ := 2 * Nat.size N + 1

/-- 模 `N` 单位群的元素阶不超过 `N`。 -/
theorem orderOf_le_N {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) : orderOf a ≤ N := by
  have h1 : orderOf a ≤ Fintype.card (ZMod N)ˣ := orderOf_le_card_univ
  have h2 : Fintype.card (ZMod N)ˣ = N.totient := ZMod.card_units_eq_totient N
  have h3 : N.totient ≤ N := Nat.totient_le N
  omega

/-- **规模条件**：`n = shorN N` 时 `2·r² ≤ 2^n`（因为 `r = orderOf a ≤ N < 2^{|N|}`）。 -/
theorem two_mul_sq_le_two_pow_shorN {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) :
    2 * (orderOf a * orderOf a) ≤ 2 ^ shorN N := by
  have hNpos : 0 < N := NeZero.pos N
  have hrN : orderOf a ≤ N := orderOf_le_N a
  have hNlt : N < 2 ^ Nat.size N := Nat.lt_size_self N
  have hpowpos : 0 < 2 ^ Nat.size N := pow_pos (by decide) _
  have hrr : orderOf a * orderOf a ≤ N * N := Nat.mul_le_mul hrN hrN
  have hsq : N * N < 2 ^ Nat.size N * 2 ^ Nat.size N := by
    have h1 : N * N < N * 2 ^ Nat.size N :=
      Nat.mul_lt_mul_of_pos_left hNlt hNpos
    have h2 : N * 2 ^ Nat.size N < 2 ^ Nat.size N * 2 ^ Nat.size N :=
      Nat.mul_lt_mul_of_pos_right hNlt hpowpos
    omega
  have h2 : 2 * (orderOf a * orderOf a) < 2 * (2 ^ Nat.size N * 2 ^ Nat.size N) := by
    have h1 : 2 * (orderOf a * orderOf a) ≤ 2 * (N * N) := Nat.mul_le_mul_left 2 hrr
    have h3 : 2 * (N * N) < 2 * (2 ^ Nat.size N * 2 ^ Nat.size N) :=
      Nat.mul_lt_mul_of_pos_left hsq (by decide)
    omega
  have hpow : 2 * (2 ^ Nat.size N * 2 ^ Nat.size N) = 2 ^ shorN N := by
    unfold shorN
    calc 2 * (2 ^ Nat.size N * 2 ^ Nat.size N)
        = 2 ^ 1 * (2 ^ Nat.size N * 2 ^ Nat.size N) := by norm_num
      _ = 2 ^ (1 + (Nat.size N + Nat.size N)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]
      _ = 2 ^ (2 * Nat.size N + 1) := by
            rw [show 1 + (Nat.size N + Nat.size N) = 2 * Nat.size N + 1 by omega]
  rw [← hpow]
  omega

/-- **gap-`p` 参数化的忠实 BQP 类**（`BQP_atm_gen` 的阈值推广）。 -/
def BQP_atm_gen_gap (p : ℝ) (L : Set (List F4)) : Prop :=
  ∃ (c : CompilerCodeG) (F : FamilyG c),
    PCompilesG c F ∧
      (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
        (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
      ∀ w : List F4, IsSymbolAligned w →
        (L w → p ≤ bornAcceptGen c F w) ∧
        (¬ L w → bornAcceptGen c F w ≤ 1 - p)

/-- **`BQP_atm_gen` 就是 gap-`2/3` 类**。 -/
theorem BQP_atm_gen_iff_gap_two_thirds {L : Set (List F4)} :
    BQP_atm_gen L ↔ BQP_atm_gen_gap (2 / 3) L := by
  constructor
  · rintro ⟨c, F, hcomp, hsize, hgap⟩
    refine ⟨c, F, hcomp, hsize, fun w hal => ?_⟩
    have h := hgap w hal
    refine ⟨h.1, fun hnot => ?_⟩
    have hle := h.2 hnot
    linarith
  · rintro ⟨c, F, hcomp, hsize, hgap⟩
    refine ⟨c, F, hcomp, hsize, fun w hal => ?_⟩
    have h := hgap w hal
    refine ⟨h.1, fun hnot => ?_⟩
    have hle := h.2 hnot
    linarith

/-- gap 类的单调性：gap `p` 蕴含 gap `q`（`q ≤ p`）。 -/
theorem BQP_atm_gen_gap_mono {p q : ℝ} (hqp : q ≤ p) {L : Set (List F4)}
    (h : BQP_atm_gen_gap p L) : BQP_atm_gen_gap q L := by
  obtain ⟨c, F, hcomp, hsize, hgap⟩ := h
  refine ⟨c, F, hcomp, hsize, fun w hal => ?_⟩
  have hw := hgap w hal
  exact ⟨fun hL => le_trans hqp (hw.1 hL),
    fun hnot => le_trans (hw.2 hnot) (by linarith)⟩

/-- **单侧逐点 gap 类**：正例接受概率 ≥ `p w`、反例 ≤ `1/3`（无需负例也达到 `1-p`）。
Shor 链只给正例下界，故这是与链匹配的接口。 -/
def BQP_atm_gen_lowerGap (p : List F4 → ℝ) (L : Set (List F4)) : Prop :=
  ∃ (c : CompilerCodeG) (F : FamilyG c),
    PCompilesG c F ∧
      (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
        (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
      (∀ w : List F4, IsSymbolAligned w → 0 < p w) ∧
      (∀ w : List F4, IsSymbolAligned w → L w → p w ≤ bornAcceptGen c F w) ∧
      (∀ w : List F4, IsSymbolAligned w → ¬ L w → bornAcceptGen c F w ≤ 1 / 3)

/-- **放大封装假设**：经典均匀编译器能对任意逐点正下界 `p` 的编译族 `(c,F)` 做
重复-多数放大，输出**另一个**编译族 `(c',F')`，其 Born 接受在正例上 `≥ 2/3`、
在反例上 `≤ 1/3`（即 `BQP_atm_gen` 的完整 gap）。

这是本文件**未构造**的部分：需要一台 `CompilerCodeG` 的经典编译器把
「重复 `t` 次 + 多数表决」的电路一致地写入编译族。`p` 允许依赖输入（Shor 链只给
`φ(r)/(4r)` 这样的逐实例下界；统一常数下界需要数论估计，见诚实边界）。 -/
def AmpWrapper : Prop :=
  ∀ (p : List F4 → ℝ) (L : Set (List F4)) (c : CompilerCodeG) (F : FamilyG c),
    PCompilesG c F →
    (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
      (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) →
    (∀ w : List F4, IsSymbolAligned w → 0 < p w) →
    (∀ w : List F4, IsSymbolAligned w → L w → p w ≤ bornAcceptGen c F w) →
    (∀ w : List F4, IsSymbolAligned w → ¬ L w → bornAcceptGen c F w ≤ 1 / 3) →
    ∃ (c' : CompilerCodeG) (F' : FamilyG c'),
      PCompilesG c' F' ∧
      (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
        (F' m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
      ∀ w : List F4, IsSymbolAligned w →
        (L w → (2 / 3 : ℝ) ≤ bornAcceptGen c' F' w) ∧
        (¬ L w → bornAcceptGen c' F' w ≤ (1 / 3 : ℝ))

/-- **无须放大的情形**：若逐点下界已经 `≥ 2/3`，则单侧 gap 直接给出 `BQP_atm_gen`。
这说明 `AmpWrapper` 的额外内容恰是「把小 gap 放大到 2/3」。 -/
theorem BQP_atm_gen_of_lowerGap_ge_two_thirds {p : List F4 → ℝ} {L : Set (List F4)}
    (hge : ∀ w : List F4, IsSymbolAligned w → (2 / 3 : ℝ) ≤ p w)
    (hgap : BQP_atm_gen_lowerGap p L) : BQP_atm_gen L := by
  obtain ⟨c, F, hcomp, hsize, _hp0, hpos, hneg⟩ := hgap
  refine ⟨c, F, hcomp, hsize, fun w hal => ?_⟩
  exact ⟨fun hL => le_trans (hge w hal) (hpos w hal hL), fun hnot => hneg w hal hnot⟩

/-! ### 均匀编译假设与条件桥 -/

/-- **均匀编译假设（相对逐实例 Shor 门级实现 `R`）**：存在一个通用编译码 `c` 与编译族 `F`，使

* `PCompilesG c F` 且 `F` 具有多项式长度界；
* **Born 转移**：在编码输入 `encN N` 上，`F` 的接受概率至少达到逐实例 Shor 电路
  `R.circuit (shorN N) N a` 的 Born 接受概率（由 `ShorGateRealization.bornAccept_eq_mass`
  即 `≥ ShorEnd.mass (shorN N) N a`），对每个好样本 `a`；`shorN N = 2·|N|+1` 自动满足
  标度条件 `2r² ≤ 2^{shorN N}`（`two_mul_sq_le_two_pow_shorN`）；
* **正例正接受**：每个有非平凡因子的 `N`，`encN N` 上接受概率严格为正
  （覆盖 `N = 4, 9` 等无 `GoodSample` 的正例；Shor 链不提供它们的下界）；
* **可靠性**（Shor 链不提供，必须显式假设）：所有非 `factorLang` 的对齐输入接受 ≤ 1/3。 -/
structure UniformCompiler (R : ShorGateRealization) where
  c : CompilerCodeG
  F : FamilyG c
  hcomp : PCompilesG c F
  hsize : ∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
      (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg
  hrealize : ∀ (N : ℕ) [NeZero N] (a : (ZMod N)ˣ),
      ShorOrder2.GoodSample a →
      bornAcceptA (List.replicate (shorN N + Nat.size N) F4.zero) 0
          (R.circuit (shorN N) N a)
        ≤ bornAcceptGen c F (encN N)
  hpos : ∀ N : ℕ, ShorEnd.HasNontrivialFactor N →
      0 < bornAcceptGen c F (encN N)
  hsound : ∀ w : List F4, IsSymbolAligned w → w ∉ factorLang →
      bornAcceptGen c F w ≤ 1 / 3

/-- 均匀编译族在编码输入上的 Born 接受 ≥ Shor 真实 Born 窗口质量（规范规模 `shorN N`）。 -/
theorem UniformCompiler.mass_le_shorN {R : ShorGateRealization} (hU : UniformCompiler R)
    (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (hgood : ShorOrder2.GoodSample a) :
    ShorEnd.mass (shorN N) N a ≤ bornAcceptGen hU.c hU.F (encN N) := by
  rw [← R.bornAccept_eq_mass (shorN N) N a]
  exact hU.hrealize N a hgood

/-- **半素数情形的 Shor 下界转移**：`N = p·q`（不同奇素数）时，由 Shor 链的
`exists_goodSample` + `mass_ge_phi_over_r` 与 `UniformCompiler.hrealize`，存在好样本 `a`
使编码输入上的 Born 接受概率 `≥ φ(r)/(3π²r)`。 -/
theorem uniformCompiler_semiprime_lower {R : ShorGateRealization} (hU : UniformCompiler R)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q)
    [NeZero (p * q)] :
    ∃ a : (ZMod (p * q))ˣ, ShorOrder2.GoodSample a ∧
      ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
        ≤ bornAcceptGen hU.c hU.F (encN (p * q)) := by
  obtain ⟨a, hgood⟩ := ShorEnd.exists_goodSample hp hq hpq hp2 hq2
  have hscale : 2 * (orderOf a * orderOf a) ≤ 2 ^ shorN (p * q) :=
    two_mul_sq_le_two_pow_shorN a
  have hmass := ShorEnd.mass_ge_phi_over_r (shorN (p * q)) (p * q) a
    (ShorOrder2.orderOf_pos a) hscale
  exact ⟨a, hgood, le_trans hmass (hU.mass_le_shorN (p * q) a hgood)⟩

/-- 由 `UniformCompiler` 读出的逐点正下界函数：正例取接受概率的一半，反例取 `1/3`。 -/
noncomputable def shorPosLower {R : ShorGateRealization} (hU : UniformCompiler R)
    (w : List F4) : ℝ :=
  if factorLang w then bornAcceptGen hU.c hU.F w / 2 else 1 / 3

/-- `UniformCompiler` 导出的单侧 gap 三要素：正下界严格正、正例下界、反例 ≤ 1/3。 -/
theorem uniformCompiler_lowerGap_components {R : ShorGateRealization}
    (hU : UniformCompiler R) :
    (∀ w : List F4, IsSymbolAligned w → 0 < shorPosLower hU w) ∧
      (∀ w : List F4, IsSymbolAligned w → factorLang w →
        shorPosLower hU w ≤ bornAcceptGen hU.c hU.F w) ∧
      (∀ w : List F4, IsSymbolAligned w → ¬ factorLang w →
        bornAcceptGen hU.c hU.F w ≤ 1 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w _hal
    by_cases hw : factorLang w
    · rw [shorPosLower, if_pos hw]
      obtain ⟨N, rfl, _h1, hfac⟩ := hw
      have hposN := hU.hpos N hfac
      linarith
    · rw [shorPosLower, if_neg hw]
      norm_num
  · intro w _hal hw
    rw [shorPosLower, if_pos hw]
    obtain ⟨N, rfl, _h1, hfac⟩ := hw
    have hposN := hU.hpos N hfac
    linarith
  · intro w hal hw
    exact hU.hsound w hal hw

/-- **由均匀编译假设得到单侧 gap 类**。 -/
theorem uniformCompiler_lowerGap {R : ShorGateRealization} (hU : UniformCompiler R) :
    BQP_atm_gen_lowerGap (shorPosLower hU) factorLang := by
  obtain ⟨hpos, hle, hneg⟩ := uniformCompiler_lowerGap_components hU
  exact ⟨hU.c, hU.F, hU.hcomp, hU.hsize, hpos, hle, hneg⟩

/-- **条件桥（主定理）**：若

* `R : ShorGateRealization`：逐实例 `InstrA` 电路实现 Shor 窗口事件（Born 对齐）；
* `hU : UniformCompiler R`：存在一个均匀编译族，其 Born 接受在编码输入上至少达到
  逐实例 Shor 电路的接受概率、正例接受为正、反例接受 ≤ 1/3；
* `hA : AmpWrapper`：均匀编译器能把逐点正 gap 的编译族放大为另一个 2/3–1/3 gap
  的编译族；

则 **`factorLang ∈ BQP_atm_gen`**。 -/
theorem factorLang_mem_BQP_atm_gen (R : ShorGateRealization) (hU : UniformCompiler R)
    (hA : AmpWrapper) : BQP_atm_gen factorLang := by
  obtain ⟨hpos, hle, hneg⟩ := uniformCompiler_lowerGap_components hU
  obtain ⟨c', F', hcomp', hsize', hgap'⟩ :=
    hA (shorPosLower hU) factorLang hU.c hU.F hU.hcomp hU.hsize hpos hle hneg
  exact ⟨c', F', hcomp', hsize', hgap'⟩

/-- **条件桥的“无放大”特例**：若 `UniformCompiler` 的逐点下界本身满足 `p ≥ 2/3`，
则无需 `AmpWrapper` 直接得 `BQP_atm_gen factorLang`。 -/
theorem factorLang_mem_BQP_atm_gen_of_ge_two_thirds (R : ShorGateRealization)
    (hU : UniformCompiler R)
    (hge : ∀ w : List F4, IsSymbolAligned w → (2 / 3 : ℝ) ≤ shorPosLower hU w) :
    BQP_atm_gen factorLang :=
  BQP_atm_gen_of_lowerGap_ge_two_thirds hge (uniformCompiler_lowerGap hU)

/-! ## 第 6 级（部分）：QFT 门级编译到 `InstrA` 的可行片段

`QC/QFTCompile.lean` 的 `QOp` 有 5 种构造：`identity`、`hadamardTop`、`ctrlPhase`、
`lift`、`bitRev`。其中：

* `hadamardTop`：直接是最高位的 `H`（本节 `hadamardTop_realized`）；
* `bitRev`：按 `QC/SwapDecomp.lean` 的 `revPairs` 分解为 `InstrA` 的 SWAP 链
  （本节 `evalCircuitA_bitRevInstr` / `bitRev_realized`）；
* `identity`：空电路；
* `lift`：把低 `n` 位的实现按位置嵌入到 `n+1` 位（结构上直接，未在本文展开）；
* `ctrlPhase`：相位为 `exp(iπ/2^k)`。`QGateA = {H,X,Z,T,CNOT,SWAP,TOFFOLI}` 中只有
  `T = e^{iπ/4}`（`k = 2`）与 `Z`（`k = 1`）；`k ≥ 3` 需要 `e^{iπ/8}` 等非 Clifford+T
  相位（本文件不声称它们可由 `QGateA` 精确实现）。因此**完整 QFT 编译到 `InstrA`
  未完成**，卡点就是任意角度受控相位门的门集实现（见诚实边界）。 -/

/-- **`hadamardTop` 的门级实现**：最高位上的 `H` 门。 -/
theorem hadamardTop_realized (m : ℕ) :
    evalInstrA (m + 1) (InstrA.gate .H (topPos m) (topPos m) (topPos m))
      = QFTCompile.eval (m + 1) (QFTCompile.QOp.hadamardTop m) := by
  simp only [evalInstrA, evalInstr, singleMat, singleAt_succ, topPos, swapMat_self,
    Matrix.one_mul, Matrix.mul_one, QFTCompile.eval, QFTGates.stepH, topGate,
    QFTCompile.nextEquiv, QFTGates.eStep, QFTGates.two_mul_pow, QFTGates.H2]

/-- 把 `SwapDecomp.revPairs n` 的反序对列表翻译为 `InstrA` 的 SWAP 链。 -/
def bitRevInstr (n : ℕ) : List (InstrA n) :=
  (SwapDecomp.revPairs n).map (fun p : Fin n × Fin n =>
    InstrA.gate .SWAP p.1 p.2 p.2)

/-- **SWAP 链的求值**：`bitRevInstr n` 的矩阵正是 `SwapDecomp.revMat n`（即 `n` 位比特反序）。 -/
theorem evalCircuitA_bitRevInstr (n : ℕ) :
    evalCircuitA n (bitRevInstr n) = QFTGates.revMat n := by
  have h : ∀ l : List (Fin n × Fin n),
      evalCircuitA n (l.map (fun p : Fin n × Fin n =>
          InstrA.gate .SWAP p.1 p.2 p.2))
        = SwapDecomp.swapProd n l := by
    intro l
    induction l with
    | nil => simp [evalCircuitA, SwapDecomp.swapProd, SwapDecomp.swapFold]
    | cons p rest ih =>
        simp only [List.map_cons, evalCircuitA_cons]
        have hg : evalInstrA n (InstrA.gate .SWAP p.1 p.2 p.2)
            = SwapDecomp.swapMat n p.1 p.2 := rfl
        rw [hg, ih]
        have hcons : SwapDecomp.swapProd n (p :: rest)
            = SwapDecomp.swapMat n p.1 p.2 * SwapDecomp.swapProd n rest := by
          calc SwapDecomp.swapProd n (p :: rest)
              = SwapDecomp.swapFold n rest (1 * SwapDecomp.swapMat n p.1 p.2) := rfl
            _ = SwapDecomp.swapFold n rest (SwapDecomp.swapMat n p.1 p.2) := by
                  rw [Matrix.one_mul]
            _ = SwapDecomp.swapMat n p.1 p.2 * SwapDecomp.swapProd n rest :=
                  SwapDecomp.swapFold_mul n rest (SwapDecomp.swapMat n p.1 p.2)
        rw [hcons]
  rw [bitRevInstr, h]
  exact (SwapDecomp.revMat_eq_swapProd n).symm

/-- **`bitRev` 的门级实现**：`QFTCompile` 的 `bitRev m` 由 `(m+1)` 位 SWAP 链实现。 -/
theorem bitRev_realized (m : ℕ) :
    evalCircuitA (m + 1) (bitRevInstr (m + 1))
      = QFTCompile.eval (m + 1) (QFTCompile.QOp.bitRev m) := by
  rw [evalCircuitA_bitRevInstr]
  simp [QFTCompile.eval]

end

end ShorBQP
end QC

/-! ## 公理审计（`#print axioms`） -/

#print axioms QC.ShorBQP.encN_injective
#print axioms QC.ShorBQP.decN_encN
#print axioms QC.ShorBQP.factorLang_encN
#print axioms QC.ShorBQP.shor_mass_ge_phi
#print axioms QC.ShorBQP.shor_choice_ge_phi
#print axioms QC.ShorBQP.exists_shor_choice_ge_phi
#print axioms QC.ShorBQP.shor_choice_repeat_bound
#print axioms QC.ShorBQP.shor_chain_lower_bounds
#print axioms QC.ShorBQP.shor_end_to_end_mass_factor
#print axioms QC.ShorBQP.exists_choice_with_repeat_of_shor
#print axioms QC.ShorBQP.factorInBQP_shor_end_to_end_phi
#print axioms QC.ShorBQP.failProb_ceil_two_div_le_third
#print axioms QC.ShorBQP.failProb_phi_div_explicit
#print axioms QC.ShorBQP.shor_choice_repeat_third
#print axioms QC.ShorBQP.shor_mass_repeat_third
#print axioms QC.ShorBQP.amplification_phi_elementary
#print axioms QC.ShorBQP.amplification_phi_poly_conditional
#print axioms QC.ShorBQP.amplification_phi_poly_in_n
#print axioms QC.ShorBQP.card_acceptSet
#print axioms QC.ShorBQP.bornAcceptA_eq_mass_of_aligned
#print axioms QC.ShorBQP.ShorGateRealization.bornAccept_eq_mass
#print axioms QC.ShorBQP.ShorGateRealization.bornAccept_ge_phi
#print axioms QC.ShorBQP.orderOf_le_N
#print axioms QC.ShorBQP.two_mul_sq_le_two_pow_shorN
#print axioms QC.ShorBQP.BQP_atm_gen_iff_gap_two_thirds
#print axioms QC.ShorBQP.BQP_atm_gen_gap_mono
#print axioms QC.ShorBQP.BQP_atm_gen_of_lowerGap_ge_two_thirds
#print axioms QC.ShorBQP.UniformCompiler.mass_le_shorN
#print axioms QC.ShorBQP.uniformCompiler_semiprime_lower
#print axioms QC.ShorBQP.uniformCompiler_lowerGap_components
#print axioms QC.ShorBQP.uniformCompiler_lowerGap
#print axioms QC.ShorBQP.factorLang_mem_BQP_atm_gen
#print axioms QC.ShorBQP.factorLang_mem_BQP_atm_gen_of_ge_two_thirds
#print axioms QC.ShorBQP.hadamardTop_realized
#print axioms QC.ShorBQP.evalCircuitA_bitRevInstr
#print axioms QC.ShorBQP.bitRev_realized
