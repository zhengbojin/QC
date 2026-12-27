/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BPPAtm
import QC.BQPAtmGen
import Mathlib.Tactic

/-!
# QC.BPPBQP：P/BPP ⊆ BQP（Ring 1：pairWord 检查器编译器；Ring 2：可逆经典电路 → BQP）

本文件只新建 `QC/BPPBQP.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无 `sorry`/`admit`/自造 axiom/`native_decide`。内容在 namespace `QC.BPPBQP`。

## 0. 路线图位置与结论速览

路线图第 3 项：推进 **P/BPP ⊆ BQP**。本文件完成：

* **Ring 1（无条件 `P_localFin_atm ⊆ BPP_atm_uni`）**：`pairCheckCompiler` 已无条件构造并机检
  （解析器 + `T` 模拟器写在同一台 `ClassicalLocTM` `pairMachine T e` 内）。
  由此无条件得到：
  * `P_localFin_atm_subset_BPP_atm_uni : ∀ L, P_localFin_atm L → BPP_atm_uni L`
  * `P_localFin_atm_subset_BPP_atm_prob : P_localFin_atm L → BPP_atm_prob L`
  * 条件版有效 BPP：`P_localFin_atm_subset_BPP_atm_prob_eff_of_bridge`
    （桥接假设：模型内所有 `InP_LocalFin` 谓词 Lean-可计算）。
* **Ring 2（语义级；无条件）**：可逆经典电路族框架已机检：
  * `RevClassicalOf`（`CNOT`/`TOFFOLI` + 均匀编译 `PCompilesG` + 多项式大小界）；
  * `revAccept_bornAccept`（**Born 概率恒 0/1**：接受概率 = 经典置换输出位的指示函数）；
  * `RevClassical`（带均匀编译码的语义语言类）；
  * `RevClassical_subset_BQP_atm_gen : RevClassical L → BQP_atm_gen L`（无条件）；
  * 条件形式 `P_localFin_atm_subset_BQP_atm_gen_of_rev_compiler`：
    若每个 `P_localFin_atm` 语言都有可逆经典族实现，则 `P_localFin_atm ⊆ BQP_atm_gen`。
    **任意 TM 的多项式可逆编译（Bennett 模拟）本文件未形式化**，故此包含是条件形式。
* **Ring 3（诚实边界）**：见 §3；未做标准 BPP 随机串版、误差放大、Shor、经典 `{0,1}*` 桥，
  且不包含非有效 CBTM 的 `P_atm`。

## 1. Ring 1 的构造（实现细节）

给定 `InP_LocalFin Lb`，经 `QC.LocP.FinAlphabet.InP_LocalFin_to_InP_Classical` 取得经典
判定机 `T : ClassicalLocTM`（字母表 `Fin T.k`、状态 `Fin T.m`）与编码 `e : CInit T`、
接受状态集 `acc`、多项式 `poly`。构造检查器 `C = pairMachine T e`：

* **字母表** `Fin T.k × Fin 2`：两个标签 `0=tagPlain`、`1=tagBase`；`encSym`/`symOrig`/`symTag`
  打包与解包。输入 `x` 的 `cEncode` 符号天然是 `(T 符号, 0)`；`T` 的 `e.bitFalse`/`e.bitTrue`/
  `e.endSym` 直接作为 `C` 的位与终止符（`pairInit`）。
* **状态**（`Fin (9 + T.m)`）：`stStart/ stScan/ stCheckP1/ stAtBase/ stScanEnd/ stLeftTrue/
  stErase/ stFindBase/ stReject`，以及偏移 9 的 `stT q`（`q : Fin T.m`）。初始状态为 0。
* **解析阶段**（不计数、不用工作区，O(N) 步；对任意输入都多项式时间停机）：
  1. 从 0 向右找第一个非 `false` 单元；先遇 `endSym` 则拒绝。设其位置为 `p`；
     对 `pairWord w v`，`p = 2|w|`（`firstTrue_pairWord`）。
  2. 校验 `x[p+1] = false`（`pairWord_getD_succ_p`）与 `x[p+2] ≠ endSym`；令 `base = p+2`，
     在 `base` 加 `tagBase`（保留原符号）。`base` 是 `T` 带位置 0，也是左移钳制点。
  3. 向右扫描至 `endSym`（位置 `N = |x|`），再向左找第一个 `true`（即 `pairWord` 的
     第二个分隔符）；设其位置为 `s`。在 `s` 写 `T.endSym`（保留标签）。
     对 `pairWord w v`，`s = 4|w|+2`，`base = 2|w|+2`，`s - base = 2|w| = |toBits w|`
     （`lastTrue_pairWord`、`uOf_pairWord`）。找到 `true` 前若先遇 `tagBase`（即无 `true`
     落在 `[base,N)`），拒绝。
  4. 从 `s+1` 向右到 `endSym`（含）全改写为 `T.bitFalse`；再向左找 `tagBase` 定位 `base`。
  5. 进入 `stT T.q0` 于 `base`，此时带（自 `base` 起）恰为 `cEncode T e u`，其中
     `u = (x.drop base).take (s-base) = uOf x base s`；对 `pairWord w v`，`u = toBits w`。
  6. `T` 状态直接按 `T.delta` 模拟；读 `tagBase` 时左移改为原地（对应 `T` 在位置 0 的左移
     钳制）；`T` 停机则 `C` 停机。
* **停机/接受**：`C` 的接受状态集 `pairAccStates T acc = acc.image (fun v => 9 + v)`；
  拒绝汇与 9 个解析状态均非接受。`pairLang T e d C0 acc` 用 `(5+C0)(N+1)^(d+1)` 处的
  运行状态定义 `C` 接受的语言。

**关键机检引理**：
* 单步：`cStepFn_start_false/true/end`、`cStepFn_scan_*`、`cStepFn_checkP1_*`、
  `cStepFn_atBase_*`、`cStepFn_scanEnd_*`、`cStepFn_leftTrue_*`、`cStepFn_erase_*`、
  `cStepFn_findBase_*`、`delta_T`（`tagBase` 处左移改原地）。
* 运行：`run_no_true`（无 `true` 拒绝，N+1 步）、`run_checkP1_reject`、
  `run_atBase_end_reject`、`run_parser_to_leftTrue`（N+1 步到 `leftTrue`）、
  `run_leftTrue_reject/found`、`run_erase`、`run_findBase`、`run_parser_pair`
  （`pairWord` 形状恰好 `4N+1-2s-p` 步到模拟起点）、`run_parser_reject_after_left`。
* 停机界：`pairMachine_halts_bound` 对**任意** `x : List Bool`，
  在 `≤ (5+C0)(N+1)^(d+1)` 步内停机（解析 ≤ `4N+1`，模拟由 `T` 的 `poly` 界控制，
  `|u| ≤ N`）；进而 `timeBoundedFrom_of_halting_at` 给出 `CTimeBoundedFrom`。
* 模拟：`SimRel`、`simStep_sim`、`simStep_halting`、`simRun`、`simRun_halting`；
  `tapeErase_shift` 把 `tapeErase` 在 `[base,∞)` 上的段识别为 `cEncode T e u` 的平移。
* 语义：`pairLang_inP_Classical`、`mem_pairAccStates`、`pairLang_pairWord_iff`。
* 编译器：`pairCheckCompiler`；Ring 1 三个主定理见 §4。

技术说明：为消除 `QC.Decision.Word`（`def := List Bool`）在 `rw`/类型类搜索中的半可约摩擦，
本文件用 `set_option allowUnsafeReducibility true` 与 `attribute [local reducible] QC.Decision.Word`
（与 `QC/LocPEquality.lean` 相同做法；仅改可约性标记，不引入公理）。`pairMachine` 用
`noncomputable abbrev`，使 `(pairMachine T e).k` 与 `T.k * 2` 在归约层面一致。

## 2. Ring 2：可逆经典电路族 → `BQP_atm_gen`

* `RevClassicalOf c F`：`PCompilesG c F`（`CompilerCodeG` 显式均匀编译）、多项式大小界、
  且 `F m` 的逆序 `(F m).reverse` 只含 `IsRevInstr`（`CNOT`/`TOFFOLI`）。
* `revAccept c F w`：初态基向量 `initIndexA w (c.anc (2|w|))` 在置换
  `permOfPhys ... ((F (2|w|)).reverse)` 下落入输出位为 1 的区域。
* `revAccept_bornAccept`：`bornAcceptA w (c.anc (2|w|)) (F (2|w|)) = if revAccept c F w then 1 else 0`。
  证明：`evalCircuitA_reverse_eq_permMatrix` 把全可逆电路矩阵化为置换矩阵，
  再用 `bornAcceptA_eq_perm`（基向量 → 基向量，输出位检验）。
* `RevClassical L`：存在 `c,F` 满足 `RevClassicalOf` 且在符号对齐域上 `L w ↔ revAccept c F w`。
* `RevClassical_subset_BQP_atm_gen`：`RevClassical L → BQP_atm_gen L`（gap = 1/0）。
* `P_localFin_atm_subset_BQP_atm_gen_of_rev_compiler`：给定
  `∀ L, P_localFin_atm L → RevClassical L`，则 `P_localFin_atm ⊆ BQP_atm_gen`。

## 3. 诚实边界（必读）

1. **只做 `P_localFin_atm`/`BPP_atm_uni`/`BPP_atm_prob`**：不含 CBTM 非有效类 `Mp.IsP_atm`；
   `P_localFin_atm ⊆ BPP_atm_uni` 的语言域是 `List F4` 对齐域，`C` 在 `pairWord` 的所有 `w`
   （对齐与否）上满足 `C (pairWord w v) ↔ Lb (toBits w)`；`P_localFin_atm` 本身只在
   `IsSymbolAligned` 上要求 `L w ↔ Lb (toBits w)`。
2. **`pairWord` 编码口径**：`BPP_atm_uni` 的随机串 `v` 是一元编码（`pairWord` 尾部 `false^(v+1)`），
   check 的时间界是编码输入长度 `4|w|+v+5` 的多项式；`v` 均匀于 `Fin (2^|w|)`。因此该包含是
   本框架 `BPP_atm_uni` 的无条件包含，不是标准 BPP 的逐字翻译；`BPP_atm` 等随机串版与
   标准 BPP 的关系、误差放大、经典 `{0,1}*` 桥均未在本文证明。
3. **有效版 `BPP_atm_prob_eff` 只是条件形式**：`pairLang` 的 `T.delta` 是任意 Lean 函数
   （`ClassicalLocTM` 不携带 `Computable` 数据），故 `ComputablePred (pairLang ...)` 未证；
   仅给出 `P_localFin_atm_subset_BPP_atm_prob_eff_of_bridge`，假设模型内所有 `InP_LocalFin`
   谓词都 Lean-可计算（`BPP_atm_prob_eq_eff_of_bridge`）。
4. **Ring 2 是语义级，且门集限于 `CNOT`/`TOFFOLI`**：复用 `BQPAtmAnc.IsRevInstr`；`X`、`SWAP`
   未纳入（`X` 的置换矩阵语义未在本文补）；不声称覆盖 `{X,CNOT,TOFFOLI}` 全部门集。
   `RevClassical` 不要求电路由某个 `P_localFin` 检查器编译而来，只要求存在 `CompilerCodeG`
   与 `PCompilesG`；**没有**把任意 `ClassicalLocTM`/`pairMachine` 均匀编译为可逆电路的
   Bennett 模拟，因此 `P_localFin_atm ⊆ BQP_atm_gen` 是条件形式，不是无条件定理。
5. **未做 BPP → BQP / 误差放大**：随机性、重复测量、gap 放大、BQP 的误差放大均未形式化；
   本文件也不涉及 Shor 算法、QFT、量子相位估计或任何具体量子算法的正确性。
6. **未做经典 `{0,1}*` 编码忠实性**：仍在 ATM 字母表 / `List F4` 对齐域 / `pairWord` 编码内；
   `BQP_atm_gen` 是既有类，本文件不重新定义它。
7. **非退化性/分离**不在本文件证明；`BQP_atm_gen` 已有的 `BQP_atm_gen_ne_top` 等未重复。
8. **构造口径**：`pairMachine` 的解析器对任意输入都停机（含畸形输入），但只在
   `pairWord w v` 上断言 `C (pairWord w v) ↔ Lb (toBits w)`；畸形输入上的接受行为由
   `pairLang` 自身定义，`pairLang_inP_Classical` 证明 `InP_Classical (pairLang ...)` 对所有输入成立。
9. 无 `sorry`/`admit`/自造 axiom/`native_decide`；文末 `#print axioms` 显示主定理只依赖
   `propext`、`Classical.choice`、`Quot.sound`。

## 4. 定理一览

* Ring 1 定义/构造：`tagPlain`、`tagBase`、`encSym`、`symOrig`、`symTag`、`pairMachine`、
  `pairInit`、`encTape`、`tapeBase`、`tapeSep`、`tapeAfter`、`tapeErase`、`uOf`、
  `pairAccStates`、`pairLang`。
* Ring 1 位置：`firstTrue`/`lastTrue` 及其 `*_iff`、`firstTrue_pairWord`、`lastTrue_pairWord`、
  `pairWord_getD_succ_p`、`pairWord_getD_bits`、`uOf_pairWord`。
* Ring 1 运行/停机：`run_no_true`、`run_checkP1_reject`、`run_atBase_end_reject`、
  `run_parser_to_leftTrue`、`run_leftTrue_false/reject/found`、`run_erase`、`run_findBase`、
  `run_parser_pair`、`run_parser_reject_after_left`、`pairMachine_halts_bound`、
  `pairLang_halting`、`pairLang_timeBounded`、`cRunSteps_le_of_halting`、
  `timeBoundedFrom_of_halting_at`。
* Ring 1 模拟/语义：`SimRel`、`tapeErase_shift`、`simStep_sim`、`simStep_halting`、`simRun`、
  `simRun_halting`、`simRel_init`、`pairLang_inP_Classical`、`pairLang_pairWord_iff`。
* Ring 1 主定理：`pairCheckCompiler`、`P_localFin_atm_subset_BPP_atm_uni`、
  `P_localFin_atm_subset_BPP_atm_prob`、`P_localFin_atm_subset_BPP_atm_prob_eff_of_bridge`。
* Ring 2：`RevClassicalOf`、`revAccept`、`revAccept_bornAccept`、`RevClassical`、
  `RevClassical_subset_BQP_atm_gen`、`P_localFin_atm_subset_BQP_atm_gen_of_rev_compiler`。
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

set_option allowUnsafeReducibility true
attribute [local reducible] QC.Decision.Word

namespace QC.BPPBQP

open Mp Mp.QChoice QC QC.LocP QC.BQPAtmFixed QC.BPPAtm QC.BQPAtm QC.BQPAtmAnc
  QC.BQPAtmGen
open scoped BigOperators Classical

/-! ## 第 1 级：符号编码与 `pairMachine` -/

/-- 标签 `0`：普通单元。 -/
def tagPlain : Fin 2 := ⟨0, by decide⟩

/-- 标签 `1`：`T` 的带位置 0（`base`）标记，兼作左移钳制标记。 -/
def tagBase : Fin 2 := ⟨1, by decide⟩

/-- 把 `T` 的字母 `a` 与标签 `t` 打包为 `C` 的字母：`a * 2 + t`。 -/
def encSym (T : ClassicalLocTM) (a : Fin T.k) (t : Fin 2) : Fin (T.k * 2) :=
  ⟨a.val * 2 + t.val, by have := a.isLt; have := t.isLt; omega⟩

/-- `C` 字母的原符号分量（`T` 的字母）。 -/
def symOrig (T : ClassicalLocTM) (s : Fin (T.k * 2)) : Fin T.k :=
  ⟨s.val / 2, by have := s.isLt; omega⟩

/-- `C` 字母的标签分量。 -/
def symTag (T : ClassicalLocTM) (s : Fin (T.k * 2)) : Fin 2 :=
  ⟨s.val % 2, by have := s.isLt; omega⟩

lemma symOrig_encSym (T : ClassicalLocTM) (a : Fin T.k) (t : Fin 2) :
    symOrig T (encSym T a t) = a := by
  apply Fin.ext
  simp only [symOrig, encSym]
  have ht := t.isLt
  omega

lemma symTag_encSym (T : ClassicalLocTM) (a : Fin T.k) (t : Fin 2) :
    symTag T (encSym T a t) = t := by
  apply Fin.ext
  simp only [symTag, encSym]
  have ht := t.isLt
  omega

lemma encSym_symOrig_tag (T : ClassicalLocTM) (s : Fin (T.k * 2)) :
    encSym T (symOrig T s) (symTag T s) = s := by
  apply Fin.ext
  simp only [encSym, symOrig, symTag]
  have := Nat.div_add_mod s.val 2
  omega

lemma encSym_inj (T : ClassicalLocTM) {a a' : Fin T.k} {t t' : Fin 2}
    (h : encSym T a t = encSym T a' t') : a = a' ∧ t = t' := by
  have hv := congrArg Fin.val h
  simp only [encSym] at hv
  have ht := t.isLt
  have ht' := t'.isLt
  constructor
  · apply Fin.ext; omega
  · apply Fin.ext; omega

lemma encSym_ne_of_orig_ne (T : ClassicalLocTM) {a a' : Fin T.k} {t t' : Fin 2}
    (h : a ≠ a') : encSym T a t ≠ encSym T a' t' := by
  intro heq
  exact h (encSym_inj T heq).1

/-! ### 状态编号 -/

def stStart (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨0, by omega⟩
def stScan (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨1, by omega⟩
def stCheckP1 (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨2, by omega⟩
def stAtBase (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨3, by omega⟩
def stScanEnd (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨4, by omega⟩
def stLeftTrue (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨5, by omega⟩
def stErase (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨6, by omega⟩
def stFindBase (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨7, by omega⟩
def stReject (T : ClassicalLocTM) : Fin (9 + T.m) := ⟨8, by omega⟩
def stT (T : ClassicalLocTM) (q : Fin T.m) : Fin (9 + T.m) := ⟨9 + q.val, by omega⟩

lemma stT_lt (T : ClassicalLocTM) (q : Fin T.m) : 9 ≤ (stT T q).val := by
  simp [stT]

lemma stT_inj (T : ClassicalLocTM) {q₁ q₂ : Fin T.m} (h : stT T q₁ = stT T q₂) : q₁ = q₂ := by
  have hv := congrArg Fin.val h
  simp only [stT] at hv
  exact Fin.ext (by omega)

lemma stStart_val (T : ClassicalLocTM) : (stStart T).val = 0 := rfl
lemma stScan_val (T : ClassicalLocTM) : (stScan T).val = 1 := rfl
lemma stCheckP1_val (T : ClassicalLocTM) : (stCheckP1 T).val = 2 := rfl
lemma stAtBase_val (T : ClassicalLocTM) : (stAtBase T).val = 3 := rfl
lemma stScanEnd_val (T : ClassicalLocTM) : (stScanEnd T).val = 4 := rfl
lemma stLeftTrue_val (T : ClassicalLocTM) : (stLeftTrue T).val = 5 := rfl
lemma stErase_val (T : ClassicalLocTM) : (stErase T).val = 6 := rfl
lemma stFindBase_val (T : ClassicalLocTM) : (stFindBase T).val = 7 := rfl
lemma stReject_val (T : ClassicalLocTM) : (stReject T).val = 8 := rfl
lemma stT_val (T : ClassicalLocTM) (q : Fin T.m) : (stT T q).val = 9 + q.val := rfl

/-- **检查器机器**：解析 `pairWord` 形状并在 `toBits w` 上模拟 `T`。 -/
noncomputable abbrev pairMachine (T : ClassicalLocTM) (e : CInit T) : ClassicalLocTM where
  k := T.k * 2
  m := 9 + T.m
  hk := by have := T.hk; omega
  hm := by have := T.hm; omega
  q0 := stStart T
  delta := fun q sym =>
    if hq : q.val < 9 then
      match q.val with
      | 0 =>
          if symOrig T sym = e.endSym then some (sym, Move.stay, stReject T)
          else if symOrig T sym = e.bitTrue then some (sym, Move.right, stCheckP1 T)
          else some (sym, Move.right, stScan T)
      | 1 =>
          if symOrig T sym = e.endSym then some (sym, Move.stay, stReject T)
          else if symOrig T sym = e.bitTrue then some (sym, Move.right, stCheckP1 T)
          else some (sym, Move.right, stScan T)
      | 2 =>
          if symOrig T sym = e.bitFalse then some (sym, Move.right, stAtBase T)
          else some (sym, Move.stay, stReject T)
      | 3 =>
          if symOrig T sym = e.endSym then some (sym, Move.stay, stReject T)
          else some (encSym T (symOrig T sym) tagBase, Move.right, stScanEnd T)
      | 4 =>
          if symOrig T sym = e.endSym then some (sym, Move.left, stLeftTrue T)
          else some (sym, Move.right, stScanEnd T)
      | 5 =>
          if symOrig T sym = e.bitTrue then
            some (encSym T e.endSym (symTag T sym), Move.right, stErase T)
          else if symTag T sym = tagBase then some (sym, Move.stay, stReject T)
          else some (sym, Move.left, stLeftTrue T)
      | 6 =>
          if symOrig T sym = e.endSym then
            some (encSym T e.bitFalse tagPlain, Move.right, stFindBase T)
          else some (encSym T e.bitFalse tagPlain, Move.right, stErase T)
      | 7 =>
          if symTag T sym = tagBase then some (sym, Move.stay, stT T T.q0)
          else some (sym, Move.left, stFindBase T)
      | _ => none
    else
      let qv : Fin T.m := ⟨q.val - 9, by omega⟩
      let a := symOrig T sym
      match T.delta qv a with
      | none => none
      | some (a', mv, q') =>
          let mv' : Move :=
            if symTag T sym = tagBase ∧ mv = Move.left then Move.stay else mv
          some (encSym T a' (symTag T sym), mv', stT T q')

/-- 检查器 `C` 的初始编码：位符号与终止符均带普通标签，且原符号取自 `T` 的 `e`。 -/
noncomputable def pairInit (T : ClassicalLocTM) (e : CInit T) : CInit (pairMachine T e) where
  bitFalse := encSym T e.bitFalse tagPlain
  bitTrue := encSym T e.bitTrue tagPlain
  endSym := encSym T e.endSym tagPlain
  hFT := by
    intro heq
    exact e.hFT (encSym_inj T heq).1
  hFE := by
    intro heq
    exact e.hFE (encSym_inj T heq).1
  hTE := by
    intro heq
    exact e.hTE (encSym_inj T heq).1

/-! ### `firstTrue` / `lastTrue`：输入串中第一个/最后一个 `true` 的位置 -/

/-- 第一个 `true` 的位置（无 `true` 时为 `none`）。 -/
def firstTrue : List Bool → Option ℕ
  | [] => none
  | b :: rest => if b then some 0 else (firstTrue rest).map (· + 1)

lemma firstTrue_none_iff (x : List Bool) :
    firstTrue x = none ↔ ∀ j < x.length, x.getD j false = false := by
  induction x with
  | nil => simp [firstTrue]
  | cons b rest ih =>
      cases b with
      | true =>
          constructor
          · intro h; simp [firstTrue] at h
          · intro h
            have := h 0 (by simp)
            simp at this
      | false =>
          simp only [firstTrue, Bool.false_eq_true, if_false, Option.map_eq_none_iff]
          rw [ih]
          constructor
          · intro h j hj
            cases j with
            | zero => simp
            | succ j =>
                simp only [List.length_cons] at hj
                simpa using h j (by omega)
          · intro h j hj
            have := h (j + 1) (by simp; omega)
            simpa using this

lemma firstTrue_some_iff (x : List Bool) (p : ℕ) :
    firstTrue x = some p ↔ p < x.length ∧ x.getD p false = true ∧
      ∀ j < p, x.getD j false = false := by
  induction x generalizing p with
  | nil => simp [firstTrue]
  | cons b rest ih =>
      cases b with
      | true =>
          constructor
          · intro h
            simp only [firstTrue, if_true, Option.some.injEq] at h
            have hp : p = 0 := by omega
            subst hp
            simp
          · intro h
            have hp : p = 0 := by
              by_contra hp
              have h0 := h.2.2 0 (by omega)
              simp at h0
            subst hp
            simp [firstTrue]
      | false =>
          simp only [firstTrue, Bool.false_eq_true, if_false, Option.map_eq_some_iff]
          constructor
          · rintro ⟨k, hk, rfl⟩
            obtain ⟨h1, h2, h3⟩ := (ih k).mp hk
            refine ⟨by simp; omega, ?_, ?_⟩
            · simpa using h2
            · intro j hj
              cases j with
              | zero => simp
              | succ j =>
                  have hj' : j < k := by simp at hj; omega
                  simpa using h3 j hj'
          · intro h
            obtain ⟨h1, h2, h3⟩ := h
            cases p with
            | zero => simp at h2
            | succ k =>
                refine ⟨k, (ih k).mpr ⟨?_, ?_, ?_⟩, rfl⟩
                · simp at h1; omega
                · simpa using h2
                · intro j hj
                  simpa using h3 (j + 1) (by simp; omega)

lemma getD_reverse {x : List Bool} {k : ℕ} (hk : k < x.length) :
    x.reverse.getD k false = x.getD (x.length - 1 - k) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hk),
    List.getD_eq_getElem?_getD]

/-- 最后一个 `true` 的位置（无 `true` 时为 `none`）。 -/
def lastTrue (x : List Bool) : Option ℕ :=
  (firstTrue x.reverse).map (fun k => x.length - 1 - k)

lemma lastTrue_none_iff (x : List Bool) :
    lastTrue x = none ↔ ∀ j < x.length, x.getD j false = false := by
  unfold lastTrue
  rw [Option.map_eq_none_iff, firstTrue_none_iff]
  constructor
  · intro h j hj
    have hrev : x.length - 1 - j < x.reverse.length := by simp; omega
    have h1 := h (x.length - 1 - j) hrev
    have hlt : x.length - 1 - j < x.length := by omega
    rw [getD_reverse hlt] at h1
    have heq : x.length - 1 - (x.length - 1 - j) = j := by omega
    rwa [heq] at h1
  · intro h k hk
    have hk' : k < x.length := by simpa using hk
    rw [getD_reverse hk']
    exact h _ (by omega)

lemma lastTrue_some_iff (x : List Bool) (s : ℕ) :
    lastTrue x = some s ↔ s < x.length ∧ x.getD s false = true ∧
      ∀ j, s < j → j < x.length → x.getD j false = false := by
  constructor
  · intro h
    cases hf : firstTrue x.reverse with
    | none => simp [lastTrue, hf] at h
    | some k =>
        have hk := (firstTrue_some_iff x.reverse k).mp hf
        obtain ⟨hk1, hk2, hk3⟩ := hk
        have hklen : k < x.length := by simpa using hk1
        have hl : lastTrue x = some (x.length - 1 - k) := by
          unfold lastTrue; rw [hf]; rfl
        rw [hl] at h
        simp only [Option.some.injEq] at h
        have hs : s = x.length - 1 - k := h.symm
        subst hs
        refine ⟨by omega, ?_, ?_⟩
        · rw [← getD_reverse hklen]
          exact hk2
        · intro j hsj hjlt
          have hk' : x.length - 1 - j < k := by omega
          have hrev : x.length - 1 - j < x.reverse.length := by simp; omega
          have hfalse := hk3 (x.length - 1 - j) hk'
          have hlt : x.length - 1 - j < x.length := by omega
          rw [getD_reverse hlt] at hfalse
          have heq : x.length - 1 - (x.length - 1 - j) = j := by omega
          rwa [heq] at hfalse
  · intro h
    obtain ⟨hslt, hstrue, hsmax⟩ := h
    let k := x.length - 1 - s
    have hklen : k < x.length := by omega
    have hft : firstTrue x.reverse = some k := by
      apply (firstTrue_some_iff x.reverse k).mpr
      refine ⟨by simpa using hklen, ?_, ?_⟩
      · rw [getD_reverse hklen]
        have heq : x.length - 1 - k = s := by omega
        rw [heq]; exact hstrue
      · intro j hjk
        have hjk' : j < x.reverse.length := by simp; omega
        rw [getD_reverse (by simpa using hjk')]
        have hlt : s < x.length - 1 - j := by omega
        have hlt2 : x.length - 1 - j < x.length := by omega
        exact hsmax (x.length - 1 - j) hlt hlt2
    have hl : lastTrue x = some (x.length - 1 - k) := by
      unfold lastTrue; rw [hft]; rfl
    rw [hl]
    congr 1
    omega

/-! ### `pairWord` 的结构 -/

lemma falseRun_eq_replicate (m : ℕ) : falseRun m = List.replicate m false := by
  unfold falseRun
  have h : (fun _ : ℕ => (false : Bool)) = Function.const ℕ false := rfl
  rw [h, List.map_const, List.length_range]

lemma falseRun_succ (m : ℕ) : falseRun (m + 1) = false :: falseRun m := by
  rw [falseRun_eq_replicate, falseRun_eq_replicate, List.replicate_succ]

lemma getD_append_left {α : Type} (a b : List α) (d : α) {i : ℕ} (hi : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]

lemma getD_append_right {α : Type} (a b : List α) (d : α) {i : ℕ} (hi : a.length ≤ i) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hi, List.getD_eq_getElem?_getD]

lemma getD_falseRun (m i : ℕ) : (falseRun m).getD i false = false := by
  rw [falseRun_eq_replicate, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  by_cases h : i < m <;> simp [h]

lemma firstTrue_append_falseRun (m : ℕ) (rest : List Bool) :
    firstTrue (falseRun m ++ rest) = (firstTrue rest).map (· + m) := by
  induction m with
  | zero => simp [falseRun]
  | succ m ih =>
      rw [falseRun_succ, List.cons_append]
      change (if false then some 0 else (firstTrue (falseRun m ++ rest)).map (· + 1)) = _
      rw [if_neg (by decide), ih]
      cases firstTrue rest <;> simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma pairWord_decomp (w : List F4) (v : ℕ) :
    pairWord w v =
      (falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++ [true]) ++
        falseRun (v + 2) := by
  have h1 : ([true, false] : List Bool) ++ falseRun (v + 1) = [true] ++ falseRun (v + 2) := by
    have hv : falseRun (v + 2) = false :: falseRun (v + 1) := by
      rw [show v + 2 = (v + 1) + 1 by omega]
      exact falseRun_succ (v + 1)
    rw [hv]
    simp
  unfold pairWord
  calc
    falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++ [true, false] ++
        falseRun (v + 1)
        = falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++
            ([true, false] ++ falseRun (v + 1)) := by simp [List.append_assoc]
    _ = falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++
            ([true] ++ falseRun (v + 2)) := by rw [h1]
    _ = (falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++ [true]) ++
            falseRun (v + 2) := by simp [List.append_assoc]

lemma pairWord_length (w : List F4) (v : ℕ) :
    (pairWord w v).length = 4 * w.length + v + 5 := by
  simp only [pairWord, List.length_append, falseRun_length, QC.BQPAtm.toBits_length,
    List.length_cons, List.length_nil]
  ring

lemma firstTrue_pairWord (w : List F4) (v : ℕ) :
    firstTrue (pairWord w v) = some (2 * w.length) := by
  have hdecomp : pairWord w v =
      falseRun (2 * w.length) ++ ([true, false] ++ Mp.QChoice.toBits w ++ [true, false] ++
        falseRun (v + 1)) := by
    unfold pairWord
    simp only [List.append_assoc]
  rw [hdecomp, firstTrue_append_falseRun]
  have hrest : firstTrue ([true, false] ++ Mp.QChoice.toBits w ++ [true, false] ++
      falseRun (v + 1)) = some 0 := by
    simp [firstTrue]
  rw [hrest]
  simp

lemma lastTrue_append_falseRun (a : List Bool) (m : ℕ) :
    lastTrue (a ++ falseRun m) = lastTrue a := by
  cases h : lastTrue a with
  | none =>
      have ha := (lastTrue_none_iff a).mp h
      rw [lastTrue_none_iff]
      intro j hj
      by_cases hja : j < a.length
      · rw [getD_append_left a (falseRun m) false hja]
        exact ha j hja
      · rw [getD_append_right a (falseRun m) false (by omega), getD_falseRun]
  | some s =>
      have ha := (lastTrue_some_iff a s).mp h
      rw [lastTrue_some_iff]
      refine ⟨by simp at ha ⊢; omega, ?_, ?_⟩
      · rw [getD_append_left a (falseRun m) false (by omega)]
        exact ha.2.1
      · intro j hsj hjlt
        by_cases hja : j < a.length
        · rw [getD_append_left a (falseRun m) false hja]
          exact ha.2.2 j hsj hja
        · rw [getD_append_right a (falseRun m) false (by omega), getD_falseRun]

lemma lastTrue_append_singleton_true (a : List Bool) :
    lastTrue (a ++ [true]) = some a.length := by
  rw [lastTrue_some_iff]
  refine ⟨by simp, ?_, ?_⟩
  · rw [getD_append_right a [true] false (by simp)]
    simp
  · intro j hsj hjlt
    simp at hjlt
    omega

lemma lastTrue_pairWord (w : List F4) (v : ℕ) :
    lastTrue (pairWord w v) = some (4 * w.length + 2) := by
  rw [pairWord_decomp]
  rw [lastTrue_append_falseRun]
  have hA : falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w ++ [true]
      = (falseRun (2 * w.length) ++ [true, false] ++ Mp.QChoice.toBits w) ++ [true] := by
    simp [List.append_assoc]
  rw [hA, lastTrue_append_singleton_true]
  congr 1
  simp only [List.length_append, falseRun_length, QC.BQPAtm.toBits_length,
    List.length_cons, List.length_nil]
  ring

/-! ### `cEncode` 在检查器机器上的展开 -/

lemma cEncode_pair_lt (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : n < x.length) :
    cEncode (pairMachine T e) (pairInit T e) x n =
      encSym T (if x.getD n false then e.bitTrue else e.bitFalse) tagPlain := by
  unfold cEncode
  rw [dif_pos hn]
  simp only [pairInit, pairMachine]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  by_cases h : x[n] = true <;> simp [h]

lemma cEncode_pair_eq (T : ClassicalLocTM) (e : CInit T) (x : List Bool) :
    cEncode (pairMachine T e) (pairInit T e) x x.length =
      encSym T e.endSym tagPlain := by
  unfold cEncode
  rw [dif_neg (Nat.lt_irrefl _), if_pos rfl]
  rfl

lemma cEncode_pair_gt (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : x.length < n) :
    cEncode (pairMachine T e) (pairInit T e) x n =
      encSym T e.bitFalse tagPlain := by
  unfold cEncode
  rw [dif_neg (by omega), if_neg (by omega)]
  rfl

lemma cEncode_pair_tag (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (n : ℕ) :
    symTag T (cEncode (pairMachine T e) (pairInit T e) x n) = tagPlain := by
  by_cases hn : n < x.length
  · rw [cEncode_pair_lt T e x hn, symTag_encSym]
  · by_cases he : n = x.length
    · subst he; rw [cEncode_pair_eq, symTag_encSym]
    · rw [cEncode_pair_gt T e x (by omega), symTag_encSym]

/-! ## 第 2 级：检查器的逐步语义 -/

/-- 由转移表值给出的 `cStepFn` 展开。 -/
lemma cStep_of_delta {T : ClassicalLocTM} {tape : ℕ → Fin T.k} {h : ℕ}
    {q q' : Fin T.m} {w : Fin T.k} {mv : Move}
    (hd : T.delta q (tape h) = some (w, mv, q')) :
    cStepFn T (tape, h, q) = (Function.update tape h w, moveHead mv h, q') := by
  simp [cStepFn, cStepTarget, hd]

/-- 由“无转移”给出的停机。 -/
lemma cStep_of_delta_none {T : ClassicalLocTM} {tape : ℕ → Fin T.k} {h : ℕ}
    {q : Fin T.m} (hd : T.delta q (tape h) = none) :
    cStepFn T (tape, h, q) = (tape, h, q) := by
  simp [cStepFn, hd]

lemma delta_start (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stStart T) sym =
      if symOrig T sym = e.endSym then some (sym, Move.stay, stReject T)
      else if symOrig T sym = e.bitTrue then some (sym, Move.right, stCheckP1 T)
      else some (sym, Move.right, stScan T) := by
  simp [pairMachine, stStart]

lemma delta_scan (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stScan T) sym =
      if symOrig T sym = e.endSym then some (sym, Move.stay, stReject T)
      else if symOrig T sym = e.bitTrue then some (sym, Move.right, stCheckP1 T)
      else some (sym, Move.right, stScan T) := by
  simp [pairMachine, stScan]

lemma delta_checkP1 (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stCheckP1 T) sym =
      if symOrig T sym = e.bitFalse then some (sym, Move.right, stAtBase T)
      else some (sym, Move.stay, stReject T) := by
  simp [pairMachine, stCheckP1]

lemma delta_atBase (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stAtBase T) sym =
      if symOrig T sym = e.endSym then some (sym, Move.stay, stReject T)
      else some (encSym T (symOrig T sym) tagBase, Move.right, stScanEnd T) := by
  simp [pairMachine, stAtBase]

lemma delta_scanEnd (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stScanEnd T) sym =
      if symOrig T sym = e.endSym then some (sym, Move.left, stLeftTrue T)
      else some (sym, Move.right, stScanEnd T) := by
  simp [pairMachine, stScanEnd]

lemma delta_leftTrue (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stLeftTrue T) sym =
      if symOrig T sym = e.bitTrue then
        some (encSym T e.endSym (symTag T sym), Move.right, stErase T)
      else if symTag T sym = tagBase then some (sym, Move.stay, stReject T)
      else some (sym, Move.left, stLeftTrue T) := by
  simp [pairMachine, stLeftTrue]

lemma delta_erase (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stErase T) sym =
      if symOrig T sym = e.endSym then
        some (encSym T e.bitFalse tagPlain, Move.right, stFindBase T)
      else some (encSym T e.bitFalse tagPlain, Move.right, stErase T) := by
  simp [pairMachine, stErase]

lemma delta_findBase (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stFindBase T) sym =
      if symTag T sym = tagBase then some (sym, Move.stay, stT T T.q0)
      else some (sym, Move.left, stFindBase T) := by
  simp [pairMachine, stFindBase]

lemma delta_reject (T : ClassicalLocTM) (e : CInit T) (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stReject T) sym = none := by
  simp [pairMachine, stReject]

/-- `T` 状态上的转移：直接按 `T.delta` 模拟，`tagBase` 处左移改为原地。 -/
lemma delta_T (T : ClassicalLocTM) (e : CInit T) (q : Fin T.m)
    (sym : Fin (T.k * 2)) :
    (pairMachine T e).delta (stT T q) sym =
      match T.delta q (symOrig T sym) with
      | none => none
      | some (a', mv, q') =>
          let mv' : Move :=
            if symTag T sym = tagBase ∧ mv = Move.left then Move.stay else mv
          some (encSym T a' (symTag T sym), mv', stT T q') := by
  have hq : ¬ (stT T q).val < 9 := by
    rw [stT_val]; omega
  simp only [pairMachine, hq, dif_neg, not_false_eq_true]
  have hqv : (⟨(stT T q).val - 9, by omega⟩ : Fin T.m) = q := by
    apply Fin.ext
    simp [stT]
  rw [hqv]

/-! ### 编码带、解析阶段的带形态 -/

/-- 检查器 `C` 在输入 `x` 上的初始带 `cEncode C eC x`。 -/
noncomputable def encTape (T : ClassicalLocTM) (e : CInit T) (x : List Bool) :
    ℕ → Fin (pairMachine T e).k :=
  cEncode (pairMachine T e) (pairInit T e) x

/-- `atBase` 阶段之后、`base` 被标记为 `tagBase` 的带。 -/
noncomputable def tapeBase (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base : ℕ) :
    ℕ → Fin (pairMachine T e).k :=
  Function.update (encTape T e x) base
    (encSym T (symOrig T (encTape T e x base)) tagBase)

/-- 在分隔符位置 `s` 写入 `T.endSym` 之后的带（保留 `base` 标签）。 -/
noncomputable def tapeSep (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s : ℕ) : ℕ → Fin (pairMachine T e).k :=
  Function.update (tapeBase T e x base) s
    (encSym T e.endSym (if s = base then tagBase else tagPlain))

/-- 擦除阶段进行到读写头位置 `h` 时的带：`(s, h)` 已擦成空白。 -/
noncomputable def tapeAfter (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s h : ℕ) : ℕ → Fin (pairMachine T e).k :=
  fun n => if n ≤ s then tapeSep T e x base s n
           else if n < h then encSym T e.bitFalse tagPlain
           else tapeSep T e x base s n

/-- 擦除完成后的带：`s` 之后全部为空白。 -/
noncomputable def tapeErase (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s : ℕ) : ℕ → Fin (pairMachine T e).k :=
  fun n => if n ≤ s then tapeSep T e x base s n else encSym T e.bitFalse tagPlain

/-- 从 `x` 的 `[base, s)` 段提取的位串（模拟 `T` 的输入）。 -/
def uOf (x : List Bool) (base s : ℕ) : List Bool := (x.drop base).take (s - base)

lemma getD_drop {α : Type} (l : List α) (i j : ℕ) (d : α) :
    (l.drop i).getD j d = l.getD (i + j) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]

lemma getD_take {α : Type} (l : List α) (i j : ℕ) (d : α) :
    (l.take i).getD j d = if j < i then l.getD j d else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getD_eq_getElem?_getD]
  by_cases h : j < i <;> simp [h]

lemma length_uOf (x : List Bool) {base s : ℕ} (hbs : base ≤ s) (hsN : s ≤ x.length) :
    (uOf x base s).length = s - base := by
  unfold uOf
  rw [List.length_take, List.length_drop]
  omega

lemma getD_uOf (x : List Bool) (base s j : ℕ) :
    (uOf x base s).getD j false =
      if j < s - base then x.getD (base + j) false else false := by
  unfold uOf
  rw [getD_take, getD_drop]

/-! ### 一般 `cEncode` 的逐点展开 -/

lemma cEncode_T_lt (T : ClassicalLocTM) (e : CInit T) (u : List Bool) {j : ℕ}
    (hj : j < u.length) :
    cEncode T e u j = if u.getD j false then e.bitTrue else e.bitFalse := by
  unfold cEncode
  rw [dif_pos hj]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  by_cases h : u[j] = true <;> simp [h]

lemma cEncode_T_eq (T : ClassicalLocTM) (e : CInit T) (u : List Bool) :
    cEncode T e u u.length = e.endSym := by
  unfold cEncode
  rw [dif_neg (Nat.lt_irrefl _), if_pos rfl]

lemma cEncode_T_gt (T : ClassicalLocTM) (e : CInit T) (u : List Bool) {j : ℕ}
    (hj : u.length < j) :
    cEncode T e u j = e.bitFalse := by
  unfold cEncode
  rw [dif_neg (by omega), if_neg (by omega)]

lemma encTape_apply (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (n : ℕ) :
    encTape T e x n = cEncode (pairMachine T e) (pairInit T e) x n := rfl

lemma encTape_lt (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : n < x.length) :
    encTape T e x n =
      encSym T (if x.getD n false then e.bitTrue else e.bitFalse) tagPlain :=
  cEncode_pair_lt T e x hn

lemma encTape_eq (T : ClassicalLocTM) (e : CInit T) (x : List Bool) :
    encTape T e x x.length = encSym T e.endSym tagPlain :=
  cEncode_pair_eq T e x

lemma encTape_gt (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : x.length < n) :
    encTape T e x n = encSym T e.bitFalse tagPlain :=
  cEncode_pair_gt T e x hn

lemma symOrig_encTape_lt (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : n < x.length) :
    symOrig T (encTape T e x n) =
      if x.getD n false then e.bitTrue else e.bitFalse := by
  rw [encTape_lt T e x hn, symOrig_encSym]

lemma symTag_encTape (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (n : ℕ) :
    symTag T (encTape T e x n) = tagPlain :=
  cEncode_pair_tag T e x n

lemma tapeBase_self (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base : ℕ) :
    tapeBase T e x base base =
      encSym T (symOrig T (encTape T e x base)) tagBase := by
  simp [tapeBase]

lemma tapeBase_of_ne (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base : ℕ)
    {n : ℕ} (hn : n ≠ base) :
    tapeBase T e x base n = encTape T e x n := by
  simp [tapeBase, Function.update_of_ne hn]

lemma tapeSep_self (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base s : ℕ) :
    tapeSep T e x base s s = encSym T e.endSym (if s = base then tagBase else tagPlain) := by
  simp [tapeSep]

lemma tapeSep_of_ne (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base s : ℕ)
    {n : ℕ} (hn : n ≠ s) :
    tapeSep T e x base s n = tapeBase T e x base n := by
  simp [tapeSep, Function.update_of_ne hn]

lemma tapeAfter_of_le (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s h : ℕ) {n : ℕ} (hn : n ≤ s) :
    tapeAfter T e x base s h n = tapeSep T e x base s n := by
  simp [tapeAfter, hn]

lemma tapeAfter_of_gt (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s h : ℕ) {n : ℕ} (hn : s < n) :
    tapeAfter T e x base s h n =
      if n < h then encSym T e.bitFalse tagPlain else tapeSep T e x base s n := by
  rw [tapeAfter]
  simp only [show ¬ (n ≤ s) by omega, if_false]

lemma tapeErase_of_le (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s : ℕ) {n : ℕ} (hn : n ≤ s) :
    tapeErase T e x base s n = tapeSep T e x base s n := by
  simp [tapeErase, hn]

lemma tapeErase_of_gt (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s : ℕ) {n : ℕ} (hn : s < n) :
    tapeErase T e x base s n = encSym T e.bitFalse tagPlain := by
  simp [tapeErase, show ¬ (n ≤ s) by omega]

lemma symTag_tapeBase (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base : ℕ)
    (n : ℕ) :
    symTag T (tapeBase T e x base n) = if n = base then tagBase else tagPlain := by
  by_cases h : n = base
  · subst h
    rw [tapeBase_self, symTag_encSym]
    simp
  · rw [tapeBase_of_ne T e x base h, symTag_encTape]
    simp [h]

lemma symTag_tapeSep (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base s : ℕ)
    (n : ℕ) :
    symTag T (tapeSep T e x base s n) =
      if n = base then tagBase else if n = s then (if s = base then tagBase else tagPlain)
      else tagPlain := by
  by_cases hs : n = s
  · subst hs
    rw [tapeSep_self, symTag_encSym]
    by_cases hb : n = base <;> simp [hb]
  · rw [tapeSep_of_ne T e x base s hs, symTag_tapeBase]
    by_cases hb : n = base <;> simp [hb, hs]

lemma symTag_tapeErase (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s : ℕ) (hbs : base ≤ s) (n : ℕ) :
    symTag T (tapeErase T e x base s n) = if n = base then tagBase else tagPlain := by
  by_cases hle : n ≤ s
  · rw [tapeErase_of_le T e x base s hle, symTag_tapeSep]
    by_cases hb : n = base
    · subst hb; simp
    · by_cases hs : n = s
      · subst hs
        have hne : n ≠ base := hb
        simp [hne]
      · simp [hb, hs]
  · rw [tapeErase_of_gt T e x base s (by omega), symTag_encSym]
    have hb : n ≠ base := by omega
    simp [hb]

/-! ### 解析阶段的单步引理 -/

lemma symOrig_tapeBase (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base n : ℕ) :
    symOrig T (tapeBase T e x base n) = symOrig T (encTape T e x n) := by
  by_cases h : n = base
  · subst h
    rw [tapeBase_self, symOrig_encSym]
  · rw [tapeBase_of_ne T e x base h]

lemma symOrig_tapeSep (T : ClassicalLocTM) (e : CInit T) (x : List Bool) (base s n : ℕ) :
    symOrig T (tapeSep T e x base s n) =
      if n = s then e.endSym else symOrig T (encTape T e x n) := by
  by_cases h : n = s
  · subst h
    rw [tapeSep_self, symOrig_encSym]
    simp
  · rw [tapeSep_of_ne T e x base s h, symOrig_tapeBase]
    simp [h]

lemma cStepFn_start_false (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (hx : 0 < x.length) (h0 : x.getD 0 false = false) :
    cStepFn (pairMachine T e) (encTape T e x, 0, stStart T) =
      (encTape T e x, 1, stScan T) := by
  have hnotE : symOrig T (encTape T e x 0) ≠ e.endSym := by
    rw [symOrig_encTape_lt T e x hx, h0]; simp [e.hFE]
  have hnotT : symOrig T (encTape T e x 0) ≠ e.bitTrue := by
    rw [symOrig_encTape_lt T e x hx, h0]; simp [e.hFT]
  have hdelta : (pairMachine T e).delta (stStart T) (encTape T e x 0) =
      some (encTape T e x 0, Move.right, stScan T) := by
    rw [delta_start]
    simp only [hnotE, if_false, hnotT]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := 0) (q := stStart T)
    (w := encTape T e x 0) (mv := Move.right) (q' := stScan T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_start_true (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (hx : 0 < x.length) (h0 : x.getD 0 false = true) :
    cStepFn (pairMachine T e) (encTape T e x, 0, stStart T) =
      (encTape T e x, 1, stCheckP1 T) := by
  have hsym : symOrig T (encTape T e x 0) = e.bitTrue := by
    rw [symOrig_encTape_lt T e x hx, h0]; simp
  have hnotE : symOrig T (encTape T e x 0) ≠ e.endSym := by
    rw [hsym]; exact e.hTE
  have hdelta : (pairMachine T e).delta (stStart T) (encTape T e x 0) =
      some (encTape T e x 0, Move.right, stCheckP1 T) := by
    rw [delta_start]
    simp only [hsym, e.hTE, if_false, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := 0) (q := stStart T)
    (w := encTape T e x 0) (mv := Move.right) (q' := stCheckP1 T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_start_end (T : ClassicalLocTM) (e : CInit T) :
    cStepFn (pairMachine T e) (encTape T e [], 0, stStart T) =
      (encTape T e [], 0, stReject T) := by
  have hsym : symOrig T (encTape T e [] 0) = e.endSym := by
    have h := encTape_eq T e []
    simp only [List.length_nil] at h
    rw [h, symOrig_encSym]
  have hdelta : (pairMachine T e).delta (stStart T) (encTape T e [] 0) =
      some (encTape T e [] 0, Move.stay, stReject T) := by
    rw [delta_start]; simp only [hsym, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e []) (h := 0) (q := stStart T)
    (w := encTape T e [] 0) (mv := Move.stay) (q' := stReject T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_scan_false (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {h : ℕ}
    (hh : h < x.length) (h0 : x.getD h false = false) :
    cStepFn (pairMachine T e) (encTape T e x, h, stScan T) =
      (encTape T e x, h + 1, stScan T) := by
  have hnotE : symOrig T (encTape T e x h) ≠ e.endSym := by
    rw [symOrig_encTape_lt T e x hh, h0]; simp [e.hFE]
  have hnotT : symOrig T (encTape T e x h) ≠ e.bitTrue := by
    rw [symOrig_encTape_lt T e x hh, h0]; simp [e.hFT]
  have hdelta : (pairMachine T e).delta (stScan T) (encTape T e x h) =
      some (encTape T e x h, Move.right, stScan T) := by
    rw [delta_scan]; simp only [hnotE, if_false, hnotT]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := h) (q := stScan T)
    (w := encTape T e x h) (mv := Move.right) (q' := stScan T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_scan_true (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {h : ℕ}
    (hh : h < x.length) (h0 : x.getD h false = true) :
    cStepFn (pairMachine T e) (encTape T e x, h, stScan T) =
      (encTape T e x, h + 1, stCheckP1 T) := by
  have hsym : symOrig T (encTape T e x h) = e.bitTrue := by
    rw [symOrig_encTape_lt T e x hh, h0]; simp
  have hnotE : symOrig T (encTape T e x h) ≠ e.endSym := by
    rw [hsym]; exact e.hTE
  have hdelta : (pairMachine T e).delta (stScan T) (encTape T e x h) =
      some (encTape T e x h, Move.right, stCheckP1 T) := by
    rw [delta_scan]; simp only [hsym, e.hTE, if_false, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := h) (q := stScan T)
    (w := encTape T e x h) (mv := Move.right) (q' := stCheckP1 T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_scan_end (T : ClassicalLocTM) (e : CInit T) (x : List Bool) :
    cStepFn (pairMachine T e) (encTape T e x, x.length, stScan T) =
      (encTape T e x, x.length, stReject T) := by
  have hsym : symOrig T (encTape T e x x.length) = e.endSym := by
    rw [encTape_eq, symOrig_encSym]
  have hdelta : (pairMachine T e).delta (stScan T) (encTape T e x x.length) =
      some (encTape T e x x.length, Move.stay, stReject T) := by
    rw [delta_scan]; simp only [hsym, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := x.length) (q := stScan T)
    (w := encTape T e x x.length) (mv := Move.stay) (q' := stReject T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_checkP1_false (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {h : ℕ}
    (hh : h < x.length) (h0 : x.getD h false = false) :
    cStepFn (pairMachine T e) (encTape T e x, h, stCheckP1 T) =
      (encTape T e x, h + 1, stAtBase T) := by
  have hsym : symOrig T (encTape T e x h) = e.bitFalse := by
    rw [symOrig_encTape_lt T e x hh, h0]; simp
  have hdelta : (pairMachine T e).delta (stCheckP1 T) (encTape T e x h) =
      some (encTape T e x h, Move.right, stAtBase T) := by
    rw [delta_checkP1]; simp only [hsym, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := h) (q := stCheckP1 T)
    (w := encTape T e x h) (mv := Move.right) (q' := stAtBase T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_checkP1_reject (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {h : ℕ}
    (hcond : h = x.length ∨ (h < x.length ∧ x.getD h false = true)) :
    cStepFn (pairMachine T e) (encTape T e x, h, stCheckP1 T) =
      (encTape T e x, h, stReject T) := by
  have hnot : symOrig T (encTape T e x h) ≠ e.bitFalse := by
    rcases hcond with rfl | ⟨hh, h0⟩
    · rw [encTape_eq, symOrig_encSym]; exact fun hh => e.hFE hh.symm
    · rw [symOrig_encTape_lt T e x hh, h0]
      simpa using fun hh => e.hFT hh.symm
  have hdelta : (pairMachine T e).delta (stCheckP1 T) (encTape T e x h) =
      some (encTape T e x h, Move.stay, stReject T) := by
    rw [delta_checkP1]; simp only [hnot, if_false]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := h) (q := stCheckP1 T)
    (w := encTape T e x h) (mv := Move.stay) (q' := stReject T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_atBase_cont (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {h : ℕ}
    (hh : h < x.length) :
    cStepFn (pairMachine T e) (encTape T e x, h, stAtBase T) =
      (tapeBase T e x h, h + 1, stScanEnd T) := by
  have hnot : symOrig T (encTape T e x h) ≠ e.endSym := by
    rw [symOrig_encTape_lt T e x hh]
    by_cases hc : x.getD h false = true
    · rw [hc, if_pos rfl]; exact e.hTE
    · rw [if_neg hc]; exact e.hFE
  have hdelta : (pairMachine T e).delta (stAtBase T) (encTape T e x h) =
      some (encSym T (symOrig T (encTape T e x h)) tagBase, Move.right, stScanEnd T) := by
    rw [delta_atBase, if_neg hnot]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := h) (q := stAtBase T)
    (w := encSym T (symOrig T (encTape T e x h)) tagBase) (mv := Move.right)
    (q' := stScanEnd T) hdelta
  rw [hstep]
  rw [tapeBase]
  simp

lemma cStepFn_atBase_end (T : ClassicalLocTM) (e : CInit T) (x : List Bool) :
    cStepFn (pairMachine T e) (encTape T e x, x.length, stAtBase T) =
      (encTape T e x, x.length, stReject T) := by
  have hsym : symOrig T (encTape T e x x.length) = e.endSym := by
    rw [encTape_eq, symOrig_encSym]
  have hdelta : (pairMachine T e).delta (stAtBase T) (encTape T e x x.length) =
      some (encTape T e x x.length, Move.stay, stReject T) := by
    rw [delta_atBase]; simp only [hsym, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := x.length) (q := stAtBase T)
    (w := encTape T e x x.length) (mv := Move.stay) (q' := stReject T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_scanEnd_cont (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {h : ℕ}
    (hh : h < x.length) :
    cStepFn (pairMachine T e) (encTape T e x, h, stScanEnd T) =
      (encTape T e x, h + 1, stScanEnd T) := by
  have hnot : symOrig T (encTape T e x h) ≠ e.endSym := by
    rw [symOrig_encTape_lt T e x hh]
    by_cases hc : x.getD h false = true
    · rw [hc, if_pos rfl]; exact e.hTE
    · rw [if_neg hc]; exact e.hFE
  have hdelta : (pairMachine T e).delta (stScanEnd T) (encTape T e x h) =
      some (encTape T e x h, Move.right, stScanEnd T) := by
    rw [delta_scanEnd]; simp only [hnot, if_false]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := h) (q := stScanEnd T)
    (w := encTape T e x h) (mv := Move.right) (q' := stScanEnd T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_scanEnd_end (T : ClassicalLocTM) (e : CInit T) (x : List Bool) :
    cStepFn (pairMachine T e) (encTape T e x, x.length, stScanEnd T) =
      (encTape T e x, x.length - 1, stLeftTrue T) := by
  have hsym : symOrig T (encTape T e x x.length) = e.endSym := by
    rw [encTape_eq, symOrig_encSym]
  have hdelta : (pairMachine T e).delta (stScanEnd T) (encTape T e x x.length) =
      some (encTape T e x x.length, Move.left, stLeftTrue T) := by
    rw [delta_scanEnd]; simp only [hsym, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := encTape T e x) (h := x.length) (q := stScanEnd T)
    (w := encTape T e x x.length) (mv := Move.left) (q' := stLeftTrue T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_leftTrue_false (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base h : ℕ} (hbh : base < h) (hh : h < x.length) (h0 : x.getD h false = false) :
    cStepFn (pairMachine T e) (tapeBase T e x base, h, stLeftTrue T) =
      (tapeBase T e x base, h - 1, stLeftTrue T) := by
  have hsymOrig : symOrig T (tapeBase T e x base h) = e.bitFalse := by
    rw [symOrig_tapeBase, symOrig_encTape_lt T e x hh, h0]; simp
  have hsymTag : symTag T (tapeBase T e x base h) = tagPlain := by
    rw [symTag_tapeBase]; simp [show h ≠ base by omega]
  have hdelta : (pairMachine T e).delta (stLeftTrue T) (tapeBase T e x base h) =
      some (tapeBase T e x base h, Move.left, stLeftTrue T) := by
    rw [delta_leftTrue]
    have h1 : symOrig T (tapeBase T e x base h) ≠ e.bitTrue := by
      rw [hsymOrig]; exact e.hFT
    have h2 : symTag T (tapeBase T e x base h) ≠ tagBase := by
      rw [hsymTag]; decide
    rw [if_neg h1, if_neg h2]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := tapeBase T e x base) (h := h) (q := stLeftTrue T)
    (w := tapeBase T e x base h) (mv := Move.left) (q' := stLeftTrue T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_leftTrue_base (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base : ℕ} (hbN : base < x.length) (h0 : x.getD base false = false) :
    cStepFn (pairMachine T e) (tapeBase T e x base, base, stLeftTrue T) =
      (tapeBase T e x base, base, stReject T) := by
  have hsymOrig : symOrig T (tapeBase T e x base base) = e.bitFalse := by
    rw [symOrig_tapeBase, symOrig_encTape_lt T e x hbN, h0]; simp
  have hsymTag : symTag T (tapeBase T e x base base) = tagBase := by
    rw [symTag_tapeBase]; simp
  have hdelta : (pairMachine T e).delta (stLeftTrue T) (tapeBase T e x base base) =
      some (tapeBase T e x base base, Move.stay, stReject T) := by
    rw [delta_leftTrue]
    have h1 : symOrig T (tapeBase T e x base base) ≠ e.bitTrue := by
      rw [hsymOrig]; exact e.hFT
    rw [if_neg h1, if_pos hsymTag]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := tapeBase T e x base) (h := base)
    (q := stLeftTrue T) (w := tapeBase T e x base base) (mv := Move.stay)
    (q' := stReject T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_leftTrue_true (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base h : ℕ} (hbh : base ≤ h) (hh : h < x.length) (ht : x.getD h false = true) :
    cStepFn (pairMachine T e) (tapeBase T e x base, h, stLeftTrue T) =
      (tapeSep T e x base h, h + 1, stErase T) := by
  have hsymOrig : symOrig T (tapeBase T e x base h) = e.bitTrue := by
    rw [symOrig_tapeBase, symOrig_encTape_lt T e x hh, ht]; simp
  have hsymTag : symTag T (tapeBase T e x base h) = if h = base then tagBase else tagPlain :=
    symTag_tapeBase T e x base h
  have hdelta : (pairMachine T e).delta (stLeftTrue T) (tapeBase T e x base h) =
      some (encSym T e.endSym (symTag T (tapeBase T e x base h)), Move.right, stErase T) := by
    rw [delta_leftTrue, if_pos hsymOrig]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := tapeBase T e x base) (h := h) (q := stLeftTrue T)
    (w := encSym T e.endSym (symTag T (tapeBase T e x base h))) (mv := Move.right)
    (q' := stErase T) hdelta
  rw [hstep]
  rw [tapeSep]
  rw [hsymTag]
  simp

lemma tapeAfter_succ_eq_tapeSep (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s : ℕ) :
    tapeAfter T e x base s (s + 1) = tapeSep T e x base s := by
  funext n
  by_cases h : n ≤ s
  · rw [tapeAfter_of_le T e x base s (s + 1) h]
  · have hgt : s < n := by omega
    rw [tapeAfter_of_gt T e x base s (s + 1) hgt]
    simp [show ¬ n < s + 1 by omega]

lemma update_tapeAfter_self (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s h : ℕ) (hs : s < h) :
    Function.update (tapeAfter T e x base s h) h (encSym T e.bitFalse tagPlain) =
      tapeAfter T e x base s (h + 1) := by
  funext n
  by_cases hn : n = h
  · rw [hn, Function.update_self]
    rw [tapeAfter_of_gt T e x base s (h + 1) hs]
    simp
  · rw [Function.update_of_ne hn]
    by_cases hle : n ≤ s
    · rw [tapeAfter_of_le T e x base s h hle, tapeAfter_of_le T e x base s (h + 1) hle]
    · have hgt : s < n := by omega
      rw [tapeAfter_of_gt T e x base s h hgt, tapeAfter_of_gt T e x base s (h + 1) hgt]
      by_cases hlt : n < h
      · have hlt' : n < h + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ n < h + 1 := by omega
        simp [hlt, hlt']

lemma cStepFn_erase_cont (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s h : ℕ} (hbs : base ≤ s) (hs : s < h) (hh : h < x.length) :
    cStepFn (pairMachine T e) (tapeAfter T e x base s h, h, stErase T) =
      (tapeAfter T e x base s (h + 1), h + 1, stErase T) := by
  have hread : tapeAfter T e x base s h h = encSym T (if x.getD h false then e.bitTrue else e.bitFalse) tagPlain := by
    rw [tapeAfter_of_gt T e x base s h hs]
    rw [if_neg (by omega)]
    -- tapeSep h = tapeBase h = encTape h
    rw [tapeSep_of_ne T e x base s (by omega)]
    rw [tapeBase_of_ne T e x base (by omega)]
    exact encTape_lt T e x hh
  have hnot : symOrig T (tapeAfter T e x base s h h) ≠ e.endSym := by
    rw [hread, symOrig_encSym]
    by_cases hcase : x.getD h false = true
    · rw [hcase, if_pos rfl]; exact e.hTE
    · rw [if_neg hcase]; exact e.hFE
  have hdelta : (pairMachine T e).delta (stErase T) (tapeAfter T e x base s h h) =
      some (encSym T e.bitFalse tagPlain, Move.right, stErase T) := by
    rw [delta_erase]; rw [if_neg hnot]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := tapeAfter T e x base s h) (h := h)
    (q := stErase T) (w := encSym T e.bitFalse tagPlain) (mv := Move.right)
    (q' := stErase T) hdelta
  rw [hstep]
  rw [update_tapeAfter_self T e x base s h hs]
  simp

lemma tapeSep_at_N (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) :
    tapeSep T e x base s x.length = encSym T e.endSym tagPlain := by
  rw [tapeSep_of_ne T e x base s (by omega)]
  rw [tapeBase_of_ne T e x base (by omega)]
  exact encTape_eq T e x

lemma update_tapeAfter_end (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (base s : ℕ) (hbs : base ≤ s) (hsN : s < x.length) :
    Function.update (tapeAfter T e x base s x.length) x.length
        (encSym T e.bitFalse tagPlain) =
      tapeErase T e x base s := by
  funext n
  by_cases hn : n = x.length
  · subst hn
    rw [Function.update_self, tapeErase_of_gt T e x base s (by omega)]
  · rw [Function.update_of_ne hn]
    by_cases hle : n ≤ s
    · rw [tapeAfter_of_le T e x base s x.length hle]
      rw [tapeErase_of_le T e x base s hle]
    · have hgt : s < n := by omega
      rw [tapeAfter_of_gt T e x base s x.length hgt]
      rw [tapeErase_of_gt T e x base s hgt]
      by_cases hlt : n < x.length
      · simp [hlt]
      · have hge : x.length < n := by omega
        rw [if_neg hlt]
        rw [tapeSep_of_ne T e x base s (by omega)]
        rw [tapeBase_of_ne T e x base (by omega)]
        exact encTape_gt T e x hge

lemma cStepFn_erase_end (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) :
    cStepFn (pairMachine T e) (tapeAfter T e x base s x.length, x.length, stErase T) =
      (tapeErase T e x base s, x.length + 1, stFindBase T) := by
  have hread : tapeAfter T e x base s x.length x.length = encSym T e.endSym tagPlain := by
    rw [tapeAfter_of_gt T e x base s x.length (by omega)]
    rw [if_neg (by omega)]
    exact tapeSep_at_N T e x hbs hsN
  have hsym : symOrig T (tapeAfter T e x base s x.length x.length) = e.endSym := by
    rw [hread, symOrig_encSym]
  have hdelta : (pairMachine T e).delta (stErase T)
      (tapeAfter T e x base s x.length x.length) =
      some (encSym T e.bitFalse tagPlain, Move.right, stFindBase T) := by
    rw [delta_erase]; simp only [hsym, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := tapeAfter T e x base s x.length)
    (h := x.length) (q := stErase T) (w := encSym T e.bitFalse tagPlain)
    (mv := Move.right) (q' := stFindBase T) hdelta
  rw [hstep]
  rw [update_tapeAfter_end T e x base s hbs hsN]
  simp

lemma cStepFn_findBase_plain (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s h : ℕ} (hbs : base ≤ s) (hsN : s < x.length) (hbh : base < h) :
    cStepFn (pairMachine T e) (tapeErase T e x base s, h, stFindBase T) =
      (tapeErase T e x base s, h - 1, stFindBase T) := by
  have htag : symTag T (tapeErase T e x base s h) = tagPlain := by
    rw [symTag_tapeErase T e x base s hbs]; simp [show h ≠ base by omega]
  have hnot : symTag T (tapeErase T e x base s h) ≠ tagBase := by
    rw [htag]; decide
  have hdelta : (pairMachine T e).delta (stFindBase T) (tapeErase T e x base s h) =
      some (tapeErase T e x base s h, Move.left, stFindBase T) := by
    rw [delta_findBase]; rw [if_neg hnot]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := tapeErase T e x base s) (h := h)
    (q := stFindBase T) (w := tapeErase T e x base s h) (mv := Move.left)
    (q' := stFindBase T) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

lemma cStepFn_findBase_base (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) :
    cStepFn (pairMachine T e) (tapeErase T e x base s, base, stFindBase T) =
      (tapeErase T e x base s, base, stT T T.q0) := by
  have htag : symTag T (tapeErase T e x base s base) = tagBase := by
    rw [symTag_tapeErase T e x base s hbs]; simp
  have hdelta : (pairMachine T e).delta (stFindBase T) (tapeErase T e x base s base) =
      some (tapeErase T e x base s base, Move.stay, stT T T.q0) := by
    rw [delta_findBase]; simp only [htag, if_true]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := tapeErase T e x base s) (h := base)
    (q := stFindBase T) (w := tapeErase T e x base s base) (mv := Move.stay)
    (q' := stT T T.q0) hdelta
  rw [hstep]
  simp only [Function.update_eq_self]
  rfl

/-! ### 通用单步引理（任意带，条件只涉及当前格） -/

lemma run_one (T : ClassicalLocTM) (c : Cfg T) : runStepsFn T c 1 = cStepFn T c := rfl

lemma symOrig_encTape_lt_eq (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : n < x.length) (h0 : x.getD n false = false) :
    symOrig T (encTape T e x n) = e.bitFalse := by
  rw [symOrig_encTape_lt T e x hn, h0]; simp

lemma symOrig_encTape_lt_eq_true (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : n < x.length) (h0 : x.getD n false = true) :
    symOrig T (encTape T e x n) = e.bitTrue := by
  rw [symOrig_encTape_lt T e x hn, h0]; simp

lemma symOrig_encTape_lt_ne_endSym (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {n : ℕ}
    (hn : n < x.length) : symOrig T (encTape T e x n) ≠ e.endSym := by
  rw [symOrig_encTape_lt T e x hn]
  by_cases hc : x.getD n false = true
  · rw [hc, if_pos rfl]; exact e.hTE
  · rw [if_neg hc]; exact e.hFE

lemma cStepFn_scanEnd_gen (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (ht : t h = encTape T e x h) (hh : h < x.length) :
    cStepFn (pairMachine T e) (t, h, stScanEnd T) = (t, h + 1, stScanEnd T) := by
  have hnot : symOrig T (t h) ≠ e.endSym := by
    rw [ht]; exact symOrig_encTape_lt_ne_endSym T e x hh
  have hd : (pairMachine T e).delta (stScanEnd T) (t h) =
      some (t h, Move.right, stScanEnd T) := by
    rw [delta_scanEnd, if_neg hnot]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stScanEnd T) (w := t h) (mv := Move.right) (q' := stScanEnd T) hd
  rw [hstep]
  simp [Function.update_eq_self]

lemma cStepFn_scanEnd_end_gen (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {t : ℕ → Fin (pairMachine T e).k}
    (ht : t x.length = encTape T e x x.length) :
    cStepFn (pairMachine T e) (t, x.length, stScanEnd T) =
      (t, x.length - 1, stLeftTrue T) := by
  have hsym : symOrig T (t x.length) = e.endSym := by
    rw [ht, encTape_eq, symOrig_encSym]
  have hd : (pairMachine T e).delta (stScanEnd T) (t x.length) =
      some (t x.length, Move.left, stLeftTrue T) := by
    rw [delta_scanEnd, if_pos hsym]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := x.length)
    (q := stScanEnd T) (w := t x.length) (mv := Move.left) (q' := stLeftTrue T) hd
  rw [hstep]
  simp [Function.update_eq_self]

lemma cStepFn_leftTrue_of_false_gen (T : ClassicalLocTM) (e : CInit T)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (ho : symOrig T (t h) = e.bitFalse) (htg : symTag T (t h) = tagPlain) :
    cStepFn (pairMachine T e) (t, h, stLeftTrue T) = (t, h - 1, stLeftTrue T) := by
  have h1 : symOrig T (t h) ≠ e.bitTrue := by rw [ho]; exact e.hFT
  have h2 : symTag T (t h) ≠ tagBase := by rw [htg]; decide
  have hd : (pairMachine T e).delta (stLeftTrue T) (t h) =
      some (t h, Move.left, stLeftTrue T) := by
    rw [delta_leftTrue, if_neg h1, if_neg h2]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stLeftTrue T) (w := t h) (mv := Move.left) (q' := stLeftTrue T) hd
  rw [hstep]
  simp [Function.update_eq_self]

lemma cStepFn_leftTrue_of_base_gen (T : ClassicalLocTM) (e : CInit T)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (ho : symOrig T (t h) = e.bitFalse) (htg : symTag T (t h) = tagBase) :
    cStepFn (pairMachine T e) (t, h, stLeftTrue T) = (t, h, stReject T) := by
  have h1 : symOrig T (t h) ≠ e.bitTrue := by rw [ho]; exact e.hFT
  have hd : (pairMachine T e).delta (stLeftTrue T) (t h) =
      some (t h, Move.stay, stReject T) := by
    rw [delta_leftTrue, if_neg h1, if_pos htg]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stLeftTrue T) (w := t h) (mv := Move.stay) (q' := stReject T) hd
  rw [hstep]
  simp [Function.update_eq_self]

lemma cStepFn_leftTrue_of_true_gen (T : ClassicalLocTM) (e : CInit T)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (ho : symOrig T (t h) = e.bitTrue) :
    cStepFn (pairMachine T e) (t, h, stLeftTrue T) =
      (Function.update t h (encSym T e.endSym (symTag T (t h))), h + 1, stErase T) := by
  have hd : (pairMachine T e).delta (stLeftTrue T) (t h) =
      some (encSym T e.endSym (symTag T (t h)), Move.right, stErase T) := by
    rw [delta_leftTrue, if_pos ho]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stLeftTrue T) (w := encSym T e.endSym (symTag T (t h))) (mv := Move.right)
    (q' := stErase T) hd
  rw [hstep]
  simp

lemma cStepFn_erase_of_bit_gen (T : ClassicalLocTM) (e : CInit T)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (ho : symOrig T (t h) ≠ e.endSym) :
    cStepFn (pairMachine T e) (t, h, stErase T) =
      (Function.update t h (encSym T e.bitFalse tagPlain), h + 1, stErase T) := by
  have hd : (pairMachine T e).delta (stErase T) (t h) =
      some (encSym T e.bitFalse tagPlain, Move.right, stErase T) := by
    rw [delta_erase, if_neg ho]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stErase T) (w := encSym T e.bitFalse tagPlain) (mv := Move.right)
    (q' := stErase T) hd
  rw [hstep]
  simp

lemma cStepFn_erase_of_end_gen (T : ClassicalLocTM) (e : CInit T)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (ho : symOrig T (t h) = e.endSym) :
    cStepFn (pairMachine T e) (t, h, stErase T) =
      (Function.update t h (encSym T e.bitFalse tagPlain), h + 1, stFindBase T) := by
  have hd : (pairMachine T e).delta (stErase T) (t h) =
      some (encSym T e.bitFalse tagPlain, Move.right, stFindBase T) := by
    rw [delta_erase, if_pos ho]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stErase T) (w := encSym T e.bitFalse tagPlain) (mv := Move.right)
    (q' := stFindBase T) hd
  rw [hstep]
  simp

lemma cStepFn_findBase_of_plain_gen (T : ClassicalLocTM) (e : CInit T)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (htg : symTag T (t h) ≠ tagBase) :
    cStepFn (pairMachine T e) (t, h, stFindBase T) = (t, h - 1, stFindBase T) := by
  have hd : (pairMachine T e).delta (stFindBase T) (t h) =
      some (t h, Move.left, stFindBase T) := by
    rw [delta_findBase, if_neg htg]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stFindBase T) (w := t h) (mv := Move.left) (q' := stFindBase T) hd
  rw [hstep]
  simp [Function.update_eq_self]

lemma cStepFn_findBase_of_base_gen (T : ClassicalLocTM) (e : CInit T)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (htg : symTag T (t h) = tagBase) :
    cStepFn (pairMachine T e) (t, h, stFindBase T) = (t, h, stT T T.q0) := by
  have hd : (pairMachine T e).delta (stFindBase T) (t h) =
      some (t h, Move.stay, stT T T.q0) := by
    rw [delta_findBase, if_pos htg]
  have hstep := cStep_of_delta (T := pairMachine T e) (tape := t) (h := h)
    (q := stFindBase T) (w := t h) (mv := Move.stay) (q' := stT T T.q0) hd
  rw [hstep]
  simp [Function.update_eq_self]

/-! ### 扫描阶段：从输入起点到 `checkP1` -/

lemma run_scan_false (T : ClassicalLocTM) (e : CInit T) (x : List Bool) :
    ∀ (m k : ℕ), k + m ≤ x.length →
      (∀ j < m, x.getD (k + j) false = false) →
      runStepsFn (pairMachine T e) (encTape T e x, k, stScan T) m =
        (encTape T e x, k + m, stScan T) := by
  intro m
  induction m with
  | zero => intro k _ _; simp [runStepsFn]
  | succ m ih =>
      intro k hkm hfalse
      have hk : k < x.length := by omega
      have h0 : x.getD k false = false := by simpa using hfalse 0 (by omega)
      have hstep := cStepFn_scan_false T e x hk h0
      rw [show m + 1 = 1 + m by omega, runStepsFn_add, run_one, hstep]
      rw [ih (k + 1) (by omega) (fun j hj => by
        have h := hfalse (j + 1) (by omega)
        have heq : k + (j + 1) = (k + 1) + j := by omega
        rwa [heq] at h)]
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma run_scan_to_true (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {k p : ℕ}
    (hkp : k ≤ p) (hpN : p < x.length)
    (hfalse : ∀ j, k ≤ j → j < p → x.getD j false = false)
    (htrue : x.getD p false = true) :
    runStepsFn (pairMachine T e) (encTape T e x, k, stScan T) (p - k + 1) =
      (encTape T e x, p + 1, stCheckP1 T) := by
  have hscan := run_scan_false T e x (k := k) (m := p - k) (by omega)
    (fun j hj => hfalse (k + j) (by omega) (by omega))
  have hk' : k + (p - k) = p := by omega
  rw [hk'] at hscan
  rw [show p - k + 1 = (p - k) + 1 by omega, runStepsFn_succ, hscan]
  exact cStepFn_scan_true T e x hpN htrue

lemma run_start_to_checkP1 (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {p : ℕ}
    (hp : firstTrue x = some p) :
    runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x) (p + 1) =
      (encTape T e x, p + 1, stCheckP1 T) := by
  obtain ⟨hpN, hptrue, hpf⟩ := (firstTrue_some_iff x p).mp hp
  cases p with
  | zero =>
      have hx : 0 < x.length := hpN
      have h0 : x.getD 0 false = true := by simpa using hptrue
      have hstart := cStepFn_start_true T e x hx h0
      rw [show 0 + 1 = 1 by omega, run_one]
      exact hstart
  | succ p' =>
      have hx : 0 < x.length := by omega
      have h0 : x.getD 0 false = false := by simpa using hpf 0 (by omega)
      have hstart := cStepFn_start_false T e x hx h0
      have h1 : runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x) 1 =
          (encTape T e x, 1, stScan T) := by
        rw [run_one]; exact hstart
      have hscan := run_scan_to_true T e x (k := 1) (p := p' + 1) (by omega) hpN
        (fun j hj1 hj2 => by
          have h := hpf j (by omega)
          simpa using h)
        (by simpa using hptrue)
      rw [show p' + 1 + 1 = 1 + (p' + 1) by omega, runStepsFn_add, h1]
      rw [show 1 + (p' + 1) = p' + 1 + 1 by omega]
      rw [show (p' + 1) - 1 + 1 = p' + 1 by omega] at hscan
      exact hscan

lemma run_scanEnd_gen (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {t : ℕ → Fin (pairMachine T e).k} {h : ℕ}
    (hh : h ≤ x.length)
    (hagree : ∀ j, h ≤ j → j ≤ x.length → t j = encTape T e x j) :
    runStepsFn (pairMachine T e) (t, h, stScanEnd T) (x.length - h + 1) =
      (t, x.length - 1, stLeftTrue T) := by
  have aux : ∀ d, d ≤ x.length - h →
      runStepsFn (pairMachine T e) (t, x.length - d, stScanEnd T) (d + 1) =
        (t, x.length - 1, stLeftTrue T) := by
    intro d
    induction d with
    | zero =>
        intro _
        rw [show x.length - 0 = x.length by omega, Nat.zero_add, run_one]
        exact cStepFn_scanEnd_end_gen T e x (hagree x.length (by omega) (by omega))
    | succ d ih =>
        intro hd
        have hd' : d ≤ x.length - h := by omega
        have hlt : x.length - (d + 1) < x.length := by omega
        have hle : h ≤ x.length - (d + 1) := by omega
        have hag : t (x.length - (d + 1)) = encTape T e x (x.length - (d + 1)) :=
          hagree _ hle (by omega)
        have hstep := cStepFn_scanEnd_gen T e x hag hlt
        rw [show d + 1 + 1 = 1 + (d + 1) by omega, runStepsFn_add, run_one, hstep]
        have heq : x.length - (d + 1) + 1 = x.length - d := by omega
        rw [heq]
        exact ih hd'
  have hd := aux (x.length - h) (by omega)
  have heq : x.length - (x.length - h) = h := by omega
  rw [heq] at hd
  rw [show x.length - h + 1 = (x.length - h) + 1 by omega]
  exact hd

lemma run_parser_to_leftTrue (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {p : ℕ}
    (hp : firstTrue x = some p)
    (hp1 : p + 1 < x.length)
    (hfalse1 : x.getD (p + 1) false = false)
    (hbase : p + 2 < x.length) :
    runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x) (x.length + 1) =
      (tapeBase T e x (p + 2), x.length - 1, stLeftTrue T) := by
  obtain ⟨hpN, hptrue, hpf⟩ := (firstTrue_some_iff x p).mp hp
  have h1 := run_start_to_checkP1 T e x hp
  have h2 : runStepsFn (pairMachine T e) (encTape T e x, p + 1, stCheckP1 T) 1 =
      (encTape T e x, p + 2, stAtBase T) := by
    rw [run_one]; exact cStepFn_checkP1_false T e x hp1 hfalse1
  have h3 : runStepsFn (pairMachine T e) (encTape T e x, p + 2, stAtBase T) 1 =
      (tapeBase T e x (p + 2), p + 3, stScanEnd T) := by
    rw [run_one]; exact cStepFn_atBase_cont T e x hbase
  have hscan := run_scanEnd_gen T e x (t := tapeBase T e x (p + 2)) (h := p + 3)
    (by omega) (fun j hj1 hj2 => by
      rw [tapeBase_of_ne T e x (p + 2) (by omega)])
  have hlen : x.length - (p + 3) + 1 = x.length - (p + 2) := by omega
  rw [hlen] at hscan
  rw [show x.length + 1 = (p + 1) + (1 + (1 + (x.length - (p + 2)))) by omega]
  rw [runStepsFn_add, h1]
  rw [runStepsFn_add, h2]
  rw [runStepsFn_add, h3]
  exact hscan

/-! ### 向左扫描 `true`：`leftTrue` 阶段 -/

lemma run_leftTrue_false (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s h : ℕ} (hbs : base ≤ s) (hsh : s ≤ h) (hhN : h < x.length)
    (hfalse : ∀ j, s < j → j ≤ h → x.getD j false = false) :
    runStepsFn (pairMachine T e) (tapeBase T e x base, h, stLeftTrue T) (h - s) =
      (tapeBase T e x base, s, stLeftTrue T) := by
  have aux : ∀ d, s + d < x.length →
      (∀ j, s < j → j ≤ s + d → x.getD j false = false) →
      runStepsFn (pairMachine T e) (tapeBase T e x base, s + d, stLeftTrue T) d =
        (tapeBase T e x base, s, stLeftTrue T) := by
    intro d
    induction d with
    | zero => intro _ _; simp [runStepsFn]
    | succ d ih =>
        intro hlt hfalse'
        have h0 : x.getD (s + (d + 1)) false = false :=
          hfalse' (s + (d + 1)) (by omega) (by omega)
        have hnotbase : s + (d + 1) ≠ base := by omega
        have ho : symOrig T (tapeBase T e x base (s + (d + 1))) = e.bitFalse := by
          rw [symOrig_tapeBase]
          exact symOrig_encTape_lt_eq T e x hlt h0
        have htg : symTag T (tapeBase T e x base (s + (d + 1))) = tagPlain := by
          rw [symTag_tapeBase]; simp [hnotbase]
        have hstep := cStepFn_leftTrue_of_false_gen (T := T) (e := e)
          (t := tapeBase T e x base) (h := s + (d + 1)) ho htg
        rw [show d + 1 = 1 + d by omega, runStepsFn_add, run_one]
        rw [show s + (1 + d) = s + (d + 1) by omega, hstep]
        have heq : s + (d + 1) - 1 = s + d := by omega
        rw [heq]
        exact ih (by omega) (fun j hj1 hj2 => hfalse' j hj1 (by omega))
  have hlt : s + (h - s) < x.length := by omega
  have := aux (h - s) hlt (fun j hj1 hj2 => hfalse j hj1 (by omega))
  rwa [show s + (h - s) = h by omega] at this

lemma run_leftTrue_reject (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base h : ℕ} (hbN : base < x.length) (hbh : base ≤ h) (hhN : h < x.length)
    (hfalse : ∀ j, base ≤ j → j ≤ h → x.getD j false = false) :
    runStepsFn (pairMachine T e) (tapeBase T e x base, h, stLeftTrue T) (h - base + 1) =
      (tapeBase T e x base, base, stReject T) := by
  have hrun := run_leftTrue_false T e x (base := base) (s := base) (h := h)
    (le_refl base) hbh hhN (fun j hj1 hj2 => hfalse j (by omega) hj2)
  rw [show h - base + 1 = (h - base) + 1 by omega, runStepsFn_succ, hrun]
  exact cStepFn_leftTrue_base T e x hbN (hfalse base (le_refl base) hbh)

lemma run_leftTrue_found (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s h : ℕ} (hbs : base ≤ s) (hsh : s ≤ h) (hsN : s < x.length)
    (hhN : h < x.length)
    (hfalse : ∀ j, s < j → j ≤ h → x.getD j false = false)
    (htrue : x.getD s false = true) :
    runStepsFn (pairMachine T e) (tapeBase T e x base, h, stLeftTrue T) (h - s + 1) =
      (tapeSep T e x base s, s + 1, stErase T) := by
  have hrun := run_leftTrue_false T e x (base := base) (s := s) (h := h)
    hbs hsh hhN hfalse
  rw [show h - s + 1 = (h - s) + 1 by omega, runStepsFn_succ, hrun]
  exact cStepFn_leftTrue_true T e x hbs hsN htrue

/-! ### 擦除阶段与定位 `base` -/

lemma run_erase (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) :
    runStepsFn (pairMachine T e) (tapeSep T e x base s, s + 1, stErase T) (x.length - s) =
      (tapeErase T e x base s, x.length + 1, stFindBase T) := by
  have aux : ∀ d, d ≤ x.length - s - 1 →
      runStepsFn (pairMachine T e)
          (tapeAfter T e x base s (x.length - d), x.length - d, stErase T) (d + 1) =
        (tapeErase T e x base s, x.length + 1, stFindBase T) := by
    intro d
    induction d with
    | zero =>
        intro _
        rw [show x.length - 0 = x.length by omega, run_one]
        exact cStepFn_erase_end T e x hbs hsN
    | succ d ih =>
        intro hd
        have hd' : d ≤ x.length - s - 1 := by omega
        have hlt : x.length - (d + 1) < x.length := by omega
        have hsh : s < x.length - (d + 1) := by omega
        rw [show d + 1 + 1 = 1 + (d + 1) by omega, runStepsFn_add, run_one,
          cStepFn_erase_cont T e x hbs hsh hlt]
        have heq : x.length - (d + 1) + 1 = x.length - d := by omega
        rw [heq]
        exact ih hd'
  have hd : x.length - s - 1 ≤ x.length - s - 1 := le_refl _
  have hrun := aux (x.length - s - 1) hd
  have heq : x.length - (x.length - s - 1) = s + 1 := by omega
  rw [heq] at hrun
  rw [show x.length - s = (x.length - s - 1) + 1 by omega]
  rw [← tapeAfter_succ_eq_tapeSep T e x base s]
  exact hrun

lemma run_findBase_aux (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) :
    ∀ d, d ≤ x.length + 1 - base →
      runStepsFn (pairMachine T e)
          (tapeErase T e x base s, base + d, stFindBase T) (d + 1) =
        (tapeErase T e x base s, base, stT T T.q0) := by
  intro d
  induction d with
  | zero =>
      intro _
      rw [Nat.add_zero, run_one]
      exact cStepFn_findBase_base T e x hbs hsN
  | succ d ih =>
      intro hd
      have hgt : base < base + (d + 1) := by omega
      have hstep := cStepFn_findBase_plain T e x hbs hsN hgt
      rw [show d + 1 + 1 = 1 + (d + 1) by omega, runStepsFn_add, run_one, hstep]
      have heq : base + (d + 1) - 1 = base + d := by omega
      rw [heq]
      exact ih (by omega)

lemma run_findBase (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) :
    runStepsFn (pairMachine T e) (tapeErase T e x base s, x.length + 1, stFindBase T)
        (x.length + 2 - base) =
      (tapeErase T e x base s, base, stT T T.q0) := by
  have hd := run_findBase_aux T e x (base := base) (s := s) hbs hsN (x.length + 1 - base)
    (le_refl _)
  have heq : base + (x.length + 1 - base) = x.length + 1 := by omega
  rw [heq] at hd
  rw [show x.length + 2 - base = (x.length + 1 - base) + 1 by omega]
  exact hd

/-! ### 解析阶段的完整执行 -/

lemma run_no_true (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    (hnone : firstTrue x = none) :
    runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x) (x.length + 1) =
      (encTape T e x, x.length, stReject T) := by
  have hall := (firstTrue_none_iff x).mp hnone
  cases x with
  | nil =>
      rw [show ([] : List Bool).length = 0 by rfl, Nat.zero_add, run_one]
      exact cStepFn_start_end T e
  | cons b rest =>
      have hlen : (b :: rest).length = rest.length + 1 := rfl
      have hx0 : 0 < (b :: rest).length := by simp
      have h0 : (b :: rest).getD 0 false = false := by simpa using hall 0 (by simp)
      have hstart := cStepFn_start_false T e (b :: rest) hx0 h0
      have h1 : runStepsFn (pairMachine T e)
          (cStart (pairMachine T e) (pairInit T e) (b :: rest)) 1 =
          (encTape T e (b :: rest), 1, stScan T) := by
        rw [run_one]; exact hstart
      have hscan := run_scan_false T e (b :: rest) (m := rest.length) (k := 1)
        (by rw [hlen]; omega)
        (fun j hj => by
          have h := hall (1 + j) (by rw [hlen]; omega)
          simpa using h)
      have heq : 1 + rest.length = (b :: rest).length := by rw [hlen]; omega
      rw [heq] at hscan
      have hend := cStepFn_scan_end T e (b :: rest)
      rw [show (b :: rest).length + 1 = 1 + (rest.length + 1) by rw [hlen]; omega]
      rw [runStepsFn_add, h1]
      rw [runStepsFn_add, hscan, run_one]
      exact hend

lemma run_checkP1_reject (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {p : ℕ}
    (hp : firstTrue x = some p)
    (hcond : p + 1 = x.length ∨ (p + 1 < x.length ∧ x.getD (p + 1) false = true)) :
    runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x) (p + 2) =
      (encTape T e x, p + 1, stReject T) := by
  have h1 := run_start_to_checkP1 T e x hp
  rw [show p + 2 = (p + 1) + 1 by omega, runStepsFn_succ, h1]
  exact cStepFn_checkP1_reject T e x hcond

lemma run_atBase_end_reject (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {p : ℕ}
    (hp : firstTrue x = some p)
    (hp1 : p + 1 < x.length) (hfalse1 : x.getD (p + 1) false = false)
    (hN : p + 2 = x.length) :
    runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x) (p + 3) =
      (encTape T e x, x.length, stReject T) := by
  have h1 := run_start_to_checkP1 T e x hp
  have h2 : runStepsFn (pairMachine T e) (encTape T e x, p + 1, stCheckP1 T) 1 =
      (encTape T e x, p + 2, stAtBase T) := by
    rw [run_one]; exact cStepFn_checkP1_false T e x hp1 hfalse1
  have h3 := cStepFn_atBase_end T e x
  rw [show p + 3 = (p + 1) + (1 + 1) by omega, runStepsFn_add, h1]
  rw [runStepsFn_add, h2, run_one]
  rw [hN]
  exact h3

lemma run_parser_reject_after_left (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {p s : ℕ}
    (hp : firstTrue x = some p)
    (hp1 : p + 1 < x.length) (hfalse1 : x.getD (p + 1) false = false)
    (hbase : p + 2 < x.length)
    (hlast : lastTrue x = some s) (hsbase : s < p + 2) :
    runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x)
        (2 * x.length + 1 - (p + 2)) =
      (tapeBase T e x (p + 2), p + 2, stReject T) := by
  obtain ⟨hsN, hstrue, hsmax⟩ := (lastTrue_some_iff x s).mp hlast
  have h1 := run_parser_to_leftTrue T e x hp hp1 hfalse1 hbase
  have hrun := run_leftTrue_reject T e x (base := p + 2) (h := x.length - 1) hbase
    (by omega) (by omega)
    (fun j hj1 hj2 => by
      have h := hsmax j (by omega) (by omega)
      exact h)
  have hrun' : runStepsFn (pairMachine T e)
      (tapeBase T e x (p + 2), x.length - 1, stLeftTrue T) (x.length - (p + 2)) =
      (tapeBase T e x (p + 2), p + 2, stReject T) := by
    rwa [show x.length - 1 - (p + 2) + 1 = x.length - (p + 2) by omega] at hrun
  rw [show 2 * x.length + 1 - (p + 2) = (x.length + 1) + (x.length - (p + 2)) by omega]
  rw [runStepsFn_add, h1]
  exact hrun'

lemma run_parser_pair (T : ClassicalLocTM) (e : CInit T) (x : List Bool) {p s : ℕ}
    (hp : firstTrue x = some p)
    (hp1 : p + 1 < x.length) (hfalse1 : x.getD (p + 1) false = false)
    (hbase : p + 2 < x.length)
    (hlast : lastTrue x = some s) (hbs : p + 2 ≤ s) :
    runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x)
        (4 * x.length + 1 - 2 * s - p) =
      (tapeErase T e x (p + 2) s, p + 2, stT T T.q0) := by
  obtain ⟨hsN, hstrue, hsmax⟩ := (lastTrue_some_iff x s).mp hlast
  have h1 := run_parser_to_leftTrue T e x hp hp1 hfalse1 hbase
  have h2 := run_leftTrue_found T e x (base := p + 2) (s := s) (h := x.length - 1)
    hbs (by omega) hsN (by omega) (fun j hj1 hj2 => hsmax j hj1 (by omega)) hstrue
  have h2' : runStepsFn (pairMachine T e)
      (tapeBase T e x (p + 2), x.length - 1, stLeftTrue T) (x.length - s) =
      (tapeSep T e x (p + 2) s, s + 1, stErase T) := by
    rwa [show x.length - 1 - s + 1 = x.length - s by omega] at h2
  have h3 := run_erase T e x (base := p + 2) (s := s) hbs hsN
  have h4 := run_findBase T e x (base := p + 2) (s := s) hbs hsN
  have h4' : runStepsFn (pairMachine T e)
      (tapeErase T e x (p + 2) s, x.length + 1, stFindBase T) (x.length + 2 - (p + 2)) =
      (tapeErase T e x (p + 2) s, p + 2, stT T T.q0) := h4
  rw [show 4 * x.length + 1 - 2 * s - p =
      (x.length + 1) + ((x.length - s) +
        ((x.length - s) + (x.length + 2 - (p + 2)))) by omega]
  rw [runStepsFn_add, h1]
  rw [runStepsFn_add, h2']
  rw [runStepsFn_add, h3]
  exact h4'

/-! ### 模拟阶段：`T` 与检查器 `C` 的逐步对应 -/

/-- `tapeErase` 在 `base` 之后的段恰为 `cEncode T e (uOf x base s)` 的平移，
且 `base` 处带 `tagBase` 标签。 -/
lemma tapeErase_shift (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) (j : ℕ) :
    tapeErase T e x base s (base + j) =
      encSym T (cEncode T e (uOf x base s) j) (if j = 0 then tagBase else tagPlain) := by
  have hlen : (uOf x base s).length = s - base := length_uOf x hbs (le_of_lt hsN)
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.add_zero]
    rw [tapeErase_of_le T e x base s hbs]
    by_cases hsb : s = base
    · subst s
      rw [tapeSep_self]
      have hu0 : (uOf x base base).length = 0 := by
        rw [length_uOf x (le_refl base) (le_of_lt hsN)]; omega
      have hc : cEncode T e (uOf x base base) 0 = e.endSym := by
        unfold cEncode
        rw [dif_neg (by omega), if_pos (by omega)]
      rw [hc]
      simp
    · have hne : base ≠ s := by omega
      rw [tapeSep_of_ne T e x base s hne, tapeBase_self]
      rw [symOrig_encTape_lt T e x (by omega : base < x.length)]
      have hu_pos : 0 < (uOf x base s).length := by
        rw [hlen]; omega
      have hc : cEncode T e (uOf x base s) 0 =
          if x.getD base false then e.bitTrue else e.bitFalse := by
        rw [cEncode_T_lt T e _ hu_pos]
        congr 1
        rw [getD_uOf]
        simp [show 0 < s - base by omega]
      rw [hc]
      simp
  · have hjpos : 0 < j := by omega
    by_cases hlt : base + j < s
    · rw [tapeErase_of_le T e x base s (by omega)]
      rw [tapeSep_of_ne T e x base s (by omega)]
      rw [tapeBase_of_ne T e x base (by omega)]
      rw [encTape_lt T e x (by omega)]
      have hjlt : j < (uOf x base s).length := by rw [hlen]; omega
      rw [cEncode_T_lt T e _ hjlt]
      have hgu : (uOf x base s).getD j false = x.getD (base + j) false := by
        rw [getD_uOf]; simp [show j < s - base by omega]
      rw [hgu]
      simp [show j ≠ 0 by omega]
    · by_cases heq : base + j = s
      · rw [heq, tapeErase_of_le T e x base s (le_refl s), tapeSep_self]
        have hsb : s ≠ base := by omega
        have hjlen : j = (uOf x base s).length := by rw [hlen]; omega
        have hc : cEncode T e (uOf x base s) j = e.endSym := by
          rw [hjlen]; exact cEncode_T_eq T e _
        rw [hc]
        simp [show j ≠ 0 by omega, hsb]
      · have hgt : s < base + j := by omega
        rw [tapeErase_of_gt T e x base s hgt]
        have hjgt : (uOf x base s).length < j := by rw [hlen]; omega
        rw [cEncode_T_gt T e _ hjgt]
        simp [show j ≠ 0 by omega]

/-- 检查器格局与 `T` 格局的模拟关系（带头位置平移 `base` 与 `tagBase` 标签）。 -/
def SimRel (T : ClassicalLocTM) (e : CInit T) (base : ℕ)
    (c : Cfg (pairMachine T e)) (cT : Cfg T) : Prop :=
  c.2.1 = base + cT.2.1 ∧
  (∀ j : ℕ, c.1 (base + j) =
      encSym T (cT.1 j) (if j = 0 then tagBase else tagPlain)) ∧
  c.2.2 = stT T cT.2.2

lemma moveHead_sim (base hT : ℕ) (tag : Fin 2) (mv : Move)
    (htag : tag = if hT = 0 then tagBase else tagPlain) :
    moveHead (if tag = tagBase ∧ mv = Move.left then Move.stay else mv) (base + hT) =
      base + moveHead mv hT := by
  cases mv with
  | left =>
      by_cases h0 : hT = 0
      · subst h0
        rw [htag]
        simp [moveHead_stay]
      · have hne : tag ≠ tagBase := by
          rw [htag]; simp [h0, show tagPlain ≠ tagBase by decide]
        rw [if_neg (by simp [hne]), moveHead_left, moveHead_left]
        omega
  | stay =>
      have hcond : ¬ (tag = tagBase ∧ Move.stay = Move.left) := by simp
      rw [if_neg hcond]
      simp only [moveHead_stay]
  | right =>
      have hcond : ¬ (tag = tagBase ∧ Move.right = Move.left) := by simp
      rw [if_neg hcond]
      simp only [moveHead_right]
      omega

lemma simStep_halting (T : ClassicalLocTM) (e : CInit T) (base : ℕ)
    {c : Cfg (pairMachine T e)} {cT : Cfg T}
    (h : SimRel T e base c cT) :
    CHalting (pairMachine T e) c ↔ CHalting T cT := by
  rcases c with ⟨tc, hc, qc⟩
  rcases cT with ⟨tT, hT, qT⟩
  rcases h with ⟨hhead, htape, hstate⟩
  dsimp only at hhead htape hstate
  subst hc
  subst qc
  have hread : tc (base + hT) = encSym T (tT hT) (if hT = 0 then tagBase else tagPlain) :=
    htape hT
  change (pairMachine T e).delta (stT T qT) (tc (base + hT)) = none ↔
    T.delta qT (tT hT) = none
  rw [hread, delta_T, symOrig_encSym]
  cases T.delta qT (tT hT) with
  | none => simp
  | some r => simp

lemma simStep_sim (T : ClassicalLocTM) (e : CInit T) (base : ℕ)
    {c : Cfg (pairMachine T e)} {cT : Cfg T}
    (h : SimRel T e base c cT) :
    SimRel T e base (cStepFn (pairMachine T e) c) (cStepFn T cT) := by
  rcases c with ⟨tc, hc, qc⟩
  rcases cT with ⟨tT, hT, qT⟩
  rcases h with ⟨hhead, htape, hstate⟩
  dsimp only at hhead htape hstate
  subst hc
  subst qc
  have hread : tc (base + hT) = encSym T (tT hT) (if hT = 0 then tagBase else tagPlain) :=
    htape hT
  cases hd : T.delta qT (tT hT) with
  | none =>
      have hhaltT : CHalting T (tT, hT, qT) := hd
      have hhaltC : CHalting (pairMachine T e) (tc, base + hT, stT T qT) := by
        show (pairMachine T e).delta (stT T qT) (tc (base + hT)) = none
        rw [hread, delta_T, symOrig_encSym, hd]
      rw [cStepFn_eq_of_halt hhaltT, cStepFn_eq_of_halt hhaltC]
      exact ⟨rfl, htape, rfl⟩
  | some r =>
      rcases r with ⟨a', mv, q'⟩
      have hTstep : cStepFn T (tT, hT, qT) =
          (Function.update tT hT a', moveHead mv hT, q') :=
        cStep_of_delta (T := T) hd
      set tag : Fin 2 := if hT = 0 then tagBase else tagPlain with htagdef
      have htag : tag = if hT = 0 then tagBase else tagPlain := htagdef
      have hsymTag : symTag T (encSym T (tT hT) tag) = tag := symTag_encSym T _ _
      have hdeltaC : (pairMachine T e).delta (stT T qT) (tc (base + hT)) =
          some (encSym T a' tag,
            (if tag = tagBase ∧ mv = Move.left then Move.stay else mv), stT T q') := by
        rw [hread, delta_T, symOrig_encSym, hsymTag, hd]
      have hCstep : cStepFn (pairMachine T e) (tc, base + hT, stT T qT) =
          (Function.update tc (base + hT) (encSym T a' tag),
            moveHead (if tag = tagBase ∧ mv = Move.left then Move.stay else mv) (base + hT),
            stT T q') :=
        cStep_of_delta (T := pairMachine T e) hdeltaC
      rw [hTstep, hCstep]
      refine ⟨?_, ?_, rfl⟩
      · exact moveHead_sim base hT tag mv htag
      · intro j
        dsimp only
        by_cases hj : j = hT
        · subst hj
          rw [Function.update_self, Function.update_self]
        · have hne : base + j ≠ base + hT := by omega
          rw [Function.update_of_ne hne, Function.update_of_ne hj]
          exact htape j

lemma simRun (T : ClassicalLocTM) (e : CInit T) (base : ℕ)
    (c0 : Cfg (pairMachine T e)) (cT0 : Cfg T) (h0 : SimRel T e base c0 cT0) :
    ∀ k : ℕ, SimRel T e base (runStepsFn (pairMachine T e) c0 k) (runStepsFn T cT0 k) := by
  intro k
  induction k generalizing c0 cT0 with
  | zero => exact h0
  | succ k ih =>
      rw [runStepsFn_succ, runStepsFn_succ]
      exact simStep_sim T e base (ih c0 cT0 h0)

lemma simRun_halting (T : ClassicalLocTM) (e : CInit T) (base : ℕ)
    (c0 : Cfg (pairMachine T e)) (cT0 : Cfg T) (h0 : SimRel T e base c0 cT0) (k : ℕ) :
    CHalting (pairMachine T e) (runStepsFn (pairMachine T e) c0 k) ↔
      CHalting T (runStepsFn T cT0 k) :=
  simStep_halting T e base (simRun T e base c0 cT0 h0 k)

lemma simRel_init (T : ClassicalLocTM) (e : CInit T) (x : List Bool)
    {base s : ℕ} (hbs : base ≤ s) (hsN : s < x.length) :
    SimRel T e base (tapeErase T e x base s, base, stT T T.q0)
      (cStart T e (uOf x base s)) := by
  refine ⟨?_, ?_, rfl⟩
  · show base = base + 0
    omega
  · intro j
    exact tapeErase_shift T e x hbs hsN j

/-! ## 第 3 级：停机时间界、`InP_Classical` 与 `pairCheckCompiler` -/

lemma cStepFn_eq_of_cStep {T : ClassicalLocTM} {c c' : Cfg T} (h : CStep T c c') :
    cStepFn T c = c' := by
  obtain ⟨r, hd, hc⟩ := h
  unfold cStepFn
  rw [hd]
  exact hc.symm

lemma cReach_runStepsFn {T : ClassicalLocTM} {c0 c : Cfg T} (h : CReach T c0 c) :
    ∃ k : ℕ, c = runStepsFn T c0 k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
      obtain ⟨k, rfl⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [runStepsFn_succ, cStepFn_eq_of_cStep hstep]

lemma cReach_runStepsFn_of_any (T : ClassicalLocTM) (c0 : Cfg T) (k : ℕ) :
    CReach T c0 (runStepsFn T c0 k) := by
  induction k with
  | zero => exact Reach.refl _
  | succ k ih =>
      by_cases h : CHalting T (runStepsFn T c0 k)
      · rw [runStepsFn_succ, cStepFn_eq_of_halt h]
        exact ih
      · rw [runStepsFn_succ]
        exact Reach.tail ih (cStepFn_step_of_not_halt h)

lemma cRunSteps_le_of_halting (T : ClassicalLocTM) :
    ∀ (c : Cfg T) (k : ℕ) (c' : Cfg T) (N : ℕ),
      CHalting T (runStepsFn T c N) → CRunSteps T c k c' → k ≤ N := by
  intro c k
  induction k generalizing c with
  | zero => intro c' N _ _; omega
  | succ k ih =>
      intro c' N hh hrun
      obtain ⟨c1, hstep, hrest⟩ := cRunSteps_succ_cases hrun
      cases N with
      | zero =>
          exact absurd hstep ((cHalting_iff_no_step T c).mp hh _)
      | succ N' =>
          have hc : ¬ CHalting T c := by
            intro hc
            exact absurd hstep ((cHalting_iff_no_step T c).mp hc _)
          have hc1eq : c1 = cStepFn T c :=
            cStep_functional T hstep (cStepFn_step_of_not_halt hc)
          have hhalt' : CHalting T (runStepsFn T c1 N') := by
            rw [hc1eq]
            exact hh
          have hle := ih c1 c' N' hhalt' hrest
          omega

lemma timeBoundedFrom_of_halting_at {T : ClassicalLocTM} {c : Cfg T} {N T' : ℕ}
    (hN : N ≤ T') (hhalt : CHalting T (runStepsFn T c N)) :
    CTimeBoundedFrom T c T' := by
  intro c' k hrun
  have hle := cRunSteps_le_of_halting T c k c' N hhalt hrun
  omega

lemma pairHalting_reject (T : ClassicalLocTM) (e : CInit T)
    (tape : ℕ → Fin (pairMachine T e).k) (h : ℕ) :
    CHalting (pairMachine T e) (tape, h, stReject T) :=
  delta_reject T e (tape h)

lemma arith_polyC_parser (N d C0 : ℕ) :
    4 * N + 1 ≤ (5 + C0) * (N + 1) ^ (d + 1) := by
  have h1 : N + 1 ≤ (N + 1) ^ (d + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero d) (N + 1)
  have h2 : 5 * (N + 1) ≤ 5 * (N + 1) ^ (d + 1) := Nat.mul_le_mul_left 5 h1
  have h3 : 5 * (N + 1) ^ (d + 1) ≤ (5 + C0) * (N + 1) ^ (d + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

lemma poly_le_polyC (poly : ℕ → ℕ) (d C0 : ℕ) (hpoly : ∀ n, poly n ≤ C0 * (n + 1) ^ d)
    {L N : ℕ} (hLN : L ≤ N) :
    poly L ≤ C0 * (N + 1) ^ (d + 1) := by
  have h1 : (L + 1) ^ d ≤ (N + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have h2 : (N + 1) ^ d ≤ (N + 1) ^ (d + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < N + 1) (Nat.le_succ d)
  calc
    poly L ≤ C0 * (L + 1) ^ d := hpoly L
    _ ≤ C0 * (N + 1) ^ d := Nat.mul_le_mul_left C0 h1
    _ ≤ C0 * (N + 1) ^ (d + 1) := Nat.mul_le_mul_left C0 h2

lemma pairMachine_halts_bound (T : ClassicalLocTM) (e : CInit T)
    (poly : ℕ → ℕ) (d C0 : ℕ) (hpoly : ∀ n, poly n ≤ C0 * (n + 1) ^ d)
    (htime : ∀ u : List Bool, CTimeBoundedFrom T (cStart T e u) (poly u.length))
    (x : List Bool) :
    ∃ t0 : ℕ, t0 ≤ (5 + C0) * (x.length + 1) ^ (d + 1) ∧
      CHalting (pairMachine T e)
        (runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x) t0) := by
  cases hft : firstTrue x with
  | none =>
      refine ⟨x.length + 1, ?_, ?_⟩
      · exact le_trans (by omega) (arith_polyC_parser x.length d C0)
      · rw [run_no_true T e x hft]
        exact pairHalting_reject T e (encTape T e x) x.length
  | some p =>
      obtain ⟨hpN, hptrue, hpf⟩ := (firstTrue_some_iff x p).mp hft
      by_cases hp1 : p + 1 < x.length
      · by_cases hx1 : x.getD (p + 1) false = true
        · have hrun := run_checkP1_reject T e x hft (Or.inr ⟨hp1, hx1⟩)
          refine ⟨p + 2, ?_, ?_⟩
          · exact le_trans (by omega) (arith_polyC_parser x.length d C0)
          · rw [hrun]
            exact pairHalting_reject T e (encTape T e x) (p + 1)
        · have hfalse1 : x.getD (p + 1) false = false := by
            cases hb : x.getD (p + 1) false <;> simp_all
          by_cases hN2 : p + 2 = x.length
          · have hrun := run_atBase_end_reject T e x hft hp1 hfalse1 hN2
            refine ⟨p + 3, ?_, ?_⟩
            · exact le_trans (by omega) (arith_polyC_parser x.length d C0)
            · rw [hrun]
              exact pairHalting_reject T e (encTape T e x) x.length
          · have hbase : p + 2 < x.length := by omega
            cases hlast : lastTrue x with
            | none =>
                exfalso
                have h := (lastTrue_none_iff x).mp hlast p hpN
                rw [hptrue] at h
                simp at h
            | some s =>
                obtain ⟨hsN, hstrue, hsmax⟩ := (lastTrue_some_iff x s).mp hlast
                by_cases hsbase : s < p + 2
                · have hrun := run_parser_reject_after_left T e x hft hp1 hfalse1
                    hbase hlast hsbase
                  refine ⟨2 * x.length + 1 - (p + 2), ?_, ?_⟩
                  · exact le_trans (by omega) (arith_polyC_parser x.length d C0)
                  · rw [hrun]
                    exact pairHalting_reject T e (tapeBase T e x (p + 2)) (p + 2)
                · have hbs : p + 2 ≤ s := by omega
                  let u := uOf x (p + 2) s
                  let ksim := 4 * x.length + 1 - 2 * s - p
                  have hrun := run_parser_pair T e x hft hp1 hfalse1 hbase hlast hbs
                  have hinit := simRel_init T e x (base := p + 2) (s := s) hbs hsN
                  have hulen : u.length = s - (p + 2) := length_uOf x hbs (le_of_lt hsN)
                  have htime' : CTimeBoundedFrom T (cStart T e u) (poly (s - (p + 2))) := by
                    have h := htime u
                    rwa [hulen] at h
                  have hThalt : CHalting T (runStepsFn T (cStart T e u) (poly (s - (p + 2)))) :=
                    runStepsFn_halts_of_timeBounded T (cStart T e u) _ htime'
                  have hCsim : CHalting (pairMachine T e)
                      (runStepsFn (pairMachine T e)
                        (tapeErase T e x (p + 2) s, p + 2, stT T T.q0) (poly (s - (p + 2)))) :=
                    (simRun_halting T e (p + 2)
                      (tapeErase T e x (p + 2) s, p + 2, stT T T.q0)
                      (cStart T e u) hinit (poly (s - (p + 2)))).mpr hThalt
                  have hChalt : CHalting (pairMachine T e)
                      (runStepsFn (pairMachine T e)
                        (cStart (pairMachine T e) (pairInit T e) x)
                        (ksim + poly (s - (p + 2)))) := by
                    rw [runStepsFn_add]
                    have hksim : runStepsFn (pairMachine T e)
                        (cStart (pairMachine T e) (pairInit T e) x) ksim =
                        (tapeErase T e x (p + 2) s, p + 2, stT T T.q0) := hrun
                    rw [hksim]
                    exact hCsim
                  refine ⟨ksim + poly (s - (p + 2)), ?_, hChalt⟩
                  have hk5 : ksim ≤ 5 * (x.length + 1) := by
                    have : ksim ≤ 4 * x.length + 1 := by omega
                    omega
                  have hk5' : 5 * (x.length + 1) ≤ 5 * (x.length + 1) ^ (d + 1) :=
                    Nat.mul_le_mul_left 5 (Nat.le_self_pow (Nat.succ_ne_zero d) (x.length + 1))
                  have hpL := poly_le_polyC poly d C0 hpoly (by omega : s - (p + 2) ≤ x.length)
                  have hsum : ksim + poly (s - (p + 2)) ≤
                      5 * (x.length + 1) ^ (d + 1) + C0 * (x.length + 1) ^ (d + 1) := by
                    omega
                  have hring : (5 + C0) * (x.length + 1) ^ (d + 1) =
                      5 * (x.length + 1) ^ (d + 1) + C0 * (x.length + 1) ^ (d + 1) := by ring
                  omega
      · -- p + 1 = x.length
        have hN1 : p + 1 = x.length := by omega
        have hrun := run_checkP1_reject T e x hft (Or.inl hN1)
        refine ⟨p + 2, ?_, ?_⟩
        · exact le_trans (by omega) (arith_polyC_parser x.length d C0)
        · rw [hrun]
          exact pairHalting_reject T e (encTape T e x) (p + 1)

/-! ### `pairWord` 的位置与提取 -/

lemma pairWord_getD_succ_p (w : List F4) (v : ℕ) :
    (pairWord w v).getD (2 * w.length + 1) false = false := by
  rw [pairWord_decomp]
  simp only [List.append_assoc]
  rw [getD_append_right (falseRun (2 * w.length))
    ([true, false] ++ (Mp.QChoice.toBits w ++ ([true] ++ falseRun (v + 2)))) false
    (by simp [falseRun_length])]
  rw [show 2 * w.length + 1 - (falseRun (2 * w.length)).length = 1 by
    simp [falseRun_length]]
  rw [getD_append_left ([true, false])
    (Mp.QChoice.toBits w ++ ([true] ++ falseRun (v + 2))) false (by simp)]
  simp

lemma pairWord_getD_bits (w : List F4) (v : ℕ) {j : ℕ} (hj : j < 2 * w.length) :
    (pairWord w v).getD (2 * w.length + 2 + j) false =
      (Mp.QChoice.toBits w).getD j false := by
  rw [pairWord_decomp]
  simp only [List.append_assoc]
  rw [getD_append_right (falseRun (2 * w.length))
    ([true, false] ++ (Mp.QChoice.toBits w ++ ([true] ++ falseRun (v + 2)))) false
    (by simp [falseRun_length]; omega)]
  rw [show 2 * w.length + 2 + j - (falseRun (2 * w.length)).length = 2 + j by
    simp [falseRun_length]; omega]
  rw [getD_append_right ([true, false])
    (Mp.QChoice.toBits w ++ ([true] ++ falseRun (v + 2))) false (by simp)]
  rw [show 2 + j - ([true, false] : List Bool).length = j by simp]
  rw [getD_append_left (Mp.QChoice.toBits w) ([true] ++ falseRun (v + 2)) false
    (by simp [QC.BQPAtm.toBits_length]; omega)]

lemma uOf_pairWord (w : List F4) (v : ℕ) :
    uOf (pairWord w v) (2 * w.length + 2) (4 * w.length + 2) = Mp.QChoice.toBits w := by
  apply List.ext_getElem
  · rw [length_uOf (x := pairWord w v) (by omega) (by rw [pairWord_length]; omega)]
    simp [QC.BQPAtm.toBits_length]
    omega
  · intro i hi1 hi2
    rw [List.getElem_eq_getD (fallback := false), List.getElem_eq_getD (fallback := false)]
    rw [getD_uOf]
    have hi : i < 2 * w.length := by simpa [QC.BQPAtm.toBits_length] using hi2
    rw [if_pos (by omega : i < 4 * w.length + 2 - (2 * w.length + 2))]
    exact pairWord_getD_bits w v hi

/-! ### 检查器接受语言及其 `InP_Classical` -/

noncomputable def pairAccStates (_T : ClassicalLocTM) (acc : Finset ℕ) : Finset ℕ :=
  acc.image (fun v : ℕ => 9 + v)

lemma mem_pairAccStates (T : ClassicalLocTM) (acc : Finset ℕ) (q : Fin T.m) :
    (9 + q.val) ∈ pairAccStates T acc ↔ q.val ∈ acc := by
  unfold pairAccStates
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, hv, hval⟩
    have : v = q.val := by omega
    subst this
    exact hv
  · intro h
    exact ⟨q.val, h, rfl⟩

noncomputable def pairLang (T : ClassicalLocTM) (e : CInit T) (d C0 : ℕ)
    (acc : Finset ℕ) : List Bool → Prop :=
  fun x =>
    (runStepsFn (pairMachine T e)
      (cStart (pairMachine T e) (pairInit T e) x)
      ((5 + C0) * (x.length + 1) ^ (d + 1))).2.2.val ∈ pairAccStates T acc

lemma crunSteps_eq_runStepsFn {T : ClassicalLocTM} :
    ∀ {c c' : Cfg T} {k : ℕ}, CRunSteps T c k c' → c' = runStepsFn T c k
  | c, c', 0, h => by cases h; rfl
  | c, c', k + 1, h => by
      obtain ⟨c1, hstep, hrest⟩ := cRunSteps_succ_cases h
      have ih := crunSteps_eq_runStepsFn hrest
      have hc1 : c1 = cStepFn T c := (cStepFn_eq_of_cStep hstep).symm
      rw [hc1] at ih
      exact ih

lemma pairLang_halting (T : ClassicalLocTM) (e : CInit T)
    (poly : ℕ → ℕ) (d C0 : ℕ) (hpoly : ∀ n, poly n ≤ C0 * (n + 1) ^ d)
    (htime : ∀ u : List Bool, CTimeBoundedFrom T (cStart T e u) (poly u.length))
    (acc : Finset ℕ) (x : List Bool) :
    CHalting (pairMachine T e)
      (runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x)
        ((5 + C0) * (x.length + 1) ^ (d + 1))) := by
  obtain ⟨t0, ht0, hhalt⟩ := pairMachine_halts_bound T e poly d C0 hpoly htime x
  have heq := runStepsFn_stable_of_halt (pairMachine T e)
    (cStart (pairMachine T e) (pairInit T e) x)
    (j := t0) (k := (5 + C0) * (x.length + 1) ^ (d + 1)) ht0 hhalt
  rw [heq]
  exact hhalt

lemma pairLang_timeBounded (T : ClassicalLocTM) (e : CInit T)
    (poly : ℕ → ℕ) (d C0 : ℕ) (hpoly : ∀ n, poly n ≤ C0 * (n + 1) ^ d)
    (htime : ∀ u : List Bool, CTimeBoundedFrom T (cStart T e u) (poly u.length))
    (acc : Finset ℕ) (x : List Bool) :
    CTimeBoundedFrom (pairMachine T e)
      (cStart (pairMachine T e) (pairInit T e) x)
      ((5 + C0) * (x.length + 1) ^ (d + 1)) := by
  obtain ⟨t0, ht0, hhalt⟩ := pairMachine_halts_bound T e poly d C0 hpoly htime x
  exact timeBoundedFrom_of_halting_at ht0 hhalt

theorem pairLang_inP_Classical (T : ClassicalLocTM) (e : CInit T)
    (poly : ℕ → ℕ) (d C0 : ℕ) (hpoly : ∀ n, poly n ≤ C0 * (n + 1) ^ d)
    (htime : ∀ u : List Bool, CTimeBoundedFrom T (cStart T e u) (poly u.length))
    (acc : Finset ℕ) :
    InP_Classical (pairLang T e d C0 acc) := by
  let C := pairMachine T e
  let eC := pairInit T e
  let ACC := pairAccStates T acc
  have hq0 : C.q0.val = 0 := rfl
  refine ⟨C, eC, ACC, fun n => (5 + C0) * (n + 1) ^ (d + 1),
    ⟨d + 1, 5 + C0, fun n => le_refl _⟩, hq0, ?_, ?_⟩
  · intro x
    exact pairLang_timeBounded T e poly d C0 hpoly htime acc x
  · intro x
    constructor
    · refine ⟨runStepsFn C (cStart C eC x) ((5 + C0) * (x.length + 1) ^ (d + 1)),
        cReach_runStepsFn_of_any C (cStart C eC x) _, ?_, ?_⟩
      · exact pairLang_halting T e poly d C0 hpoly htime acc x
      · rfl
    · intro c' hreach hhalt
      obtain ⟨k, hkrun⟩ := (cReach_iff_exists_runSteps).mp hreach
      have hk_eq : c' = runStepsFn C (cStart C eC x) k := crunSteps_eq_runStepsFn hkrun
      have hrel : CHalting C (runStepsFn C (cStart C eC x) k) := by
        rwa [← hk_eq]
      have hpolyHalt := pairLang_halting T e poly d C0 hpoly htime acc x
      have hle := cRunSteps_le_of_halting C (cStart C eC x) k c'
        ((5 + C0) * (x.length + 1) ^ (d + 1)) hpolyHalt hkrun
      have hstable := runStepsFn_stable_of_halt C (cStart C eC x)
        (j := k) (k := (5 + C0) * (x.length + 1) ^ (d + 1)) hle hrel
      subst hk_eq
      rw [← hstable]
      unfold pairLang
      rfl

/-- **`pairWord` 上的接受语义**：检查器 `pairLang` 在 `pairWord w v` 上的接受恰好是
`Lb (toBits w)`，与随机串 `v` 无关。 -/
lemma pairLang_pairWord_iff (T : ClassicalLocTM) (e : CInit T)
    (poly : ℕ → ℕ) (d C0 : ℕ) (hpoly : ∀ n, poly n ≤ C0 * (n + 1) ^ d)
    (htime : ∀ u : List Bool, CTimeBoundedFrom T (cStart T e u) (poly u.length))
    (acc : Finset ℕ) (Lb : List Bool → Prop)
    (hdec : ∀ u : List Bool,
      (∃ c', CReach T (cStart T e u) c' ∧ CHalting T c' ∧ (c'.2.2.val ∈ acc ↔ Lb u)) ∧
      (∀ c', CReach T (cStart T e u) c' → CHalting T c' → (c'.2.2.val ∈ acc ↔ Lb u)))
    (w : List F4) (v : ℕ) :
    pairLang T e d C0 acc (pairWord w v) ↔ Lb (Mp.QChoice.toBits w) := by
  let x := pairWord w v
  let p := 2 * w.length
  let s := 4 * w.length + 2
  let u := uOf x (p + 2) s
  have hN : x.length = 4 * w.length + v + 5 := pairWord_length w v
  have hp : firstTrue x = some p := firstTrue_pairWord w v
  have hlast : lastTrue x = some s := lastTrue_pairWord w v
  obtain ⟨hsN, hstrue, hsmax⟩ := (lastTrue_some_iff x s).mp hlast
  have hp1 : p + 1 < x.length := by rw [hN]; dsimp only [p]; omega
  have hbase : p + 2 < x.length := by rw [hN]; dsimp only [p]; omega
  have hfalse1 : x.getD (p + 1) false = false := by
    dsimp only [x, p]; exact pairWord_getD_succ_p w v
  have hbs : p + 2 ≤ s := by dsimp only [p, s]; omega
  have hulen : u.length = s - (p + 2) := length_uOf x hbs (le_of_lt hsN)
  have hu_eq : u = Mp.QChoice.toBits w := by
    dsimp only [u, x, p, s]; exact uOf_pairWord w v
  have hrun := run_parser_pair T e x hp hp1 hfalse1 hbase hlast hbs
  have hinit := simRel_init T e x (base := p + 2) (s := s) hbs hsN
  have htime' : CTimeBoundedFrom T (cStart T e u) (poly (s - (p + 2))) := by
    have h := htime u
    rwa [hulen] at h
  have hThalt : CHalting T (runStepsFn T (cStart T e u) (poly (s - (p + 2)))) :=
    runStepsFn_halts_of_timeBounded T (cStart T e u) _ htime'
  let simCfg : Cfg (pairMachine T e) := (tapeErase T e x (p + 2) s, p + 2, stT T T.q0)
  let q : Fin T.m := (runStepsFn T (cStart T e u) (poly (s - (p + 2)))).2.2
  have hCsim : CHalting (pairMachine T e)
      (runStepsFn (pairMachine T e) simCfg (poly (s - (p + 2)))) :=
    (simRun_halting T e (p + 2) simCfg (cStart T e u) hinit (poly (s - (p + 2)))).mpr hThalt
  have hChalt_t0 : CHalting (pairMachine T e)
      (runStepsFn (pairMachine T e) (cStart (pairMachine T e) (pairInit T e) x)
        ((4 * x.length + 1 - 2 * s - p) + poly (s - (p + 2)))) := by
    rw [runStepsFn_add]
    have hks : runStepsFn (pairMachine T e)
        (cStart (pairMachine T e) (pairInit T e) x) (4 * x.length + 1 - 2 * s - p) = simCfg := hrun
    rw [hks]
    exact hCsim
  have ht0_le : (4 * x.length + 1 - 2 * s - p) + poly (s - (p + 2)) ≤
      (5 + C0) * (x.length + 1) ^ (d + 1) := by
    have hk5 : 4 * x.length + 1 - 2 * s - p ≤ 5 * (x.length + 1) := by
      dsimp only [p, s]; omega
    have hN1 : x.length + 1 ≤ (x.length + 1) ^ (d + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero d) (x.length + 1)
    have hk5' : 5 * (x.length + 1) ≤ 5 * (x.length + 1) ^ (d + 1) :=
      Nat.mul_le_mul_left 5 hN1
    have hpL := poly_le_polyC poly d C0 hpoly (by dsimp only [p, s]; omega : s - (p + 2) ≤ x.length)
    have hsum : (4 * x.length + 1 - 2 * s - p) + poly (s - (p + 2)) ≤
        5 * (x.length + 1) ^ (d + 1) + C0 * (x.length + 1) ^ (d + 1) := by
      omega
    have hring : (5 + C0) * (x.length + 1) ^ (d + 1) =
        5 * (x.length + 1) ^ (d + 1) + C0 * (x.length + 1) ^ (d + 1) := by ring
    omega
  have hstable := runStepsFn_stable_of_halt (pairMachine T e)
    (cStart (pairMachine T e) (pairInit T e) x)
    (j := (4 * x.length + 1 - 2 * s - p) + poly (s - (p + 2)))
    (k := (5 + C0) * (x.length + 1) ^ (d + 1)) ht0_le hChalt_t0
  have hrun_poly : runStepsFn (pairMachine T e)
      (cStart (pairMachine T e) (pairInit T e) x)
      ((5 + C0) * (x.length + 1) ^ (d + 1)) =
      runStepsFn (pairMachine T e) simCfg (poly (s - (p + 2))) := by
    rw [hstable, runStepsFn_add]
    have hks : runStepsFn (pairMachine T e)
        (cStart (pairMachine T e) (pairInit T e) x) (4 * x.length + 1 - 2 * s - p) = simCfg := hrun
    rw [hks]
  have hstate : (runStepsFn (pairMachine T e) simCfg (poly (s - (p + 2)))).2.2 = stT T q :=
    (simRun T e (p + 2) simCfg (cStart T e u) hinit (poly (s - (p + 2)))).2.2
  have hq : q.val ∈ acc ↔ Lb u :=
    (hdec u).2 (runStepsFn T (cStart T e u) (poly (s - (p + 2))))
      (cReach_runStepsFn_of_any T (cStart T e u) (poly (s - (p + 2)))) hThalt
  unfold pairLang
  change (runStepsFn (pairMachine T e)
      (cStart (pairMachine T e) (pairInit T e) x)
      ((5 + C0) * (x.length + 1) ^ (d + 1))).2.2.val ∈ pairAccStates T acc ↔
    Lb (Mp.QChoice.toBits w)
  rw [hrun_poly]
  have hval : (runStepsFn (pairMachine T e) simCfg (poly (s - (p + 2)))).2.2.val = 9 + q.val := by
    rw [hstate]
    rfl
  rw [hval, mem_pairAccStates T acc q, hq, hu_eq]

/-- **Ring 1 核心**：`pairWord` 检查器编译器。 -/
theorem pairCheckCompiler :
    ∀ (Lb : List Bool → Prop), InP_LocalFin Lb →
      ∃ C : List Bool → Prop, InP_LocalFin C ∧
        ∀ (w : List F4) (v : ℕ), C (pairWord w v) ↔ Lb (Mp.QChoice.toBits w) := by
  intro Lb hLb
  obtain ⟨T, e, acc, poly, hpoly, hq0, htime, hdec⟩ :=
    QC.LocP.FinAlphabet.InP_LocalFin_to_InP_Classical hLb
  obtain ⟨d, C0, hbound⟩ := hpoly
  refine ⟨pairLang T e d C0 acc, ?_, ?_⟩
  · exact QC.LocP.InP_Classical_to_InP_LocalFin
      (pairLang_inP_Classical T e poly d C0 hbound htime acc)
  · intro w v
    exact pairLang_pairWord_iff T e poly d C0 hbound htime acc Lb hdec w v

/-! ## 第 4 级：Ring 1 主定理 -/

/-- **无条件 `P_localFin_atm ⊆ BPP_atm_uni`**（gap 版）。 -/
theorem P_localFin_atm_subset_BPP_atm_uni :
    ∀ L : Set (List F4), QC.BPPAtm.P_localFin_atm L → QC.BPPAtm.BPP_atm_uni L :=
  QC.BPPAtm.P_localFin_atm_subset_BPP_atm_uni_of_check_compiler pairCheckCompiler

/-- **无条件 `P_localFin_atm ⊆ BPP_atm_prob`**（阈值版）。 -/
theorem P_localFin_atm_subset_BPP_atm_prob {L : Set (List F4)}
    (h : QC.BPPAtm.P_localFin_atm L) : BPP_atm_prob L :=
  QC.BPPAtm.BPP_atm_uni_subset_BPP_atm_prob (P_localFin_atm_subset_BPP_atm_uni L h)

/-- 条件版有效 BPP：若模型内所有 `InP_LocalFin` 谓词都是 Lean-可计算的（桥接假设），
则 `P_localFin_atm ⊆ BPP_atm_prob_eff`。 -/
theorem P_localFin_atm_subset_BPP_atm_prob_eff_of_bridge
    (hbridge : ∀ C : List Bool → Prop, EffectiveCheck C → ComputablePred C)
    {L : Set (List F4)} (h : QC.BPPAtm.P_localFin_atm L) : BPP_atm_prob_eff L :=
  (BPP_atm_prob_eq_eff_of_bridge hbridge L).mp (P_localFin_atm_subset_BPP_atm_prob h)

/-! ## 第 5 级：Ring 2 —— 可逆经典电路族 → `BQP_atm_gen`（语义级） -/

/-- 可逆经典族：电路由 `CNOT`/`TOFFOLI` 组成（`IsRevInstr`），并带均匀编译器与多项式大小界。 -/
def RevClassicalOf (c : CompilerCodeG) (F : FamilyG c) : Prop :=
  PCompilesG c F ∧
    (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
      (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
    (∀ m : ℕ, ∀ g ∈ (F m).reverse, IsRevInstr g)

/-- 可逆经典族的经典接受谓词：初态基向量 `initIndexA w anc` 在置换下映到输出位为 1 的区域。 -/
def revAccept (c : CompilerCodeG) (F : FamilyG c) (w : List F4) : Prop :=
  2 ^ (2 * w.length + c.anc (2 * w.length)) ≤
    (permOfPhys (2 * w.length + c.anc (2 * w.length) + 1)
      ((F (2 * w.length)).reverse)
      (initIndexA w (c.anc (2 * w.length)))).val

/-- **关键引理（Born 概率恒 0/1）**：仅含 `CNOT`/`TOFFOLI` 的族，其 Born 接受概率是
经典接受谓词 `revAccept` 的指示函数。证明用 `evalCircuitA_reverse_eq_permMatrix` 把电路矩阵
化为置换矩阵，再用 `bornAcceptA_eq_perm` 把 Born 概率化为基向量像的输出位。 -/
theorem revAccept_bornAccept (c : CompilerCodeG) (F : FamilyG c)
    (hrev : ∀ m : ℕ, ∀ g ∈ (F m).reverse, IsRevInstr g) (w : List F4) :
    bornAcceptA w (c.anc (2 * w.length)) (F (2 * w.length)) =
      if revAccept c F w then (1 : ℝ) else 0 := by
  have hC : evalCircuitA (2 * w.length + c.anc (2 * w.length) + 1) (F (2 * w.length)) =
      QC.Perm.permMatrix (permOfPhys (2 * w.length + c.anc (2 * w.length) + 1)
        ((F (2 * w.length)).reverse)) := by
    have h := evalCircuitA_reverse_eq_permMatrix (2 * w.length + c.anc (2 * w.length) + 1)
      ((F (2 * w.length)).reverse) (hrev (2 * w.length))
    simpa [List.reverse_reverse] using h
  have h := bornAcceptA_eq_perm (w := w) (anc := c.anc (2 * w.length))
    (C := F (2 * w.length))
    (σ := permOfPhys (2 * w.length + c.anc (2 * w.length) + 1)
      ((F (2 * w.length)).reverse)) hC
  rw [h]
  by_cases hp : revAccept c F w
  · have hp' : 2 ^ (2 * w.length + c.anc (2 * w.length)) ≤
        (permOfPhys (2 * w.length + c.anc (2 * w.length) + 1)
          ((F (2 * w.length)).reverse) (initIndexA w (c.anc (2 * w.length)))).val := hp
    rw [if_pos hp', if_pos hp]
  · have hp' : ¬ (2 ^ (2 * w.length + c.anc (2 * w.length)) ≤
        (permOfPhys (2 * w.length + c.anc (2 * w.length) + 1)
          ((F (2 * w.length)).reverse) (initIndexA w (c.anc (2 * w.length)))).val) := hp
    rw [if_neg hp', if_neg hp]

/-- 可逆经典电路族所判定的语言类（语义级，含均匀编译码）。 -/
def RevClassical (L : Set (List F4)) : Prop :=
  ∃ (c : CompilerCodeG) (F : FamilyG c),
    RevClassicalOf c F ∧
      ∀ w : List F4, IsSymbolAligned w → (L w ↔ revAccept c F w)

/-- **Ring 2 主定理**：可逆经典电路族（`CNOT`/`TOFFOLI`，带均匀编译与多项式大小界）
判定的每个语言都属于 `BQP_atm_gen`。gap 为 `1`（是）与 `0`（否）。 -/
theorem RevClassical_subset_BQP_atm_gen {L : Set (List F4)} (h : RevClassical L) :
    BQP_atm_gen L := by
  obtain ⟨c, F, ⟨hcomp, hsize, hrev⟩, hL⟩ := h
  refine ⟨c, F, hcomp, hsize, ?_⟩
  intro w hal
  have hborn := revAccept_bornAccept c F hrev w
  simp only [bornAcceptGen]
  by_cases hr : revAccept c F w
  · rw [hborn, if_pos hr]
    constructor
    · intro hw; norm_num
    · intro hnot; exact absurd ((hL w hal).mpr hr) hnot
  · rw [hborn, if_neg hr]
    constructor
    · intro hw; exact absurd ((hL w hal).mp hw) hr
    · intro _; norm_num

/-- 条件形式：若 `P_localFin_atm` 的每个语言都有可逆经典电路族实现（即存在把
`pairMachine` 均匀编译为 `CNOT`/`TOFFOLI` 电路的多项式编译器），则
`P_localFin_atm ⊆ BQP_atm_gen`。**该可逆编译器的构造尚未形式化**（Bennett 可逆模拟），
故此处只给条件形式；Ring 1 的无条件包含是 `P_localFin_atm ⊆ BPP_atm_uni`。 -/
theorem P_localFin_atm_subset_BQP_atm_gen_of_rev_compiler
    (hrev : ∀ L : Set (List F4), QC.BPPAtm.P_localFin_atm L → RevClassical L) :
    ∀ L : Set (List F4), QC.BPPAtm.P_localFin_atm L → BQP_atm_gen L :=
  fun L hL => RevClassical_subset_BQP_atm_gen (hrev L hL)

/-! ## 公理审计 -/

#print axioms pairCheckCompiler
#print axioms pairLang_inP_Classical
#print axioms pairLang_pairWord_iff
#print axioms P_localFin_atm_subset_BPP_atm_uni
#print axioms P_localFin_atm_subset_BPP_atm_prob
#print axioms P_localFin_atm_subset_BPP_atm_prob_eff_of_bridge
#print axioms revAccept_bornAccept
#print axioms RevClassical_subset_BQP_atm_gen
#print axioms P_localFin_atm_subset_BQP_atm_gen_of_rev_compiler

end QC.BPPBQP
