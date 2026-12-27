/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtmAncCompile
import QC.BQPAtmGen

/-!
# QC.ParitySep：parity 的非结构性分离（`reParity ∉ Mp.IsP_atm` 且 `reParity ∈ BQP_atm_gen`）

本文件只新增/修改 `QC/ParitySep.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit）。
全文无 `sorry`/`admit`/自造 axiom/`native_decide`；内容在 namespace `QC.ParitySep`。
本文档的所有定理均经 `lean -o ... QC\ParitySep.lean` 机检（exit 0）。

## 0. 模型口径（2026-12-15 用户裁定）

* ATM 层字母表是 `bool × bool` 的 4 值符号（`0/1/sep/#`），其中
  `F4.zero = (false,false)`、`F4.one = (true,false)`、`F4.alpha = sep = (false,true)`、
  `F4.beta = (true,true)`。
* **`blank = sep = α`**；`blank` **不要求**在机器的读字母表内。引擎读取 `sep` 时按
  “把 `sep` 内部转换为 `alpha`”处理，这次转换会**分支**（card 2）。
* **`Mp.IsP_atm`** 仍为 `Mp.IsP_sym0`：存在受限 CBTM（`Mp.CBTM.IsRestricted`：
  `alphabet ⊆ {zero, one}`、`alphabet` 的虚部全 false、`card = 1`），在符号对齐输入上
  按符号层多项式时间接受。`Mp` 当前已删除 `h_blank_in_alphabet`；本文件的 Level 2
  证明只用 `h_alphabet_subset` 与 `h_transition_outside`，**不使用**任何 blank/结尾探测论证。
* 因受限 CBTM 的字母表 ⊆ `{zero,one}` 且每符号转移基数 1，读到 `sep`（及其分支）对它是
  不可实现的；token（`α`/`β`）位置因此不可读。分离来自“读取 `sep` 需要转成 `α` 并分支”，
  而不是“blank 在结尾不可探测”。
* 与经典 DTM 层区分：`P_atm` 是上述**符号层受限 CBTM** 类；它**不是**经典 DTM 层
  `P_A`/`P_cb`（`Mp/ATMDom` 中无标记写入、blank=zero 的经典投影层）。parity 语言在经典
  bool×bool DTM 上可读 `sep/#`，属于经典 P；本文件**不**声称 `P_atm ≠ 经典 P`，也不把
  该分离归因于 blank/结尾。

## 1. `F4` 的 2-bit → 1-bit 映射与奇偶

`F4 = (re, im)` 是 2 bit 符号；逻辑数据位映射为 `bitOf s := F4.re s`（`im` 是指示带），
映射后的奇偶为 `parity w := xorList (w.map bitOf)`（所有符号 `bitOf` 的 XOR）；并证明
`parity_eq_true_iff_reParity : parity w = true ↔ reParity w`，其中
`reParity w := ((w.map F4.re).countP id) % 2 = 1`。

见证词（对齐域内）：
* `w1 = flat4F4 [α false] = [0,0,0,α]`，`reParity w1 = false`（`parity w1 = false`）；
* `w2 = flat4F4 [α true]  = [0,0,0,β]`，`reParity w2 = true`（`parity w2 = true`）；
* `z4 = flat4F4 [0 false]   = [0,0,0,0]`（`evenParity` 对照）。

`α` 的 `re = false`、`β` 的 `re = true`；`w1`/`w2` 前三位相同、第 4 位是 marker
（`α`/`β`），受限机同样读不到第 4 位，故 `reParity ∉ P_atm`（Level 2），而 `w1`/`w2` 的
映射奇偶相反。由于 `bitsToNat (QChoice.toBits w)` 是 MSB-first，`re` 位位于**奇数** qubit
位；`reFamily` 用 `CNOT(2j mod (m+1), top)` 把奇数位扇入输出，`bornAcceptA_reFamily` 与
`bornAcceptA_reFamily_parity` 证明它计算的正是映射后的 `parity`（marker `α` 的 `re=0`
不贡献；本文件取“所有 `re` 位奇偶”，故不需要额外的 marker 忽略 gadget）。

## 2. Level 1（编码事实）与 Level 2（`reParity ∉ Mp.IsP_atm`）

* Level 1：`w1_eq`、`w2_eq`、`z4_eq`、`w1_aligned`、`w2_aligned`、`z4_aligned`、
  前三位相同、长度、`reParity_w1`、`reParity_w2`、`evenParity_w1`、`evenParity_z4` 等。
* Level 2：`tapeReachable_head_bound_of_token` 证明 token 源位置不可被受限机访问；
  `restricted_tapeAccepts_congr_of_token` 证明只在 token 位置不同的两条输入接受性相同；
  取 `x=w2, y=w1` 得 `reParity_not_in_P_atm : ¬ Mp.IsP_atm reParity`；
  取 `x=w1, y=z4` 得 `evenParity_not_in_P_atm`。
  证明只依赖 `h_alphabet_subset` 与 `h_transition_outside`，不依赖 `h_blank_in_alphabet`。

## 3. Level 3（结构化码、`parityTM`、`PCompilesA` 与无条件 BQP 成员）

* **结构化码**：`rePrefix m` 为长度 `3m+2` 的交替 `10` 前缀；`reCode m = rePrefix m ++ [true,true] ++ parityBlockBits`，
  长度 `3m+20`；`decodeBitsA_reCode` 证明 `decodeBitsA m m (bitsToNat (reCode m)) = reFamily m`。
  与任务建议的 `(10)^(m/2)` 码不同：`m/2` 次循环只访问偶数 qubit 位（算 `evenParity`，
  `w1` 即反例）；`k = (3m+2)/2 = 3*(m/2)+1+(m%2)` 的绕回使偶位出现两次、奇位出现一次，
  才计算 `reParity`。`rePhys`/`reControls` 的绕回分析见 `reControls_map_testBit`、`xor_reControls`。
* **`parityTM`**：显式 `ClassicalLocTM`（40 状态、7 字母），含 `parityInit`。算法先扫描输入
  写 `L`/`C`/`E`/`R` 标记，用 `C` 从 1 向右逐格推进、`R` 从 `m+1` 每次右移 2 的方式计数
  `m-1` 轮，再用 `R` 额外右移 3 到 `3m+2`；随后从 0 对 `3m+2` 个位置写交替前缀，写
  `11` 与 16 位指令块，最后停机。
  * `parityTM_run_exact`：`m=0` 运行 20 步；`m≥1` 运行 `3m²+11m+24` 步；停机带为
    `finalTape m`，头在 `3m+20`，状态 `qHalt`。
  * `parityTM_timeBounded`：时间界 `100*(m+1)²`（CTimeBoundedFrom，所有 CRunSteps）。
  * `parityTM_run_timePoly`：在 `100*(m+1)²` 步处带为 `finalTape m`（已停机，稳定）。
  * `tapeBits_parityTM`：停机磁带头下位串恰为 `reCode m`。
* **编译码**：`reCompilerCode`（`T=parityTM`, `e=parityInit`, `anc=0`, `fmt=structured`,
  `post=[]`, `timeDeg=2`, `timeCoeff=100`）；`compiledFamilyA_reCompilerCode` 与
  `PCompilesA_reCompilerCode : PCompilesA reCompilerCode reFamily`。
* **BQP 成员与分离**：
  * `reParity_in_BQP_atm_wide : BQP_atm_wide reParity`（无条件；`anc=0`，
    尺寸界 `2*(m+1)`，Born 概率为 `1`/`0`）；
  * `reParity_in_BQP_atm_gen : BQP_atm_gen reParity`（由 `BQP_atm_wide ⊆ BQP_atm_gen`）；
  * `P_atm_neq_BQP_atm_gen_parity : Mp.IsP_atm ≠ BQP_atm_gen`，见证 `reParity`
    （结合第 2 级 `reParity_not_in_P_atm` 与上述 BQP 成员）。这是非结构性（计算性）见证：
    语言是映射 `bitOf = F4.re` 后的奇偶，不是编码/语法工具构造的谓词。

## 4. 诚实边界

* 本文件不涉及 `NP_atm`、不证明 `P_atm ≠ NP_atm`；也不涉及 `BPP`/`BQP_atm_fixed` 的分离。
* `P_atm` 是符号层受限 CBTM 类；parity 在经典 bool×bool DTM 上属于经典 P，但本文件
  **不**声称 `P_atm ≠ 经典 P`，也不使用 blank/结尾不可探测论证。
* 未证明 `P_atm` 机器是“有效/可由高层语言编译”的：`parityTM` 是显式转移表
  （`ClassicalLocTM.transition` 任意），`reCompilerCode` 只证 `PCompilesA`（时间有界 +
  编译族等于 `reFamily`），不涉及编译器的可构造性/效率。
* `BQPAtmAnc` 的模型把 Toffoli 作为门原语（与既有 `orFamily` 一致），本文件未把
  Toffoli 分解为 CNOT/H/T，也未声称 Shor/P/BPP 等包含关系；`post=[]`，无辅助位。
* `m=0` 是 qInit 的单独分支（20 步）；`m≥1` 用统一公式。`m=1` 的 setup 走 `endTape 1 2`
  分支，`m≥2` 走计数循环；`run_m0`/`run_eq1`/`run_ge2`/`parityTM_run_exact` 分别覆盖。
* 未修改 `Mp`/其他仓库文件；仅在 `QC/ParitySep.lean` 内新增内容。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open QC QC.BQPAtm QC.BQPAtmAnc QC.BQPAtmAncCompile QC.BQPAtmGen QC.LocP Mp
open scoped Matrix Kronecker BigOperators Classical

namespace QC.ParitySep

noncomputable section

/-! ## 第 1 级：re 位奇偶与两个见证词 -/

/-- `re` 位奇偶：`w` 中实部为 `true` 的符号个数为奇数。 -/
def reParity (w : List F4) : Prop := ((w.map F4.re).countP id) % 2 = 1

/-- 2-bit 符号到逻辑数据位的映射：`F4 = (re, im)` 取实部 `re`（`im` 为指示带）。 -/
def bitOf (s : F4) : Bool := F4.re s

/-- 偶位（虚部）奇偶：`w` 中虚部为 `true` 的符号个数为奇数。
等价于 `toBits w` 的偶数位真值数奇偶（见 `evenParity_iff_countP_even_testBits`）。 -/
def evenParity (w : List F4) : Prop := ((w.map F4.im).countP id) % 2 = 1

/-- 见证词 1：`flat4F4 [Sym.alpha (mark=false)]`。 -/
def w1 : List F4 := SymToF4.flat4F4 [Mp.Sym.mk Mp.SymKind.alpha false]

/-- 见证词 2：`flat4F4 [Sym.alpha (mark=true)]`。 -/
def w2 : List F4 := SymToF4.flat4F4 [Mp.Sym.mk Mp.SymKind.alpha true]

/-- 零词：`flat4F4 [Sym.data0 (mark=false)]`，用于 `evenParity` 的对照。 -/
def z4 : List F4 := SymToF4.flat4F4 [Mp.Sym.mk Mp.SymKind.data0 false]

lemma w1_eq : w1 = [F4.zero, F4.zero, F4.zero, F4.alpha] := by
  unfold w1 SymToF4.flat4F4
  decide

lemma w2_eq : w2 = [F4.zero, F4.zero, F4.zero, F4.beta] := by
  unfold w2 SymToF4.flat4F4
  decide

lemma z4_eq : z4 = [F4.zero, F4.zero, F4.zero, F4.zero] := by
  unfold z4 SymToF4.flat4F4
  decide

lemma w1_length : w1.length = 4 := by rw [w1_eq]; rfl

lemma w2_length : w2.length = 4 := by rw [w2_eq]; rfl

lemma z4_length : z4.length = 4 := by rw [z4_eq]; rfl

lemma w1_aligned : IsSymbolAligned w1 :=
  ⟨[Mp.Sym.mk Mp.SymKind.alpha false], rfl⟩

lemma w2_aligned : IsSymbolAligned w2 :=
  ⟨[Mp.Sym.mk Mp.SymKind.alpha true], rfl⟩

lemma z4_aligned : IsSymbolAligned z4 :=
  ⟨[Mp.Sym.mk Mp.SymKind.data0 false], rfl⟩

/-- `w1` 的前三位。 -/
lemma w1_take3 : w1.take 3 = [F4.zero, F4.zero, F4.zero] := by rw [w1_eq]; rfl

/-- `w2` 的前三位。 -/
lemma w2_take3 : w2.take 3 = [F4.zero, F4.zero, F4.zero] := by rw [w2_eq]; rfl

lemma z4_take3 : z4.take 3 = [F4.zero, F4.zero, F4.zero] := by rw [z4_eq]; rfl

/-- 两个见证词前三位相同。 -/
lemma w1_take3_eq_w2_take3 : w1.take 3 = w2.take 3 := by
  rw [w1_take3, w2_take3]

lemma w1_take3_eq_z4_take3 : w1.take 3 = z4.take 3 := by
  rw [w1_take3, z4_take3]

/-- `w1` 的第 4 个符号是 token `F4.alpha`。 -/
lemma w1_getD3 : w1.getD 3 F4.zero = F4.alpha := by rw [w1_eq]; rfl

/-- `w2` 的第 4 个符号是 token `F4.beta`。 -/
lemma w2_getD3 : w2.getD 3 F4.zero = F4.beta := by rw [w2_eq]; rfl

/-- `z4` 的第 4 个符号是 `F4.zero`（在受限机字母表内）。 -/
lemma z4_getD3 : z4.getD 3 F4.zero = F4.zero := by rw [z4_eq]; rfl

lemma alpha_not_mem_zero_one : F4.alpha ∉ ({F4.zero, F4.one} : Finset F4) := by decide

lemma beta_not_mem_zero_one : F4.beta ∉ ({F4.zero, F4.one} : Finset F4) := by decide

lemma w1_getD3_not_mem : w1.getD 3 F4.zero ∉ ({F4.zero, F4.one} : Finset F4) := by
  rw [w1_getD3]; exact alpha_not_mem_zero_one

lemma w2_getD3_not_mem : w2.getD 3 F4.zero ∉ ({F4.zero, F4.one} : Finset F4) := by
  rw [w2_getD3]; exact beta_not_mem_zero_one

lemma reParity_w1 : ¬ reParity w1 := by
  unfold reParity
  rw [w1_eq]
  decide

lemma reParity_w2 : reParity w2 := by
  unfold reParity
  rw [w2_eq]
  decide

lemma reParity_w1_iff_not_w2 : reParity w1 ↔ ¬ reParity w2 := by
  constructor
  · intro h; exact absurd h reParity_w1
  · intro h; exact absurd reParity_w2 h

lemma evenParity_w1 : evenParity w1 := by
  unfold evenParity
  rw [w1_eq]
  decide

lemma evenParity_w2 : evenParity w2 := by
  unfold evenParity
  rw [w2_eq]
  decide

lemma evenParity_z4 : ¬ evenParity z4 := by
  unfold evenParity
  rw [z4_eq]
  decide

/-- `w1` 与 `w2` 的 `re` 位奇偶相反。 -/
lemma reParity_w1_ne_w2 : reParity w1 ≠ reParity w2 := by
  intro h
  exact reParity_w1 (h ▸ reParity_w2)

/-- `evenParity` 与 `reParity` 在 `w1` 上不同：`w1` 的虚部奇偶为真而实部奇偶为假。 -/
lemma evenParity_w1_and_not_reParity_w1 : evenParity w1 ∧ ¬ reParity w1 :=
  ⟨evenParity_w1, reParity_w1⟩

/-- 见证词 `w1` 与 `w2` 的 `re` 位奇偶一假一真。 -/
lemma reParity_witness :
    ¬ reParity w1 ∧ reParity w2 ∧ IsSymbolAligned w1 ∧ IsSymbolAligned w2 :=
  ⟨reParity_w1, reParity_w2, w1_aligned, w2_aligned⟩

/-! ## 第 2 级：受限机在 token 输入上的接受性不变与 `reParity ∉ P_atm` -/

/-- `getD` 与 `take` 交换（界内）。 -/
lemma getD_take_of_lt {α : Type} (l : List α) (d : α) {n i : ℕ} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  by_cases h : i < l.length
  · have hlen : i < (l.take n).length := by
      rw [List.length_take]; omega
    rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ h]
    simp [List.getElem_take]
  · have hle : l.length ≤ i := by omega
    have hlen : (l.take n).length ≤ i := by
      rw [List.length_take]; omega
    rw [List.getD_eq_default _ _ hlen, List.getD_eq_default _ _ hle]

/-- 输入只在位置 3 不同、其余位置相同 ⇒ 初始磁带除位置 3 外相同。 -/
lemma initialTapeOf_congr_off_three {x y : List F4}
    (hx : x.length = 4) (hy : y.length = 4)
    (hpre : x.take 3 = y.take 3) (blank : F4) :
    ∀ j : ℤ, j ≠ 3 → initialTapeOf x blank j = initialTapeOf y blank j := by
  intro j hj
  have hpreD : ∀ i < 3, x.getD i F4.zero = y.getD i F4.zero := by
    intro i hi
    have h3 : (x.take 3).getD i F4.zero = (y.take 3).getD i F4.zero := by rw [hpre]
    rw [← getD_take_of_lt x F4.zero hi, ← getD_take_of_lt y F4.zero hi]
    exact h3
  unfold initialTapeOf
  by_cases h0 : 0 ≤ j ∧ j.toNat < x.length
  · have h0y : 0 ≤ j ∧ j.toNat < y.length := ⟨h0.1, by omega⟩
    rw [dif_pos h0, dif_pos h0y]
    have hi : j.toNat < 3 := by
      by_contra hge
      have h3 : j.toNat = 3 := by omega
      exact hj (by omega)
    have hd := hpreD j.toNat hi
    rw [getD_eq_get x j.toNat F4.zero h0.2,
      getD_eq_get y j.toNat F4.zero h0y.2] at hd
    exact hd
  · have h0y : ¬ (0 ≤ j ∧ j.toNat < y.length) := by
      intro h; exact h0 ⟨h.1, by omega⟩
    rw [dif_neg h0, dif_neg h0y]

/-- 末端格局等于 `configAt` 的末端格局。 -/
lemma configAt_length_eq_of_tapeReachable {M : CBTM} {w : List F4}
    {π : ComputationPath} {cfg : CBTMConfig M w}
    (hp : TapeReachablePath M w π cfg) :
    CBTM.configAt M w π π.length = cfg := by
  have hsteps : SymToF4.TapeSteps M w (initialConfig M w) π cfg :=
    (SymToF4.tapeSteps_initial_iff M w π cfg).2 hp
  exact (tapeSteps_cfg_eq_configAt hsteps).symm

/-- **带 token 的输入：路径的"有后继"格局带头位置 ≤ 2。**

若输入长度 4 且位置 3 的符号在字母表外，则任何磁带可达路径中：
* 每个步数 `< π.length` 的格局（即下一步要读一格）带头位置 ≤ 2；
* 末端带头位置 ≤ 3；
* 位置 3 的磁带内容始终等于输入的 `w.getD 3`（从未被写）。

证明：对路径归纳。若当前格局（有后继）的带头在 3，则它读到的正是 token（位置 3 从未被写），
转移为空，与有后继矛盾；若带头 > 3，则上一步带头至少为 3，同样矛盾；故当前带头 ≤ 2。
于是下一步至多到 3，且写只发生在 ≤ 2 的位置。 -/
theorem tapeReachable_head_bound_of_token {M : CBTM} {w : List F4}
    (hlen : w.length = 4)
    (htok : w.getD 3 F4.zero ∉ M.alphabet)
    {π : ComputationPath} {cfg : CBTMConfig M w}
    (hp : TapeReachablePath M w π cfg) :
    (∀ t < π.length, (CBTM.configAt M w π t).headPos ≤ 2) ∧
      cfg.headPos ≤ 3 ∧ cfg.tapeAt 3 = w.getD 3 F4.zero := by
  induction hp with
  | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp at ht
      · show (0 : ℤ) ≤ 3
        norm_num
      · show initialTapeOf w M.blankSym (3 : ℤ) = w.getD 3 F4.zero
        unfold initialTapeOf
        have hmem : 0 ≤ (3 : ℤ) ∧ (3 : ℤ).toNat < w.length := by
          constructor
          · norm_num
          · rw [show (3 : ℤ).toNat = 3 from rfl]; omega
        rw [dif_pos hmem]
        change w.get ⟨3, by omega⟩ = w.getD 3 F4.zero
        rw [getD_eq_get w 3 F4.zero (by omega)]
  | cons π₀ step cfg₀ h_ind h_from h_read h_trans ih =>
      rcases ih with ⟨ihbound, ihhead, ihtape⟩
      -- 当前（有后继的）格局带头 ≤ 2
      have hmid : cfg₀.headPos ≤ 2 := by
        by_contra hle
        have hge3 : 3 ≤ cfg₀.headPos := by omega
        have heq : cfg₀.headPos = 3 := by omega
        have hmem : cfg₀.tapeAt cfg₀.headPos ∈ M.alphabet :=
          QChoice.mem_alphabet_of_transition_nonempty M cfg₀.state
            (cfg₀.tapeAt cfg₀.headPos) cfg₀.headPos ⟨step.result, h_trans⟩
        rw [heq, ihtape] at hmem
        exact htok hmem
      have hcfg0 : CBTM.configAt M w π₀ π₀.length = cfg₀ :=
        configAt_length_eq_of_tapeReachable h_ind
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [List.length_append, List.length_singleton] at ht
        by_cases hlt : t < π₀.length
        · rw [configAt_append_left π₀ step (le_of_lt hlt)]
          exact ihbound t hlt
        · have ht' : t = π₀.length := by omega
          subst ht'
          rw [configAt_append_left π₀ step (le_refl _), hcfg0]
          exact hmid
      · show (stepConfig cfg₀ step.result).headPos ≤ 3
        unfold stepConfig
        dsimp only
        have hdir : step.result.moveDir.toInt ≤ 1 := by
          cases step.result.moveDir <;> decide
        omega
      · show (stepConfig cfg₀ step.result).tapeAt 3 = w.getD 3 F4.zero
        have hne : (3 : ℤ) ≠ cfg₀.headPos := by omega
        rw [stepConfig_tapeAt_ne cfg₀ step.result hne]
        exact ihtape

/-- **核心转移引理（单向）**：受限机在"位置 3 为字母表外 token"的输入上接受 ⇒
在任何与它仅位置 3 不同、长度相同的输入上接受。 -/
theorem tapeAccepts_of_token_source {M : CBTM} {x y : List F4}
    (hx : x.length = 4) (hy : y.length = 4)
    (hpre : x.take 3 = y.take 3)
    (htok : x.getD 3 F4.zero ∉ M.alphabet)
    (hacc : M.tapeAccepts x) : M.tapeAccepts y := by
  rcases hacc with ⟨π, cfg, hp, ha⟩
  have hb := tapeReachable_head_bound_of_token hx htok hp
  have hskip : ∀ t, t < π.length → (CBTM.configAt M x π t).headPos ≠ 3 := by
    intro t ht
    have := hb.1 t ht
    omega
  have hinit : ∀ j : ℤ, j ≠ 3 →
      (initialConfig M x).tapeAt j = (initialConfig M y).tapeAt j := by
    intro j hj
    exact initialTapeOf_congr_off_three hx hy hpre M.blankSym j hj
  exact tapeAccepts_insensitive_to_unread_update hp ha hinit hskip

/-- **一般引理（任务第 2 级核心）**：受限机 `M` 在一对"前三位相同、第 4 位均为字母表外
token"的长度 4 输入上接受性相同。 -/
theorem restricted_tapeAccepts_congr_of_token {M : CBTM}
    {x y : List F4} (hx : x.length = 4) (hy : y.length = 4)
    (hpre : x.take 3 = y.take 3)
    (hxtok : x.getD 3 F4.zero ∉ M.alphabet)
    (hytok : y.getD 3 F4.zero ∉ M.alphabet) :
    M.tapeAccepts x ↔ M.tapeAccepts y :=
  ⟨tapeAccepts_of_token_source hx hy hpre hxtok,
    tapeAccepts_of_token_source hy hx hpre.symm hytok⟩

/-- 受限机在 `w1`/`w2` 上接受性相同（两个见证词：前三位都是 `0`，第 4 位是 `α`/`β`）。

模型口径（2026-12-15 用户裁决）：ATM 输入为 bool×bool 串（0,1,sep,# 四值），`sep = α = (0,1)`，
`blank = sep`（**不要求** `blank ∈ 字母表`；`mp` 已放宽 `h_blank_in_alphabet`）；机器读到 `sep`
后**在机器内转成 α（分支 token）**，读 α 即分支（card 2）。受限 CBTM（κ=0，字母表 ⊆ {zero,one}）
做不到这个转换，故读不到 `sep`/`α`/`β` 等 token。本证明只用到 `h_alphabet_subset` 与
`h_transition_outside`（token 无转移），不使用任何"blank/结尾可探测"论证。 -/
theorem restricted_tapeAccepts_w1_w2 (M : CBTM) (hM : M.IsRestricted) :
    M.tapeAccepts w1 ↔ M.tapeAccepts w2 := by
  have htok1 : w1.getD 3 F4.zero ∉ M.alphabet := by
    intro hmem
    exact w1_getD3_not_mem (hM.h_alphabet_subset hmem)
  have htok2 : w2.getD 3 F4.zero ∉ M.alphabet := by
    intro hmem
    exact w2_getD3_not_mem (hM.h_alphabet_subset hmem)
  exact restricted_tapeAccepts_congr_of_token w1_length w2_length
    w1_take3_eq_w2_take3 htok1 htok2

/-- **一般分离模板**：若 `x` 是"第 4 位为 token（`sep`/`α`/`β`）"的长度 4 对齐输入、
`y` 与 `x` 前三位相同，且 `L x` 真而 `L y` 假，则 `L ∉ P_atm`。

机理（2026-12-15 用户裁决）：受限 CBTM 字母表 ⊆ {zero,one}，读不到 `sep`/`α`/`β`
（读 `sep` 需在机器内转成 α 分支；κ=0 做不到，形式上 token 无转移）。故位置 3 的 marker
永不被读；两条输入只在位置 3 不同 ⇒ 接受性相同。这里**不是**"blank/结尾不可探测"的论证：
`blank = sep` 本身就不在受限读字母表中，分离来自 marker 不可读。 -/
theorem not_in_P_atm_of_token_source (L : Set (List F4)) {x y : List F4}
    (hx : x.length = 4) (hy : y.length = 4)
    (hpre : x.take 3 = y.take 3)
    (hxa : IsSymbolAligned x) (hya : IsSymbolAligned y)
    (htok : x.getD 3 F4.zero ∉ ({F4.zero, F4.one} : Finset F4))
    (hLx : L x) (hLy : ¬ L y) :
    ¬ Mp.IsP_atm L := by
  intro hP
  obtain ⟨M, hrest, _hpoly, hcorr⟩ := hP
  have hxtok : x.getD 3 F4.zero ∉ M.alphabet :=
    fun hmem => htok (hrest.h_alphabet_subset hmem)
  have haccx : M.tapeAccepts x := (hcorr x hxa).2 hLx
  have haccy : M.tapeAccepts y :=
    tapeAccepts_of_token_source hx hy hpre hxtok haccx
  exact hLy ((hcorr y hya).1 haccy)

/-- **`reParity ∉ Mp.IsP_atm`**（以 `w2` 为 token 源：`reParity w2` 真、`reParity w1` 假）。

模型口径（2026-12-15）：`sep = α`，`blank = sep`（不在受限字母表 {zero,one} 内）；
受限机 κ=0 无法做 sep→α 转换，读不到 marker。证明只用 `h_alphabet_subset` 与
`h_transition_outside`，不依赖 `h_blank_in_alphabet`（mp 已放宽该字段）。 -/
theorem reParity_not_in_P_atm : ¬ Mp.IsP_atm reParity := by
  apply not_in_P_atm_of_token_source reParity w2_length w1_length
    (w2_take3.trans w1_take3.symm) w2_aligned w1_aligned w2_getD3_not_mem
    reParity_w2 reParity_w1

/-- **`evenParity ∉ Mp.IsP_atm`**（`w1` 为 token 源，`z4` 为第 4 位在字母表内的对照）。
附赠结果：结构化字面码 `k=m/2` 天然算 `evenParity`（见 `QC.BQPAtmAnc` 的 `orFamily` 语义）。 -/
theorem evenParity_not_in_P_atm : ¬ Mp.IsP_atm evenParity := by
  apply not_in_P_atm_of_token_source evenParity w1_length z4_length
    w1_take3_eq_z4_take3 w1_aligned z4_aligned w1_getD3_not_mem
    evenParity_w1 evenParity_z4

/-! ## 第 3 级：`reParity` 的结构化码、Born 语义与忠实 BQP 成员 -/

/-! ### 布尔异或列表 -/

/-- 布尔列表的异或（右折叠）。 -/
def xorList : List Bool → Bool
  | [] => false
  | b :: t => b ^^ xorList t

lemma xorList_append (l₁ l₂ : List Bool) :
    xorList (l₁ ++ l₂) = (xorList l₁ ^^ xorList l₂) := by
  induction l₁ with
  | nil => simp [xorList]
  | cons b t ih => simp [xorList, ih]

lemma xorList_singleton (b : Bool) : xorList [b] = b := by simp [xorList]

lemma succ_mod_two_eq_one_iff (n : ℕ) : (n + 1) % 2 = 1 ↔ n % 2 = 0 := by
  have h := Nat.mod_two_eq_zero_or_one n
  rcases h with h | h <;> omega

/-- `xorList l = true` 当且仅当 `l` 中 `true` 的个数为奇数。 -/
lemma xorList_eq_true_iff (l : List Bool) : xorList l = true ↔ l.countP id % 2 = 1 := by
  induction l with
  | nil => simp [xorList]
  | cons b t ih =>
      cases b with
      | false => simpa [xorList] using ih
      | true =>
          have hmod := succ_mod_two_eq_one_iff (t.countP id)
          rw [xorList, Bool.true_xor]
          have hcp : (true :: t).countP id = t.countP id + 1 := by simp
          rw [hcp, hmod]
          cases hx : xorList t with
          | false =>
              have hne : t.countP id % 2 ≠ 1 := by
                intro h1
                have h2 : xorList t = true := ih.mpr h1
                rw [hx] at h2
                exact Bool.false_ne_true h2
              have h0 : t.countP id % 2 = 0 := by
                rcases Nat.mod_two_eq_zero_or_one (t.countP id) with h | h
                · exact h
                · exact absurd h hne
              simp [h0]
          | true =>
              have h1 : t.countP id % 2 = 1 := ih.mp hx
              have h0 : ¬ t.countP id % 2 = 0 := by omega
              simp [h0]

/-- 映射后的逻辑位奇偶：所有符号经 `bitOf`（取 `re`）映射后做 XOR。 -/
def parity (w : List F4) : Bool := xorList (w.map bitOf)

lemma parity_eq_true_iff_reParity (w : List F4) : parity w = true ↔ reParity w := by
  unfold parity bitOf reParity
  rw [xorList_eq_true_iff]

lemma parity_w1 : parity w1 = false := by
  cases hp : parity w1 with
  | false => rfl
  | true => exact absurd ((parity_eq_true_iff_reParity w1).mp hp) reParity_w1

lemma parity_w2 : parity w2 = true :=
  (parity_eq_true_iff_reParity w2).mpr reParity_w2

/-! ### 指令块、结构化码与解码 -/

/-- 结构化 parity 指令块：`kind=0`、`CNOT`、模式 `(0,6,6)`（循环中为 `CNOT(2j, top)`）。 -/
def parityBlock : OrBlock := { kind := 0, gate := .CNOT, m0 := 0, m1 := 6, m2 := 6 }

/-- 16 位指令块编码（`kind=0, gate=CNOT(4), m0=0, m1=6, m2=6`）。 -/
def parityBlockBits : List Bool := encBlock 0 4 0 6 6

lemma parityBlockBits_length : parityBlockBits.length = 16 := rfl

lemma parseOrBlock_parityBlockBits : parseOrBlock parityBlockBits = parityBlock := by decide

lemma parseBlocks_parityBlockBits : parseBlocks parityBlockBits = [parityBlock] := by decide

/-- 结构化前缀（长度 `3m+2`）：逐位交替 `10`（即偶数位 `true`）。 -/
def rePrefix (m : ℕ) : List Bool :=
  (List.range (3 * m + 2)).map (fun i => decide (i % 2 = 0))

/-- `reParity` 的结构化码：`rePrefix m ++ 11 ++ 16 位块`，总长 `3m+20`。

与任务建议的 `(10)^(m/2) ++ ...` 不同：`m/2` 个循环只能访问偶数 qubit 位（= `im` 位，
算 `evenParity`）；要访问奇数位（`re` 位），取 `k = (3m+2)/2 = 3*(m/2)+1+(m%2)`，
`2j mod (m+1)` 的绕回使偶位出现两次、奇位出现一次（见 `reControls_map_testBit`）。 -/
def reCode (m : ℕ) : List Bool := rePrefix m ++ [true, true] ++ parityBlockBits

lemma rePrefix_eq_orLoopBits (m : ℕ) :
    rePrefix m = orLoopBits ((3 * m + 2) / 2) ++ List.replicate ((3 * m + 2) % 2) true := by
  unfold rePrefix
  exact (orCode_prefix (3 * m + 2)).symm

lemma rePrefix_length (m : ℕ) : (rePrefix m).length = 3 * m + 2 := by
  unfold rePrefix; simp

lemma reCode_eq_prefix (m : ℕ) :
    reCode m = rePrefix m ++ ([true, true] ++ parityBlockBits) := by
  rw [reCode]; simp only [List.append_assoc]

lemma mod_two_three_mul_add_two (m : ℕ) : (3 * m + 2) % 2 = m % 2 := by
  have h : 3 * m + 2 = m + 2 * (m + 1) := by omega
  rw [h, Nat.add_mul_mod_self_left]

lemma reCode_canonical (m : ℕ) : reCode m = [] ∨ ∃ t, reCode m = true :: t := by
  refine Or.inr ?_
  obtain ⟨k, hk⟩ : ∃ k, (3 * m + 2) / 2 = k + 1 := by
    have hq : 0 < (3 * m + 2) / 2 :=
      Nat.div_pos (by omega : 2 ≤ 3 * m + 2) (by decide : 0 < 2)
    exact ⟨(3 * m + 2) / 2 - 1, by omega⟩
  refine ⟨false :: (orLoopBits k ++ List.replicate ((3 * m + 2) % 2) true ++
      [true, true] ++ parityBlockBits), ?_⟩
  rw [reCode, rePrefix_eq_orLoopBits, hk]
  simp [orLoopBits]

lemma countLoopsAux_reCode (m : ℕ) : countLoopsAux (reCode m) 0 = (3 * m + 2) / 2 := by
  have hcode : reCode m =
      orLoopBits ((3 * m + 2) / 2) ++
        (List.replicate ((3 * m + 2) % 2) true ++ ([true, true] ++ parityBlockBits)) := by
    rw [reCode, rePrefix_eq_orLoopBits]; simp only [List.append_assoc]
  rw [hcode, countLoopsAux_orLoopBits_append]
  rcases Nat.mod_two_eq_zero_or_one (3 * m + 2) with h | h
  · rw [h, List.replicate_zero]; simp [countLoopsAux]
  · rw [h, List.replicate_one]; simp [countLoopsAux]

lemma reCode_drop (m : ℕ) :
    (reCode m).drop (2 * ((3 * m + 2) / 2) + m % 2) = [true, true] ++ parityBlockBits := by
  have hdropidx : 2 * ((3 * m + 2) / 2) + m % 2 = 3 * m + 2 := by
    have h1 := Nat.div_add_mod (3 * m + 2) 2
    have h2 := mod_two_three_mul_add_two m
    omega
  rw [hdropidx, reCode_eq_prefix,
    List.drop_append_of_le_length (le_of_eq (rePrefix_length m).symm),
    List.drop_eq_nil_of_le (le_of_eq (rePrefix_length m))]
  simp

lemma parseBlocks_reCode (m : ℕ) :
    parseBlocks (((reCode m).drop (2 * ((3 * m + 2) / 2) + m % 2)).drop 2) = [parityBlock] := by
  rw [reCode_drop]
  show parseBlocks parityBlockBits = [parityBlock]
  exact parseBlocks_parityBlockBits

/-- 物理顺序的 `reParity` 门表：在 `j < (3m+2)/2` 上做 `CNOT(2j mod (m+1), top)`。 -/
def rePhys (m : ℕ) : List (InstrA (m + 1)) :=
  (List.range ((3 * m + 2) / 2)).map
    (fun j => InstrA.gate .CNOT (posMod m (2 * j)) (topPos m) (topPos m))

/-- `reParity` 族（矩阵乘积顺序 = 物理顺序的逆序）。 -/
def reFamily (m : ℕ) : List (InstrA (m + 1)) := (rePhys m).reverse

lemma evalOrBlock_parityBlock (m j : ℕ) :
    evalOrBlock m m j parityBlock =
      InstrA.gate .CNOT (posMod m (2 * j)) (topPos m) (topPos m) := rfl

lemma decodeBitsA_reCode (m : ℕ) :
    decodeBitsA m m (bitsToNat (reCode m)) = reFamily m := by
  have hbs : bitsOfNatA (bitsToNat (reCode m)) = reCode m :=
    bitsOfNatA_bitsToNat (reCode m) (reCode_canonical m)
  have hk : countLoopsAux (reCode m) 0 = (3 * m + 2) / 2 := countLoopsAux_reCode m
  have hdrop : (reCode m).drop (2 * ((3 * m + 2) / 2) + m % 2) =
      [true, true] ++ parityBlockBits := reCode_drop m
  have hblocks : parseBlocks (List.drop 2 ([true, true] ++ parityBlockBits)) = [parityBlock] := by
    rw [show List.drop 2 ([true, true] ++ parityBlockBits) = parityBlockBits from rfl]
    exact parseBlocks_parityBlockBits
  have hkind0 : ([parityBlock] : List OrBlock).filter (fun b => b.kind = 0) = [parityBlock] := by decide
  have hkind1 : ([parityBlock] : List OrBlock).filter (fun b => b.kind ≠ 0) = [] := by decide
  unfold decodeBitsA
  dsimp only
  rw [hbs, hk, hdrop, hblocks, hkind0, hkind1]
  by_cases hk0 : (3 * m + 2) / 2 = 0
  · have hq : 0 < (3 * m + 2) / 2 :=
      Nat.div_pos (by omega : 2 ≤ 3 * m + 2) (by decide : 0 < 2)
    omega
  · simp only [List.map_nil, List.append_nil]
    rw [if_neg hk0]
    have hmap : (List.range ((3 * m + 2) / 2)).flatMap
        (fun j => [parityBlock].map (fun b => evalOrBlock m m j b)) = rePhys m := by
      have hfun : (fun j => [parityBlock].map (fun b => evalOrBlock m m j b))
          = (fun j => [evalOrBlock m m j parityBlock]) := by
        funext j
        simp [evalOrBlock_parityBlock]
      rw [hfun, ← List.map_eq_flatMap]
      unfold rePhys
      apply List.map_congr_left
      intro j hj
      exact evalOrBlock_parityBlock m j
    rw [hmap]
    rfl

lemma reFamily_length_le (m : ℕ) : (reFamily m).length ≤ 2 * (m + 1) := by
  unfold reFamily rePhys
  rw [List.length_reverse, List.length_map, List.length_range]
  exact Nat.div_le_of_le_mul (k := 2) (n := 2 * (m + 1)) (by omega)

/-! ### 奇数 qubit 位（`re` 位）与 `reParity` -/

lemma testBit_at_mul_pow_succ {e x L : ℕ} (hx : x < 2 ^ L) :
    (e * 2 ^ L + x).testBit (L + 1) = decide ((e / 2) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdivL : (e * 2 ^ L + x) / 2 ^ L = e := by
    have h1 : e * 2 ^ L + x = x + 2 ^ L * e := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add]
  have hdiv : (e * 2 ^ L + x) / 2 ^ (L + 1) = e / 2 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, hdivL]
  rw [hdiv]

/-- `toBits w` 的奇数位（`bitsToNat` 位号 `2t+1`）恰为 `w` 的实部位（逆序）。 -/
lemma testBit_odd_toBits (w : List F4) {t : ℕ} (ht : t < w.length) :
    (bitsToNat (Mp.QChoice.toBits w)).testBit (2 * t + 1) =
      F4.re (w.get ⟨w.length - 1 - t, by omega⟩) := by
  induction w generalizing t with
  | nil => simp at ht
  | cons s rest ih =>
      let L := 2 * rest.length
      let x := bitsToNat (Mp.QChoice.toBits rest)
      let e := 2 * (if F4.re s then 1 else 0) + (if F4.im s then 1 else 0)
      have hl : (Mp.QChoice.toBits rest).length = L := by simp [L, toBits_length]
      have hx : x < 2 ^ L := by
        have h := bitsToNat_lt (Mp.QChoice.toBits rest)
        rw [hl] at h; exact h
      have hval : bitsToNat (Mp.QChoice.toBits (s :: rest)) = e * 2 ^ L + x := by
        have hbits : Mp.QChoice.toBits (s :: rest) = F4.re s :: F4.im s :: Mp.QChoice.toBits rest := rfl
        rw [hbits, bitsToNat_cons2]
        simp only [hl]
        have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow]
        dsimp [e, x]
        cases F4.re s <;> cases F4.im s <;> simp <;> ring
      by_cases hlast : t = rest.length
      · have hget : (s :: rest).get ⟨(s :: rest).length - 1 - t, by omega⟩ = s := by
          have hidx : (s :: rest).length - 1 - t = 0 := by simp [hlast]
          have hfin : (⟨(s :: rest).length - 1 - t, by omega⟩ : Fin (s :: rest).length) =
              ⟨0, by simp⟩ := by apply Fin.ext; exact hidx
          rw [hfin]; rfl
        rw [hget]
        have ht2 : 2 * t + 1 = L + 1 := by simp [hlast, L]
        rw [ht2, hval, testBit_at_mul_pow_succ hx]
        have he2 : e / 2 = (if F4.re s then 1 else 0) := by
          dsimp [e]
          cases F4.re s <;> cases F4.im s <;> simp
        rw [he2]
        cases F4.re s <;> simp
      · have hlt : t < rest.length := by
          simp only [List.length_cons] at ht; omega
        have htlt : 2 * t + 1 < L := by simp [L]; omega
        rw [hval, testBit_add_mul_two_pow hx htlt]
        rw [ih hlt]
        have hget : (s :: rest).get ⟨(s :: rest).length - 1 - t, by omega⟩ =
            rest.get ⟨rest.length - 1 - t, by omega⟩ := by
          have hfin : (⟨(s :: rest).length - 1 - t, by omega⟩ : Fin (s :: rest).length) =
              ⟨(rest.length - 1 - t) + 1, by simp; omega⟩ := by
            apply Fin.ext; simp; omega
          rw [hfin]
          exact list_get_cons_succ s rest (rest.length - 1 - t) (by simp; omega)
        rw [hget]

lemma map_odd_testBit_eq_re_reverse (w : List F4) :
    (List.range w.length).map (fun t => (bitsToNat (Mp.QChoice.toBits w)).testBit (2 * t + 1))
      = (w.map F4.re).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    rw [List.getElem_map, List.getElem_range]
    rw [testBit_odd_toBits w (by simpa using hi1)]
    rw [List.getElem_reverse]
    simp [List.getElem_map]

/-- `reParity w` 等价于 `bitsToNat (toBits w)` 的奇数位异或。 -/
lemma reParity_iff_xor_odd (w : List F4) :
    xorList ((List.range w.length).map
      (fun t => (bitsToNat (Mp.QChoice.toBits w)).testBit (2 * t + 1))) = true ↔ reParity w := by
  rw [xorList_eq_true_iff, map_odd_testBit_eq_re_reverse, List.countP_reverse]
  rfl

/-! ### 控制位集合 `reControls` 的绕回分析 -/

/-- `j = 0..3n` 的控制位：`2j mod (2n+1)`。 -/
def reControls (n : ℕ) : List (Fin (2 * n + 1)) :=
  (List.range (3 * n + 1)).map (fun j => posMod (2 * n) (2 * j))

/-- 把 `reControls` 按 `[0,n]`、`[n+1,2n]`、`[2n+1,3n]` 三段展开。 -/
lemma reControls_eq_segments (n : ℕ) :
    reControls n =
      (List.range n).map (fun u => posMod (2 * n) (2 * u)) ++
      [posMod (2 * n) (2 * n)] ++
      (List.range n).map (fun u => posMod (2 * n) (2 * (n + 1 + u))) ++
      (List.range n).map (fun u => posMod (2 * n) (2 * (2 * n + 1 + u))) := by
  unfold reControls
  have h3 : 3 * n + 1 = (n + 1) + (n + n) := by omega
  rw [h3, List.range_add]
  rw [List.range_add (n := n) (m := n)]
  simp only [List.map_append, List.map_map, Function.comp_def]
  rw [List.range_succ (n := n), List.map_append, List.map_singleton]
  have hfun1 : (fun x => posMod (2 * n) (2 * ((n + 1) + x))) =
      (fun u => posMod (2 * n) (2 * (n + 1 + u))) := by funext x; rfl
  have hfun2 : (fun x => posMod (2 * n) (2 * ((n + 1) + (n + x)))) =
      (fun u => posMod (2 * n) (2 * (2 * n + 1 + u))) := by funext x; congr 2; omega
  rw [hfun1, hfun2]
  simp only [List.append_assoc]

/-- 控制位的测试比特列表 = `E ++ [false] ++ O ++ E`（`E` 为偶位，`O` 为奇位）。 -/
lemma reControls_map_testBit (n : ℕ) (x : Fin (2 ^ (2 * n + 1))) (hx : x.val < 2 ^ (2 * n)) :
    (reControls n).map (fun c => x.val.testBit c.val)
      = (List.range n).map (fun u => x.val.testBit (2 * u)) ++ [false] ++
        (List.range n).map (fun u => x.val.testBit (2 * u + 1)) ++
        (List.range n).map (fun u => x.val.testBit (2 * u)) := by
  rw [reControls_eq_segments]
  simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def]
  have h1 : (List.range n).map (fun u => x.val.testBit (posMod (2 * n) (2 * u)).val)
      = (List.range n).map (fun u => x.val.testBit (2 * u)) := by
    apply List.map_congr_left; intro u hu
    rw [List.mem_range] at hu
    have hv : (posMod (2 * n) (2 * u)).val = 2 * u := by
      show (2 * u) % (2 * n + 1) = 2 * u
      exact Nat.mod_eq_of_lt (by omega : 2 * u < 2 * n + 1)
    rw [hv]
  have h2 : x.val.testBit (posMod (2 * n) (2 * n)).val = false := by
    have hv : (posMod (2 * n) (2 * n)).val = 2 * n := by
      show (2 * n) % (2 * n + 1) = 2 * n
      exact Nat.mod_eq_of_lt (by omega : 2 * n < 2 * n + 1)
    rw [hv]; exact Nat.testBit_eq_false_of_lt hx
  have h3 : (List.range n).map (fun u => x.val.testBit (posMod (2 * n) (2 * (n + 1 + u))).val)
      = (List.range n).map (fun u => x.val.testBit (2 * u + 1)) := by
    apply List.map_congr_left; intro u hu
    rw [List.mem_range] at hu
    have hv : (posMod (2 * n) (2 * (n + 1 + u))).val = 2 * u + 1 := by
      show (2 * (n + 1 + u)) % (2 * n + 1) = 2 * u + 1
      rw [show 2 * (n + 1 + u) = (2 * u + 1) + (2 * n + 1) * 1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * u + 1 < 2 * n + 1)]
    rw [hv]
  have h4 : (List.range n).map (fun u => x.val.testBit (posMod (2 * n) (2 * (2 * n + 1 + u))).val)
      = (List.range n).map (fun u => x.val.testBit (2 * u)) := by
    apply List.map_congr_left; intro u hu
    rw [List.mem_range] at hu
    have hv : (posMod (2 * n) (2 * (2 * n + 1 + u))).val = 2 * u := by
      show (2 * (2 * n + 1 + u)) % (2 * n + 1) = 2 * u
      rw [show 2 * (2 * n + 1 + u) = 2 * u + (2 * n + 1) * 2 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2 * u < 2 * n + 1)]
    rw [hv]
  rw [h1, h2, h3, h4]

/-- 控制位异或 = 奇位测试比特异或（偶位与顶位各出现偶数次/无操作）。 -/
lemma xor_reControls (n : ℕ) (x : Fin (2 ^ (2 * n + 1))) (hx : x.val < 2 ^ (2 * n)) :
    xorList ((reControls n).map (fun c => x.val.testBit c.val))
      = xorList ((List.range n).map (fun u => x.val.testBit (2 * u + 1))) := by
  rw [reControls_map_testBit n x hx]
  simp only [xorList_append, xorList_singleton]
  cases hE : xorList ((List.range n).map (fun u => x.val.testBit (2 * u))) <;>
    cases hO : xorList ((List.range n).map (fun u => x.val.testBit (2 * u + 1))) <;> simp

/-! ### 顶位 CNOT 链的置换语义 -/

/-- 目标位固定为顶位 `M` 的 CNOT 列表：非顶位不变；顶位 = 初值异或全部（非顶）控制位。 -/
lemma permOfPhys_cnot_to_top_gen (M : ℕ) (cs : List (Fin (M + 1)))
    (x : Fin (2 ^ (M + 1))) :
    (∀ p : ℕ, p < M + 1 → p ≠ M →
      (permOfPhys (M + 1)
        (cs.map (fun c => InstrA.gate .CNOT c (topPos M) (topPos M))) x).val.testBit p
        = x.val.testBit p) ∧
    (permOfPhys (M + 1)
        (cs.map (fun c => InstrA.gate .CNOT c (topPos M) (topPos M))) x).val.testBit M
        = (x.val.testBit M ^^ xorList (cs.map (fun c => if c.val = M then false else x.val.testBit c.val))) := by
  induction cs generalizing x with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro p hp _; simp [permOfPhys]
      · simp [permOfPhys, xorList]
  | cons c rest ih =>
      simp only [List.map_cons]
      by_cases hcval : c.val = M
      · have hc : c = topPos M := Fin.ext hcval
        have hstep : permOfPhys (M + 1)
            ((InstrA.gate .CNOT c (topPos M) (topPos M)) ::
              (rest.map (fun c' => InstrA.gate .CNOT c' (topPos M) (topPos M)))) x
            = permOfPhys (M + 1)
              (rest.map (fun c' => InstrA.gate .CNOT c' (topPos M) (topPos M))) x := by
          rw [permOfPhys_cons_apply]
          have hid : instrPerm (M + 1) (InstrA.gate .CNOT c (topPos M) (topPos M)) x = x := by
            unfold instrPerm
            have h : ¬ (c ≠ topPos M) := by rw [hc]; exact fun h => h rfl
            simp [h]
          rw [hid]
        refine ⟨?_, ?_⟩
        · intro p hp hneM
          rw [hstep]; exact (ih x).1 p hp hneM
        · rw [hstep, (ih x).2, hcval]; simp [xorList]
      · have hcne : c ≠ topPos M := by intro h; exact hcval (by rw [h]; rfl)
        have hval : permOfPhys (M + 1)
            ((InstrA.gate .CNOT c (topPos M) (topPos M)) ::
              (rest.map (fun c' => InstrA.gate .CNOT c' (topPos M) (topPos M)))) x
            = permOfPhys (M + 1)
              (rest.map (fun c' => InstrA.gate .CNOT c' (topPos M) (topPos M)))
              (cnotEquiv (M + 1) c (topPos M) hcne x) := by
          rw [permOfPhys_cons_apply, instrPerm_CNOT_apply]
        have htop : (cnotEquiv (M + 1) c (topPos M) hcne x).val.testBit M
            = (x.val.testBit M ^^ x.val.testBit c.val) := by
          have hv : (cnotEquiv (M + 1) c (topPos M) hcne x).val = cnotMap c.val M x.val := rfl
          rw [hv, testBit_cnotMap_target]
        have hother : ∀ p, p < M + 1 → p ≠ M →
            (cnotEquiv (M + 1) c (topPos M) hcne x).val.testBit p = x.val.testBit p := by
          intro p hp hneM
          have hv : (cnotEquiv (M + 1) c (topPos M) hcne x).val = cnotMap c.val M x.val := rfl
          rw [hv]; exact testBit_cnotMap_of_ne hneM
        have ih' := ih (cnotEquiv (M + 1) c (topPos M) hcne x)
        refine ⟨?_, ?_⟩
        · intro p hp hneM
          rw [hval, ih'.1 p hp hneM, hother p hp hneM]
        · rw [hval, ih'.2, htop]
          have hmap : (rest.map (fun c' => if c'.val = M then false else
              (cnotEquiv (M + 1) c (topPos M) hcne x).val.testBit c'.val))
              = (rest.map (fun c' => if c'.val = M then false else x.val.testBit c'.val)) := by
            apply List.map_congr_left
            intro c' hc'
            by_cases h : c'.val = M
            · simp [h]
            · simp [h, hother c'.val (by simp [c'.isLt]) h]
          rw [hmap]
          have hcif : (if c.val = M then false else x.val.testBit c.val) = x.val.testBit c.val := by
            rw [if_neg hcval]
          rw [hcif]
          simp [xorList]

/-! ### `reFamily` 与 Born 接受语义 -/

lemma rePhys_eq_controls (n : ℕ) :
    rePhys (2 * n) =
      (reControls n).map
        (fun c => InstrA.gate .CNOT c (topPos (2 * n)) (topPos (2 * n))) := by
  unfold rePhys reControls
  rw [show (3 * (2 * n) + 2) / 2 = 3 * n + 1 by omega, List.map_map]
  rfl

lemma rePhys_rev (m : ℕ) : ∀ g ∈ rePhys m, IsRevInstr g := by
  intro g hg
  simp only [rePhys, List.mem_map] at hg
  rcases hg with ⟨j, _, rfl⟩
  exact Or.inl ⟨_, _, _, rfl⟩

lemma map_control_bits_masked (n : ℕ) (x : Fin (2 ^ (2 * n + 1)))
    (hx : x.val < 2 ^ (2 * n)) :
    (reControls n).map (fun c => if c.val = 2 * n then false else x.val.testBit c.val)
      = (reControls n).map (fun c => x.val.testBit c.val) := by
  apply List.map_congr_left
  intro c hc
  by_cases h : c.val = 2 * n
  · rw [if_pos h, h]
    exact (Nat.testBit_eq_false_of_lt hx).symm
  · rw [if_neg h]

/-- **`reFamily` 的精确 Born 语义**：对任意输入 `w`（对齐域内外都成立），
`bornAcceptA w 0 (reFamily (2|w|)) = if reParity w then 1 else 0`。 -/
theorem bornAcceptA_reFamily (w : List F4) :
    bornAcceptA w 0 (reFamily (2 * w.length)) = if reParity w then 1 else 0 := by
  let n := w.length
  let x := initIndexA w 0
  let σ := permOfPhys (2 * n + 1) (rePhys (2 * n))
  have hC : evalCircuitA (2 * n + 1) (reFamily (2 * n)) = QC.Perm.permMatrix σ := by
    apply evalCircuitA_reverse_eq_permMatrix
    exact rePhys_rev (2 * n)
  have h := bornAcceptA_eq_perm (w := w) (anc := 0) (C := reFamily (2 * w.length)) (σ := σ) hC
  rw [h]
  have hxlt : x.val < 2 ^ (2 * n) := initIndexA_val_lt w 0
  have htop : (σ x).val.testBit (2 * n)
      = xorList ((List.range n).map (fun u => x.val.testBit (2 * u + 1))) := by
    have hperm := (permOfPhys_cnot_to_top_gen (2 * n) (reControls n) x).2
    have hphys := rePhys_eq_controls n
    have hσ : σ = permOfPhys (2 * n + 1)
        ((reControls n).map (fun c => InstrA.gate .CNOT c (topPos (2 * n)) (topPos (2 * n)))) := by
      unfold σ; rw [hphys]
    rw [hσ, hperm, map_control_bits_masked n x hxlt, xor_reControls n x hxlt]
    rw [Nat.testBit_eq_false_of_lt hxlt]
    simp
  have htarget : (2 ^ (2 * n) ≤ (σ x).val) ↔ reParity w := by
    rw [ge_two_pow_iff_testBit (σ x), htop]
    have hxval : x.val = bitsToNat (Mp.QChoice.toBits w) := rfl
    rw [hxval]
    exact reParity_iff_xor_odd w
  change (if 2 ^ (2 * n) ≤ (σ x).val then (1 : ℝ) else 0) = if reParity w then 1 else 0
  by_cases hre : reParity w
  · rw [if_pos (htarget.mpr hre), if_pos hre]
  · rw [if_neg (fun hle => hre (htarget.mp hle)), if_neg hre]

/-- 映射口径下的 Born 语义：`reFamily`（CNOT 奇数 qubit 位扇入输出）恰计算
`bitOf = F4.re` 映射后的逻辑位奇偶 `parity`。 -/
theorem bornAcceptA_reFamily_parity (w : List F4) :
    bornAcceptA w 0 (reFamily (2 * w.length)) = if parity w then (1 : ℝ) else 0 := by
  rw [bornAcceptA_reFamily]
  by_cases h : reParity w
  · have hp : parity w = true := (parity_eq_true_iff_reParity w).mpr h
    rw [if_pos h, if_pos hp]
  · have hp : parity w = false := by
      cases h' : parity w with
      | false => rfl
      | true => exact absurd ((parity_eq_true_iff_reParity w).mp h') h
    rw [if_neg h, if_neg (by simp [hp])]


/-! ## 第 3 级（`reParity` 的 TM 实现与无条件 BQP 成员） -/

def sF : Fin 7 := ⟨0, by decide⟩
def sT : Fin 7 := ⟨1, by decide⟩
def sE : Fin 7 := ⟨2, by decide⟩
def sL : Fin 7 := ⟨3, by decide⟩
def sR : Fin 7 := ⟨4, by decide⟩
def sC : Fin 7 := ⟨5, by decide⟩
def sP : Fin 7 := ⟨6, by decide⟩

def qInit : Fin 40 := ⟨0, by decide⟩
def qScan : Fin 40 := ⟨1, by decide⟩
def qPlaceR : Fin 40 := ⟨2, by decide⟩
def qBackToM : Fin 40 := ⟨3, by decide⟩
def qAtM1 : Fin 40 := ⟨4, by decide⟩
def qAtSrc : Fin 40 := ⟨5, by decide⟩
def qAtLast : Fin 40 := ⟨6, by decide⟩
def qFindR : Fin 40 := ⟨7, by decide⟩
def qMoveR1 : Fin 40 := ⟨8, by decide⟩
def qMoveR2 : Fin 40 := ⟨9, by decide⟩
def qBackL : Fin 40 := ⟨10, by decide⟩
def qNextSrc : Fin 40 := ⟨11, by decide⟩
def qLastFound : Fin 40 := ⟨12, by decide⟩
def qFindRLast : Fin 40 := ⟨13, by decide⟩
def qLastR1 : Fin 40 := ⟨14, by decide⟩
def qLastR2 : Fin 40 := ⟨15, by decide⟩
def qLastR3 : Fin 40 := ⟨16, by decide⟩
def qBackToL : Fin 40 := ⟨17, by decide⟩
def qAltTrue : Fin 40 := ⟨18, by decide⟩
def qAltFalse : Fin 40 := ⟨19, by decide⟩
def qSuffix2 : Fin 40 := ⟨20, by decide⟩
def qBlock (r : ℕ) (hr : r < 16) : Fin 40 := ⟨21 + r, by omega⟩
def qHalt : Fin 40 := ⟨37, by decide⟩
def qM0_1 : Fin 40 := ⟨38, by decide⟩
def qM0_2 : Fin 40 := ⟨39, by decide⟩

def qBlockOrHalt (r : ℕ) : Fin 40 := if h : r < 16 then qBlock r h else qHalt

def blockBits : List Bool :=
  [false,false,false,false,true,false,false,false,false,true,true,false,true,true,false,false]


/-- TM 中的 16 位指令块与语义部分的 `parityBlockBits` 相同。 -/
lemma blockBits_eq_parityBlockBits : blockBits = parityBlockBits := by decide

def sBlock (r : ℕ) : Fin 7 := if blockBits.getD r false then sT else sF

def qBlkNext (r : ℕ) (hr : r < 16) : Fin 40 := if h : r = 15 then qHalt else qBlock (r + 1) (by omega)


def qToL : Fin 40 := ⟨3, by decide⟩
def qPlaceC : Fin 40 := ⟨4, by decide⟩
def qAtC : Fin 40 := ⟨5, by decide⟩
def qBackC : Fin 40 := ⟨10, by decide⟩
def qAdvance : Fin 40 := ⟨11, by decide⟩
def qDone : Fin 40 := ⟨12, by decide⟩

def parityTM : ClassicalLocTM where
  k := 7
  m := 40
  hk := by decide
  hm := by decide
  q0 := qInit
  delta := fun q a =>
    if hq : q.val < 21 then
      match q.val with
      | 0 => if a = sE then some (sT, Move.right, qM0_1) else some (sL, Move.right, qScan)
      | 1 => if a = sE then some (sE, Move.right, qPlaceR) else some (a, Move.right, qScan)
      | 2 => some (sR, Move.left, qToL)
      | 3 => if a = sL then some (sL, Move.right, qPlaceC) else some (a, Move.left, qToL)
      | 4 => if a = sE then some (sE, Move.stay, qDone) else some (sC, Move.stay, qAtC)
      | 5 => some (a, Move.right, qFindR)
      | 6 => none
      | 7 => if a = sR then some (sF, Move.right, qMoveR1) else some (a, Move.right, qFindR)
      | 8 => some (sF, Move.right, qMoveR2)
      | 9 => some (sR, Move.left, qBackC)
      | 10 => if a = sC then some (sF, Move.right, qAdvance) else some (a, Move.left, qBackC)
      | 11 => if a = sE then some (sE, Move.stay, qDone) else some (sC, Move.stay, qAtC)
      | 12 => some (a, Move.right, qFindRLast)
      | 13 => if a = sR then some (sF, Move.right, qLastR1) else some (a, Move.right, qFindRLast)
      | 14 => some (sF, Move.right, qLastR2)
      | 15 => some (sF, Move.right, qLastR3)
      | 16 => some (sR, Move.left, qBackToL)
      | 17 => if a = sL then some (sT, Move.right, qAltFalse) else some (a, Move.left, qBackToL)
      | 18 => if a = sR then some (sT, Move.right, qSuffix2) else some (sT, Move.right, qAltFalse)
      | 19 => if a = sR then some (sT, Move.right, qSuffix2) else some (sF, Move.right, qAltTrue)
      | 20 => some (sT, Move.right, qBlock 0 (by decide))
      | _ => none
    else if hq2 : q.val < 37 then
      some (sBlock (q.val - 21), Move.right, qBlkNext (q.val - 21) (by omega))
    else if q.val = 38 then some (sF, Move.right, qM0_2)
    else if q.val = 39 then some (sT, Move.right, qSuffix2)
    else none

def parityInit : CInit parityTM where
  bitFalse := sF
  bitTrue := sT
  endSym := sE
  hFT := by decide
  hFE := by decide
  hTE := by decide

/-! transition lemmas for the counting machine -/

lemma delta_qInit_of_ne {a : Fin 7} (h : a ≠ sE) :
    parityTM.delta qInit a = some (sL, Move.right, qScan) := by
  change (if a = sE then some (sT, Move.right, qM0_1) else some (sL, Move.right, qScan))
    = some (sL, Move.right, qScan)
  rw [if_neg h]

lemma delta_qScan_of_ne {a : Fin 7} (h : a ≠ sE) :
    parityTM.delta qScan a = some (a, Move.right, qScan) := by
  change (if a = sE then some (sE, Move.right, qPlaceR) else some (a, Move.right, qScan))
    = some (a, Move.right, qScan)
  rw [if_neg h]

lemma delta_qScan_end : parityTM.delta qScan sE = some (sE, Move.right, qPlaceR) := by decide
lemma delta_qPlaceR (a : Fin 7) :
    parityTM.delta qPlaceR a = some (sR, Move.left, qToL) := rfl
lemma delta_qToL_L : parityTM.delta qToL sL = some (sL, Move.right, qPlaceC) := by decide
lemma delta_qToL_of_ne {a : Fin 7} (h : a ≠ sL) :
    parityTM.delta qToL a = some (a, Move.left, qToL) := by
  change (if a = sL then some (sL, Move.right, qPlaceC) else some (a, Move.left, qToL))
    = some (a, Move.left, qToL)
  rw [if_neg h]
lemma delta_qPlaceC_E : parityTM.delta qPlaceC sE = some (sE, Move.stay, qDone) := by decide
lemma delta_qPlaceC_of_ne {a : Fin 7} (h : a ≠ sE) :
    parityTM.delta qPlaceC a = some (sC, Move.stay, qAtC) := by
  change (if a = sE then some (sE, Move.stay, qDone) else some (sC, Move.stay, qAtC))
    = some (sC, Move.stay, qAtC)
  rw [if_neg h]
lemma delta_qAtC (a : Fin 7) :
    parityTM.delta qAtC a = some (a, Move.right, qFindR) := rfl
lemma delta_qFindR_R : parityTM.delta qFindR sR = some (sF, Move.right, qMoveR1) := by decide
lemma delta_qFindR_of_ne {a : Fin 7} (h : a ≠ sR) :
    parityTM.delta qFindR a = some (a, Move.right, qFindR) := by
  change (if a = sR then some (sF, Move.right, qMoveR1) else some (a, Move.right, qFindR))
    = some (a, Move.right, qFindR)
  rw [if_neg h]
lemma delta_qMoveR1 (a : Fin 7) :
    parityTM.delta qMoveR1 a = some (sF, Move.right, qMoveR2) := rfl
lemma delta_qMoveR2 (a : Fin 7) :
    parityTM.delta qMoveR2 a = some (sR, Move.left, qBackC) := rfl
lemma delta_qBackC_C : parityTM.delta qBackC sC = some (sF, Move.right, qAdvance) := by decide
lemma delta_qBackC_of_ne {a : Fin 7} (h : a ≠ sC) :
    parityTM.delta qBackC a = some (a, Move.left, qBackC) := by
  change (if a = sC then some (sF, Move.right, qAdvance) else some (a, Move.left, qBackC))
    = some (a, Move.left, qBackC)
  rw [if_neg h]
lemma delta_qAdvance_E : parityTM.delta qAdvance sE = some (sE, Move.stay, qDone) := by decide
lemma delta_qAdvance_of_ne {a : Fin 7} (h : a ≠ sE) :
    parityTM.delta qAdvance a = some (sC, Move.stay, qAtC) := by
  change (if a = sE then some (sE, Move.stay, qDone) else some (sC, Move.stay, qAtC))
    = some (sC, Move.stay, qAtC)
  rw [if_neg h]
lemma delta_qDone (a : Fin 7) :
    parityTM.delta qDone a = some (a, Move.right, qFindRLast) := rfl
lemma delta_qFindRLast_R : parityTM.delta qFindRLast sR = some (sF, Move.right, qLastR1) := by decide
lemma delta_qFindRLast_of_ne {a : Fin 7} (h : a ≠ sR) :
    parityTM.delta qFindRLast a = some (a, Move.right, qFindRLast) := by
  change (if a = sR then some (sF, Move.right, qLastR1) else some (a, Move.right, qFindRLast))
    = some (a, Move.right, qFindRLast)
  rw [if_neg h]
lemma delta_qLastR1 (a : Fin 7) :
    parityTM.delta qLastR1 a = some (sF, Move.right, qLastR2) := rfl
lemma delta_qLastR2 (a : Fin 7) :
    parityTM.delta qLastR2 a = some (sF, Move.right, qLastR3) := rfl
lemma delta_qLastR3 (a : Fin 7) :
    parityTM.delta qLastR3 a = some (sR, Move.left, qBackToL) := rfl
lemma delta_qBackToL_L : parityTM.delta qBackToL sL = some (sT, Move.right, qAltFalse) := by decide
lemma delta_qBackToL_of_ne {a : Fin 7} (h : a ≠ sL) :
    parityTM.delta qBackToL a = some (a, Move.left, qBackToL) := by
  change (if a = sL then some (sT, Move.right, qAltFalse) else some (a, Move.left, qBackToL))
    = some (a, Move.left, qBackToL)
  rw [if_neg h]
lemma delta_qHalt (a : Fin 7) : parityTM.delta qHalt a = none := by
  unfold parityTM qHalt
  simp

/-! helpers and scans -/

lemma cStepFn_eq_of_delta {c : Cfg parityTM} {sym : Fin 7} {mv : Move} {next : Fin 40}
    (h : parityTM.delta c.2.2 (c.1 c.2.1) = some (sym, mv, next)) :
    cStepFn parityTM c = (Function.update c.1 c.2.1 sym, moveHead mv c.2.1, next) := by
  unfold cStepFn
  rw [h]
  rfl

lemma update_self_apply {α : Type} (f : ℕ → α) (p : ℕ) :
    Function.update f p (f p) = f := by
  funext n
  by_cases h : n = p <;> simp [Function.update, h]

lemma run_right_until (t : ℕ → Fin 7) (p r : ℕ) (state : Fin 40)
    (stop : Fin 7 → Prop) [DecidablePred stop]
    (hdelta : ∀ a, ¬ stop a → parityTM.delta state a = some (a, Move.right, state))
    (hno : ∀ n, p ≤ n → n < r → ¬ stop (t n)) (hpr : p ≤ r) :
    runStepsFn parityTM (t, p, state) (r - p) = (t, r, state) := by
  have key : ∀ d p', p ≤ p' → p' ≤ r → p' + d = r →
      runStepsFn parityTM (t, p', state) d = (t, r, state) := by
    intro d
    induction d with
    | zero =>
        intro p' hp' hpr' hd
        have hpr'' : p' = r := by omega
        subst hpr''
        rfl
    | succ d ih =>
        intro p' hp' hpr' hd
        have hplt : p' < r := by omega
        have hstep : cStepFn parityTM (t, p', state) = (t, p' + 1, state) := by
          rw [cStepFn_eq_of_delta (hdelta (t p') (hno p' hp' hplt))]
          simp only [moveHead]
          apply Prod.ext
          · funext n
            by_cases h : n = p'
            · subst n; simp [Function.update]
            · simp [Function.update, h]
          · rfl
        change runStepsFn parityTM (cStepFn parityTM (t, p', state)) d = (t, r, state)
        rw [hstep]
        exact ih (p' + 1) (by omega) (by omega) (by omega)
  exact key (r - p) p (le_refl p) hpr (by omega)

lemma run_left_until (t : ℕ → Fin 7) (p q : ℕ) (state : Fin 40)
    (stop : Fin 7 → Prop) [DecidablePred stop]
    (hdelta : ∀ a, ¬ stop a → parityTM.delta state a = some (a, Move.left, state))
    (hno : ∀ n, q < n → n ≤ p → ¬ stop (t n)) (hqp : q ≤ p) :
    runStepsFn parityTM (t, p, state) (p - q) = (t, q, state) := by
  have key : ∀ d p', p' ≤ p → q ≤ p' → q + d = p' →
      runStepsFn parityTM (t, p', state) d = (t, q, state) := by
    intro d
    induction d with
    | zero =>
        intro p' hp' hqp' hd
        have hpq : p' = q := by omega
        subst hpq
        rfl
    | succ d ih =>
        intro p' hp' hqp' hd
        have hqp'' : q < p' := by omega
        have hdelta_p := hdelta (t p') (hno p' hqp'' hp')
        have hstep : cStepFn parityTM (t, p', state) = (t, p' - 1, state) := by
          rw [cStepFn_eq_of_delta hdelta_p]
          simp only [moveHead]
          apply Prod.ext
          · funext n
            by_cases h : n = p'
            · subst n; simp [Function.update]
            · simp [Function.update, h]
          · rfl
        change runStepsFn parityTM (cStepFn parityTM (t, p', state)) d = (t, q, state)
        rw [hstep]
        exact ih (p' - 1) (by omega) (by omega) (by omega)
  exact key (p - q) p (le_refl p) hqp (by omega)

/-! alternating sweep -/

def altState (j : ℕ) : Fin 40 := if j % 2 = 0 then qAltTrue else qAltFalse

lemma altState_one : altState 1 = qAltFalse := by simp [altState]

lemma delta_qAltTrue_of_ne {a : Fin 7} (h : a ≠ sR) :
    parityTM.delta qAltTrue a = some (sT, Move.right, qAltFalse) := by
  change (if a = sR then some (sT, Move.right, qSuffix2)
    else some (sT, Move.right, qAltFalse)) = some (sT, Move.right, qAltFalse)
  rw [if_neg h]

lemma delta_qAltFalse_of_ne {a : Fin 7} (h : a ≠ sR) :
    parityTM.delta qAltFalse a = some (sF, Move.right, qAltTrue) := by
  change (if a = sR then some (sT, Move.right, qSuffix2)
    else some (sF, Move.right, qAltTrue)) = some (sF, Move.right, qAltTrue)
  rw [if_neg h]

lemma delta_qAltTrue_R : parityTM.delta qAltTrue sR = some (sT, Move.right, qSuffix2) := by decide
lemma delta_qAltFalse_R : parityTM.delta qAltFalse sR = some (sT, Move.right, qSuffix2) := by decide

def sweepTape (t : ℕ → Fin 7) (k : ℕ) : ℕ → Fin 7 :=
  fun n => if n < k then (if n % 2 = 0 then sT else sF) else t n

lemma sweepTape_update (t : ℕ → Fin 7) (j : ℕ) :
    Function.update (sweepTape t j) j (if j % 2 = 0 then sT else sF) = sweepTape t (j + 1) := by
  funext x
  by_cases hx : x < j
  · have hx1 : x < j + 1 := by omega
    have hne : x ≠ j := by omega
    simp [sweepTape, Function.update, hx, hx1, hne]
  · by_cases hxj : x = j
    · subst x
      simp [sweepTape, Function.update]
    · have hx1 : ¬ x < j + 1 := by omega
      simp [sweepTape, Function.update, hx, hxj, hx1]

lemma altSweep_aux (t : ℕ → Fin 7) (n : ℕ)
    (hR : ∀ j, 1 ≤ j → j < n → t j ≠ sR) :
    ∀ d j, j + d = n → 1 ≤ j →
      runStepsFn parityTM (sweepTape t j, j, altState j) d
        = (sweepTape t n, n, altState n) := by
  intro d
  induction d with
  | zero =>
      intro j hd hj1
      have hjn : j = n := by omega
      subst hjn
      rfl
  | succ d ih =>
      intro j hd hj1
      have hlt : j < n := by omega
      have hread : t j ≠ sR := hR j hj1 hlt
      have hstep : cStepFn parityTM (sweepTape t j, j, altState j)
          = (sweepTape t (j + 1), j + 1, altState (j + 1)) := by
        rcases Nat.mod_two_eq_zero_or_one j with hp | hp
        · have hst : altState j = qAltTrue := by simp [altState, hp]
          have hdel : parityTM.delta qAltTrue ((sweepTape t j) j) = some (sT, Move.right, qAltFalse) := by
            rw [show (sweepTape t j) j = t j from by simp [sweepTape]]
            exact delta_qAltTrue_of_ne hread
          rw [hst]
          rw [cStepFn_eq_of_delta hdel]
          change (Function.update (sweepTape t j) j sT, j + 1, qAltFalse)
            = (sweepTape t (j + 1), j + 1, altState (j + 1))
          have hbit : (if j % 2 = 0 then sT else sF) = sT := by simp [hp]
          rw [← hbit, sweepTape_update]
          have hnext : altState (j + 1) = qAltFalse := by
            simp [altState, show (j + 1) % 2 ≠ 0 by omega]
          rw [hnext]
        · have hst : altState j = qAltFalse := by simp [altState, hp]
          have hdel : parityTM.delta qAltFalse ((sweepTape t j) j) = some (sF, Move.right, qAltTrue) := by
            rw [show (sweepTape t j) j = t j from by simp [sweepTape]]
            exact delta_qAltFalse_of_ne hread
          rw [hst]
          rw [cStepFn_eq_of_delta hdel]
          change (Function.update (sweepTape t j) j sF, j + 1, qAltTrue)
            = (sweepTape t (j + 1), j + 1, altState (j + 1))
          have hbit : (if j % 2 = 0 then sT else sF) = sF := by simp [hp]
          rw [← hbit, sweepTape_update]
          have hnext : altState (j + 1) = qAltTrue := by
            simp [altState, show (j + 1) % 2 = 0 by omega]
          rw [hnext]
      change runStepsFn parityTM (cStepFn parityTM (sweepTape t j, j, altState j)) d
        = (sweepTape t n, n, altState n)
      rw [hstep]
      exact ih (j + 1) (by omega) (by omega)

lemma altSweep (t : ℕ → Fin 7) (n : ℕ) (hn : 1 ≤ n)
    (hR : ∀ j, 1 ≤ j → j < n → t j ≠ sR) :
    runStepsFn parityTM (sweepTape t 1, 1, altState 1) (n - 1)
      = (sweepTape t n, n, altState n) := by
  have h := altSweep_aux t n hR (n - 1) 1 (by omega) (le_refl 1)
  rw [altState_one] at h
  exact h

/-! block writing -/

def blockTape (t : ℕ → Fin 7) (p r : ℕ) : ℕ → Fin 7 :=
  fun n => if p ≤ n ∧ n < p + r then
    (if blockBits.getD (n - p) false then sT else sF) else t n

lemma blockTape_zero (t : ℕ → Fin 7) (p : ℕ) : blockTape t p 0 = t := by
  funext n; simp [blockTape]

lemma blockTape_update (t : ℕ → Fin 7) (p r : ℕ) :
    Function.update (blockTape t p r) (p + r)
      (if blockBits.getD r false then sT else sF) = blockTape t p (r + 1) := by
  funext n
  by_cases hn : n = p + r
  · subst n
    have hc1 : ¬ (p ≤ p + r ∧ p + r < p + r) := by omega
    have hc2 : p ≤ p + r ∧ p + r < p + (r + 1) := by omega
    have hsub : p + r - p = r := by omega
    simp [blockTape, Function.update, hc1, hc2, hsub]
  · by_cases hge : p ≤ n
    · by_cases hlt : n < p + r
      · have hlt1 : n < p + (r + 1) := by omega
        simp [blockTape, Function.update, hge, hlt, hlt1, hn]
      · have hlt1 : ¬ n < p + (r + 1) := by omega
        simp [blockTape, Function.update, hge, hlt, hlt1, hn]
    · have hge1 : ¬ (p ≤ n ∧ n < p + (r + 1)) := by omega
      simp [blockTape, Function.update, hge, hge1, hn]

lemma delta_qBlock (r : ℕ) (hr : r < 16) (a : Fin 7) :
    parityTM.delta (qBlock r hr) a = some (sBlock r, Move.right, qBlkNext r hr) := by
  unfold parityTM
  simp only [qBlock, Fin.val_mk]
  rw [dif_neg (by omega : ¬ 21 + r < 21), dif_pos (by omega : 21 + r < 37)]
  have hsub : 21 + r - 21 = r := by omega
  simp only [hsub]

lemma blockRun_from (t : ℕ → Fin 7) (p : ℕ) :
    ∀ k r (hr : r < 16), r + k = 16 →
      runStepsFn parityTM (blockTape t p r, p + r, qBlock r hr) k =
        (blockTape t p 16, p + 16, qHalt) := by
  intro k
  induction k with
  | zero =>
      intro r hr hk
      omega
  | succ k ih =>
      intro r hr hk
      have hstep : cStepFn parityTM (blockTape t p r, p + r, qBlock r hr)
          = (blockTape t p (r + 1), p + (r + 1), qBlockOrHalt (r + 1)) := by
        have hdel := delta_qBlock r hr (blockTape t p r (p + r))
        have hupd : Function.update (blockTape t p r) (p + r) (sBlock r)
            = blockTape t p (r + 1) := by
          have hbit : (if blockBits.getD r false then sT else sF) = sBlock r := rfl
          rw [← hbit]
          exact blockTape_update t p r
        have hnext : qBlkNext r hr = qBlockOrHalt (r + 1) := by
          unfold qBlkNext qBlockOrHalt
          by_cases h15 : r = 15
          · have h16 : r + 1 = 16 := by omega
            simp [h15, h16]
          · have hlt : r + 1 < 16 := by omega
            simp [h15, hlt]
        unfold cStepFn
        rw [hdel]
        dsimp only [cStepTarget]
        apply Prod.ext
        · change Function.update (blockTape t p r) (p + r) (sBlock r) = blockTape t p (r + 1)
          exact hupd
        · apply Prod.ext
          · show p + r + 1 = p + (r + 1); omega
          · rw [hnext]
      by_cases hlast : r + 1 = 16
      · have hk0 : k = 0 := by omega
        subst hk0
        change runStepsFn parityTM (cStepFn parityTM (blockTape t p r, p + r, qBlock r hr)) 0
          = (blockTape t p 16, p + 16, qHalt)
        rw [hstep, hlast]
        rfl
      · have hr1 : r + 1 < 16 := by omega
        have hnext : qBlockOrHalt (r + 1) = qBlock (r + 1) hr1 := by
          simp [qBlockOrHalt, hr1]
        change runStepsFn parityTM (cStepFn parityTM (blockTape t p r, p + r, qBlock r hr)) k
          = (blockTape t p 16, p + 16, qHalt)
        rw [hstep, hnext]
        exact ih (r + 1) hr1 (by omega)

/-! initial config and setup -/

def initTape (m : ℕ) : ℕ → Fin 7 :=
  fun n => if n < m then sF else if n = m then sE else sF

lemma cStart_eq (m : ℕ) :
    cStart parityTM parityInit (compilerInput m) = (initTape m, 0, qInit) := by
  apply Prod.ext
  · funext n
    by_cases hlt : n < m
    · have hn : n < (compilerInput m).length := by simp [compilerInput, hlt]
      have hne : n ≠ m := by omega
      simp [cStart, cEncode, parityInit, compilerInput, initTape, hlt, hne, hn]
    · by_cases heq : n = m
      · subst heq
        have hn : ¬ n < (compilerInput n).length := by simp [compilerInput]
        simp [cStart, cEncode, parityInit, compilerInput, initTape, hn]
      · have hn : ¬ n < (compilerInput m).length := by simp [compilerInput]; omega
        simp [cStart, cEncode, parityInit, compilerInput, initTape, hlt, heq, hn]
  · rfl

lemma runStepsFn_succ_local (T : ClassicalLocTM) (c : Cfg T) (k : ℕ) :
    runStepsFn T c (k + 1) = cStepFn T (runStepsFn T c k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
      rw [runStepsFn, ih (cStepFn T c)]
      rfl

lemma runStepsFn_add_local (T : ClassicalLocTM) (c : Cfg T) (j d : ℕ) :
    runStepsFn T c (j + d) = runStepsFn T (runStepsFn T c j) d := by
  induction j generalizing c with
  | zero => simp [runStepsFn]
  | succ j ih =>
      rw [Nat.succ_add, runStepsFn_succ_local]
      rw [runStepsFn_succ_local (T := T) (c := c) (k := j)]
      rw [ih c]
      exact (runStepsFn_succ_local T (runStepsFn T c j) d).symm

lemma run_add_eq {c1 c2 c3 : Cfg parityTM} {a b : ℕ}
    (h1 : runStepsFn parityTM c1 a = c2) (h2 : runStepsFn parityTM c2 b = c3) :
    runStepsFn parityTM c1 (a + b) = c3 := by
  rw [runStepsFn_add_local, h1, h2]

lemma run_one_eq {c c' : Cfg parityTM} (h : cStepFn parityTM c = c') :
    runStepsFn parityTM c 1 = c' := h

lemma run_trans {c1 c2 c3 : Cfg parityTM} {a b : ℕ}
    (h1 : runStepsFn parityTM c1 a = c2) (h2 : runStepsFn parityTM c2 b = c3) :
    runStepsFn parityTM c1 (a + b) = c3 := by
  rw [runStepsFn_add_local, h1, h2]

lemma step_to {t : ℕ → Fin 7} {p : ℕ} {state : Fin 40} {sym : Fin 7} {mv : Move} {next : Fin 40}
    (h : parityTM.delta state (t p) = some (sym, mv, next)) :
    runStepsFn parityTM (t, p, state) 1 =
      (Function.update t p sym, moveHead mv p, next) := by
  show cStepFn parityTM (t, p, state) = _
  exact cStepFn_eq_of_delta h

lemma step_to_same {t : ℕ → Fin 7} {p : ℕ} {state : Fin 40} {mv : Move} {next : Fin 40}
    (h : parityTM.delta state (t p) = some (t p, mv, next)) :
    runStepsFn parityTM (t, p, state) 1 = (t, moveHead mv p, next) := by
  have hstep := step_to h
  rw [hstep]
  apply Prod.ext
  · funext n
    by_cases hn : n = p
    · subst n; simp [Function.update]
    · simp [Function.update, hn]
  · rfl



def countTape (m c r : ℕ) : ℕ → Fin 7 :=
  fun n =>
    if n = 0 then sL
    else if n = c then sC
    else if n = m then sE
    else if n = r then sR
    else sF

def endTape (m r : ℕ) : ℕ → Fin 7 :=
  fun n => if n = 0 then sL else if n = m then sE else if n = r then sR else sF

lemma countTape_updR (m c r : ℕ) (hc0 : c ≠ 0) (hcm : c < m) (hmr : m < r) :
    Function.update (Function.update (countTape m c r) r sF) (r + 2) sR
      = countTape m c (r + 2) := by
  funext n
  have hr0 : r ≠ 0 := by omega
  have hrc : r ≠ c := by omega
  have hrm : r ≠ m := by omega
  by_cases hnr : n = r
  · subst n
    have hlt : ¬ r < r := by omega
    simp [countTape, Function.update, hr0, hrc, hrm, hlt]
  · by_cases hnr2 : n = r + 2
    · subst n
      have h0 : r + 2 ≠ 0 := by omega
      have hc : r + 2 ≠ c := by omega
      have hm : r + 2 ≠ m := by omega
      have hne : r + 2 ≠ r := by omega
      simp [countTape, Function.update, h0, hc, hm, hne, hnr]
    · simp [countTape, Function.update, hnr, hnr2]

lemma countTape_updC (m c r : ℕ) (hc1 : 1 ≤ c) (hcm : c + 1 < m) (hcr : c + 1 < r) :
    Function.update (Function.update (countTape m c r) c sF) (c + 1) sC
      = countTape m (c + 1) r := by
  funext n
  have hc0 : c ≠ 0 := by omega
  have hr : c < r := by omega
  by_cases hnc : n = c
  · subst n
    have h1 : c ≠ c + 1 := by omega
    have h2 : c ≠ m := by omega
    have h3 : c ≠ r := by omega
    simp [countTape, Function.update, hc0, h1, h2, h3]
  · by_cases hnc1 : n = c + 1
    · subst n
      have h0 : c + 1 ≠ 0 := by omega
      have h1 : c + 1 ≠ c := by omega
      have h2 : c + 1 ≠ m := by omega
      have h3 : c + 1 ≠ r := by omega
      simp [countTape, Function.update, h0, h1, h2, h3, hnc]
    · simp [countTape, Function.update, hnc, hnc1]

lemma countTape_end (m r : ℕ) (hm : 2 ≤ m) (hr : m < r) :
    Function.update (countTape m (m - 1) r) (m - 1) sF = endTape m r := by
  funext n
  by_cases hn : n = m - 1
  · subst n
    have h0 : m - 1 ≠ 0 := by omega
    have h1 : m - 1 ≠ m := by omega
    have h2 : m - 1 ≠ r := by omega
    simp [countTape, endTape, Function.update, h0, h1, h2]
  · simp [countTape, endTape, Function.update, hn]

/-! new setup phase -/

def preTape (m : ℕ) : ℕ → Fin 7 :=
  fun n => if n = 0 then sL else if n = m then sE else sF

lemma initTape_update_zero (m : ℕ) (hm : 1 ≤ m) :
    Function.update (initTape m) 0 sL = preTape m := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp [initTape, preTape, Function.update, show (0 : ℕ) < m by omega]
  · by_cases hnm : n = m
    · subst n
      simp [initTape, preTape, Function.update, hn]
    · simp [initTape, preTape, Function.update, hn, hnm]

lemma setup_pre (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput m)) (2 * m + 3)
      = (Function.update (preTape m) (m + 1) sR, 1, qPlaceC) := by
  let u : ℕ → Fin 7 := Function.update (preTape m) (m + 1) sR
  have h1 : runStepsFn parityTM (cStart parityTM parityInit (compilerInput m)) 1
      = (preTape m, 1, qScan) := by
    rw [cStart_eq]
    have hdel : parityTM.delta qInit (initTape m 0) = some (sL, Move.right, qScan) := by
      have hval : initTape m 0 = sF := by simp [initTape, show (0 : ℕ) < m by omega]
      rw [hval]; exact delta_qInit_of_ne (by decide)
    have hs := step_to hdel
    rw [initTape_update_zero m hm] at hs
    have hhead : moveHead Move.right (0 : ℕ) = 1 := rfl
    rw [hhead] at hs
    exact hs
  have hscan : runStepsFn parityTM (preTape m, 1, qScan) (m - 1) = (preTape m, m, qScan) := by
    have hdelta : ∀ a : Fin 7, ¬ (a = sE) → parityTM.delta qScan a = some (a, Move.right, qScan) := by
      intro a ha; exact delta_qScan_of_ne ha
    have hno : ∀ n, 1 ≤ n → n < m → ¬ (preTape m n = sE) := by
      intro n hn1 hnm hnE
      have hn0 : n ≠ 0 := by omega
      have hval : preTape m n = sF := by simp [preTape, hn0, show n ≠ m by omega]
      rw [hval] at hnE
      exact absurd hnE (by decide)
    exact run_right_until (preTape m) 1 m qScan (fun a => a = sE) hdelta hno (by omega)
  have h3 : runStepsFn parityTM (preTape m, m, qScan) 1 = (preTape m, m + 1, qPlaceR) := by
    have hval : preTape m m = sE := by
      have hm0 : m ≠ 0 := by omega
      simp [preTape, hm0]
    have hdel : parityTM.delta qScan (preTape m m) = some (preTape m m, Move.right, qPlaceR) := by
      rw [hval]; exact delta_qScan_end
    exact step_to_same hdel
  have h4 : runStepsFn parityTM (preTape m, m + 1, qPlaceR) 1 = (u, m, qToL) := by
    have hval : preTape m (m + 1) = sF := by
      have h1 : m + 1 ≠ 0 := by omega
      have h2 : m + 1 ≠ m := by omega
      simp [preTape, h1, h2]
    have hdel : parityTM.delta qPlaceR (preTape m (m + 1)) = some (sR, Move.left, qToL) := by
      rw [hval]; exact delta_qPlaceR sF
    exact step_to hdel
  have h5 : runStepsFn parityTM (u, m, qToL) m = (u, 0, qToL) := by
    have hdelta : ∀ a : Fin 7, ¬ (a = sL) → parityTM.delta qToL a = some (a, Move.left, qToL) := by
      intro a ha; exact delta_qToL_of_ne ha
    have hno : ∀ n, 0 < n → n ≤ m → ¬ (u n = sL) := by
      intro n hn1 hn2 hnE
      by_cases hnm : n = m
      · have hval : u n = sE := by
          subst n
          have hm0 : m ≠ 0 := by omega
          have hne : m ≠ m + 1 := by omega
          simp [u, preTape, Function.update, hm0, hne]
        rw [hval] at hnE
        exact absurd hnE (by decide)
      · have hval : u n = sF := by
          have hn0 : n ≠ 0 := by omega
          have hne : n ≠ m + 1 := by omega
          simp [u, preTape, Function.update, hn0, hnm, hne]
        rw [hval] at hnE
        exact absurd hnE (by decide)
    exact run_left_until u m 0 qToL (fun a => a = sL) hdelta hno (by omega)
  have h6 : runStepsFn parityTM (u, 0, qToL) 1 = (u, 1, qPlaceC) := by
    have hval : u 0 = sL := by
      have hne : (0 : ℕ) ≠ m + 1 := by omega
      simp [u, preTape, Function.update, hne]
    have hdel : parityTM.delta qToL (u 0) = some (u 0, Move.right, qPlaceC) := by
      rw [hval]; exact delta_qToL_L
    exact step_to_same hdel
  have h := run_trans (run_trans (run_trans (run_trans (run_trans h1 hscan) h3) h4) h5) h6
  have ht : (((((1 + (m - 1)) + 1) + 1) + m) + 1) = 2 * m + 3 := by omega
  rw [ht] at h
  exact h

lemma setupTape_ge2 (m : ℕ) (hm : 2 ≤ m) :
    Function.update (Function.update (preTape m) (m + 1) sR) 1 sC
      = countTape m 1 (m + 1) := by
  funext n
  by_cases h0 : n = 0
  · subst n
    have hne1 : (0 : ℕ) ≠ 1 := by decide
    have hne2 : (0 : ℕ) ≠ m + 1 := by omega
    simp [countTape, preTape, Function.update, hne1, hne2]
  · by_cases h1 : n = 1
    · subst n
      have hne : (1 : ℕ) ≠ m + 1 := by omega
      have hne0 : (1 : ℕ) ≠ 0 := by decide
      simp [countTape, preTape, Function.update, hne0, hne]
    · by_cases hm' : n = m
      · subst n
        have hne1 : m ≠ 1 := by omega
        have hne0 : m ≠ 0 := by omega
        have hne2 : m ≠ m + 1 := by omega
        simp [countTape, preTape, Function.update, hne0, hne1, hne2]
      · by_cases hr : n = m + 1
        · subst n
          have hne0 : m + 1 ≠ 0 := by omega
          have hne1 : m + 1 ≠ 1 := by omega
          have hnem : m + 1 ≠ m := by omega
          simp [countTape, preTape, Function.update, hne0, hne1, hnem]
        · simp [countTape, preTape, Function.update, h0, h1, hm', hr]

lemma setup_run_eq1 :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput 1)) 6
      = (endTape 1 2, 1, qDone) := by
  let u : ℕ → Fin 7 := Function.update (preTape 1) (1 + 1) sR
  have hpre := setup_pre 1 (by decide)
  have hstep : runStepsFn parityTM (u, 1, qPlaceC) 1 = (u, 1, qDone) := by
    have hval : u 1 = sE := by simp [u, preTape, Function.update]
    have hdel : parityTM.delta qPlaceC (u 1) = some (u 1, Move.stay, qDone) := by
      rw [hval]; exact delta_qPlaceC_E
    exact step_to_same hdel
  have h := run_trans hpre hstep
  have ht : 2 * 1 + 3 + 1 = 6 := by omega
  rw [ht] at h
  have htape : u = endTape 1 2 := by
    funext n
    by_cases hn0 : n = 0
    · subst n; simp [u, preTape, endTape, Function.update]
    · by_cases hn1 : n = 1
      · subst n; simp [u, preTape, endTape, Function.update, hn0]
      · by_cases hn2 : n = 2
        · subst n; simp [u, preTape, endTape, Function.update, hn0, hn1]
        · simp [u, preTape, endTape, Function.update, hn0, hn1, hn2]
  rw [htape] at h
  exact h

lemma setup_run_ge2 (m : ℕ) (hm : 2 ≤ m) :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput m)) (2 * m + 4)
      = (countTape m 1 (m + 1), 1, qAtC) := by
  let u : ℕ → Fin 7 := Function.update (preTape m) (m + 1) sR
  have hpre := setup_pre m (by omega)
  have hstep : runStepsFn parityTM (u, 1, qPlaceC) 1
      = (Function.update u 1 sC, 1, qAtC) := by
    have hval : u 1 = sF := by
      have h1 : (1 : ℕ) ≠ 0 := by decide
      have h2 : (1 : ℕ) ≠ m := by omega
      have h3 : (1 : ℕ) ≠ m + 1 := by omega
      have h0 : m ≠ 0 := by omega
      simp [u, preTape, Function.update, h0, h1, h2, h3]
    have hdel : parityTM.delta qPlaceC (u 1) = some (sC, Move.stay, qAtC) := by
      rw [hval]; exact delta_qPlaceC_of_ne (by decide)
    exact step_to hdel
  have h := run_trans hpre hstep
  have ht : 2 * m + 3 + 1 = 2 * m + 4 := by omega
  rw [ht] at h
  have htape : Function.update u 1 sC = countTape m 1 (m + 1) := setupTape_ge2 m hm
  rw [htape] at h
  exact h


/-! counting iteration -/

lemma iter_mid (m c r : ℕ) (hc1 : 1 ≤ c) (hcm : c < m) (hr : r = m + 2 * c - 1) :
    runStepsFn parityTM (countTape m c r, c, qAtC) (2 * r - 2 * c + 5)
      = (Function.update
          (Function.update
            (Function.update (countTape m c r) r sF) (r + 2) sR) c sF, c + 1, qAdvance) := by
  let tR : ℕ → Fin 7 := Function.update (Function.update (countTape m c r) r sF) (r + 2) sR
  let tP : ℕ → Fin 7 := Function.update tR c sF
  have hc0 : c ≠ 0 := by omega
  have hmr : m < r := by omega
  have hcr : c < r := by omega
  have h1 : runStepsFn parityTM (countTape m c r, c, qAtC) 1 = (countTape m c r, c + 1, qFindR) := by
    have hval : countTape m c r c = sC := by simp [countTape, hc0]
    have hdel : parityTM.delta qAtC (countTape m c r c) = some (countTape m c r c, Move.right, qFindR) := by
      rw [hval]; exact delta_qAtC sC
    exact step_to_same hdel
  have hscan : runStepsFn parityTM (countTape m c r, c + 1, qFindR) (r - (c + 1))
      = (countTape m c r, r, qFindR) := by
    have hdelta : ∀ a : Fin 7, ¬ (a = sR) → parityTM.delta qFindR a = some (a, Move.right, qFindR) := by
      intro a ha; exact delta_qFindR_of_ne ha
    have hno : ∀ n, c + 1 ≤ n → n < r → ¬ (countTape m c r n = sR) := by
      intro n hn1 hn2 hnE
      by_cases hnm : n = m
      · have hval : countTape m c r n = sE := by
          subst n
          have h0 : m ≠ 0 := by omega
          have h1 : m ≠ c := by omega
          simp [countTape, h0, h1]
        rw [hval] at hnE; exact absurd hnE (by decide)
      · have hval : countTape m c r n = sF := by
          have hn0 : n ≠ 0 := by omega
          have hne : n ≠ c := by omega
          have hnr : n ≠ r := by omega
          simp [countTape, hn0, hne, hnm, hnr]
        rw [hval] at hnE; exact absurd hnE (by decide)
    exact run_right_until (countTape m c r) (c + 1) r qFindR (fun a => a = sR) hdelta hno (by omega)
  have h3 : runStepsFn parityTM (countTape m c r, r, qFindR) 1
      = (Function.update (countTape m c r) r sF, r + 1, qMoveR1) := by
    have hval : countTape m c r r = sR := by
      have h0 : r ≠ 0 := by omega
      have h1 : r ≠ c := by omega
      have h2 : r ≠ m := by omega
      simp [countTape, h0, h1, h2]
    have hdel : parityTM.delta qFindR (countTape m c r r) = some (sF, Move.right, qMoveR1) := by
      rw [hval]; exact delta_qFindR_R
    exact step_to hdel
  have h4 : runStepsFn parityTM
      (Function.update (countTape m c r) r sF, r + 1, qMoveR1) 1
      = (Function.update (countTape m c r) r sF, r + 2, qMoveR2) := by
    have hval : (Function.update (countTape m c r) r sF) (r + 1) = sF := by
      have hne : r + 1 ≠ r := by omega
      have h0 : r + 1 ≠ 0 := by omega
      have h1 : r + 1 ≠ c := by omega
      have h2 : r + 1 ≠ m := by omega
      simp [countTape, Function.update, hne, h0, h1, h2]
    have hdel : parityTM.delta qMoveR1 ((Function.update (countTape m c r) r sF) (r + 1))
        = some ((Function.update (countTape m c r) r sF) (r + 1), Move.right, qMoveR2) := by
      rw [hval]; exact delta_qMoveR1 sF
    exact step_to_same hdel
  have h5 : runStepsFn parityTM
      (Function.update (countTape m c r) r sF, r + 2, qMoveR2) 1
      = (tR, r + 1, qBackC) := by
    have hval : (Function.update (countTape m c r) r sF) (r + 2) = sF := by
      have hne : r + 2 ≠ r := by omega
      have h0 : r + 2 ≠ 0 := by omega
      have h1 : r + 2 ≠ c := by omega
      have h2 : r + 2 ≠ m := by omega
      simp [countTape, Function.update, hne, h0, h1, h2]
    have hdel : parityTM.delta qMoveR2 ((Function.update (countTape m c r) r sF) (r + 2))
        = some (sR, Move.left, qBackC) := by
      rw [hval]; exact delta_qMoveR2 sF
    exact step_to hdel
  have hscan2 : runStepsFn parityTM (tR, r + 1, qBackC) (r + 1 - c)
      = (tR, c, qBackC) := by
    have hdelta : ∀ a : Fin 7, ¬ (a = sC) → parityTM.delta qBackC a = some (a, Move.left, qBackC) := by
      intro a ha; exact delta_qBackC_of_ne ha
    have hno : ∀ n, c < n → n ≤ r + 1 → ¬ (tR n = sC) := by
      intro n hn1 hn2 hnE
      have hn0 : n ≠ 0 := by omega
      have hnc : n ≠ c := by omega
      have hnr2 : n ≠ r + 2 := by omega
      by_cases hnm : n = m
      · have hval : tR n = sE := by
          subst n
          have h0 : m ≠ 0 := by omega
          have h1 : m ≠ c := by omega
          have h2 : m ≠ r := by omega
          have h3 : m ≠ r + 2 := by omega
          have h4 : m ≠ c := by omega
          simp [tR, countTape, Function.update, h0, h1, h2, h3, h4]
        rw [hval] at hnE; exact absurd hnE (by decide)
      · have hval : tR n = sF := by
          by_cases hnr : n = r
          · subst n
            have h0 : r ≠ 0 := by omega
            have h1 : r ≠ c := by omega
            have h2 : r ≠ m := by omega
            have h3 : r ≠ r + 2 := by omega
            simp [tR, countTape, Function.update, h0, h1, h2, h3]
          · simp [tR, countTape, Function.update, hn0, hnc, hnm, hnr, hnr2]
        rw [hval] at hnE; exact absurd hnE (by decide)
    exact run_left_until tR (r + 1) c qBackC (fun a => a = sC) hdelta hno (by omega)
  have h7 : runStepsFn parityTM (tR, c, qBackC) 1 = (tP, c + 1, qAdvance) := by
    have hval : tR c = sC := by
      have h0 : c ≠ 0 := by omega
      have h1 : c ≠ m := by omega
      have h2 : c ≠ r := by omega
      have h3 : c ≠ r + 2 := by omega
      simp [tR, countTape, Function.update, h0, h1, h2, h3]
    have hdel : parityTM.delta qBackC (tR c) = some (sF, Move.right, qAdvance) := by
      rw [hval]; exact delta_qBackC_C
    exact step_to hdel
  have h := run_trans (run_trans (run_trans (run_trans (run_trans (run_trans h1 hscan) h3) h4) h5) hscan2) h7
  have ht : (((((1 + (r - (c + 1))) + 1) + 1) + 1) + (r + 1 - c)) + 1 = 2 * r - 2 * c + 5 := by omega
  rw [ht] at h
  exact h


lemma iter_step (m c r : ℕ) (hc1 : 1 ≤ c) (hcm : c < m) (hr : r = m + 2 * c - 1) :
    runStepsFn parityTM (countTape m c r, c, qAtC) (2 * r - 2 * c + 6)
      = if c + 1 = m then (endTape m (r + 2), m, qDone)
        else (countTape m (c + 1) (r + 2), c + 1, qAtC) := by
  have hmid := iter_mid m c r hc1 hcm hr
  let tR : ℕ → Fin 7 := Function.update (Function.update (countTape m c r) r sF) (r + 2) sR
  let tP : ℕ → Fin 7 := Function.update tR c sF
  have hc0 : c ≠ 0 := by omega
  have hmr : m < r := by omega
  by_cases hlast : c + 1 = m
  · have hval : tP (c + 1) = sE := by
      rw [hlast]
      dsimp only [tP, tR]
      have hm0 : m ≠ 0 := by omega
      have hmc : m ≠ c := by omega
      have hmr' : m ≠ r := by omega
      have hmr2 : m ≠ r + 2 := by omega
      simp [countTape, Function.update, hm0, hmc, hmr', hmr2]
    have hstep : runStepsFn parityTM (tP, c + 1, qAdvance) 1 = (tP, c + 1, qDone) := by
      have hdel : parityTM.delta qAdvance (tP (c + 1)) = some (tP (c + 1), Move.stay, qDone) := by
        rw [hval]; exact delta_qAdvance_E
      exact step_to_same hdel
    have h := run_trans hmid hstep
    have ht : (2 * r - 2 * c + 5) + 1 = 2 * r - 2 * c + 6 := by omega
    rw [ht] at h
    rw [if_pos hlast]
    have htape : tP = endTape m (r + 2) := by
      dsimp only [tP, tR]
      rw [show Function.update (Function.update (countTape m c r) r sF) (r + 2) sR
          = countTape m c (r + 2) from countTape_updR m c r hc0 hcm hmr]
      rw [show c = m - 1 from by omega]
      exact countTape_end m (r + 2) (by omega) (by omega)
    rw [htape] at h
    simpa [hlast] using h
  · have hlt : c + 1 < m := by omega
    have hval : tP (c + 1) = sF := by
      dsimp only [tP, tR]
      have h0 : c + 1 ≠ 0 := by omega
      have h1 : c + 1 ≠ c := by omega
      have h2 : c + 1 ≠ r := by omega
      have h3 : c + 1 ≠ r + 2 := by omega
      have h4 : c ≠ r + 1 := by omega
      have h5 : c ≠ r - 1 := by omega
      simp [countTape, Function.update, h0, h1, h2, h3, h4, h5, hlast]
    have hstep : runStepsFn parityTM (tP, c + 1, qAdvance) 1
        = (Function.update tP (c + 1) sC, c + 1, qAtC) := by
      have hdel : parityTM.delta qAdvance (tP (c + 1)) = some (sC, Move.stay, qAtC) := by
        rw [hval]; exact delta_qAdvance_of_ne (by decide)
      exact step_to hdel
    have h := run_trans hmid hstep
    rw [show (2 * r - 2 * c + 5) + 1 = 2 * r - 2 * c + 6 by omega] at h
    rw [if_neg hlast]
    have htape : Function.update tP (c + 1) sC = countTape m (c + 1) (r + 2) := by
      dsimp only [tP, tR]
      rw [show Function.update (Function.update (countTape m c r) r sF) (r + 2) sR
          = countTape m c (r + 2) from countTape_updR m c r hc0 hcm hmr]
      exact countTape_updC m c (r + 2) hc1 (by omega) (by omega)
    rw [htape] at h
    exact h


lemma count_loop (m : ℕ) (hm : 2 ≤ m) :
    ∀ j ≤ m - 1,
      runStepsFn parityTM (countTape m 1 (m + 1), 1, qAtC) (j * j + (2 * m + 5) * j)
        = if j = m - 1 then (endTape m (3 * m - 1), m, qDone)
          else (countTape m (1 + j) (m + 1 + 2 * j), 1 + j, qAtC) := by
  intro j
  induction j with
  | zero =>
      intro hj
      have hne : (0 : ℕ) ≠ m - 1 := by omega
      rw [if_neg hne]
      rfl
  | succ j ih =>
      intro hj
      have hjle : j ≤ m - 1 := by omega
      have ih' := ih hjle
      have hjm : j ≠ m - 1 := by omega
      have hstart : runStepsFn parityTM (countTape m 1 (m + 1), 1, qAtC)
          (j * j + (2 * m + 5) * j)
          = (countTape m (1 + j) (m + 1 + 2 * j), 1 + j, qAtC) := by
        rw [ih']
        rw [if_neg hjm]
      have hc1 : 1 ≤ 1 + j := by omega
      have hcm : 1 + j < m := by omega
      have hr : m + 1 + 2 * j = m + 2 * (1 + j) - 1 := by omega
      have hstep := iter_step m (1 + j) (m + 1 + 2 * j) hc1 hcm hr
      have htime : 2 * (m + 1 + 2 * j) - 2 * (1 + j) + 6 = 2 * m + 2 * j + 6 := by omega
      rw [htime] at hstep
      have h := run_trans hstart hstep
      have ht : (j * j + (2 * m + 5) * j) + (2 * m + 2 * j + 6)
          = (j + 1) * (j + 1) + (2 * m + 5) * (j + 1) := by ring
      rw [ht] at h
      by_cases hnext : j + 1 = m - 1
      · have hcu : 1 + j + 1 = m := by omega
        have hr2 : m + 1 + 2 * j + 2 = 3 * m - 1 := by omega
        rw [if_pos hcu] at h
        rw [hr2] at h
        rw [if_pos hnext]
        exact h
      · have hcu : ¬ (1 + j + 1 = m) := by omega
        rw [if_neg hcu] at h
        rw [if_neg hnext]
        have h1 : 1 + j + 1 = 1 + (j + 1) := by omega
        have h2 : m + 1 + 2 * j + 2 = m + 1 + 2 * (j + 1) := by ring
        rw [h1, h2] at h
        exact h


lemma delta_qSuffix2 (a : Fin 7) :
    parityTM.delta qSuffix2 a = some (sT, Move.right, qBlock 0 (by decide)) := rfl

lemma endTape_moveR3 (m r : ℕ) (hm : m < r) :
    Function.update (Function.update (endTape m r) r sF) (r + 3) sR
      = endTape m (r + 3) := by
  funext x
  have hr0 : r ≠ 0 := by omega
  have hrm : r ≠ m := by omega
  by_cases hxr : x = r
  · subst x
    have h0 : r ≠ r + 3 := by omega
    simp [endTape, Function.update, hr0, hrm, h0]
  · by_cases hxr3 : x = r + 3
    · subst x
      have h0 : r + 3 ≠ 0 := by omega
      have h1 : r + 3 ≠ m := by omega
      have h2 : r + 3 ≠ r := by omega
      simp [endTape, Function.update, h0, h1, h2, hxr]
    · simp [endTape, Function.update, hxr, hxr3]


def finalTape (m : ℕ) : ℕ → Fin 7 :=
  fun x =>
    if x < 3 * m + 2 then (if x % 2 = 0 then sT else sF)
    else if x = 3 * m + 2 then sT
    else if x = 3 * m + 3 then sT
    else if x < 3 * m + 20 then
      (if blockBits.getD (x - (3 * m + 4)) false then sT else sF)
    else sF

lemma last_suffix (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn parityTM
      (sweepTape (endTape m (3 * m + 2)) (3 * m + 2), 3 * m + 2,
        altState (3 * m + 2)) 18
      = (finalTape m, 3 * m + 20, qHalt) := by
  let n : ℕ := 3 * m + 2
  let t : ℕ → Fin 7 := endTape m n
  let tS : ℕ → Fin 7 := sweepTape t n
  have hn0 : n ≠ 0 := by omega
  have hnm : n ≠ m := by omega
  have h1 : runStepsFn parityTM (tS, n, altState n) 1
      = (Function.update tS n sT, n + 1, qSuffix2) := by
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · have hstate : altState n = qAltTrue := by simp [altState, hp]
      have hval : tS n = sR := by
        have hnlt : ¬ n < n := by omega
        simp [tS, sweepTape, t, endTape, hnlt, hn0, hnm]
      have hdel : parityTM.delta qAltTrue (tS n) = some (sT, Move.right, qSuffix2) := by
        rw [hval]; exact delta_qAltTrue_R
      rw [hstate]; exact step_to hdel
    · have hstate : altState n = qAltFalse := by simp [altState, hp]
      have hval : tS n = sR := by
        have hnlt : ¬ n < n := by omega
        simp [tS, sweepTape, t, endTape, hnlt, hn0, hnm]
      have hdel : parityTM.delta qAltFalse (tS n) = some (sT, Move.right, qSuffix2) := by
        rw [hval]; exact delta_qAltFalse_R
      rw [hstate]; exact step_to hdel
  have h2 : runStepsFn parityTM (Function.update tS n sT, n + 1, qSuffix2) 1
      = (Function.update (Function.update tS n sT) (n + 1) sT, n + 2, qBlock 0 (by decide)) := by
    have hval : (Function.update tS n sT) (n + 1) = sF := by
      have hne : n + 1 ≠ n := by omega
      have h1' : (n + 1) ≠ 0 := by omega
      have h2' : (n + 1) ≠ m := by omega
      have h3' : ¬ (n + 1 < n) := by omega
      simp [tS, sweepTape, t, endTape, Function.update, hne, h1', h2', h3']
    have hdel : parityTM.delta qSuffix2 ((Function.update tS n sT) (n + 1))
        = some (sT, Move.right, qBlock 0 (by decide)) := delta_qSuffix2 _
    exact step_to hdel
  have h3 : runStepsFn parityTM
      (Function.update (Function.update tS n sT) (n + 1) sT, n + 2, qBlock 0 (by decide)) 16
      = (blockTape (Function.update (Function.update tS n sT) (n + 1) sT) (n + 2) 16,
          n + 2 + 16, qHalt) := by
    have hb := blockRun_from (Function.update (Function.update tS n sT) (n + 1) sT) (n + 2)
      16 0 (by decide) (by omega)
    rw [blockTape_zero] at hb
    exact hb
  have hfinal : blockTape (Function.update (Function.update tS n sT) (n + 1) sT) (n + 2) 16
      = finalTape m := by
    funext x
    have hn2 : n + 2 = 3 * m + 4 := by omega
    have hn3 : n + 3 = 3 * m + 5 := by omega
    by_cases hx : x < n
    · have h1' : ¬ (n + 2 ≤ x) := by omega
      have h2' : ¬ (n + 2 ≤ x ∧ x < n + 2 + 16) := by omega
      have h3' : x < 3 * m + 2 := by omega
      have h4' : x ≠ 3 * m + 2 := by omega
      have h5' : x ≠ 3 * m + 2 + 1 := by omega
      have h6' : x ≠ 3 * m + 3 := by omega
      have hxval : tS x = if x % 2 = 0 then sT else sF := by
        simp [tS, sweepTape, t, hx]
      simp [blockTape, finalTape, Function.update, hx, h1', h2', h3', h4', h5', h6', hxval, n]
    · by_cases hxn : x = n
      · subst x
        have h1' : ¬ (n + 2 ≤ n) := by omega
        have h2' : ¬ (n + 2 ≤ n ∧ n < n + 2 + 16) := by omega
        have h3' : n = 3 * m + 2 := by omega
        simp [blockTape, finalTape, Function.update, h1', h2', h3', tS, sweepTape, t, endTape, hn0, hnm, n]
      · by_cases hxn1 : x = n + 1
        · subst x
          have h1' : ¬ (n + 2 ≤ n + 1) := by omega
          have h2' : ¬ (n + 2 ≤ n + 1 ∧ n + 1 < n + 2 + 16) := by omega
          have h3' : n + 1 = 3 * m + 3 := by omega
          have h4' : ¬ (n + 1 < 3 * m + 2) := by omega
          simp [blockTape, finalTape, Function.update, h1', h2', h3', h4', tS, sweepTape, t, endTape, hn0, hnm, n]
        · by_cases hxlt : x < n + 18
          · have h1' : n + 2 ≤ x := by omega
            have h2' : x < n + 2 + 16 := by omega
            have h3' : ¬ (x < 3 * m + 2) := by omega
            have h4' : x ≠ 3 * m + 2 := by omega
            have h5' : x ≠ 3 * m + 3 := by omega
            have h6' : x < 3 * m + 20 := by omega
            have h7' : ¬ x < 3 * m + 4 := by omega
            have h8' : x ≠ n := by omega
            have h9' : x ≠ n + 1 := by omega
            have h10' : x < 3 * m + 4 + 16 := by omega
            have h11' : 3 * m + 4 ≤ x := by omega
            have hxval : (Function.update (Function.update tS n sT) (n + 1) sT) x = sF := by
              simp [Function.update, h8', h9', tS, sweepTape, t, endTape, hx, hxn, hxn1, show x ≠ 0 by omega, show x ≠ m by omega]
            simp [blockTape, finalTape, Function.update, h1', h2', h3', h4', h5', h6', h7', h11', h10', h8', h9', hxval, hn2]
          · have h1' : ¬ (n + 2 ≤ x ∧ x < n + 2 + 16) := by omega
            have h2' : ¬ (x < 3 * m + 2) := by omega
            have h3' : x ≠ 3 * m + 2 := by omega
            have h4' : x ≠ 3 * m + 3 := by omega
            have h5' : ¬ (x < 3 * m + 20) := by omega
            have hxval : tS x = sF := by
              have hxgt : ¬ (x < n) := hx
              have hxne : x ≠ n := hxn
              simp [tS, sweepTape, t, endTape, hxgt, hxne, show x ≠ 0 by omega, show x ≠ m by omega]
            simp [blockTape, finalTape, Function.update, h1', h2', h3', h4', h5', hxn, hxn1, hxval]
  have h := run_trans (run_trans h1 h2) h3
  have ht : 1 + 1 + 16 = 18 := by omega
  rw [ht] at h
  rw [hfinal] at h
  have hhead : n + 2 + 16 = 3 * m + 20 := by omega
  rw [hhead] at h
  exact h


lemma update_zero_sweep (t : ℕ → Fin 7) :
    Function.update t 0 sT = sweepTape t 1 := by
  funext x
  by_cases hx : x = 0
  · subst x; simp [sweepTape, Function.update]
  · have hx1 : ¬ x < 1 := by omega
    simp [sweepTape, Function.update, hx, hx1]

lemma last_pre (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn parityTM (endTape m (3 * m - 1), m, qDone) (5 * m + 5)
      = (sweepTape (endTape m (3 * m + 2)) 1, 1, qAltFalse) := by
  let r0 : ℕ := 3 * m - 1
  let n : ℕ := 3 * m + 2
  let tR : ℕ → Fin 7 := Function.update (endTape m r0) r0 sF
  have hmr0 : m < r0 := by omega
  have h1 : runStepsFn parityTM (endTape m r0, m, qDone) 1
      = (endTape m r0, m + 1, qFindRLast) := by
    have hval : endTape m r0 m = sE := by
      have hm0 : m ≠ 0 := by omega
      simp [endTape, hm0]
    have hdel : parityTM.delta qDone (endTape m r0 m)
        = some (endTape m r0 m, Move.right, qFindRLast) := by
      rw [hval]; exact delta_qDone sE
    exact step_to_same hdel
  have hscan : runStepsFn parityTM (endTape m r0, m + 1, qFindRLast) (r0 - (m + 1))
      = (endTape m r0, r0, qFindRLast) := by
    have hdelta : ∀ a : Fin 7, ¬ (a = sR) → parityTM.delta qFindRLast a
        = some (a, Move.right, qFindRLast) := by
      intro a ha; exact delta_qFindRLast_of_ne ha
    have hno : ∀ x, m + 1 ≤ x → x < r0 → ¬ (endTape m r0 x = sR) := by
      intro x hx1 hx2 hxE
      have hx0 : x ≠ 0 := by omega
      have hxm : x ≠ m := by omega
      have hxr : x ≠ r0 := by omega
      have hval : endTape m r0 x = sF := by simp [endTape, hx0, hxm, hxr]
      rw [hval] at hxE; exact absurd hxE (by decide)
    exact run_right_until (endTape m r0) (m + 1) r0 qFindRLast (fun a => a = sR)
      hdelta hno (by omega)
  have h3 : runStepsFn parityTM (endTape m r0, r0, qFindRLast) 1
      = (tR, r0 + 1, qLastR1) := by
    have hval : endTape m r0 r0 = sR := by
      have h0 : r0 ≠ 0 := by omega
      have h1' : r0 ≠ m := by omega
      simp [endTape, h0, h1']
    have hdel : parityTM.delta qFindRLast (endTape m r0 r0)
        = some (sF, Move.right, qLastR1) := by
      rw [hval]; exact delta_qFindRLast_R
    exact step_to hdel
  have h4 : runStepsFn parityTM (tR, r0 + 1, qLastR1) 1 = (tR, r0 + 2, qLastR2) := by
    have hval : tR (r0 + 1) = sF := by
      have h0 : r0 + 1 ≠ 0 := by omega
      have h1' : r0 + 1 ≠ m := by omega
      have h2' : r0 + 1 ≠ r0 := by omega
      simp [tR, endTape, Function.update, h0, h1', h2']
    have hdel : parityTM.delta qLastR1 (tR (r0 + 1))
        = some (tR (r0 + 1), Move.right, qLastR2) := by
      rw [hval]; exact delta_qLastR1 sF
    exact step_to_same hdel
  have h5 : runStepsFn parityTM (tR, r0 + 2, qLastR2) 1 = (tR, r0 + 3, qLastR3) := by
    have hval : tR (r0 + 2) = sF := by
      have h0 : r0 + 2 ≠ 0 := by omega
      have h1' : r0 + 2 ≠ m := by omega
      have h2' : r0 + 2 ≠ r0 := by omega
      simp [tR, endTape, Function.update, h0, h1', h2']
    have hdel : parityTM.delta qLastR2 (tR (r0 + 2))
        = some (tR (r0 + 2), Move.right, qLastR3) := by
      rw [hval]; exact delta_qLastR2 sF
    exact step_to_same hdel
  have h6 : runStepsFn parityTM (tR, r0 + 3, qLastR3) 1 = (endTape m n, n - 1, qBackToL) := by
    have hval : tR (r0 + 3) = sF := by
      have h0 : r0 + 3 ≠ 0 := by omega
      have h1' : r0 + 3 ≠ m := by omega
      have h2' : r0 + 3 ≠ r0 := by omega
      simp [tR, endTape, Function.update, h0, h1', h2']
    have hdel : parityTM.delta qLastR3 (tR (r0 + 3))
        = some (sR, Move.left, qBackToL) := by
      rw [hval]; exact delta_qLastR3 sF
    rw [step_to hdel]
    have ht : Function.update tR (r0 + 3) sR = endTape m n := by
      dsimp only [tR]
      simpa [show r0 + 3 = n by omega] using endTape_moveR3 m r0 hmr0
    rw [ht]
    have hhead : r0 + 3 - 1 = n - 1 := by omega
    simp [moveHead, hhead]
  have hscan2 : runStepsFn parityTM (endTape m n, n - 1, qBackToL) (n - 1)
      = (endTape m n, 0, qBackToL) := by
    have hdelta : ∀ a : Fin 7, ¬ (a = sL) → parityTM.delta qBackToL a
        = some (a, Move.left, qBackToL) := by
      intro a ha; exact delta_qBackToL_of_ne ha
    have hno : ∀ x, 0 < x → x ≤ n - 1 → ¬ (endTape m n x = sL) := by
      intro x hx1 hx2 hxE
      by_cases hxm : x = m
      · have hval : endTape m n x = sE := by
          subst x
          have hm0 : m ≠ 0 := by omega
          have hmn : m ≠ n := by omega
          simp [endTape, hm0, hmn]
        rw [hval] at hxE; exact absurd hxE (by decide)
      · have hval : endTape m n x = sF := by
          have hx0 : x ≠ 0 := by omega
          have hxn : x ≠ n := by omega
          simp [endTape, hx0, hxm, hxn]
        rw [hval] at hxE; exact absurd hxE (by decide)
    exact run_left_until (endTape m n) (n - 1) 0 qBackToL (fun a => a = sL)
      hdelta hno (by omega)
  have h8 : runStepsFn parityTM (endTape m n, 0, qBackToL) 1
      = (sweepTape (endTape m n) 1, 1, qAltFalse) := by
    have hval : endTape m n 0 = sL := by simp [endTape]
    have hdel : parityTM.delta qBackToL (endTape m n 0)
        = some (sT, Move.right, qAltFalse) := by
      rw [hval]; exact delta_qBackToL_L
    rw [step_to hdel]
    rw [update_zero_sweep]
    simp [moveHead]
  have h := run_trans (run_trans (run_trans (run_trans (run_trans (run_trans (run_trans h1 hscan) h3) h4) h5) h6) hscan2) h8
  -- tR/endTape n and sweep tape
  have hn : n = 3 * m + 2 := by omega
  have hr0 : r0 = 3 * m - 1 := by omega
  rw [hr0, hn] at h
  have ht : 1 + ((3 * m - 1) - (m + 1)) + 1 + 1 + 1 + 1 + ((3 * m + 2) - 1) + 1 = 5 * m + 5 := by omega
  rw [ht] at h
  exact h


lemma last_run (m : ℕ) (hm : 1 ≤ m) :
    runStepsFn parityTM (endTape m (3 * m - 1), m, qDone) (8 * m + 24)
      = (finalTape m, 3 * m + 20, qHalt) := by
  have hpre := last_pre m hm
  have hsweep := altSweep (endTape m (3 * m + 2)) (3 * m + 2) (by omega) ?_
  · rw [altState_one] at hsweep
    have hsuf := last_suffix m hm
    have h := run_trans (run_trans hpre hsweep) hsuf
    have ht : (5 * m + 5) + (3 * m + 2 - 1) + 18 = 8 * m + 24 := by omega
    rw [ht] at h
    exact h
  · intro j hj1 hj2 hjE
    have hj0 : j ≠ 0 := by omega
    have hjn : j ≠ 3 * m + 2 := by omega
    by_cases hjm : j = m
    · subst j
      have hval : endTape m (3 * m + 2) m = sE := by
        simp [endTape, show m ≠ 0 by omega, show m ≠ 3 * m + 2 by omega]
      rw [hval] at hjE
      exact absurd hjE (by decide)
    · have hval : endTape m (3 * m + 2) j = sF := by simp [endTape, hj0, hjm, hjn]
      rw [hval] at hjE
      exact absurd hjE (by decide)


lemma delta_qInit_E : parityTM.delta qInit sE = some (sT, Move.right, qM0_1) := by decide
lemma delta_qM0_1 (a : Fin 7) :
    parityTM.delta qM0_1 a = some (sF, Move.right, qM0_2) := rfl
lemma delta_qM0_2 (a : Fin 7) :
    parityTM.delta qM0_2 a = some (sT, Move.right, qSuffix2) := rfl

lemma run_m0 :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput 0)) 20
      = (finalTape 0, 20, qHalt) := by
  let t0 : ℕ → Fin 7 := Function.update (initTape 0) 0 sT
  let t2 : ℕ → Fin 7 := Function.update t0 2 sT
  let t3 : ℕ → Fin 7 := Function.update t2 3 sT
  have h1 : runStepsFn parityTM (cStart parityTM parityInit (compilerInput 0)) 1
      = (t0, 1, qM0_1) := by
    rw [cStart_eq]
    have hval : initTape 0 0 = sE := by simp [initTape]
    have hdel : parityTM.delta qInit (initTape 0 0) = some (sT, Move.right, qM0_1) := by
      rw [hval]; exact delta_qInit_E
    exact step_to hdel
  have h2 : runStepsFn parityTM (t0, 1, qM0_1) 1 = (t0, 2, qM0_2) := by
    have hval : t0 1 = sF := by
      have hne : (1 : ℕ) ≠ 0 := by decide
      simp [t0, initTape, Function.update, hne]
    have hdel : parityTM.delta qM0_1 (t0 1) = some (t0 1, Move.right, qM0_2) := by
      rw [hval]; exact delta_qM0_1 sF
    exact step_to_same hdel
  have h3 : runStepsFn parityTM (t0, 2, qM0_2) 1 = (t2, 3, qSuffix2) := by
    have hval : t0 2 = sF := by
      have hne : (2 : ℕ) ≠ 0 := by decide
      simp [t0, initTape, Function.update, hne]
    have hdel : parityTM.delta qM0_2 (t0 2) = some (sT, Move.right, qSuffix2) := by
      rw [hval]; exact delta_qM0_2 sF
    exact step_to hdel
  have h4 : runStepsFn parityTM (t2, 3, qSuffix2) 1 = (t3, 4, qBlock 0 (by decide)) := by
    have hval : t2 3 = sF := by
      have hne : (3 : ℕ) ≠ 0 := by decide
      have hne2 : (3 : ℕ) ≠ 2 := by decide
      simp [t2, t0, initTape, Function.update, hne, hne2]
    have hdel : parityTM.delta qSuffix2 (t2 3) = some (sT, Move.right, qBlock 0 (by decide)) := by
      rw [hval]; exact delta_qSuffix2 sF
    exact step_to hdel
  have h5 : runStepsFn parityTM (t3, 4, qBlock 0 (by decide)) 16
      = (blockTape t3 4 16, 20, qHalt) := by
    have hb := blockRun_from t3 4 16 0 (by decide) (by omega)
    rw [blockTape_zero] at hb
    simpa [Nat.add_assoc] using hb
  have hfinal : blockTape t3 4 16 = finalTape 0 := by
    funext x
    by_cases hx4 : x < 4
    · have hnlt : ¬ (4 ≤ x) := by omega
      have hblk : ¬ (4 ≤ x ∧ x < 4 + 16) := by omega
      have hx0 : x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 := by omega
      -- handle cases
      interval_cases x <;> simp [blockTape, finalTape, t3, t2, t0, initTape, Function.update, hblk]
    · by_cases hx20 : x < 20
      · have hge : 4 ≤ x := by omega
        have hblk : 4 ≤ x ∧ x < 4 + 16 := by omega
        have hnlt : ¬ x < 3 * 0 + 2 := by omega
        have hn2 : x ≠ 3 * 0 + 2 := by omega
        have hn3 : x ≠ 3 * 0 + 3 := by omega
        have hn20 : x < 3 * 0 + 20 := by omega
        simp [blockTape, finalTape, hge, hblk, hnlt, hn2, hn3, hn20]
      · have hblk : ¬ (4 ≤ x ∧ x < 4 + 16) := by omega
        have hnlt : ¬ (x < 3 * 0 + 2) := by omega
        have hn2 : x ≠ 3 * 0 + 2 := by omega
        have hn3 : x ≠ 3 * 0 + 3 := by omega
        have hn20 : ¬ (x < 3 * 0 + 20) := by omega
        have hxval : t3 x = sF := by
          have hne4 : x ≠ 0 ∧ x ≠ 2 ∧ x ≠ 3 := by omega
          simp [t3, t2, t0, initTape, Function.update, hne4.1, hne4.2.1, hne4.2.2]
        simp [blockTape, finalTape, hblk, hnlt, hn2, hn3, hn20, hxval]
  have h := run_trans (run_trans (run_trans (run_trans h1 h2) h3) h4) h5
  have ht : 1 + 1 + 1 + 1 + 16 = 20 := by omega
  rw [ht] at h
  rw [hfinal] at h
  exact h


lemma count_done_ge2 (m : ℕ) (hm : 2 ≤ m) :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput m)) (3 * m ^ 2 + 3 * m)
      = (endTape m (3 * m - 1), m, qDone) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsetup := setup_run_ge2 (k + 2) (by omega)
  have hloop := count_loop (k + 2) (by omega) (k + 1) (by omega)
  have hloop' : runStepsFn parityTM (countTape (k + 2) 1 (k + 2 + 1), 1, qAtC)
      ((k + 1) * (k + 1) + (2 * (k + 2) + 5) * (k + 1))
      = (endTape (k + 2) (3 * (k + 2) - 1), k + 2, qDone) := by
    simpa using hloop
  have h := run_trans hsetup hloop'
  have ht : (2 * (k + 2) + 4) + ((k + 1) * (k + 1) + (2 * (k + 2) + 5) * (k + 1))
      = 3 * (k + 2) ^ 2 + 3 * (k + 2) := by ring
  rw [ht] at h
  exact h

lemma run_eq1 :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput 1)) 38
      = (finalTape 1, 23, qHalt) := by
  have h1 := setup_run_eq1
  have h2 := last_run 1 (by decide)
  have h := run_trans h1 h2
  have ht : 6 + (8 * 1 + 24) = 38 := by omega
  rw [ht] at h
  have hhead : 3 * 1 + 20 = 23 := by omega
  rw [hhead] at h
  exact h

lemma run_ge2 (m : ℕ) (hm : 2 ≤ m) :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput m)) (3 * m ^ 2 + 11 * m + 24)
      = (finalTape m, 3 * m + 20, qHalt) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h1 := count_done_ge2 (k + 2) (by omega)
  have h2 := last_run (k + 2) (by omega)
  have h := run_trans h1 h2
  have ht : (3 * (k + 2) ^ 2 + 3 * (k + 2)) + (8 * (k + 2) + 24)
      = 3 * (k + 2) ^ 2 + 11 * (k + 2) + 24 := by ring
  rw [ht] at h
  exact h


lemma cStepFn_step_of_not_halt_local {c : Cfg parityTM} (h : ¬ CHalting parityTM c) :
    CStep parityTM c (cStepFn parityTM c) := by
  unfold CHalting at h
  unfold cStepFn
  cases hd : parityTM.delta c.2.2 (c.1 c.2.1) with
  | none => exact absurd hd h
  | some r => exact ⟨r, hd, rfl⟩

lemma crunSteps_le_of_halting :
    ∀ (c : Cfg parityTM) (k : ℕ) (c' : Cfg parityTM) (N : ℕ),
      CHalting parityTM (runStepsFn parityTM c N) →
      CRunSteps parityTM c k c' → k ≤ N := by
  intro c k
  induction k generalizing c with
  | zero => intro c' N hh hrun; omega
  | succ k ih =>
      intro c' N hh hrun
      obtain ⟨c1, hstep, hrest⟩ := cRunSteps_succ_cases hrun
      cases N with
      | zero =>
          exact absurd hstep ((cHalting_iff_no_step parityTM c).mp hh _)
      | succ N' =>
          have hc : ¬ CHalting parityTM c := by
            intro hc
            exact absurd hstep ((cHalting_iff_no_step parityTM c).mp hc _)
          have hc1eq : c1 = cStepFn parityTM c :=
            cStep_functional parityTM hstep (cStepFn_step_of_not_halt_local hc)
          have hhalt' : CHalting parityTM (runStepsFn parityTM c1 N') := by
            rw [hc1eq]
            exact hh
          have h := ih c1 c' N' hhalt' hrest
          omega
lemma timeBoundedFrom_of_halting_at {c : Cfg parityTM} {N T' : ℕ} (hN : N ≤ T')
    (hhalt : CHalting parityTM (runStepsFn parityTM c N)) :
    CTimeBoundedFrom parityTM c T' := by
  intro c' k hrun
  have hle := crunSteps_le_of_halting c k c' N hhalt hrun
  omega

lemma parityTM_run_exact (m : ℕ) :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput m))
      (if m = 0 then 20 else if m = 1 then 38 else 3 * m ^ 2 + 11 * m + 24)
      = (finalTape m, 3 * m + 20, qHalt) := by
  rcases m with _ | _ | m
  · simpa using run_m0
  · simpa using run_eq1
  · have h := run_ge2 (m + 2) (by omega)
    simpa using h

lemma parityTM_halting_exact (m : ℕ) :
    CHalting parityTM
      (runStepsFn parityTM (cStart parityTM parityInit (compilerInput m))
        (if m = 0 then 20 else if m = 1 then 38 else 3 * m ^ 2 + 11 * m + 24)) := by
  rw [parityTM_run_exact m]
  exact delta_qHalt _

lemma time_le (m : ℕ) :
    (if m = 0 then 20 else if m = 1 then 38 else 3 * m ^ 2 + 11 * m + 24)
      ≤ 100 * (m + 1) ^ 2 := by
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · have h : 3 * (m + 2) ^ 2 + 11 * (m + 2) + 24 ≤ 100 * ((m + 2) + 1) ^ 2 := by
      nlinarith
    simpa using h

lemma parityTM_timeBounded (m : ℕ) :
    CTimeBoundedFrom parityTM (cStart parityTM parityInit (compilerInput m))
      (100 * (m + 1) ^ 2) := by
  have hN := time_le m
  have hhalt := parityTM_halting_exact m
  exact timeBoundedFrom_of_halting_at hN hhalt

lemma runStepsFn_stable_of_halt_local {c : Cfg parityTM} {j k : ℕ} (hjk : j ≤ k)
    (h : CHalting parityTM (runStepsFn parityTM c j)) :
    runStepsFn parityTM c k = runStepsFn parityTM c j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [runStepsFn_add_local]
  have hstep : cStepFn parityTM (runStepsFn parityTM c j) = runStepsFn parityTM c j := by
    unfold cStepFn
    unfold CHalting at h
    rw [h]
  have key : ∀ d, runStepsFn parityTM (runStepsFn parityTM c j) d = runStepsFn parityTM c j := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        change runStepsFn parityTM (cStepFn parityTM (runStepsFn parityTM c j)) d = _
        rw [hstep]
        exact ih
  exact key d

lemma parityTM_run_timePoly (m : ℕ) :
    runStepsFn parityTM (cStart parityTM parityInit (compilerInput m)) (100 * (m + 1) ^ 2)
      = (finalTape m, 3 * m + 20, qHalt) := by
  have hN := parityTM_run_exact m
  have hhalt := parityTM_halting_exact m
  have hle := time_le m
  rw [runStepsFn_stable_of_halt_local hle hhalt, hN]

/-! ## 第 3 级（续）：停机带、`PCompilesA` 与无条件 BQP 成员 -/

/-! ### `reCode` 的按位取值与停机带 -/

lemma reCode_length (m : ℕ) : (reCode m).length = 3 * m + 20 := by
  rw [reCode_eq_prefix, List.length_append, rePrefix_length, List.length_append, parityBlockBits_length]
  simp

lemma getD_append_left' {α : Type} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  have h : i < (l₁ ++ l₂).length := by
    rw [List.length_append]
    omega
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ hi,
    List.getElem_append_left (h' := h) hi]

lemma getD_append_right' {α : Type} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : l₁.length ≤ i) (hlt : i < (l₁ ++ l₂).length) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (h₂ := hlt) hi]
  have h2 : i - l₁.length < l₂.length := by
    rw [List.length_append] at hlt
    omega
  rw [List.getD_eq_getElem _ _ h2]

lemma reCode_getD_prefix {m i : ℕ} (hi : i < 3 * m + 2) :
    (reCode m).getD i false = decide (i % 2 = 0) := by
  rw [reCode_eq_prefix]
  rw [getD_append_left' (by simpa [rePrefix_length] using hi)]
  have hi' : i < (rePrefix m).length := by simpa [rePrefix_length] using hi
  rw [List.getD_eq_getElem _ _ hi']
  unfold rePrefix
  simp only [List.getElem_map, List.getElem_range]

lemma reCode_getD_marker1 (m : ℕ) : (reCode m).getD (3 * m + 2) false = true := by
  rw [reCode_eq_prefix]
  have hlen : (rePrefix m).length = 3 * m + 2 := rePrefix_length m
  have hge : (rePrefix m).length ≤ 3 * m + 2 := by omega
  have hlt : 3 * m + 2 < (rePrefix m ++ ([true, true] ++ parityBlockBits)).length := by
    simp [hlen]
  rw [getD_append_right' hge hlt]
  have hsub : 3 * m + 2 - (rePrefix m).length = 0 := by omega
  rw [hsub]
  simp

lemma reCode_getD_marker2 (m : ℕ) : (reCode m).getD (3 * m + 3) false = true := by
  rw [reCode_eq_prefix]
  have hlen : (rePrefix m).length = 3 * m + 2 := rePrefix_length m
  have hge : (rePrefix m).length ≤ 3 * m + 3 := by omega
  have hlt : 3 * m + 3 < (rePrefix m ++ ([true, true] ++ parityBlockBits)).length := by
    rw [List.length_append, List.length_append, hlen, parityBlockBits_length]
    simp only [List.length_cons, List.length_nil]
    omega
  rw [getD_append_right' hge hlt]
  have hsub : 3 * m + 3 - (rePrefix m).length = 1 := by omega
  rw [hsub]
  simp

lemma reCode_getD_block (m r : ℕ) (hr : r < 16) :
    (reCode m).getD (3 * m + 4 + r) false = blockBits.getD r false := by
  rw [reCode_eq_prefix]
  have hlen : (rePrefix m).length = 3 * m + 2 := rePrefix_length m
  have hge : (rePrefix m).length ≤ 3 * m + 4 + r := by omega
  have hlt : 3 * m + 4 + r < (rePrefix m ++ ([true, true] ++ parityBlockBits)).length := by
    rw [List.length_append, List.length_append, hlen, parityBlockBits_length]
    simp only [List.length_cons, List.length_nil]
    omega
  rw [getD_append_right' hge hlt]
  have hsub : 3 * m + 4 + r - (rePrefix m).length = r + 2 := by omega
  rw [hsub]
  have h1 : (([true, true] : List Bool) ++ parityBlockBits).getD (r + 2) false
      = parityBlockBits.getD r false := by
    have hb : r + 2 < (([true, true] : List Bool) ++ parityBlockBits).length := by
      simp only [List.length_append, List.length_cons, List.length_nil, parityBlockBits_length]
      omega
    rw [getD_append_right' (by simp only [List.length_cons, List.length_nil]; omega) hb]
    rfl
  rw [h1, blockBits_eq_parityBlockBits]

lemma finalTape_eq_reCode_getD (m : ℕ) :
    finalTape m = fun i => if (reCode m).getD i false then sT else sF := by
  funext i
  by_cases h1 : i < 3 * m + 2
  · rw [reCode_getD_prefix (m := m) h1]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [show decide (i % 2 = 0) = true by simp [h]]
      simp [finalTape, h1, h]
    · rw [show decide (i % 2 = 0) = false by simp [h]]
      simp [finalTape, h1, h]
  · by_cases h2 : i = 3 * m + 2
    · subst i
      rw [reCode_getD_marker1 m]
      simp [finalTape, show ¬ (3 * m + 2 < 3 * m + 2) by omega]
    · by_cases h3 : i = 3 * m + 3
      · subst i
        rw [reCode_getD_marker2 m]
        simp [finalTape, show ¬ (3 * m + 3 < 3 * m + 2) by omega,
          show ¬ (3 * m + 3 = 3 * m + 2) by omega]
      · by_cases h4 : i < 3 * m + 20
        · have hr : i - (3 * m + 4) < 16 := by omega
          have hb := reCode_getD_block m (i - (3 * m + 4)) hr
          have hsub : 3 * m + 4 + (i - (3 * m + 4)) = i := by omega
          rw [hsub] at hb
          rw [hb]
          simp [finalTape, h1, h2, h3, h4]
        · have hlen := reCode_length m
          have hdef : (reCode m).getD i false = false := by
            rw [List.getD_eq_default _ _ (by simp [hlen]; omega)]
          rw [hdef]
          simp [finalTape, h1, h2, h3, h4]

lemma tapeBits_parityTM (m : ℕ) :
    tapeBits parityTM parityInit
      (runStepsFn parityTM (cStart parityTM parityInit (compilerInput m)) (100 * (m + 1) ^ 2))
      = reCode m := by
  rw [parityTM_run_timePoly]
  have hlen : (reCode m).length = 3 * m + 20 := reCode_length m
  have hmap : (List.range (3 * m + 20)).map (fun i => decide (finalTape m i = sT))
      = reCode m := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_range]
      have hget : finalTape m i = if (reCode m).getD i false then sT else sF := by
        rw [finalTape_eq_reCode_getD]
      have hdec : decide (finalTape m i = sT) = (reCode m).getD i false := by
        rw [hget]
        cases h : (reCode m).getD i false <;> simp [h, show sF ≠ sT by decide]
      rw [hdec, List.getD_eq_getElem _ _ hi2]
  unfold tapeBits
  change (List.range (3 * m + 20)).map (fun i => decide (finalTape m i = sT)) = reCode m
  exact hmap

/-! ### 编译码、`PCompilesA` 与无条件 BQP 成员 -/

/-- `reParity` 的结构化编译码：`T = parityTM`, `anc = 0`, 时间多项式 `100*(m+1)^2`。 -/
def reCompilerCode : CompilerCodeA where
  T := parityTM
  e := parityInit
  timeDeg := 2
  timeCoeff := 100
  ancDeg := 0
  ancCoeff := 0
  fmt := .structured
  post := []

lemma compiledFamilyA_reCompilerCode (m : ℕ) :
    compiledFamilyA reCompilerCode m = reFamily m := by
  unfold compiledFamilyA reCompilerCode
  simp only [CompilerCodeA.timePoly, CompilerCodeA.anc, CodeFmt.structured,
    List.map_nil, List.nil_append]
  change decodeBitsA m m
    (bitsToNat (tapeBits parityTM parityInit
      (runStepsFn parityTM (cStart parityTM parityInit (compilerInput m))
        (100 * (m + 1) ^ 2)))) = reFamily m
  rw [tapeBits_parityTM m, decodeBitsA_reCode m]

lemma PCompilesA_reCompilerCode : PCompilesA reCompilerCode reFamily := by
  refine ⟨?_, ?_⟩
  · intro m
    simpa [reCompilerCode, CompilerCodeA.timePoly] using parityTM_timeBounded m
  · funext m
    exact (compiledFamilyA_reCompilerCode m).symm

lemma bornAcceptWide_reCompilerCode (w : List F4) :
    bornAcceptWide reCompilerCode reFamily w = if reParity w then (1 : ℝ) else 0 := by
  unfold bornAcceptWide
  change bornAcceptA w 0 (reFamily (2 * w.length)) = if reParity w then (1 : ℝ) else 0
  exact bornAcceptA_reFamily w

/-- 把 `reFamily` 显式视为 `FamilyA reCompilerCode`（辅助位多项式为 0）。 -/
def reFamilyCC : FamilyA reCompilerCode := fun m => reFamily m

lemma reFamilyCC_length_le (m : ℕ) : (reFamilyCC m).length ≤ 2 * (m + 1) := by
  show (reFamily m).length ≤ 2 * (m + 1)
  exact reFamily_length_le m

lemma PCompilesA_reCompilerCode_cc : PCompilesA reCompilerCode reFamilyCC := by
  refine ⟨?_, ?_⟩
  · intro m
    simpa [reCompilerCode, CompilerCodeA.timePoly] using parityTM_timeBounded m
  · funext m
    exact (compiledFamilyA_reCompilerCode m).symm

lemma bornAcceptWide_reCompilerCode_cc (w : List F4) :
    bornAcceptWide reCompilerCode reFamilyCC w = if reParity w then (1 : ℝ) else 0 := by
  unfold bornAcceptWide
  change bornAcceptA w 0 (reFamily (2 * w.length)) = if reParity w then (1 : ℝ) else 0
  exact bornAcceptA_reFamily w

/-- **`reParity ∈ BQP_atm_wide`**（无条件，经 `reCompilerCode`/`reFamily`）。 -/
theorem reParity_in_BQP_atm_wide : BQP_atm_wide reParity := by
  refine ⟨reCompilerCode, reFamilyCC, PCompilesA_reCompilerCode_cc, ?_, ?_⟩
  · refine ⟨1, 2, ?_⟩
    intro m
    simpa only [pow_one] using reFamilyCC_length_le m
  · intro w hal
    rw [bornAcceptWide_reCompilerCode_cc]
    constructor
    · intro h
      rw [if_pos h]; norm_num
    · intro h
      rw [if_neg h]; norm_num

/-- **`reParity ∈ BQP_atm_gen`**（无条件，由 `BQP_atm_wide ⊆ BQP_atm_gen`）。 -/
theorem reParity_in_BQP_atm_gen : BQP_atm_gen reParity :=
  BQP_atm_wide_subset_BQP_atm_gen reParity_in_BQP_atm_wide

/-- **非结构性（计算性）parity 见证：`Mp.IsP_atm ≠ BQP_atm_gen`**。
见证语言 `reParity`：由第 2 级 `reParity_not_in_P_atm` 不在 `P_atm`，而由上面的
`parityTM`/`reFamily` 编译（CNOT 奇数 qubit 位扇入输出）在 `BQP_atm_gen` 中。 -/
theorem P_atm_neq_BQP_atm_gen_parity : Mp.IsP_atm ≠ BQP_atm_gen := by
  intro h
  have hB : BQP_atm_gen reParity := reParity_in_BQP_atm_gen
  have hP : Mp.IsP_atm reParity := by rw [h]; exact hB
  exact reParity_not_in_P_atm hP


/-! ### 公理审计 -/

#print axioms w1_eq
#print axioms w2_eq
#print axioms z4_eq
#print axioms w1_aligned
#print axioms w2_aligned
#print axioms z4_aligned
#print axioms reParity_w1
#print axioms reParity_w2
#print axioms evenParity_w1
#print axioms evenParity_z4
#print axioms tapeReachable_head_bound_of_token
#print axioms tapeAccepts_of_token_source
#print axioms restricted_tapeAccepts_congr_of_token
#print axioms restricted_tapeAccepts_w1_w2
#print axioms not_in_P_atm_of_token_source
#print axioms reParity_not_in_P_atm
#print axioms evenParity_not_in_P_atm
#print axioms decodeBitsA_reCode
#print axioms reFamily_length_le
#print axioms map_odd_testBit_eq_re_reverse
#print axioms reParity_iff_xor_odd
#print axioms reControls_map_testBit
#print axioms xor_reControls
#print axioms permOfPhys_cnot_to_top_gen
#print axioms bornAcceptA_reFamily
#print axioms bitOf
#print axioms parity
#print axioms parity_eq_true_iff_reParity
#print axioms parity_w1
#print axioms parity_w2
#print axioms bornAcceptA_reFamily_parity
#print axioms blockBits_eq_parityBlockBits
#print axioms parityTM
#print axioms parityInit
#print axioms parityTM_run_exact
#print axioms parityTM_timeBounded
#print axioms parityTM_run_timePoly
#print axioms tapeBits_parityTM
#print axioms compiledFamilyA_reCompilerCode
#print axioms PCompilesA_reCompilerCode
#print axioms reFamilyCC_length_le
#print axioms PCompilesA_reCompilerCode_cc
#print axioms bornAcceptWide_reCompilerCode_cc
#print axioms reParity_in_BQP_atm_wide
#print axioms reParity_in_BQP_atm_gen
#print axioms P_atm_neq_BQP_atm_gen_parity

end

end QC.ParitySep
