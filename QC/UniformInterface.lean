/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPClass
import QC.ShorCircuit
import QC.ShorEnd

/-!
# QC.UniformInterface：均匀电路族接口与 Shor 的条件归属（计划 S2b 的**接口部分**）

本模块是计划 **S2b 的接口部分**，**不是 S2b 本身**。它做三件事：

1. 把"均匀电路族"形式化为一个**显式结构** `UniformWitness`（而不是不可检验的谓词），
   给出描述函数 `desc`、多项式界 `poly`、固定解码器接口 `Decoder` 与正确性/界条件；
2. 定义抽象**分解语言** `FactoringLang N`，并机检**条件归属定理**
   `shor_in_BQP_conditional`：若 Shor 电路族满足均匀性接口（`hw`）、数论假设
   （`p, q` 互不相同奇素数）、标度条件 `2r² ≤ 2^n`、好样本、`ShorEnd` 的质量下界，
   且一次选择装置的错误可接受，则框架内的 $\mathbf{BQP}_F$ 类包含分解的语言
   （`BQPClass.InBQPWithError (fun _ => FactoringLang (p*q)) (1/3)`）；
3. 机检**诚实边界**：`UniformWitness` 对 Shor 电路族**未被构造**；本文件明确列出 S2b
   还欠的三项工程：门级 QFT 分解、模幂电路的门级实现、编译器的多项式时间证明。

## 分级内容

**第 1 级（抽象均匀性）**

* `CircuitFamily`：题面形式的电路族 `∀ n, Matrix (Fin (2^n)) (Fin (2^n)) ℂ`；
* `GenCircuitFamily idx`：一般索引类型的电路族（Shor 电路的索引是
  `Fin (2^n) × ZMod N`，见 `shorCircuitFamily`、`shorIdx`）；
* `Decoder idx`：**固定的**解码器接口 `(n) → ℕ → Matrix (idx n) (idx n) ℂ`；
* `UniformWitness D F`：均匀性见证结构——`desc : ℕ → ℕ`（第 `n` 个电路的编码）、
  `poly : ℕ → ℕ`（多项式界）、`correct`（固定解码器把编码解回 `F n`）、
  `bounded`（描述大小被多项式界控制）；
* `UniformCircuitFamily D F := Nonempty (UniformWitness D F)`；
* `uniformWitness_iff_data`：均匀性见证等价于一组显式数据（描述 + 多项式 + 正确性 + 界）；
* `selfDecoder_vacuous`：**若解码器允许随族自选（存在量化），则均匀性对任意电路族平凡成立**
  ——这就是本文件把 `Decoder` 作为**固定接口参数**而不放进结构的原因；
* `unitary_not_imp_uniform`：**酉性推不出均匀性**（存在逐点酉、但对固定解码器无见证的族）；
* `uniformWitness_zeroFamily`：零电路族对零解码器确有见证（接口非空）。

**第 2 级（条件归属定理）**

* `FactoringLang N := ∃ d, 1 < d ∧ d < N ∧ d ∣ N`；
* `factoringLang_iff_hasNontrivialFactor`：与 `ShorEnd.HasNontrivialFactor` 是同一命题；
* `InBQPWithError_congr`：逐点等价的语言有相同的类成员性；
* `inBQPWithError_const_of_poly`：常真语言的成员性，**时间界可取任意外部多项式**
  （均匀性见证的 `poly` 就是经这里进入类定义的）；
* `AcceptableError`、`acceptableError_iff`、`exists_acceptable_repetition`：
  "误差可接受"的接口，并机检它可由 `BQPClass.amplification`（重复放大）达到；
* `shorIdx`、`shorCircuitFamily`：把 `ShorCircuit.shorCircuit` 组织成索引族
  （`shorCircuitFamily_apply`、`shorCircuitFamily_unitary`）；
* `UniformBQPMachine`：**带均匀性见证的一次选择机器**（`S`、`F`、`D`、`hw`、
  `goodProb`、`hprob`、`herr`），派生 `toBQPMachine`（时间界取 `hw.poly`）与
  `inBQPWithError_const`；
* `factoringLang_of_shor_data`：数论数据 + 好样本 + 标度 + `ShorEnd` 质量下界
  $\Rightarrow$ `FactoringLang (p*q)`（经 `ShorEnd.success_event_of_mass` 的窗口成功事件）；
* **`shor_in_BQP_conditional`（第 2 级主定理）**：上述全部假设 + 均匀性 `hw` +
  一次选择错误可接受 $\Rightarrow$
  `BQPClass.InBQPWithError (fun _ => FactoringLang (p*q)) (1/3)`；
* `shor_in_BQP_conditional_machine`：同一结论的显式机器形式（题面所说的备用陈述）：
  存在 `BQPClass.BQPMachine n` 使 `1 - goodProb ≤ 1/3` 且成功事件蕴含 `FactoringLang`；
* **`shor_in_BQP_without_uniformity`（诚实边界，机检）**：**去掉**均匀性假设后同一结论
  仍成立——因为 `InBQPWithError` 是抽象过近似，不引用电路族。

**第 3 级（诚实边界）**

* `ShorUniformityObligation`：Shor 电路族均匀性义务（`Prop` 形式）；
* `uniformity_witness_unproven`：**Shor 电路族的均匀性见证未被构造**的显式定理形式——
  它恰好等价于"固定解码器逐 `n` 还原 `shorCircuit`"的一组额外数据；
* `shor_uniformity_obligation_not_trivial`：该义务不是自动的（零解码器下不可满足）；
* 文件末节列出 S2b 需要的三项工程。

## 第 4 级：诚实标注（重要）

1. **本文件是 S2b 的接口，不是 S2b 本身。** S2b 的**计算内容**（把 Shor 电路的矩阵描述
   真正编译成统一的多项式时间门级电路）**没有被形式化**：`UniformWitness` 的 `desc`
   只是"某个 `ℕ` 编码"、`bounded` 只是"描述值被多项式控制"，二者都**没有**与真实
   编译器/图灵机的运行时间连接。`Decoder` 是**接口常数**（本文件不提供它的实现，
   也没有证明它可由某个通用图灵机在多项式时间内计算）。
2. **`InBQPWithError` 本身是抽象过近似**（见 `QC.BQPClass` 文件头诚实标注 1）：
   验证器 `V` 与多项式 `time` 都是形式参数，`V` 不受计算复杂度约束。因此本文件的条件
   归属定理的**结论**实际上不需要均匀性假设（`shor_in_BQP_without_uniformity` 机检）；
   均匀性见证在本文件中的全部技术作用是**提供类定义里的多项式时间界**（`hw.poly`，
   见 `UniformBQPMachine.inBQPWithError_const`）。把"均匀"接进类定义（即真正的
   uniform-BQP 类）超出了 S2a 的接口设计，是 S2b 的实际内容。
3. **条件归属定理的实质内容在数论侧**：`factoringLang_of_shor_data` 机检了
   "奇素数乘积 + 好样本 + 标度 `2r² ≤ 2^n` + `ShorEnd.mass` 的
   `φ(r)/(3π²r)` 下界 $\Rightarrow$ `FactoringLang (p*q)`"，经由
   `ShorEnd.success_event_of_mass` 的连分数窗口成功事件与 `ShorOrder2.factor_from_even_order`。
   即：分解语言的**真**是机检的；它在抽象类中的**成员性**是廉价的（见第 2 条）。
4. **`UniformWitness` 的签名偏题面**：题面把 `decode` 写作结构字段；本文件把解码器写作
   参数 `D : Decoder idx`。原因是若允许每个族自带解码器，则任意电路族都平凡均匀
   （`selfDecoder_vacuous` 机检），均匀性将没有内容。`bounded : desc n ≤ poly n`
   也只是题面要求的接口形状，不是"编译器在 `poly n` 步内产生描述"的时间界。
5. **未做 S3 的端到端误差放大**：条件归属定理把"一次选择装置的误差可接受"作为接口假设
   （`hprob`、`herr`）；`exists_acceptable_repetition` 机检了该假设**可达**
   （由 `BQPClass.amplification` 放大），但没有把一般 `r` 下的 Shor 成功概率经过
   放大接到 `2/3`（那是 S3 的组装）。
6. **不使用** `sorry` / `admit` / 自造 axiom / `native_decide`；文末附 `#print axioms` 审计。
7. **一次选择装置 `S` 与电路族 `F` 在接口中没有连接**：`shor_in_BQP_conditional` 的
   `S`、`hprob`、`herr` 是**独立传入**的接口数据；本文件没有形式化"由均匀电路族 `F`
   在尺寸 `n` 上导出一选择装置 `S`"（那需要把 `shorCircuitFamily` 的门级编译、
   测量与经典后处理接到 `ShorOneChoice` 上）。这是 S2b 的另一项缺口，也是第 3 级
   "编译器的多项式时间证明"义务的一部分。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace UniformIface

noncomputable section

/-! ## 第 1 级：抽象均匀电路族接口 -/

/-- **电路族**（题面形式）：每 `n` 一个 `2^n × 2^n` 复矩阵。 -/
def CircuitFamily : Type := ∀ n : ℕ, Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- **一般索引类型的电路族**：每 `n` 一个作用在索引集 `idx n` 上的方阵。

Shor 求阶电路作用在 `Fin (2^n) × ZMod N` 上（`ShorCircuit.shorCircuit`），
故需要这个推广；题面形式是 `idx n = Fin (2^n)` 的特例（`circuitFamily_eq_gen`）。 -/
def GenCircuitFamily (idx : ℕ → Type) : Type := ∀ n : ℕ, Matrix (idx n) (idx n) ℂ

/-- 题面形式的 `CircuitFamily` 是 `GenCircuitFamily (fun n => Fin (2^n))`（定义展开）。 -/
theorem circuitFamily_eq_gen :
    CircuitFamily = GenCircuitFamily (fun n : ℕ => Fin (2 ^ n)) := rfl

/-- **解码器接口**：固定的解码函数，把自然数编码与尺寸 `n` 解码成 `idx n` 上的方阵。

**这是接口参数，不是结构字段**：真实编译器需要提供它（作为统一图灵机的输出），
本文件只把它作为形式参数；若允许每族自选解码器，均匀性将平凡成立
（`selfDecoder_vacuous`）。 -/
def Decoder (idx : ℕ → Type) : Type := (n : ℕ) → ℕ → Matrix (idx n) (idx n) ℂ

/-- **均匀性见证**（显式结构）：电路族 `F` 由**统一描述**生成。

* `desc n`：第 `n` 个电路的编码（一个自然数）；
* `poly`：多项式界（`CBTMPoly.IsPolynomial`）；
* `correct`：固定解码器 `D` 在尺寸 `n` 上把 `desc n` 解回 `F n`；
* `bounded`：描述值被多项式界控制（接口形状，见文件头诚实标注 4）。

注意：`desc`/`bounded` 只是接口，未与真实编译器连接（见文件头诚实标注 1）。 -/
structure UniformWitness {idx : ℕ → Type} (D : Decoder idx) (F : GenCircuitFamily idx) where
  /-- 第 `n` 个电路的编码（自然数）。 -/
  desc : ℕ → ℕ
  /-- 多项式界。 -/
  poly : ℕ → ℕ
  /-- 界函数是多形式的（`CBTMPoly.IsPolynomial`）。 -/
  isPoly : CBTMPoly.IsPolynomial poly
  /-- **描述正确性**：固定解码器把第 `n` 个编码解回第 `n` 个电路。 -/
  correct : ∀ n : ℕ, D n (desc n) = F n
  /-- **描述大小界**：`desc n ≤ poly n`。 -/
  bounded : ∀ n : ℕ, desc n ≤ poly n

namespace UniformWitness

/-- 见证的多项式界是多形式的。 -/
theorem poly_isPolynomial {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitness D F) : CBTMPoly.IsPolynomial W.poly :=
  W.isPoly

/-- 见证的界条件：`desc n ≤ poly n`。 -/
theorem desc_le_poly {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitness D F) (n : ℕ) : W.desc n ≤ W.poly n :=
  W.bounded n

/-- 见证的正确性：解码 `desc n` 得到 `F n`。 -/
theorem decode_eq {idx : ℕ → Type} {D : Decoder idx} {F : GenCircuitFamily idx}
    (W : UniformWitness D F) (n : ℕ) : D n (W.desc n) = F n :=
  W.correct n

end UniformWitness

/-- **均匀电路族的谓词形式**：存在（针对固定解码器 `D` 的）均匀性见证。 -/
def UniformCircuitFamily {idx : ℕ → Type} (D : Decoder idx) (F : GenCircuitFamily idx) : Prop :=
  Nonempty (UniformWitness D F)

/-- `UniformCircuitFamily` 的定义展开。 -/
theorem uniformCircuitFamily_iff {idx : ℕ → Type} (D : Decoder idx) (F : GenCircuitFamily idx) :
    UniformCircuitFamily D F ↔
      ∃ (desc poly : ℕ → ℕ), CBTMPoly.IsPolynomial poly ∧
        (∀ n : ℕ, D n (desc n) = F n) ∧ ∀ n : ℕ, desc n ≤ poly n := by
  constructor
  · rintro ⟨W⟩
    exact ⟨W.desc, W.poly, W.isPoly, W.correct, W.bounded⟩
  · rintro ⟨desc, poly, hpoly, hcorr, hbdd⟩
    exact ⟨⟨desc, poly, hpoly, hcorr, hbdd⟩⟩

/-- **（题面写法的）存在量化解码器版本的均匀性谓词**。

题面把 `decode` 写在结构里（等价于存在量化解码器）。这个版本**没有内容**：
见 `selfDecoder_vacuous`。 -/
def ExistsUniform {idx : ℕ → Type} (F : GenCircuitFamily idx) : Prop :=
  ∃ D : Decoder idx, Nonempty (UniformWitness D F)

/-- **接口警示（机检）**：若解码器允许随电路族自选（存在量化），则**任意**电路族都
平凡均匀——取 `D n _ := F n`、`desc ≡ 0`、`poly ≡ 0` 即可。
故条件归属定理必须把解码器 `D` 作为固定参数。 -/
theorem selfDecoder_vacuous {idx : ℕ → Type} (F : GenCircuitFamily idx) : ExistsUniform F := by
  refine ⟨fun n _ => F n, ?_⟩
  exact ⟨fun _ => 0, fun _ => 0, CBTMPoly.isPolynomial_const 0,
    (fun n => rfl), (fun n => Nat.zero_le 0)⟩

/-- **接口非空性**：零电路族（`D ≡ 0`、`desc ≡ 0`、`poly ≡ 0`）确有均匀性见证。 -/
theorem uniformWitness_zeroFamily {idx : ℕ → Type} :
    Nonempty (UniformWitness (fun (n : ℕ) (_ : ℕ) => (0 : Matrix (idx n) (idx n) ℂ))
      (fun _ => 0)) := by
  exact ⟨fun _ => 0, fun _ => 0, CBTMPoly.isPolynomial_const 0,
    (fun n => rfl), (fun n => Nat.zero_le 0)⟩

/-- **酉性推不出均匀性（机检）**：存在逐点酉的电路族，它对固定解码器没有均匀性见证。

构造：取解码器恒为 `0`、电路族恒为单位矩阵（逐点酉）。若存在见证，则
`D 0 (desc 0) = F 0` 给出 `0 = 1`（矩阵意义下），矛盾。
这直接说明 `ShorCircuit.shorCircuit_unitary` 不能替代均匀性（见第 3 级）。 -/
theorem unitary_not_imp_uniform :
    ∃ (D : Decoder (fun n : ℕ => Fin (2 ^ n)))
      (F : GenCircuitFamily (fun n : ℕ => Fin (2 ^ n))),
      (∀ n : ℕ, star (F n) * F n = 1) ∧ ¬ Nonempty (UniformWitness D F) := by
  refine ⟨fun _ _ => 0, fun _ => 1, ?_, ?_⟩
  · intro n
    simp
  · rintro ⟨W⟩
    have h : (0 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) = 1 := W.correct 0
    exact zero_ne_one h

/-! ## 第 2 级：分解语言、类成员性与条件归属 -/

/-- **分解语言**（抽象）：`N` 有非平凡真因子。 -/
def FactoringLang (N : ℕ) : Prop := ∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N

/-- `FactoringLang` 与 `ShorEnd.HasNontrivialFactor` 是同一命题。 -/
theorem factoringLang_iff_hasNontrivialFactor (N : ℕ) :
    FactoringLang N ↔ ShorEnd.HasNontrivialFactor N := Iff.rfl

/-- **语言逐点等价保持类成员性**：`InBQPWithError` 只依赖语言的逐点真值。 -/
theorem InBQPWithError_congr {L L' : Decision.Word → Prop} {ε : ℝ}
    (h : ∀ w : Decision.Word, L w ↔ L' w)
    (hL : BQPClass.InBQPWithError L' ε) : BQPClass.InBQPWithError L ε := by
  obtain ⟨n, time, hpoly, V, hpos, hneg⟩ := hL
  exact ⟨n, time, hpoly, V,
    (fun w hw => hpos w ((h w).mp hw)),
    (fun w hw => hneg w (fun h' => hw ((h w).mpr h')))⟩

/-- **常真语言的成员性（外部多项式版）**：若命题 `P` 成立且 `time` 是多项式，
则常值语言 `fun _ => P` 以误差 `1/3` 属于 `InBQPWithError`，**并且时间界可以取
任意外部多项式 `time`**。

这正是均匀性见证接入抽象类定义的通道：`UniformBQPMachine.inBQPWithError_const`
取 `time := hw.poly`（`hw.isPoly` 提供多项式性）。验证器恒接受（`ShorAll`）。 -/
theorem inBQPWithError_const_of_poly {P : Prop} (hP : P) {time : ℕ → ℕ}
    (hpoly : CBTMPoly.IsPolynomial time) :
    BQPClass.InBQPWithError (fun _ : Decision.Word => P) (1 / 3) := by
  refine ⟨0, time, hpoly, fun _ => (ShorMinimal.ShorAll 0).good, ?_, ?_⟩
  · intro w _
    show 1 - Shor.successProb (⟨(ShorMinimal.ShorAll 0).good⟩ : Shor.ShorOneChoice 0) ≤ 1 / 3
    rw [ShorMinimal.successProb_shorAll]
    norm_num
  · intro w hw
    exact absurd hP hw

/-- **常真语言的成员性**：若 `P` 成立，则常值语言 `fun _ => P` 属于 `InBQPWithError`。 -/
theorem inBQPWithError_const {P : Prop} (hP : P) :
    BQPClass.InBQPWithError (fun _ : Decision.Word => P) (1 / 3) :=
  inBQPWithError_const_of_poly hP (CBTMPoly.isPolynomial_const 0)

/-- **误差可接受接口**：失败概率不超过 `1/3`。 -/
def AcceptableError (goodProb : ℝ) : Prop := 1 - goodProb ≤ 1 / 3

/-- `AcceptableError` 等价于成功率至少 `2/3`。 -/
theorem acceptableError_iff {goodProb : ℝ} :
    AcceptableError goodProb ↔ 2 / 3 ≤ goodProb := by
  unfold AcceptableError
  constructor <;> intro h <;> linarith

/-- **"误差可接受"假设可达（由重复放大）**：任何成功率 `p > 0` 的一次选择机器，
都存在 `t ≥ 1` 次重复版本，其失败概率 `≤ 1/3`。

引用 `BQPClass.amplification`（任意正成功率都能放大到误差 `≤ 1/3`）与
`BQPClass.BQPMachine.repeat_err`（重复机器的误差恰为 `errProb`），并取 `t+1` 保证 `t ≥ 1`。
这说明 `shor_in_BQP_conditional` 的 `herr` 接口假设不是空洞的。 -/
theorem exists_acceptable_repetition {n : ℕ} (M : BQPClass.BQPMachine n)
    (hpos : 0 < M.goodProb) :
    ∃ (t : ℕ) (ht : 1 ≤ t), 1 - (M.repeated t ht).goodProb ≤ 1 / 3 := by
  obtain ⟨t₀, ht₀⟩ := BQPClass.amplification hpos
  refine ⟨t₀ + 1, Nat.succ_le_succ (Nat.zero_le t₀), ?_⟩
  rw [BQPClass.BQPMachine.repeat_err]
  have hb0 : (0 : ℝ) ≤ 1 - M.goodProb := by linarith [M.goodProb_le_one]
  have hb1 : 1 - M.goodProb ≤ 1 := by linarith [M.goodProb_nonneg]
  have hmono : BQPClass.errProb M.goodProb (t₀ + 1) ≤ BQPClass.errProb M.goodProb t₀ := by
    unfold BQPClass.errProb
    exact pow_le_pow_of_le_one hb0 hb1 (Nat.le_succ t₀)
  linarith

/-! ### Shor 电路族：索引、矩阵族与酉性 -/

/-- Shor 求阶电路族的索引类型：`Fin (2^n) × ZMod N`。

用 `abbrev`（可归约定义）：类型类搜索在实例合一中会归约 `abbrev`，从而能对
`Matrix (shorIdx N n) (shorIdx N n) ℂ` 找到 `Mul`/`Star`/`One` 实例。 -/
abbrev shorIdx (N : ℕ) : ℕ → Type := fun n => Fin (2 ^ n) × ZMod N

/-- **Shor 电路族**（矩阵层）：固定 `N` 与底数 `a`，逐 `n` 取
`ShorCircuit.shorCircuit n a`。

注意：这只是把已有的逐 `n` 矩阵定义**包装成族**；它**没有**提供描述函数
（见第 3 级 `uniformity_witness_unproven`）。 -/
noncomputable def shorCircuitFamily (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    GenCircuitFamily (shorIdx N) :=
  fun n => ShorCircuit.shorCircuit n a

/-- Shor 电路族的第 `n` 个成员就是 `ShorCircuit.shorCircuit n a`。 -/
theorem shorCircuitFamily_apply (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (n : ℕ) :
    shorCircuitFamily N a n = ShorCircuit.shorCircuit n a := rfl

/-- **Shor 电路族逐点酉**：引用 `ShorCircuit.shorCircuit_unitary`。
（酉性只是矩阵事实，推不出均匀性：`unitary_not_imp_uniform`。） -/
theorem shorCircuitFamily_unitary (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (n : ℕ) :
    star (shorCircuitFamily N a n) * shorCircuitFamily N a n = 1 :=
  ShorCircuit.shorCircuit_unitary n a

/-- Shor 电路不是零矩阵（由酉性：若为零则 `star 0 * 0 = 0 ≠ 1`）。 -/
theorem shorCircuit_ne_zero (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (n : ℕ) :
    ShorCircuit.shorCircuit n a ≠ 0 := by
  intro h
  have huni := ShorCircuit.shorCircuit_unitary (N := N) n a
  rw [h] at huni
  have hz : star (0 : Matrix (Fin (2 ^ n) × ZMod N) (Fin (2 ^ n) × ZMod N) ℂ) *
      (0 : Matrix (Fin (2 ^ n) × ZMod N) (Fin (2 ^ n) × ZMod N) ℂ) = 0 := by simp
  rw [hz] at huni
  exact zero_ne_one huni

/-! ### 带均匀性见证的一次选择机器 -/

/-- **带均匀性见证的一次选择机器**：框架的 `BQPMachine` 数据（`S`、`goodProb`、误差界）
外加一个均匀电路族 `F`、固定解码器 `D` 与见证 `hw`。

这是"均匀电路族 + 一次选择 + 有界错误"的接口包；`toBQPMachine` 把均匀见证的
多项式界 `hw.poly` 作为框架机器的时间界。

**诚实标注**：`S` 与 `F` 之间**没有**形式化连接（`S` 不是由 `F` 在尺寸 `n` 上导出的，
本文件没有形式化门级编译 + 测量 + 经典后处理这条链，见文件头诚实标注 7）。 -/
structure UniformBQPMachine (n : ℕ) (idx : ℕ → Type) where
  /-- 一次选择装置（唯一一次测量，均匀选择）。 -/
  S : Shor.ShorOneChoice n
  /-- 电路族（承载电路结构）。 -/
  F : GenCircuitFamily idx
  /-- 固定的解码器接口。 -/
  D : Decoder idx
  /-- 均匀性见证。 -/
  hw : UniformWitness D F
  /-- 声明的单次成功概率。 -/
  goodProb : ℝ
  /-- 声明的成功概率等于一次选择装置的确切成功概率。 -/
  hprob : Shor.successProb S = goodProb
  /-- 有界错误：失败概率不超过 `1/3`。 -/
  herr : 1 - goodProb ≤ 1 / 3

/-- **均匀一次选择机器 → 框架的 `BQPMachine`**：时间界取均匀见证的多项式 `hw.poly`，
多项式性由 `hw.isPoly` 提供。这是均匀性见证在接口中唯一被真正使用的地方。 -/
def UniformBQPMachine.toBQPMachine {n : ℕ} {idx : ℕ → Type} (M : UniformBQPMachine n idx) :
    BQPClass.BQPMachine n where
  S := M.S
  poly := M.hw.poly
  isPoly := M.hw.isPoly
  goodProb := M.goodProb
  hprob := M.hprob
  herr := M.herr

/-- **均匀一次选择机器给出的类成员性**：若常值语言 `fun _ => P` 的真值 `P` 成立，
则该语言以误差 `1/3` 属于 `InBQPWithError`，时间界取 `hw.poly`。

验证器取 `S.good`（一次选择验证集），正例上的失败概率 `1 - successProb S ≤ 1/3`
来自 `herr`；负例不可能出现（`P` 为真）。 -/
theorem UniformBQPMachine.inBQPWithError_const {n : ℕ} {idx : ℕ → Type}
    (M : UniformBQPMachine n idx) {P : Prop} (hP : P) :
    BQPClass.InBQPWithError (fun _ : Decision.Word => P) (1 / 3) := by
  refine ⟨n, M.hw.poly, M.hw.isPoly, fun _ => M.S.good, ?_, ?_⟩
  · intro w _
    show 1 - Shor.successProb (⟨M.S.good⟩ : Shor.ShorOneChoice n) ≤ 1 / 3
    have hS : (⟨M.S.good⟩ : Shor.ShorOneChoice n) = M.S := rfl
    rw [hS, M.hprob]
    exact M.herr
  · intro w hw
    exact absurd hP hw

/-! ### 数论数据 ⇒ 分解语言 -/

/-- **数论数据 + `ShorEnd` 质量下界 ⇒ `FactoringLang (p*q)`**（条件归属的"真值"部分）。

由 `ShorEnd.success_event_of_mass`：质量严格为正（由 `hmass` 与左侧 `φ(r)/(3π²r) > 0`
得到）故窗口存在成功事件，成功事件的第一分量 `GoodSample a` 经
`ShorOrder2.factor_from_even_order` 给出非平凡真因子。 -/
theorem factoringLang_of_shor_data
    {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n)
    (hmass : ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
      ≤ ShorEnd.mass n (p * q) a) :
    FactoringLang (p * q) := by
  have hr : 0 < orderOf a := ShorOrder2.orderOf_pos a
  have hN : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hpos : 0 < ShorEnd.mass n (p * q) a :=
    lt_of_lt_of_le (ShorEnd.phi_div_three_pi_sq_pos hr) hmass
  obtain ⟨k, _hk, _hrec, hnf⟩ := ShorEnd.success_event_of_mass hN hgood hpos
  exact (factoringLang_iff_hasNontrivialFactor (p * q)).mpr hnf

/-! ### 第 2 级主定理：条件归属 -/

/-- **第 2 级主定理（条件归属）**：设

* `p, q` 为互不相同的奇素数（`N = p·q`）；
* `a` 是好样本，标度条件 `2r² ≤ 2^n`（`r = orderOf a`）；
* `ShorEnd.mass` 的真实 Born 窗口质量满足 $φ(r)/(3π²r)$ 下界（第 (iii) 组假设）；
* 一次选择装置 `S` 的成功概率声明 `goodProb` 满足误差可接受 `1 - goodProb ≤ 1/3`；
* **Shor 电路族满足均匀性接口**：固定解码器 `D` 与见证
  `hw : UniformWitness D (shorCircuitFamily (p*q) a)`（第 (i) 组假设）；

则框架内的 $\mathbf{BQP}_F$ 类包含分解语言：
`BQPClass.InBQPWithError (fun _ : Decision.Word => FactoringLang (p * q)) (1/3)`。

**机检说明**：`hw` 提供类定义中的多项式时间界 `hw.poly`（经
`UniformBQPMachine.inBQPWithError_const`）；结论的**真值**由
`factoringLang_of_shor_data` 提供。均匀性**计算内容**未与真实编译器连接
（见文件头诚实标注 1–2、7，以及 `shor_in_BQP_without_uniformity`）。
**注意**：一次选择装置 `S` 与 `hprob`/`herr` 是独立接口数据，本文件没有把 `S`
形式化地接到电路族 `F` 上（见文件头诚实标注 7）。 -/
theorem shor_in_BQP_conditional
    {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n)
    (hmass : ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
      ≤ ShorEnd.mass n (p * q) a)
    (S : Shor.ShorOneChoice n) {goodProb : ℝ}
    (hprob : Shor.successProb S = goodProb) (herr : 1 - goodProb ≤ 1 / 3)
    (D : Decoder (shorIdx (p * q)))
    (hw : UniformWitness D (shorCircuitFamily (p * q) a)) :
    BQPClass.InBQPWithError (fun _ : Decision.Word => FactoringLang (p * q)) (1 / 3) := by
  have hfac : FactoringLang (p * q) :=
    factoringLang_of_shor_data hp hq hpq hp2 hq2 a hgood h2r2 hmass
  let M : UniformBQPMachine n (shorIdx (p * q)) :=
    { S := S
      F := shorCircuitFamily (p * q) a
      D := D
      hw := hw
      goodProb := goodProb
      hprob := hprob
      herr := herr }
  exact M.inBQPWithError_const hfac

/-- **第 2 级主定理（显式机器形式，题面备用陈述）**：在 `shor_in_BQP_conditional` 的
全部假设下，存在显式的 `BQPClass.BQPMachine n`（时间界 `hw.poly`、验证集 `S.good`），
使失败概率 `≤ 1/3`，且**成功事件蕴含分解语言**。 -/
theorem shor_in_BQP_conditional_machine
    {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n)
    (hmass : ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
      ≤ ShorEnd.mass n (p * q) a)
    (S : Shor.ShorOneChoice n) {goodProb : ℝ}
    (hprob : Shor.successProb S = goodProb) (herr : 1 - goodProb ≤ 1 / 3)
    (D : Decoder (shorIdx (p * q)))
    (hw : UniformWitness D (shorCircuitFamily (p * q) a)) :
    ∃ M : BQPClass.BQPMachine n,
      1 - M.goodProb ≤ 1 / 3 ∧
        (∀ k : Fin (2 ^ n), M.S.good k = true → FactoringLang (p * q)) := by
  have hfac : FactoringLang (p * q) :=
    factoringLang_of_shor_data hp hq hpq hp2 hq2 a hgood h2r2 hmass
  let M : UniformBQPMachine n (shorIdx (p * q)) :=
    { S := S
      F := shorCircuitFamily (p * q) a
      D := D
      hw := hw
      goodProb := goodProb
      hprob := hprob
      herr := herr }
  refine ⟨M.toBQPMachine, M.herr, ?_⟩
  intro k _
  exact hfac

/-- **诚实边界（机检）：条件归属的结论不需要均匀性假设。**

`InBQPWithError` 是抽象过近似（见 `QC.BQPClass` 文件头诚实标注 1）：它不引用电路族、
也不约束验证器的计算复杂度。因此把 `shor_in_BQP_conditional` 的 `hw` 与一次选择数据
**全部去掉**，同一结论仍成立。这如实说明：本文件只做到了 S2b 的**接口**；
均匀性真正接入类定义（uniform-BQP）是 S2b 的实际内容。 -/
theorem shor_in_BQP_without_uniformity
    {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n)
    (hmass : ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
      ≤ ShorEnd.mass n (p * q) a) :
    BQPClass.InBQPWithError (fun _ : Decision.Word => FactoringLang (p * q)) (1 / 3) :=
  inBQPWithError_const_of_poly
    (factoringLang_of_shor_data hp hq hpq hp2 hq2 a hgood h2r2 hmass)
    (CBTMPoly.isPolynomial_const 0)

/-! ## 第 3 级：诚实边界——Shor 电路族的均匀性见证未构造 -/

/-- **Shor 电路族的均匀性义务**（`Prop` 形式）：存在针对固定解码器 `D` 的均匀性见证。

本文件**没有**证明它；见 `uniformity_witness_unproven` 与
`shor_uniformity_obligation_not_trivial`。 -/
def ShorUniformityObligation (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (D : Decoder (shorIdx N)) : Prop :=
  Nonempty (UniformWitness D (shorCircuitFamily N a))

/-- **`uniformity_witness_unproven`（诚实边界，显式定理形式）**：
本工程**未构造** `UniformWitness D shorCircuitFamily`。

Lean 中"未证明"不是命题，故这里把它机检地写成**义务的显式形状**：对固定解码器 `D`，
Shor 电路族的均匀性等价于"存在描述函数 `desc` 与多项式 `poly`，使 `D` 逐 `n` 把
`desc n` 还原成 `ShorCircuit.shorCircuit n a`，且 `desc n ≤ poly n`"。

也就是说：均匀性是一份**额外的数据/证明义务**（编码方案 + 解码正确性 + 边界），
不能从 `ShorCircuit.shorCircuit` 的逐 `n` 矩阵定义自动得到；当前文件只把它的
`Prop` 形式（`ShorUniformityObligation`）作为条件归属定理的**假设**使用。 -/
theorem uniformity_witness_unproven (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (D : Decoder (shorIdx N)) :
    ShorUniformityObligation N a D ↔
      ∃ (desc poly : ℕ → ℕ), CBTMPoly.IsPolynomial poly ∧
        (∀ n : ℕ, D n (desc n) = ShorCircuit.shorCircuit n a) ∧
          ∀ n : ℕ, desc n ≤ poly n := by
  constructor
  · rintro ⟨W⟩
    exact ⟨W.desc, W.poly, W.isPoly, W.correct, W.bounded⟩
  · rintro ⟨desc, poly, hpoly, hcorr, hbdd⟩
    exact ⟨⟨desc, poly, hpoly, hcorr, hbdd⟩⟩

/-- **义务不是自动的（机检）**：对"零解码器"（一切解码为零矩阵），Shor 电路族的
均匀性义务**不可满足**——因为 Shor 电路不是零矩阵（`shorCircuit_ne_zero`，
由酉性得到）。故 `UniformWitness` 结构确实有内容，不是恒真谓词。 -/
theorem shor_uniformity_obligation_not_trivial (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ¬ ShorUniformityObligation N a (fun (_ : ℕ) (_ : ℕ) => 0) := by
  rintro ⟨W⟩
  have h : (0 : Matrix (shorIdx N 0) (shorIdx N 0) ℂ) = ShorCircuit.shorCircuit 0 a :=
    W.correct 0
  exact shorCircuit_ne_zero N a 0 h.symm

/-! ## 第 4 级：S2b 剩余工程（文档，未形式化）

要把本文件的**接口**变成 S2b 的**内容**（即让 `UniformWitness` 真正可构造、并让
`InBQPWithError` 的时间界真与电路运行时间挂钩），还欠以下三项工程；
它们都**不在**本文件中（本文件只新增接口文件与机检定理）：

1. **门级 QFT 分解**：`ShorCircuit.shorCircuit` 中的 `QFT.qftMatrix n` 目前是矩阵定义；
   需要给出它作为基本门（Hadamard 与受控相位门）序列的分解，并证明该序列的矩阵
   恰为 `qftMatrix n`，同时给出**门数多项式界**。
2. **模幂电路的门级实现**：`Perm.jointModexp` 目前由置换矩阵给出；需要给出
   整数加/乘/模幂的门级电路（如 Montgomery 或教科书模幂），证明其置换与
   `jointModexp` 一致，并给出**门数多项式界**。
3. **编译器的多项式时间证明**：需要把"编码 `desc n`"实现为一个**具体的编译过程**
   （例如：在统一图灵机上把门序列编码成自然数），并证明
   (a) 解码正确（对应 `UniformWitness.correct`），
   (b) 编译**运行时间**是 `n` 的多项式（比 `UniformWitness.bounded` 的
   "`desc n ≤ poly n`" 强得多），
   (c) 该解码器与 `Decoder` 接口的某一具体实现一致。

只有完成 1–3，`UniformWitness (shorCircuitFamily …)` 才可能被真正构造，
`shor_in_BQP_conditional` 的结论也才在**有计算约束的**类中有实质意义。 -/

end

end UniformIface
end QC

/-! ## 公理审计：全部公开定理均只依赖标准公理 -/

#print axioms QC.UniformIface.circuitFamily_eq_gen
#print axioms QC.UniformIface.uniformCircuitFamily_iff
#print axioms QC.UniformIface.selfDecoder_vacuous
#print axioms QC.UniformIface.uniformWitness_zeroFamily
#print axioms QC.UniformIface.unitary_not_imp_uniform
#print axioms QC.UniformIface.factoringLang_iff_hasNontrivialFactor
#print axioms QC.UniformIface.InBQPWithError_congr
#print axioms QC.UniformIface.inBQPWithError_const_of_poly
#print axioms QC.UniformIface.inBQPWithError_const
#print axioms QC.UniformIface.acceptableError_iff
#print axioms QC.UniformIface.exists_acceptable_repetition
#print axioms QC.UniformIface.shorCircuitFamily_apply
#print axioms QC.UniformIface.shorCircuitFamily_unitary
#print axioms QC.UniformIface.shorCircuit_ne_zero
#print axioms QC.UniformIface.UniformBQPMachine.toBQPMachine
#print axioms QC.UniformIface.UniformBQPMachine.inBQPWithError_const
#print axioms QC.UniformIface.factoringLang_of_shor_data
#print axioms QC.UniformIface.shor_in_BQP_conditional
#print axioms QC.UniformIface.shor_in_BQP_conditional_machine
#print axioms QC.UniformIface.shor_in_BQP_without_uniformity
#print axioms QC.UniformIface.uniformity_witness_unproven
#print axioms QC.UniformIface.shor_uniformity_obligation_not_trivial
