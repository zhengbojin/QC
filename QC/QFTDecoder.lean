/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFTRecursion
import QC.CBTMPoly

/-!
# 路线图 E1：固定解码器与 QFT 均匀性义务的消去

本文件是路线图 E1「均匀电路族」的**固定解码器 / 均匀性义务**一步：在
`QC/QFTRecursion.lean` 已机检的矩阵层递归求值器 `qftRecRun` 之上，构造一个**固定**
解码器 `qftDecoder` 与对应的 `UniformWitness`，从而机检消去
`QFTUniformityObligation qftDecoder`。

## 主结果

* `qftDecoder : Decoder (fun n => Fin (2^n))`：
  `qftDecoder n k = if k = n then qftRecRun n else 0`（代码 = 尺寸）；
* `qftDecoder_eq_qftMatrix : qftDecoder n n = qftMatrix n`（引 `qftRecRun_eq_qftMatrix`）；
* `qftUniformWitness : UniformWitness qftDecoder qftFamily`：
  `desc n = n`、`poly n = n`，`correct` 与 `bounded` 全部机检；
* **`qftUniformityObligation_discharged : QFTUniformityObligation qftDecoder`**；
* `qftUniformCircuitFamily : UniformCircuitFamily qftDecoder qftFamily`。

## 分级内容

**第 1 级（固定解码器）**
* `qftDecoder`：代码等于尺寸时求值 `qftRecRun n`，否则零矩阵；
* `qftDecoder_self`、`qftDecoder_other`、`qftDecoder_eq_qftMatrix`；
* `qftDecoder_fixed`：解码器是闭项（不接收电路族参数），且不等于任何「随族投影」
  解码器 `fun n _ => F n`；`qftDecoder_not_familyDecoder` 给出后一事的证明；
* `qftDecoder_ne_zeroDecoder`；`qftDecoder_zero_code_fails`（`n > 0` 时编码 `0` 失效）；
* 备选解码器 `qftDecoderConst := fun n _ => qftRecRun n`，以及
  `qftDecoderConst_eq_familyDecoder`（它恰是 `selfDecoder_vacuous` 的投影解码器）、
  `qftDecoder_ne_qftDecoderConst`。

**第 2 级（多项式界与见证）**
* `qftDesc n = n`、`qftPoly n = n`；
* `qftPoly_isPolynomial : CBTMPoly.IsPolynomial qftPoly`（按定义证：`n ≤ 1·(n+1)^1`）；
* `qftDesc_le_poly`；
* `qftUniformWitness` 的全部字段填满（`desc`/`poly`/`isPoly`/`correct`/`bounded`）；
* 备选常数编码方案：`qftUniformWitnessConst`（`desc ≡ 0`、`poly ≡ 0`，配
  `qftDecoderConst`）。

**第 3 级（消去义务）**
* `qftUniformityObligation_discharged : QFTUniformityObligation qftDecoder`；
* `qftUniformCircuitFamily`；
* 显式数据形式 `qftUniformityObligation_data` 与等价刻画
  `qftUniformityObligation_iff_data`；
* 对照 `not_QFTUniformityObligation_zero`（`QC.QFTRec`）：义务非空洞——零解码器不满足；
  `qftDecoder_ne_zeroDecoder` 说明本解码器不是那个反例中的零解码器；
* 备选解码器的义务同样被消去（`qftUniformityObligationConst_discharged`）。

**第 4 级（诚实边界，重要）**

1. **这是接口层的消去**：`desc n = n`，解码器是固定递归求值器；**不是**门级编译器
   （`List Gate` 之类的语法对象）。门级 QFT 编译由并行工作创建/维护的
   `QC/QFTCompile.lean` 负责（见第 5 级）；本文件不导入、不依赖它。
2. **「多项式时间」未被形式化**：`UniformWitness` 只携带多项式界 `poly`；
   `CBTMPoly.IsPolynomial` 是**增长界**，不是运行时间。真正的「解码器运行时间
   ≤ poly(n)」需要计算模型与解码器在该模型中的实现，本工程没有这样的连接：
   `qftDecoder` 是 Lean 的纯函数，本文件不声称它在某个图灵机上多项式时间运行，
   也没有给出门表编译代价。
3. `qftDecoder` 是**为 QFT 族定制的**固定函数：它直接调用 `qftRecRun`，不是通用
   图灵机解释器。对别的电路族需要另给解码器；要通用性需门级编译器 + 解释器。
4. 因此 `QFTUniformityObligation qftDecoder` 的消去是**构造性证明该固定解码器可行**
   （给定编码 `n` 能还原 `qftMatrix n`），不自动推出 `UniformCircuitFamily` 的
   「真正均匀性」——后者还要求统一编译器及其复杂度。
5. 与 `selfDecoder_vacuous` 的区别：该反例把解码器取为 `fun n _ => F n`（随族选择），
   故任意族平凡均匀。本文件的 `qftDecoder` 是**固定的闭项**，不接收族参数；
   `qftDecoder_not_familyDecoder` 机检它不属于任何投影解码器。作为对照，备选
   `qftDecoderConst` 恰等于 `qftFamily` 的投影解码器
   （`qftDecoderConst_eq_familyDecoder`），它的常数编码见证（`desc ≡ 0`）正是那个
   空洞构造的形式。因此本文件的主方案（代码 = 尺寸）不是 `selfDecoder_vacuous`
   的实例。需注意：这里的「固定」是相对于接口/形式而言——它排除了随族投影，但并
   不改变 `qftDecoder` 仍是为 QFT 定制的这一事实（第 3 条）。

**第 5 级（门级强化，待办）**

本任务开始时 `Test-Path QC\QFTCompile.lean` 为 `False`；写作期间该文件由并行工作创建。
为避免依赖未定稿的并行模块，本文件**不导入** `QC/QFTCompile`，也不定义门级解码器
`qftGateDecoder` 或声称其见证。待办：在 `QC/QFTCompile.lean` 中把 `qftRecRun`/`qftStep'`
编译为门序列（如 `List Gate`），证明其矩阵求值等于 `qftMatrix n` 并给出多项式门数界；
随后定义门级解码器 `qftGateDecoder`（自然数编码 → 门序列 → 矩阵）并构造相应
`UniformWitness`（条件形式：`desc` 的多项式上界作为显式接口假设）。本文件只负责
矩阵层递归求值器这一层的固定解码器 `qftDecoder` 及其无条件见证，不伪造门级内容。

## 技术备注

* 本文件只新增 `QC/QFTDecoder.lean`，不改 `lakefile.toml`、`QC.lean`、`Main.lean`
  或任何既有模块；不 commit。
* 不使用 `sorry`/`admit`/自造 axiom/`native_decide`；文末附 `#print axioms` 审计。
* `QFTRecursion` 提示：`QC` 命名空间下 `one_mul` 等名字可能被既有模块遮蔽；本文件
  主要使用 `simp`/`rw` 与显式引理，避免该问题。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

namespace QC
namespace QFTDecoder

open QC.QFT
open QC.QFTGates
open QC.QFTRec

noncomputable section

/-! ## 第 1 级：固定解码器 -/

/-- 零比特 QFT 矩阵是 `1 × 1` 单位矩阵（`qftMatrix 0 = 1`）。
用于区分「零解码器」与本文件的固定解码器。 -/
theorem qftMatrix_zero : qftMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qftMatrix, qftCoeff_zero, omega, Complex.exp_two_pi_mul_I]

/-- QFT 矩阵从不等于零矩阵（由酉性 `qft_unitary'`）。 -/
theorem qftMatrix_ne_zero (n : ℕ) : qftMatrix n ≠ 0 := by
  intro h
  have huni := qft_unitary' n
  rw [h] at huni
  simp at huni

/-- **固定解码器（代码 = 尺寸）**：尺寸 `n` 上，若编码 `k` 恰为 `n`，输出已机检的
矩阵层递归求值器 `qftRecRun n`；否则输出零矩阵。

`qftRecRun` 是 `QC/QFTRecursion.lean` 中已证的递归程序（`qftRecRun_eq_qftMatrix`：
它恰为 `qftMatrix n`），因此本解码器把「代码 `n`」还原成第 `n` 个 QFT 矩阵。 -/
def qftDecoder : UniformIface.Decoder (fun n : ℕ => Fin (2 ^ n)) :=
  fun n k => if k = n then qftRecRun n else 0

/-- 解码器在「代码 = 尺寸」时的值。 -/
theorem qftDecoder_self (n : ℕ) : qftDecoder n n = qftRecRun n := by
  simp [qftDecoder]

/-- 解码器在「代码 ≠ 尺寸」时的值：零矩阵。 -/
theorem qftDecoder_other {n k : ℕ} (hk : k ≠ n) : qftDecoder n k = 0 := by
  simp [qftDecoder, hk]

/-- 解码器在正确编码上还原 QFT 矩阵（关键：引用 `qftRecRun_eq_qftMatrix`）。 -/
theorem qftDecoder_eq_qftMatrix (n : ℕ) : qftDecoder n n = qftMatrix n := by
  rw [qftDecoder_self, qftRecRun_eq_qftMatrix]

/-- 解码器作为 lambda 的显式形状（定义展开）：它不接收任何电路族参数。 -/
theorem qftDecoder_eq_lambda :
    qftDecoder = (fun (n k : ℕ) => if k = n then qftRecRun n else 0) := rfl

/-- **固定性（语义版，机检）**：`qftDecoder` 不等于任何「随族投影」解码器
`fun n _ => F n`（`selfDecoder_vacuous` 所用的形式）。

证明取 `n = 0`：投影解码器要求 `D 0 0 = D 0 1 = F 0`，而本解码器在 `(0,1)` 处为 `0`、
在 `(0,0)` 处为 `qftMatrix 0 = 1`，矛盾。 -/
theorem qftDecoder_not_familyDecoder
    (F : UniformIface.GenCircuitFamily (fun n : ℕ => Fin (2 ^ n))) :
    qftDecoder ≠ (fun (n : ℕ) (_ : ℕ) => F n) := by
  intro h
  have h1 : qftDecoder 0 1 = F 0 := congrFun (congrFun h 0) 1
  have h2 : qftDecoder 0 0 = F 0 := congrFun (congrFun h 0) 0
  have hzero : qftDecoder 0 1 = 0 := qftDecoder_other (n := 0) (k := 1) (by norm_num)
  have hone : qftDecoder 0 0 = 1 := by
    rw [qftDecoder_eq_qftMatrix, qftMatrix_zero]
  have hF0 : F 0 = 0 := by rw [← h1, hzero]
  have hF1 : F 0 = 1 := by rw [← h2, hone]
  rw [hF0] at hF1
  exact zero_ne_one hF1

/-- **`qftDecoder_fixed`（固定性，机检）**：`D` 是显式闭项（不接收族参数），且它
不是任何随族投影解码器 `fun n _ => F n`；因此它不是 `selfDecoder_vacuous` 那个
反例的形式。 -/
theorem qftDecoder_fixed :
    qftDecoder = (fun (n k : ℕ) => if k = n then qftRecRun n else 0) ∧
      ∀ F : UniformIface.GenCircuitFamily (fun n : ℕ => Fin (2 ^ n)),
        qftDecoder ≠ (fun (n : ℕ) (_ : ℕ) => F n) :=
  ⟨qftDecoder_eq_lambda, qftDecoder_not_familyDecoder⟩

/-- 投影解码器对 `qftFamily` 的具体实例：本解码器不是它。 -/
theorem qftDecoder_ne_familyProjection :
    qftDecoder ≠ (fun (n : ℕ) (_ : ℕ) => qftFamily n) :=
  qftDecoder_not_familyDecoder qftFamily

/-- 本解码器不是零解码器：在 `(0,0)` 处它为 `qftMatrix 0 = 1`。 -/
theorem qftDecoder_ne_zeroDecoder :
    qftDecoder ≠ (fun (_ : ℕ) (_ : ℕ) => 0) := by
  intro h
  have h00 : qftDecoder 0 0 = 0 := congrFun (congrFun h 0) 0
  rw [qftDecoder_eq_qftMatrix, qftMatrix_zero] at h00
  exact zero_ne_one h00.symm

/-- 代码 `0` 在 `n > 0` 时不能还原 `qftFamily n`：`qftDecoder n 0 = 0`，
而 `qftFamily n = qftMatrix n` 非零。故「代码 = 尺寸」方案中 `desc n` 不能恒为 `0`。 -/
theorem qftDecoder_zero_code_fails (n : ℕ) (hn : 0 < n) :
    qftDecoder n 0 ≠ qftFamily n := by
  intro h
  have h0 : qftDecoder n 0 = 0 := qftDecoder_other (n := n) (k := 0) (by omega)
  rw [h0] at h
  exact qftMatrix_ne_zero n h.symm

/-! ### 备选解码器：忽略代码参数（常数编码方案） -/

/-- 备选解码器：忽略代码参数，始终返回 `qftRecRun n`（「常数编码」方案）。 -/
def qftDecoderConst : UniformIface.Decoder (fun n : ℕ => Fin (2 ^ n)) :=
  fun n _ => qftRecRun n

theorem qftDecoderConst_apply (n k : ℕ) : qftDecoderConst n k = qftRecRun n := rfl

theorem qftDecoderConst_eq_qftMatrix (n k : ℕ) :
    qftDecoderConst n k = qftMatrix n := by
  rw [qftDecoderConst_apply, qftRecRun_eq_qftMatrix]

/-- **对照（机检）**：备选解码器恰等于 `selfDecoder_vacuous` 所用的随族投影解码器
`fun n _ => qftFamily n`。因此它的常数编码见证正对应那个「空洞」构造。 -/
theorem qftDecoderConst_eq_familyDecoder :
    qftDecoderConst = (fun (n : ℕ) (_ : ℕ) => qftFamily n) := by
  funext n k
  exact qftRecRun_eq_qftMatrix n

/-- 两个解码器不同：在 `(0,1)` 处前者为 `0`、后者为 `qftMatrix 0 = 1`。 -/
theorem qftDecoder_ne_qftDecoderConst : qftDecoder ≠ qftDecoderConst := by
  intro h
  have h1 : qftDecoder 0 1 = qftDecoderConst 0 1 := congrFun (congrFun h 0) 1
  rw [qftDecoder_other (n := 0) (k := 1) (by norm_num), qftDecoderConst_apply] at h1
  have hq0 : qftRecRun 0 = 1 := by rw [qftRecRun_eq_qftMatrix, qftMatrix_zero]
  rw [hq0] at h1
  exact zero_ne_one h1

/-! ## 第 2 级：多项式界与见证 -/

/-- 描述函数：第 `n` 个电路的编码取为 `n`（代码 = 尺寸）。 -/
def qftDesc (n : ℕ) : ℕ := n

/-- 多项式界：取 `n`（与描述同）。 -/
def qftPoly (n : ℕ) : ℕ := n

/-- `qftPoly n = n` 是多项式：按 `CBTMPoly.IsPolynomial` 定义取 `d = 1, C = 1`
（`n ≤ 1 · (n+1)^1`）。与 `QC/Separation.lean` 的 `isPolynomial_id` 是同一证明；
本文件直接按定义证，不引入 `QC.Separation`。 -/
theorem qftPoly_isPolynomial : CBTMPoly.IsPolynomial qftPoly := by
  refine ⟨1, 1, fun n => ?_⟩
  rw [Nat.pow_one, Nat.one_mul]
  exact Nat.le_succ n

/-- 描述被多项式界控制：`qftDesc n = n ≤ n = qftPoly n`。 -/
theorem qftDesc_le_poly (n : ℕ) : qftDesc n ≤ qftPoly n := by
  simp [qftDesc, qftPoly]

/-- **均匀性见证（第 2 级主结果）**：固定解码器 `qftDecoder`、QFT 族 `qftFamily`，
描述 `desc n = n`、多项式界 `poly n = n`，全部字段机检。 -/
def qftUniformWitness : UniformIface.UniformWitness qftDecoder qftFamily where
  desc := qftDesc
  poly := qftPoly
  isPoly := qftPoly_isPolynomial
  correct := by
    intro n
    show qftDecoder n n = qftMatrix n
    exact qftDecoder_eq_qftMatrix n
  bounded := fun n => qftDesc_le_poly n

/-- 见证的 `correct` 字段（逐点形式）。 -/
theorem qftUniformWitness_correct (n : ℕ) :
    qftDecoder n (qftDesc n) = qftFamily n :=
  qftUniformWitness.correct n

/-- 见证的 `bounded` 字段（逐点形式）。 -/
theorem qftUniformWitness_bounded (n : ℕ) :
    qftDesc n ≤ qftPoly n :=
  qftUniformWitness.bounded n

/-! ### 备选：常数编码 + 忽略代码的解码器 -/

/-- 常数编码方案的描述函数：恒为 `0`。 -/
def qftDescConst (n : ℕ) : ℕ := 0

/-- 常数编码方案的多项式界：恒为 `0`。 -/
def qftPolyConst (n : ℕ) : ℕ := 0

theorem qftPolyConst_isPolynomial : CBTMPoly.IsPolynomial qftPolyConst :=
  CBTMPoly.isPolynomial_const 0

theorem qftDescConst_le_poly (n : ℕ) : qftDescConst n ≤ qftPolyConst n := by
  simp [qftDescConst, qftPolyConst]

/-- 备选见证：常数编码 `desc ≡ 0`、`poly ≡ 0`，配合忽略代码的 `qftDecoderConst`。
它对应 `selfDecoder_vacuous` 的空洞构造（见 `qftDecoderConst_eq_familyDecoder`）。 -/
def qftUniformWitnessConst : UniformIface.UniformWitness qftDecoderConst qftFamily where
  desc := qftDescConst
  poly := qftPolyConst
  isPoly := qftPolyConst_isPolynomial
  correct := by
    intro n
    show qftDecoderConst n 0 = qftMatrix n
    exact qftDecoderConst_eq_qftMatrix n 0
  bounded := fun n => qftDescConst_le_poly n

/-! ## 第 3 级：消去义务 -/

/-- **`QFTUniformityObligation qftDecoder` 被消去（第 3 级主结果）**：
`Nonempty (UniformWitness qftDecoder qftFamily)`。 -/
theorem qftUniformityObligation_discharged :
    QFTUniformityObligation qftDecoder :=
  ⟨qftUniformWitness⟩

/-- 等价地：`UniformCircuitFamily qftDecoder qftFamily`。 -/
theorem qftUniformCircuitFamily :
    UniformIface.UniformCircuitFamily qftDecoder qftFamily :=
  ⟨qftUniformWitness⟩

/-- 义务的显式数据形式（描述 + 多项式 + 正确性 + 界）。 -/
theorem qftUniformityObligation_data :
    ∃ (desc poly : ℕ → ℕ), CBTMPoly.IsPolynomial poly ∧
      (∀ n : ℕ, qftDecoder n (desc n) = qftFamily n) ∧
        ∀ n : ℕ, desc n ≤ poly n :=
  ⟨qftDesc, qftPoly, qftPoly_isPolynomial,
    fun n => by
      show qftDecoder n n = qftMatrix n
      exact qftDecoder_eq_qftMatrix n,
    qftDesc_le_poly⟩

/-- 义务与显式数据的等价（引 `UniformInterface.uniformCircuitFamily_iff`）。 -/
theorem qftUniformityObligation_iff_data :
    QFTUniformityObligation qftDecoder ↔
      ∃ (desc poly : ℕ → ℕ), CBTMPoly.IsPolynomial poly ∧
        (∀ n : ℕ, qftDecoder n (desc n) = qftFamily n) ∧
          ∀ n : ℕ, desc n ≤ poly n :=
  UniformIface.uniformCircuitFamily_iff qftDecoder qftFamily

/-- 备选解码器的义务同样被消去。 -/
theorem qftUniformityObligationConst_discharged :
    QFTUniformityObligation qftDecoderConst :=
  ⟨qftUniformWitnessConst⟩

/-- 备选解码器的 `UniformCircuitFamily` 形式。 -/
theorem qftUniformCircuitFamilyConst :
    UniformIface.UniformCircuitFamily qftDecoderConst qftFamily :=
  ⟨qftUniformWitnessConst⟩

/-- **对照（非空洞性）**：`QC.QFTRec.not_QFTUniformityObligation_zero` 表明零解码器
不满足该义务；结合 `qftDecoder_ne_zeroDecoder`，本文件的主结果不是零解码器的平凡情形。 -/
theorem qftUniformityObligation_zero_fails :
    ¬ QFTUniformityObligation (fun (_ : ℕ) (_ : ℕ) => 0) :=
  QFTRec.not_QFTUniformityObligation_zero

/-- **与 `selfDecoder_vacuous` 的对照**：随族选择解码器时，`qftFamily` 的均匀性
自动成立（`ExistsUniform`）；但那与固定解码器 `qftDecoder` 的义务是两回事。 -/
theorem qftFamily_existsUniform_vacuous :
    UniformIface.ExistsUniform qftFamily :=
  UniformIface.selfDecoder_vacuous qftFamily

/-! ## 第 4/5 级：诚实边界与待办（文档）

见文件头「第 4 级」「第 5 级」。本文件不定义门级解码器 `qftGateDecoder`：
`QC/QFTCompile.lean` 在写作期间由并行工作创建（开始时不存在），本文件不导入、
不依赖它；门级解码器与条件见证留待该模块定稿后与均匀性接口对接。 -/

end

end QFTDecoder
end QC

/-! ## 公理审计 -/

#print axioms QC.QFTDecoder.qftMatrix_zero
#print axioms QC.QFTDecoder.qftMatrix_ne_zero
#print axioms QC.QFTDecoder.qftDecoder_self
#print axioms QC.QFTDecoder.qftDecoder_other
#print axioms QC.QFTDecoder.qftDecoder_eq_qftMatrix
#print axioms QC.QFTDecoder.qftDecoder_not_familyDecoder
#print axioms QC.QFTDecoder.qftDecoder_fixed
#print axioms QC.QFTDecoder.qftDecoder_ne_zeroDecoder
#print axioms QC.QFTDecoder.qftDecoder_zero_code_fails
#print axioms QC.QFTDecoder.qftDecoderConst_eq_familyDecoder
#print axioms QC.QFTDecoder.qftDecoder_ne_qftDecoderConst
#print axioms QC.QFTDecoder.qftPoly_isPolynomial
#print axioms QC.QFTDecoder.qftDesc_le_poly
#print axioms QC.QFTDecoder.qftUniformWitness
#print axioms QC.QFTDecoder.qftUniformWitnessConst
#print axioms QC.QFTDecoder.qftUniformityObligation_discharged
#print axioms QC.QFTDecoder.qftUniformCircuitFamily
#print axioms QC.QFTDecoder.qftUniformityObligation_data
#print axioms QC.QFTDecoder.qftUniformityObligation_iff_data
#print axioms QC.QFTDecoder.qftUniformityObligationConst_discharged
#print axioms QC.QFTDecoder.qftUniformCircuitFamilyConst
#print axioms QC.QFTDecoder.qftUniformityObligation_zero_fails
#print axioms QC.QFTDecoder.qftFamily_existsUniform_vacuous
