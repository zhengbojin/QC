/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtmGen
import Mathlib.Data.Nat.Size

/-!
# QC.BQPAtmUniform：`BQP_atm_gen` 的通用 TM 写入器/均匀性接口

本文件只新建 `QC/BQPAtmUniform.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无 `sorry`/`admit`/自造 axiom/`native_decide`。内容在 namespace `QC.BQPAtmUniform`。

## 0. 本文件补的是什么

`QC/BQPAtmGen.lean`（v1.50）给出了通用显式码格式 `encodeExplicit`/`decodeExplicit`/`decodeGen`
与类 `BQP_atm_gen`，并机检了接口定理

* `compiledFamilyG_explicit_of_tape`：对 `.explicit` 码 `c`，若停机磁带恰为
  `encodeExplicit (m+c.anc m) l`，则 `compiledFamilyG c m = post 门 ++ l`。

但该文件**没有**把“TM 写显式码”提升为类层面的写入器条件，也没有把
“所有多项式大小均匀电路族”的等式方向落到一个可机检的类上。本文件补上：

* 第 1 级：`ExplicitWriter c F`（TM 在时间界处停机磁带**逐位**等于
  `encodeExplicit (m+anc m) (F m)`）、`PCompilesG_of_explicitWriter`、
  `PCompilesG_iff_decodedWriter`（精确的弱写入器刻画）以及带显式磁带假设的
  `PCompilesG_iff_explicitWriter`；
* 第 2 级：`UniformExplicitFamily` / `UniformBQP`（TM 写入器 + 显式码 + Born gap），
  `BQP_atm_gen_explicit`（显式写入器子类），
  `uniform_iff_explicit_gen : UniformBQP L ↔ BQP_atm_gen_explicit L`，
  `BQP_atm_gen_explicit_subset_gen : BQP_atm_gen_explicit L → BQP_atm_gen L`，
  `UniformBQP_subset_BQP_atm_gen`，`UniformBQP_ne_top`；
  另定义 `BQP_atm_gen_fmt_explicit`（仅按 `fmt = .explicit` 的自然限制，允许 `decodeGen`
  退化到 `decodeBitsA` 分支）并证 `BQP_atm_gen_explicit ⊆ BQP_atm_gen_fmt_explicit ⊆ BQP_atm_gen`；
* 第 3 级（部分）：空电路族的显式写入器（一个具体 TM，机检其停机磁带恰为 `100`），
  由此得到 `UniformBQP_nonempty`、`UniformBQP_empty`、`UniformBQP_univ`；并给
  `parityFamily` 的条件形式。**未**构造 parity/or 的具体显式写入器 TM（见诚实边界）。
* 第 4 级：诚实边界见文件末尾。

## 1. 关键语义与命名取舍（必读）

### 1.1 `post` 的位置

`compiledFamilyG c m` 对 `.explicit` 码是

  `postInstrs c m ++ decodeGen m (m+c.anc m) (bitsToNat (tapeBits ...))`，

其中 `postInstrs c m` 把 `c.post` 的每个旧门放到输出位 `topPos (m+anc m)` 上。
所以若写入器写出的体族是 `F`，则编译族是 `postFamily c F := fun m => postInstrs c m ++ F m`，
而**不是** `F` 本身（除非 `c.post = []`）。本文件的
`PCompilesG_of_explicitWriter` 结论是 `PCompilesG c (postFamily c F)`；另有
`PCompilesG_of_explicitWriter_nil` 在 `c.post = []` 时给出 `PCompilesG c F`。
这修正了任务描述中“`PCompilesG c F`（即 `compiledFamilyG c m = post ++ F m`）”的
字面写法：真正机检的等式是
`compiledFamilyG_eq_postInstrs_append_of_explicitWriter : compiledFamilyG c m = postInstrs c m ++ F m`。

### 1.2 为什么字面强 `↔` 不成立（`orCodeG` 反例）

`PCompilesG` 的 `.explicit` 码仍可走 `decodeGen` 的**回退分支**：若规范比特串不以 `100`
开头，`decodeGen` 调用 `decodeBitsA`（structured）。`QC/BQPAtmGen` 中的 `orCodeG` 正是
`fmt = .explicit`、`PCompilesG orCodeG orFamily`、但其磁带是 `orCode m`（不以 `100` 开头）
的例子。因此“`PCompilesG c F ↔ c.TimeBounded ∧ ExplicitWriter c F`”对 `.explicit` 码
**按字面为假**。本文件机检

* `orCodeG_not_explicitWriter : ¬ ExplicitWriter orCodeG (fun m => orFamily m)`；
* `not_PCompilesG_iff_explicitWriter`：上述全局字面 `↔` 不成立；
* `PCompilesG_iff_decodedWriter`：把强条件换成精确的“解码后等于 `F`”条件后得到无条件 `↔`；
* `PCompilesG_iff_explicitWriter`：在额外假设 `ExplicitTapeOnly c`（磁带总为某个显式码）下，
  得到 `PCompilesG c F ↔ c.TimeBounded ∧ ∃ body, ExplicitWriter c body ∧ F = postFamily c body`。

### 1.3 两个显式类

* `BQP_atm_gen_fmt_explicit`：`BQP_atm_gen` 的**自然格式限制**（仅要求 `fmt = .explicit`）。
  它包含走 `decodeBitsA` 回退的码（例如 `orCodeG`）。
* `BQP_atm_gen_explicit`：**显式写入器子类**（与 `BQP_atm_gen` 平行地给出 `c, body`、
  `fmt = .explicit`、`PCompilesG c (postFamily c body)`、`ExplicitWriter c body`、size 与 gap；
  等价地存在 `UniformExplicitFamily`），正是 `UniformBQP` 对应的类。
  机检 `uniform_iff_explicit_gen` 与两条包含链。`BQP_atm_gen_fmt_explicit` 是否等于
  `BQP_atm_gen_explicit`（即能否把任意回退码转成显式写入器）**未证**，等价于一个
  structured→explicit 转码/回退消除定理；本文件不声称该等式。

### 1.4 路线图位置

`BQP_atm_gen` 的 `.legacy`/`.structured` 分支是历史/模板子类（旧 `Nat.pair` 解码与 OR 模板）；
`.explicit` 分支是“TM 写代码”的一般均匀模型。现在“所有多项式大小均匀电路族”的等式方向
精确写为 `UniformBQP`（= TM 写入器 + 显式码 + `post` + gap）：
`uniform_iff_explicit_gen` 把它识别为 `BQP_atm_gen_explicit`。本文件**没有**证明
`UniformBQP` 等于任意“门级均匀”多项式电路族类（那需要通用 TM 仿真器/编译定理，未做）。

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

open QC QC.BQPAtm QC.BQPAtmAnc QC.BQPAtmAncCompile QC.BQPAtmGen QC.LocP Mp
open scoped Matrix Kronecker BigOperators Classical

namespace QC.BQPAtmUniform

noncomputable section

/-! ## 第 1 级：显式写入器接口 -/

/-! ### 后处理门与体族 -/

/-- `postInstrs c m`：编译码 `c` 的固定后处理门，全部作用在输出位 `topPos (m + anc m)`。 -/
def postInstrs (c : CompilerCodeG) (m : ℕ) : List (InstrA (m + c.anc m + 1)) :=
  c.post.map (fun g => InstrA.gate (ofOldGate g) (topPos (m + c.anc m))
    (topPos (m + c.anc m)) (topPos (m + c.anc m)))

/-- `postFamily c F`：把 `c.post` 的后处理门前置到写入器写出的体族 `F`。 -/
def postFamily (c : CompilerCodeG) (F : FamilyG c) : FamilyG c :=
  fun m => postInstrs c m ++ F m

/-- `.explicit` 码的编译族按定义拆成 `postInstrs` 与通用解码器的输出。 -/
lemma compiledFamilyG_explicit_eq (c : CompilerCodeG) (hc : c.fmt = .explicit) (m : ℕ) :
    compiledFamilyG c m =
      postInstrs c m ++
        decodeGen m (m + c.anc m)
          (bitsToNat (tapeBits c.T c.e
            (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m)))) := by
  simp only [compiledFamilyG, hc, postInstrs]

/-! ### 强写入器条件：磁带逐位等于显式码 -/

/-- **显式写入器条件（原始参数形式）**：机器 `T`、输入编码 `e`、时间多项式
`timeCoeff*(m+1)^timeDeg`、辅助位多项式 `ancCoeff*(m+1)^ancDeg`、后处理 `post`。
在输入 `false^m` 上、时间界处，停机磁带头下位串**逐位**等于
`encodeExplicit (m + ancCoeff*(m+1)^ancDeg) (F m)`。
`post` 不改变写入的码；它由 `postFamily` 在编译族层前置。 -/
def ExplicitWriterOf (T : ClassicalLocTM) (e : CInit T)
    (timeDeg timeCoeff ancDeg ancCoeff : ℕ) (post : List QGate)
    (F : ∀ m : ℕ, List (InstrA (m + ancCoeff * (m + 1) ^ ancDeg + 1))) : Prop :=
  ∀ m : ℕ,
    tapeBits T e (runStepsFn T (cStart T e (compilerInput m))
        (timeCoeff * (m + 1) ^ timeDeg)) =
      encodeExplicit (m + ancCoeff * (m + 1) ^ ancDeg) (F m)

/-- **强显式写入器条件**（按编译码 `c` 打包）：`c` 的编译器在时间界处停机，
且磁带恰为写入体族 `F` 的显式码。 -/
def ExplicitWriter (c : CompilerCodeG) (F : FamilyG c) : Prop :=
  ExplicitWriterOf c.T c.e c.timeDeg c.timeCoeff c.ancDeg c.ancCoeff c.post F

/-- `ExplicitWriterOf` 与按码打包的 `ExplicitWriter` 是同一条件（按定义）。 -/
lemma explicitWriter_iff_explicitWriterOf (c : CompilerCodeG) (F : FamilyG c) :
    ExplicitWriter c F ↔
      ExplicitWriterOf c.T c.e c.timeDeg c.timeCoeff c.ancDeg c.ancCoeff c.post F :=
  Iff.rfl

/-- 写入器条件 + 时间界。 -/
def ExplicitWriterBounded (c : CompilerCodeG) (F : FamilyG c) : Prop :=
  c.TimeBounded ∧ ExplicitWriter c F

/-! ### 接口定理 -/

/-- **核心等式**：`.explicit` 码 + 写入器条件 ⇒ 编译族 = `postInstrs ++ F`。 -/
theorem compiledFamilyG_eq_postInstrs_append_of_explicitWriter
    (c : CompilerCodeG) (hc : c.fmt = .explicit) (F : FamilyG c)
    (hw : ExplicitWriter c F) (m : ℕ) :
    compiledFamilyG c m = postInstrs c m ++ F m := by
  have h := compiledFamilyG_explicit_of_tape c hc m (F m) (hw m)
  simpa [postInstrs] using h

/-- **`PCompilesG_of_explicitWriter`**：`.explicit` 码 + 时间界 + 强写入器条件
⇒ `PCompilesG c (postFamily c F)`；即 `compiledFamilyG c m = post 门 ++ F m`。 -/
theorem PCompilesG_of_explicitWriter (c : CompilerCodeG) (hc : c.fmt = .explicit)
    (F : FamilyG c) (h : c.TimeBounded ∧ ExplicitWriter c F) :
    PCompilesG c (postFamily c F) := by
  refine ⟨h.1, ?_⟩
  funext m
  exact (compiledFamilyG_eq_postInstrs_append_of_explicitWriter c hc F h.2 m).symm

/-- 无后处理门（`c.post = []`）时的直接形式：`PCompilesG c F`。 -/
theorem PCompilesG_of_explicitWriter_nil (c : CompilerCodeG) (hc : c.fmt = .explicit)
    (F : FamilyG c) (hpost : c.post = [])
    (h : c.TimeBounded ∧ ExplicitWriter c F) :
    PCompilesG c F := by
  have h' := PCompilesG_of_explicitWriter c hc F h
  have hpf : postFamily c F = F := by
    funext m
    simp [postFamily, postInstrs, hpost]
  simpa [hpf] using h'

/-- **弱写入器条件**：TM 写出的磁带经通用解码器 `decodeGen` 恰还原为体族 `F`。
这是与 `compiledFamilyG c = post ++ F` 精确等价的（最弱）条件。 -/
def DecodedWriter (c : CompilerCodeG) (F : FamilyG c) : Prop :=
  ∀ m : ℕ, decodeGen m (m + c.anc m)
    (bitsToNat (tapeBits c.T c.e
      (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m)))) = F m

/-- 强写入器 ⇒ 弱写入器（显式码被 `decodeGen` 还原）。 -/
lemma DecodedWriter_of_explicitWriter (c : CompilerCodeG) (F : FamilyG c)
    (hw : ExplicitWriter c F) : DecodedWriter c F := by
  intro m
  rw [hw m]
  exact decodeGen_encodeExplicit m (m + c.anc m) (F m)

/-- **精确弱刻画**：对 `.explicit` 码，`PCompilesG c (postFamily c F)` 当且仅当
时间有界且书写磁带经 `decodeGen` 还原为 `F`。 -/
theorem PCompilesG_iff_decodedWriter (c : CompilerCodeG) (hc : c.fmt = .explicit)
    (F : FamilyG c) :
    PCompilesG c (postFamily c F) ↔ c.TimeBounded ∧ DecodedWriter c F := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m
    have hm : postFamily c F m = compiledFamilyG c m := by rw [h.2]
    unfold postFamily at hm
    rw [compiledFamilyG_explicit_eq c hc m] at hm
    exact (List.append_cancel_left hm).symm
  · rintro ⟨ht, hdec⟩
    refine ⟨ht, ?_⟩
    funext m
    rw [compiledFamilyG_explicit_eq c hc m]
    unfold postFamily
    rw [hdec m]

/-- **显式磁带假设**：对每个 `m`，时间界处的磁带恰是某个显式码
（不要求写出的体族与目标族相同）。这是强 `↔` 能成立的最小正则性假设。 -/
def ExplicitTapeOnly (c : CompilerCodeG) : Prop :=
  ∀ m : ℕ, ∃ l : List (InstrA (m + c.anc m + 1)),
    tapeBits c.T c.e (runStepsFn c.T (cStart c.T c.e (compilerInput m)) (c.timePoly m)) =
      encodeExplicit (m + c.anc m) l

lemma ExplicitTapeOnly_of_explicitWriter (c : CompilerCodeG) (F : FamilyG c)
    (hw : ExplicitWriter c F) : ExplicitTapeOnly c :=
  fun m => ⟨F m, hw m⟩

/-- **`PCompilesG_iff_explicitWriter`（带显式磁带假设的精确 `↔`）**：
若 `.explicit` 码的磁带总为某个显式码，则 `PCompilesG c F` 当且仅当时间有界且存在
体族 `body`，其强写入器条件成立，并且 `F = postFamily c body`。 -/
theorem PCompilesG_iff_explicitWriter (c : CompilerCodeG) (hc : c.fmt = .explicit)
    (F : FamilyG c) (htape : ExplicitTapeOnly c) :
    PCompilesG c F ↔ c.TimeBounded ∧ ∃ body : FamilyG c,
      ExplicitWriter c body ∧ F = postFamily c body := by
  constructor
  · intro h
    let body : FamilyG c := fun m => Classical.choose (htape m)
    have hbody : ExplicitWriter c body := fun m => Classical.choose_spec (htape m)
    refine ⟨h.1, body, hbody, ?_⟩
    rw [h.2]
    funext m
    exact compiledFamilyG_eq_postInstrs_append_of_explicitWriter c hc body hbody m
  · rintro ⟨ht, body, hw, hF⟩
    refine ⟨ht, ?_⟩
    rw [hF]
    funext m
    exact (compiledFamilyG_eq_postInstrs_append_of_explicitWriter c hc body hw m).symm

/-- **`PCompilesG_iff_explicitWriter`（`post = []` + 显式磁带假设）**：
无后处理门且磁带总为显式码时，字面形式的强 `↔`
`PCompilesG c F ↔ c.TimeBounded ∧ ExplicitWriter c F` 成立。 -/
theorem PCompilesG_iff_explicitWriter_nil (c : CompilerCodeG) (hc : c.fmt = .explicit)
    (hpost : c.post = []) (F : FamilyG c) (htape : ExplicitTapeOnly c) :
    PCompilesG c F ↔ c.TimeBounded ∧ ExplicitWriter c F := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m
    obtain ⟨l, hl⟩ := htape m
    have hcomp : compiledFamilyG c m = l := by
      rw [compiledFamilyG_explicit_eq c hc m, hl, decodeGen_encodeExplicit]
      simp [postInstrs, hpost]
    have hFm : F m = l := by
      rw [show F m = compiledFamilyG c m from by rw [h.2]]
      exact hcomp
    rw [hFm]
    exact hl
  · rintro ⟨ht, hw⟩
    exact PCompilesG_of_explicitWriter_nil c hc F hpost ⟨ht, hw⟩

/-! ### 强 `↔` 的必要性：`orCodeG` 走 `decodeBitsA` 回退分支 -/

/-- `orCodeG` 的时间界 `67*(m+1)` 至少为 `m+66`。 -/
lemma orCodeG_timePoly_ge (m : ℕ) : m + 66 ≤ orCodeG.timePoly m := by
  unfold CompilerCodeG.timePoly
  change m + 66 ≤ 67 * (m + 1) ^ 1
  rw [pow_one]
  omega

/-- `orCodeG` 在时间界处的磁带就是结构化码 `orCode m`。 -/
lemma orCodeG_tapeBits (m : ℕ) :
    tapeBits orCodeG.T orCodeG.e
      (runStepsFn orCodeG.T (cStart orCodeG.T orCodeG.e (compilerInput m))
        (orCodeG.timePoly m)) = orCode m := by
  have hle : m + 66 ≤ orCodeG.timePoly m := orCodeG_timePoly_ge m
  have hstable : runStepsFn orCodeG.T (cStart orCodeG.T orCodeG.e (compilerInput m))
      (orCodeG.timePoly m) = orCfg m (m + 66) := by
    simpa [orCodeG] using orTM_runStepsFn_stable m (orCodeG.timePoly m) hle
  rw [hstable]
  exact tapeBits_orCfg m

/-- **`orCodeG` 不是显式写入器**：尽管 `PCompilesG orCodeG orFamily` 成立，但其磁带是
`orCode 0`（以 `11` 开头），不是任何 `encodeExplicit`（以 `100` 开头）。
因此“`PCompilesG c F ↔ TimeBounded ∧ ExplicitWriter c F`”对 `.explicit` 码按字面为假。 -/
theorem orCodeG_not_explicitWriter :
    ¬ ExplicitWriter orCodeG (fun m => orFamily m) := by
  intro hw
  have h0 := hw 0
  rw [orCodeG_tapeBits 0] at h0
  have hget := congrArg (fun l : List Bool => l.getD 1 false) h0
  have hL : (orCode 0).getD 1 false = true := by decide
  have hR : (encodeExplicit (0 + orCodeG.anc 0) (orFamily 0)).getD 1 false = false := by
    rfl
  rw [hL, hR] at hget
  exact absurd hget (by decide)

/-- 强 `↔` 不成立（`orCodeG` 反例）。 -/
theorem not_PCompilesG_iff_explicitWriter :
    ¬ ∀ (c : CompilerCodeG) (F : FamilyG c),
        c.fmt = .explicit → (PCompilesG c F ↔ c.TimeBounded ∧ ExplicitWriter c F) := by
  intro h
  have hiff := h orCodeG (fun m => orFamily m) rfl
  exact orCodeG_not_explicitWriter (hiff.mp orFamily_compilesG).2

/-- `orCodeG` 也不满足 `ExplicitTapeOnly`（`m = 0` 时磁带为 `orCode 0`，不以 `100` 开头）。 -/
theorem not_ExplicitTapeOnly_orCodeG : ¬ ExplicitTapeOnly orCodeG := by
  intro h
  obtain ⟨l, hl⟩ := h 0
  rw [orCodeG_tapeBits 0] at hl
  have hget := congrArg (fun bs : List Bool => bs.getD 1 false) hl
  have hL : (orCode 0).getD 1 false = true := by decide
  have hR : (encodeExplicit (0 + orCodeG.anc 0) l).getD 1 false = false := by
    rfl
  rw [hL, hR] at hget
  exact absurd hget (by decide)

/-! ## 第 2 级：均匀显式族与显式类刻画 -/

/-- **均匀显式族见证**：一个 `.explicit` 编译码 `c`、其时间界、写入器条件，以及被写入的
体族 `body`。对应的编译族是 `compiledFamily := postFamily c body`，即 `post` 门 ++ 体族。 -/
structure UniformExplicitFamily where
  /-- 编译码（要求 `.explicit` 格式分支） -/
  c : CompilerCodeG
  /-- 格式标签确为 `.explicit` -/
  fmtExplicit : c.fmt = .explicit
  /-- 写入器写出的体族 -/
  body : FamilyG c
  /-- 时间界 -/
  timeBounded : c.TimeBounded
  /-- 写入器条件：停机磁带逐位是 `encodeExplicit` -/
  writes : ExplicitWriter c body

namespace UniformExplicitFamily

/-- 见证对应的编译族（`post` 后处理门 ++ 写入的体族）。 -/
def compiledFamily (U : UniformExplicitFamily) : FamilyG U.c :=
  postFamily U.c U.body

/-- 每个 `m` 的体族长度由时间界控制（无需额外 size 假设）：
`|body m| ≤ timePoly m`。 -/
lemma body_length_le (U : UniformExplicitFamily) (m : ℕ) :
    (U.body m).length ≤ U.c.timePoly m := by
  have htape : (tapeBits U.c.T U.c.e
      (runStepsFn U.c.T (cStart U.c.T U.c.e (compilerInput m)) (U.c.timePoly m))).length =
      (encodeExplicit (m + U.c.anc m) (U.body m)).length := by
    rw [U.writes m]
  have hhead : (tapeBits U.c.T U.c.e
      (runStepsFn U.c.T (cStart U.c.T U.c.e (compilerInput m)) (U.c.timePoly m))).length
      ≤ U.c.timePoly m := by
    rw [tapeBits_length]
    exact head_runStepsFn_le U.c.T U.c.e (compilerInput m) (U.c.timePoly m)
  have hlen : (encodeExplicit (m + U.c.anc m) (U.body m)).length =
      3 + blockWidth (m + U.c.anc m) * (U.body m).length :=
    encodeExplicit_length (m + U.c.anc m) (U.body m)
  have hW : 0 < blockWidth (m + U.c.anc m) := blockWidth_pos _
  have hmul : (U.body m).length ≤ blockWidth (m + U.c.anc m) * (U.body m).length :=
    Nat.le_mul_of_pos_left _ hW
  omega

/-- **显式写入器的多项式 size 界是时间界的推论**：
`|compiledFamily m| ≤ (|post| + timeCoeff) * (m+1)^timeDeg`。
因此 `UniformBQP` 不需要把 size 界作为独立字段。 -/
lemma compiledFamily_length_le (U : UniformExplicitFamily) (m : ℕ) :
    (U.compiledFamily m).length ≤
      (U.c.post.length + U.c.timeCoeff) * (m + 1) ^ U.c.timeDeg := by
  have hbody := U.body_length_le m
  have hpost : (postInstrs U.c m).length = U.c.post.length := by
    simp [postInstrs]
  have hlen : (U.compiledFamily m).length =
      (postInstrs U.c m).length + (U.body m).length := by
    simp [compiledFamily, postFamily]
  have hpow : 1 ≤ (m + 1) ^ U.c.timeDeg := by
    have hpos : 0 < (m + 1) ^ U.c.timeDeg := pow_pos (Nat.succ_pos m) _
    omega
  have hpost_le : U.c.post.length ≤ U.c.post.length * (m + 1) ^ U.c.timeDeg := by
    simpa using Nat.mul_le_mul_left U.c.post.length hpow
  have htime : U.c.timePoly m = U.c.timeCoeff * (m + 1) ^ U.c.timeDeg := rfl
  rw [hlen, hpost, htime] at *
  calc
    U.c.post.length + (U.body m).length
        ≤ U.c.post.length + U.c.timeCoeff * (m + 1) ^ U.c.timeDeg :=
          Nat.add_le_add_left hbody _
    _ ≤ U.c.post.length * (m + 1) ^ U.c.timeDeg +
          U.c.timeCoeff * (m + 1) ^ U.c.timeDeg :=
          Nat.add_le_add_right hpost_le _
    _ = (U.c.post.length + U.c.timeCoeff) * (m + 1) ^ U.c.timeDeg := by
          rw [Nat.add_mul]

end UniformExplicitFamily

/-- **均匀显式 BQP 类**：存在一个显式写入器见证，其编译族在符号对齐域上给出
2/3–1/3 gap。即“TM 写显式码（+ 固定 `post`）的多项式均匀电路族”对应的类。 -/
def UniformBQP (L : Set (List F4)) : Prop :=
  ∃ U : UniformExplicitFamily,
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℝ) ≤ bornAcceptGen U.c U.compiledFamily w) ∧
      (¬ L w → bornAcceptGen U.c U.compiledFamily w ≤ (1 / 3 : ℝ))

/-- **显式写入器子类**：`BQP_atm_gen` 中由真正写出 `encodeExplicit` 的 `.explicit` 码见证的
语言。写法与 `BQP_atm_gen` 平行：`c, body`、`fmt = .explicit`、`PCompilesG c (postFamily c body)`、
强写入器 `ExplicitWriter c body`、size 界与对齐域 gap。
（size 界实际由时间界推出，见 `UniformExplicitFamily.compiledFamily_length_le`；
保留它只为与 `BQP_atm_gen` 的写法对齐。） -/
def BQP_atm_gen_explicit (L : Set (List F4)) : Prop :=
  ∃ (c : CompilerCodeG) (body : FamilyG c),
    c.fmt = .explicit ∧ PCompilesG c (postFamily c body) ∧ ExplicitWriter c body ∧
    (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
      (postFamily c body m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℝ) ≤ bornAcceptGen c (postFamily c body) w) ∧
      (¬ L w → bornAcceptGen c (postFamily c body) w ≤ (1 / 3 : ℝ))

/-- **`BQP_atm_gen` 的自然格式限制**：只要求编译码 `fmt = .explicit`，因此允许
`decodeGen` 退化到 `decodeBitsA` 回退分支（例如 `orCodeG`）。它包含
`BQP_atm_gen_explicit`，但不声称二者相等。 -/
def BQP_atm_gen_fmt_explicit (L : Set (List F4)) : Prop :=
  ∃ (c : CompilerCodeG) (F : FamilyG c),
    c.fmt = .explicit ∧ PCompilesG c F ∧
    (∃ sizeDeg sizeCoeff : ℕ, ∀ m : ℕ,
      (F m).length ≤ sizeCoeff * (m + 1) ^ sizeDeg) ∧
    ∀ w : List F4, IsSymbolAligned w →
      (L w → (2 / 3 : ℝ) ≤ bornAcceptGen c F w) ∧
      (¬ L w → bornAcceptGen c F w ≤ (1 / 3 : ℝ))

/-- 见证给出的族确实被 `PCompilesG` 编译。 -/
lemma uniformExplicitFamily_compiles (U : UniformExplicitFamily) :
    PCompilesG U.c U.compiledFamily := by
  refine ⟨U.timeBounded, ?_⟩
  funext m
  exact (compiledFamilyG_eq_postInstrs_append_of_explicitWriter U.c U.fmtExplicit
    U.body U.writes m).symm

/-- **显式写入器与 `BQP_atm_gen_explicit` 的精确刻画**：
`UniformBQP L ↔ BQP_atm_gen_explicit L`。 -/
theorem uniform_iff_explicit_gen {L : Set (List F4)} :
    UniformBQP L ↔ BQP_atm_gen_explicit L := by
  constructor
  · rintro ⟨U, hgap⟩
    refine ⟨U.c, U.body, U.fmtExplicit, uniformExplicitFamily_compiles U, U.writes,
      ⟨U.c.timeDeg, U.c.post.length + U.c.timeCoeff, U.compiledFamily_length_le⟩, ?_⟩
    simpa [UniformExplicitFamily.compiledFamily] using hgap
  · rintro ⟨c, body, hfmt, hcomp, hw, _hsize, hgap⟩
    let U : UniformExplicitFamily :=
      { c := c, fmtExplicit := hfmt, body := body, timeBounded := hcomp.1, writes := hw }
    refine ⟨U, ?_⟩
    simpa [U, UniformExplicitFamily.compiledFamily] using hgap

/-- **显式写入器子类包含于 `BQP_atm_gen`**：直接取 `F = postFamily c body`。 -/
theorem BQP_atm_gen_explicit_subset_gen {L : Set (List F4)}
    (hL : BQP_atm_gen_explicit L) : BQP_atm_gen L := by
  obtain ⟨c, body, _hfmt, hcomp, _hw, hsize, hgap⟩ := hL
  exact ⟨c, postFamily c body, hcomp, hsize, hgap⟩

/-- **`UniformBQP L → BQP_atm_gen L`**。 -/
theorem UniformBQP_subset_BQP_atm_gen {L : Set (List F4)} (hL : UniformBQP L) :
    BQP_atm_gen L :=
  BQP_atm_gen_explicit_subset_gen (uniform_iff_explicit_gen.mp hL)

/-- 自然格式限制包含于 `BQP_atm_gen`。 -/
theorem BQP_atm_gen_fmt_explicit_subset_gen {L : Set (List F4)}
    (hL : BQP_atm_gen_fmt_explicit L) : BQP_atm_gen L := by
  obtain ⟨c, F, _hfmt, hcomp, hsize, hgap⟩ := hL
  exact ⟨c, F, hcomp, hsize, hgap⟩

/-- 显式写入器子类包含于自然格式限制（丢弃写入器条件）。 -/
theorem BQP_atm_gen_explicit_subset_fmt_explicit {L : Set (List F4)}
    (hL : BQP_atm_gen_explicit L) : BQP_atm_gen_fmt_explicit L := by
  obtain ⟨c, body, hfmt, hcomp, _hw, hsize, hgap⟩ := hL
  exact ⟨c, postFamily c body, hfmt, hcomp, hsize, hgap⟩

/-- `UniformBQP` 包含于 `BQP_atm_gen` 的自然 `fmt = .explicit` 限制。 -/
theorem UniformBQP_subset_BQP_atm_gen_fmt_explicit {L : Set (List F4)}
    (hL : UniformBQP L) : BQP_atm_gen_fmt_explicit L :=
  BQP_atm_gen_explicit_subset_fmt_explicit (uniform_iff_explicit_gen.mp hL)

/-- **非退化性**：`UniformBQP` 不是 top（由 `BQP_atm_gen_ne_top` 与子集关系）。 -/
theorem UniformBQP_ne_top : ∃ L : Set (List F4), ¬ UniformBQP L := by
  obtain ⟨L, hL⟩ := BQP_atm_gen_ne_top
  exact ⟨L, fun hU => hL (UniformBQP_subset_BQP_atm_gen hU)⟩

theorem UniformBQP_neq_univ : UniformBQP ≠ Set.univ := by
  intro h
  obtain ⟨L, hL⟩ := UniformBQP_ne_top
  exact hL (by rw [h]; exact Set.mem_univ L)

/-- 显式写入器子类也不是 top（经 `uniform_iff_explicit_gen`）。 -/
theorem BQP_atm_gen_explicit_ne_top : ∃ L : Set (List F4), ¬ BQP_atm_gen_explicit L := by
  obtain ⟨L, hL⟩ := UniformBQP_ne_top
  exact ⟨L, fun hE => hL (uniform_iff_explicit_gen.mpr hE)⟩

/-! ## 第 3 级：具体显式写入器与条件形式 -/

/-! ### 空电路族的显式写入器（一个具体 TM） -/

/-- 空电路族写入器的字母：`false`、`true`、终止符。 -/
def ewSymFalse : Fin 3 := ⟨0, by decide⟩
def ewSymTrue : Fin 3 := ⟨1, by decide⟩
def ewSymEnd : Fin 3 := ⟨2, by decide⟩

/-- 状态：`0` 写第 0 格，`1` 右移到第 1 格，`2` 右移到第 2 格，`3` 停机。 -/
def ewQ0 : Fin 4 := ⟨0, by decide⟩
def ewQ1 : Fin 4 := ⟨1, by decide⟩
def ewQ2 : Fin 4 := ⟨2, by decide⟩
def ewQHalt : Fin 4 := ⟨3, by decide⟩

/-- **空电路族的写入器 TM**：把第 0 格写成 `true`，随后右移两格到第 3 格停机。
磁带头下 3 位恰为 `100`（显式码头），与输入长度 `m` 无关。 -/
def emptyWriterTM : ClassicalLocTM where
  k := 3
  m := 4
  hk := by decide
  hm := by decide
  delta := fun q a =>
    if q.val = 0 then some (ewSymTrue, Move.right, ewQ1)
    else if q.val = 1 then some (a, Move.right, ewQ2)
    else if q.val = 2 then some (a, Move.right, ewQHalt)
    else none
  q0 := ewQ0

def emptyWriterInit : CInit emptyWriterTM where
  bitFalse := ewSymFalse
  bitTrue := ewSymTrue
  endSym := ewSymEnd
  hFT := by decide
  hFE := by decide
  hTE := by decide

lemma emptyWriterTM_delta_q0 (a : Fin 3) :
    emptyWriterTM.delta ewQ0 a = some (ewSymTrue, Move.right, ewQ1) := by
  unfold emptyWriterTM
  simp [ewQ0, ewQ1, ewQ2, ewQHalt]

lemma emptyWriterTM_delta_q1 (a : Fin 3) :
    emptyWriterTM.delta ewQ1 a = some (a, Move.right, ewQ2) := by
  unfold emptyWriterTM
  simp [ewQ0, ewQ1, ewQ2, ewQHalt]

lemma emptyWriterTM_delta_q2 (a : Fin 3) :
    emptyWriterTM.delta ewQ2 a = some (a, Move.right, ewQHalt) := by
  unfold emptyWriterTM
  simp [ewQ0, ewQ1, ewQ2, ewQHalt]

lemma emptyWriterTM_delta_halt (a : Fin 3) :
    emptyWriterTM.delta ewQHalt a = none := by
  unfold emptyWriterTM
  simp [ewQ0, ewQ1, ewQ2, ewQHalt]

/-- 任意 `delta` 一步的 `cStepFn` 展开。 -/
lemma cStepFn_eq_of_delta_uniform {T : ClassicalLocTM} {c : Cfg T} {sym : Fin T.k}
    {mv : Move} {next : Fin T.m}
    (h : T.delta c.2.2 (c.1 c.2.1) = some (sym, mv, next)) :
    cStepFn T c = (Function.update c.1 c.2.1 sym, moveHead mv c.2.1, next) := by
  unfold cStepFn
  rw [h]
  rfl

/-- 空电路族写入器停机前的带：位置 0 已写 `true`，其余保持初态。 -/
def emptyWriterTape (m : ℕ) : ℕ → Fin 3 :=
  Function.update (cEncode emptyWriterTM emptyWriterInit (compilerInput m)) 0 ewSymTrue

lemma emptyWriter_step0 (m : ℕ) :
    cStepFn emptyWriterTM (cStart emptyWriterTM emptyWriterInit (compilerInput m)) =
      (emptyWriterTape m, 1, ewQ1) := by
  unfold cStart
  rw [cStepFn_eq_of_delta_uniform (emptyWriterTM_delta_q0 _)]
  rfl

lemma emptyWriter_step1 (m : ℕ) :
    cStepFn emptyWriterTM (emptyWriterTape m, 1, ewQ1) =
      (emptyWriterTape m, 2, ewQ2) := by
  rw [cStepFn_eq_of_delta_uniform (emptyWriterTM_delta_q1 (emptyWriterTape m 1))]
  rw [Function.update_eq_self]
  rfl

lemma emptyWriter_step2 (m : ℕ) :
    cStepFn emptyWriterTM (emptyWriterTape m, 2, ewQ2) =
      (emptyWriterTape m, 3, ewQHalt) := by
  rw [cStepFn_eq_of_delta_uniform (emptyWriterTM_delta_q2 (emptyWriterTape m 2))]
  rw [Function.update_eq_self]
  rfl

/-- 三步 `runStepsFn` 展开为三次 `cStepFn`。 -/
lemma runStepsFn_three (T : ClassicalLocTM) (c : Cfg T) :
    runStepsFn T c 3 = cStepFn T (cStepFn T (cStepFn T c)) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, runStepsFn_succ,
    show (2 : ℕ) = 1 + 1 by rfl, runStepsFn_succ,
    show (1 : ℕ) = 0 + 1 by rfl, runStepsFn_succ]
  rfl

lemma emptyWriter_run3 (m : ℕ) :
    runStepsFn emptyWriterTM (cStart emptyWriterTM emptyWriterInit (compilerInput m)) 3 =
      (emptyWriterTape m, 3, ewQHalt) := by
  rw [runStepsFn_three]
  calc
    cStepFn emptyWriterTM (cStepFn emptyWriterTM
        (cStepFn emptyWriterTM (cStart emptyWriterTM emptyWriterInit (compilerInput m)))) =
        cStepFn emptyWriterTM (cStepFn emptyWriterTM (emptyWriterTape m, 1, ewQ1)) := by
          rw [emptyWriter_step0 m]
          rfl
    _ = cStepFn emptyWriterTM (emptyWriterTape m, 2, ewQ2) := by
          rw [emptyWriter_step1 m]
          rfl
    _ = (emptyWriterTape m, 3, ewQHalt) := emptyWriter_step2 m

lemma emptyWriter_halts (m : ℕ) :
    CHalting emptyWriterTM (emptyWriterTape m, 3, ewQHalt) := by
  unfold CHalting
  exact emptyWriterTM_delta_halt (emptyWriterTape m 3)

lemma emptyWriter_halts_at3 (m : ℕ) :
    CHalting emptyWriterTM
      (runStepsFn emptyWriterTM (cStart emptyWriterTM emptyWriterInit (compilerInput m)) 3) := by
  rw [emptyWriter_run3 m]
  exact emptyWriter_halts m

/-- 停机时刻 `N` 蕴含任意 run 长度 `≤ N`。 -/
lemma cRunSteps_le_of_halting_at_uniform {T : ClassicalLocTM} :
    ∀ (c : Cfg T) (k : ℕ) (c' : Cfg T) (N : ℕ),
      CHalting T (runStepsFn T c N) → CRunSteps T c k c' → k ≤ N := by
  intro c k
  induction k generalizing c with
  | zero => intro c' N _hh _hrun; omega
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
          have h := ih c1 c' N' hhalt' hrest
          omega

lemma timeBoundedFrom_of_halting_at_uniform {T : ClassicalLocTM} {c : Cfg T}
    {N T' : ℕ} (hN : N ≤ T') (hhalt : CHalting T (runStepsFn T c N)) :
    CTimeBoundedFrom T c T' := by
  intro c' k hrun
  have hle := cRunSteps_le_of_halting_at_uniform c k c' N hhalt hrun
  omega

lemma emptyWriter_timeBoundedFrom (m : ℕ) :
    CTimeBoundedFrom emptyWriterTM
      (cStart emptyWriterTM emptyWriterInit (compilerInput m)) 3 :=
  timeBoundedFrom_of_halting_at_uniform (le_refl 3) (emptyWriter_halts_at3 m)

/-! ### 停机带的位串恰为 `100` -/

/-- `cEncode` 在输入 `false^m` 上的逐格取值：只有 `bitFalse` 与终止符，绝无 `bitTrue`。 -/
lemma cEncode_compilerInput_apply (T : ClassicalLocTM) (e : CInit T) (m n : ℕ) :
    cEncode T e (compilerInput m) n =
      if n < m then e.bitFalse else if n = m then e.endSym else e.bitFalse := by
  unfold cEncode
  have hlen : (compilerInput m).length = m := by simp [compilerInput]
  by_cases h : n < m
  · have h' : n < (compilerInput m).length := by rw [hlen]; exact h
    rw [dif_pos h']
    have hget : (compilerInput m).get ⟨n, h'⟩ = false := by
      simp [compilerInput]
    rw [hget]
    simp [h]
  · have h' : ¬ n < (compilerInput m).length := by rw [hlen]; exact h
    rw [dif_neg h']
    by_cases h2 : n = m
    · have h2' : n = (compilerInput m).length := by rw [hlen]; exact h2
      rw [if_pos h2']
      simp [h, h2]
    · have h2' : n ≠ (compilerInput m).length := by rw [hlen]; exact h2
      rw [if_neg h2']
      simp [h, h2]

lemma cEncode_compilerInput_ne_bitTrue (T : ClassicalLocTM) (e : CInit T) (m n : ℕ) :
    cEncode T e (compilerInput m) n ≠ e.bitTrue := by
  rw [cEncode_compilerInput_apply]
  by_cases h : n < m
  · simp [h, e.hFT]
  · by_cases h2 : n = m
    · simp [h, h2, Ne.symm e.hTE]
    · simp [h, h2, e.hFT]

lemma tapeBits_emptyWriterTape (m : ℕ) :
    tapeBits emptyWriterTM emptyWriterInit (emptyWriterTape m, 3, ewQHalt) =
      [true, false, false] := by
  have h0 : decide ((emptyWriterTape m) 0 = emptyWriterInit.bitTrue) = true := by
    simp [emptyWriterTape, Function.update, emptyWriterInit]
  have h1 : decide ((emptyWriterTape m) 1 = emptyWriterInit.bitTrue) = false := by
    have hne : (emptyWriterTape m) 1 ≠ emptyWriterInit.bitTrue := by
      unfold emptyWriterTape
      rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
      exact cEncode_compilerInput_ne_bitTrue emptyWriterTM emptyWriterInit m 1
    simp [hne]
  have h2 : decide ((emptyWriterTape m) 2 = emptyWriterInit.bitTrue) = false := by
    have hne : (emptyWriterTape m) 2 ≠ emptyWriterInit.bitTrue := by
      unfold emptyWriterTape
      rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 0)]
      exact cEncode_compilerInput_ne_bitTrue emptyWriterTM emptyWriterInit m 2
    simp [hne]
  unfold tapeBits
  change (List.range 3).map
      (fun i => decide ((emptyWriterTape m) i = emptyWriterInit.bitTrue)) =
    [true, false, false]
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp [h0, h1, h2]

lemma tapeBits_emptyWriter_run3 (m : ℕ) :
    tapeBits emptyWriterTM emptyWriterInit
      (runStepsFn emptyWriterTM (cStart emptyWriterTM emptyWriterInit (compilerInput m)) 3) =
      [true, false, false] := by
  rw [emptyWriter_run3 m]
  exact tapeBits_emptyWriterTape m

/-! ### 空电路族编译码与 `UniformBQP` 的非空性 -/

/-- 空电路族的显式编译码：`T = emptyWriterTM`、`e = emptyWriterInit`、`timePoly m = 3`、
`anc m = 0`、`fmt = .explicit`、无后处理门。 -/
def emptyCodeG : CompilerCodeG where
  T := emptyWriterTM
  e := emptyWriterInit
  timeDeg := 0
  timeCoeff := 3
  ancDeg := 0
  ancCoeff := 0
  fmt := .explicit
  post := []

/-- 空电路族：每个 `m` 写零条指令。 -/
def emptyBody : FamilyG emptyCodeG := fun _ => []

lemma emptyCodeG_timePoly (m : ℕ) : emptyCodeG.timePoly m = 3 := by
  unfold CompilerCodeG.timePoly
  change 3 * (m + 1) ^ 0 = 3
  simp

lemma emptyCodeG_anc (m : ℕ) : emptyCodeG.anc m = 0 := by
  unfold CompilerCodeG.anc
  change 0 * (m + 1) ^ 0 = 0
  simp

lemma encodeExplicit_nil (nq : ℕ) :
    encodeExplicit nq ([] : List (InstrA (nq + 1))) = explicitHeader := by
  simp [encodeExplicit, encodeBlocks]

/-- **具体显式写入器**：空电路族的停机磁带恰为 `100 = encodeExplicit m []`。 -/
theorem emptyCodeG_explicitWriter : ExplicitWriter emptyCodeG emptyBody := by
  intro m
  change tapeBits emptyWriterTM emptyWriterInit
      (runStepsFn emptyWriterTM (cStart emptyWriterTM emptyWriterInit (compilerInput m))
        (emptyCodeG.timePoly m)) =
    encodeExplicit (m + emptyCodeG.anc m)
      ([] : List (InstrA (m + emptyCodeG.anc m + 1)))
  rw [emptyCodeG_anc m, emptyCodeG_timePoly m]
  rw [encodeExplicit_nil (m + 0)]
  rw [tapeBits_emptyWriter_run3 m]
  rfl

/-- 空电路族写入器的时间界：`timePoly m = 3`，机器恰在 3 步停机。 -/
theorem emptyCodeG_timeBounded : emptyCodeG.TimeBounded := by
  intro m
  change CTimeBoundedFrom emptyWriterTM
    (cStart emptyWriterTM emptyWriterInit (compilerInput m)) (emptyCodeG.timePoly m)
  rw [emptyCodeG_timePoly m]
  exact emptyWriter_timeBoundedFrom m

/-- 空电路族见证。 -/
def emptyU : UniformExplicitFamily where
  c := emptyCodeG
  fmtExplicit := rfl
  body := emptyBody
  timeBounded := emptyCodeG_timeBounded
  writes := emptyCodeG_explicitWriter

lemma emptyU_compiledFamily (m : ℕ) : emptyU.compiledFamily m = [] := by
  change postFamily emptyCodeG emptyBody m = []
  unfold postFamily postInstrs
  rfl

lemma bornAccept_emptyU (w : List F4) :
    bornAcceptGen emptyU.c emptyU.compiledFamily w = 0 := by
  unfold bornAcceptGen
  rw [emptyU_compiledFamily (2 * w.length)]
  exact bornAcceptA_nil w 0

/-- **`UniformBQP` 非空**：空语言属于 `UniformBQP`。 -/
theorem UniformBQP_empty : UniformBQP (∅ : Set (List F4)) := by
  refine ⟨emptyU, fun w _hal => ?_⟩
  constructor
  · intro h
    exact ((Set.mem_empty_iff_false w).mp h).elim
  · intro _hnot
    rw [bornAccept_emptyU w]
    norm_num

/-- 带输出位 `X` 后处理的空电路码。 -/
def emptyXCodeG : CompilerCodeG := { emptyCodeG with post := [QGate.X] }

/-- `emptyXCodeG` 的体族仍为空。 -/
def emptyXBody : FamilyG emptyXCodeG := fun _ => []

theorem emptyXCodeG_explicitWriter : ExplicitWriter emptyXCodeG emptyXBody :=
  emptyCodeG_explicitWriter

theorem emptyXCodeG_timeBounded : emptyXCodeG.TimeBounded :=
  emptyCodeG_timeBounded

lemma emptyXCodeG_anc (m : ℕ) : emptyXCodeG.anc m = 0 := by
  change emptyCodeG.anc m = 0
  exact emptyCodeG_anc m

/-- 带 `X` 后处理的编译族恰为单条 `xInstrAt m`。 -/
lemma emptyXCodeG_compiledFamily (m : ℕ) :
    postFamily emptyXCodeG emptyXBody m = [xInstrAt m] := by
  unfold postFamily postInstrs emptyXBody emptyXCodeG
  rfl

/-- 带 `X` 后处理的见证。 -/
def emptyXU : UniformExplicitFamily where
  c := emptyXCodeG
  fmtExplicit := rfl
  body := emptyXBody
  timeBounded := emptyXCodeG_timeBounded
  writes := emptyXCodeG_explicitWriter

lemma emptyXU_compiledFamily (m : ℕ) : emptyXU.compiledFamily m = [xInstrAt m] := by
  change postFamily emptyXCodeG emptyXBody m = [xInstrAt m]
  exact emptyXCodeG_compiledFamily m

lemma bornAccept_emptyXU (w : List F4) :
    bornAcceptGen emptyXU.c emptyXU.compiledFamily w = 1 := by
  unfold bornAcceptGen
  rw [emptyXU_compiledFamily (2 * w.length)]
  simp only [emptyXU, emptyXCodeG, emptyCodeG, CompilerCodeG.anc]
  exact bornAcceptA_xInstr w 0

/-- **`UniformBQP` 含全集**：输出位加 `X` 的空电路族接受所有对齐输入。 -/
theorem UniformBQP_univ : UniformBQP (Set.univ : Set (List F4)) := by
  refine ⟨emptyXU, fun w _hal => ?_⟩
  constructor
  · intro _hL
    rw [bornAccept_emptyXU w]
    norm_num
  · intro hnot
    exact absurd trivial hnot

/-- `UniformBQP` 非空（空语言）。 -/
theorem UniformBQP_nonempty : ∃ L : Set (List F4), UniformBQP L :=
  ⟨∅, UniformBQP_empty⟩

/-- 显式写入器子类也非空。 -/
theorem BQP_atm_gen_explicit_empty : BQP_atm_gen_explicit (∅ : Set (List F4)) :=
  uniform_iff_explicit_gen.mp UniformBQP_empty

theorem BQP_atm_gen_explicit_univ : BQP_atm_gen_explicit (Set.univ : Set (List F4)) :=
  uniform_iff_explicit_gen.mp UniformBQP_univ

/-! ### 自然 `fmt = .explicit` 限制与写入器子类的区别：OR 回退见证 -/

/-- **OR 见证属于自然 `fmt = .explicit` 限制**：`orCodeG` 是 `.explicit` 码，但其磁带
`orCode m` 不以 `100` 开头，`decodeGen` 退化到 `decodeBitsA`。这解释了为何
`BQP_atm_gen_fmt_explicit` 比 `BQP_atm_gen_explicit` 宽；本文件不声称 `ContainsImTrueAligned`
属于后者（那需要 OR 族的显式写入器）。 -/
theorem containsImTrueAligned_in_BQP_atm_gen_fmt_explicit :
    BQP_atm_gen_fmt_explicit Mp.QChoice.ContainsImTrueAligned := by
  refine ⟨orCodeG, orFamily, rfl, orFamily_compilesG, ?_, ?_⟩
  · refine ⟨1, 4, fun m => ?_⟩
    rw [pow_one]
    exact orFamily_length_le m
  · intro w hal
    have hprob : bornAcceptGen orCodeG orFamily w =
        bornAcceptA w (orAnc (2 * w.length)) (orFamily (2 * w.length)) := by
      unfold bornAcceptGen
      rfl
    rw [hprob, bornAcceptA_orFamily_aligned w hal]
    constructor
    · intro hL
      rw [if_pos hL]
      norm_num
    · intro hnot
      rw [if_neg hnot]
      norm_num

/-! ### 条件形式：parity 族 -/

/-- 对任意 `CompilerCodeG` 的辅助位函数 `anc`，广义 parity 族：对每个输入位 `i < m`
做 `CNOT(i, top)`。`anc = 0` 时就是 `QC.BQPAtmGen.parityFamily`。 -/
def parityFamilyOf (anc : ℕ → ℕ) (m : ℕ) : List (InstrA (m + anc m + 1)) :=
  (List.finRange m).map
    (fun i : Fin m =>
      InstrA.gate .CNOT ⟨i.val, by have := i.isLt; omega⟩ (topPos (m + anc m))
        (topPos (m + anc m)))

lemma parityFamilyOf_zero : parityFamilyOf (fun _ => 0) = parityFamily := by
  funext m
  simp [parityFamilyOf, parityFamily]

/-- **条件形式（parity）**：若某个 `.explicit` 码的写入器写出广义 parity 族，
则它被 `PCompilesG` 编译（编译族为 `post ++ parity`）。 -/
theorem PCompilesG_parity_of_explicitWriter
    (c : CompilerCodeG) (hc : c.fmt = .explicit)
    (h : c.TimeBounded ∧ ExplicitWriter c (parityFamilyOf c.anc)) :
    PCompilesG c (postFamily c (parityFamilyOf c.anc)) :=
  PCompilesG_of_explicitWriter c hc _ h

/-- 条件形式的无后处理版本：`c.post = []` 时直接得到 `PCompilesG c (parityFamilyOf c.anc)`。 -/
theorem PCompilesG_parity_of_explicitWriter_nil
    (c : CompilerCodeG) (hc : c.fmt = .explicit) (hpost : c.post = [])
    (h : c.TimeBounded ∧ ExplicitWriter c (parityFamilyOf c.anc)) :
    PCompilesG c (parityFamilyOf c.anc) :=
  PCompilesG_of_explicitWriter_nil c hc _ hpost h

/-! ## 第 4 级：文档、结果清单与诚实边界

### 0. 命名与文件

* 本文件只新建 `QC/BQPAtmUniform.lean`（未改 `lakefile.toml`、`QC.lean`、`Main.lean`，未 commit），
  namespace `QC.BQPAtmUniform`。
* 全文无 `sorry`/`admit`/自造 axiom/`native_decide`；文末 `#print axioms` 覆盖主要结果。

### 1. 第 1 级（写入器接口，全部机检）

* `postInstrs c m`、`postFamily c F`：显式处理 `compiledFamilyG` 的 `post` 语义
  （`post` 门作用在输出位 `topPos (m+anc m)`，编译族 = `post ++ body`）。
* `ExplicitWriterOf T e timeDeg timeCoeff ancDeg ancCoeff post F`：任务建议的原始参数形式；
  `ExplicitWriter c F` 是同一条件按 `CompilerCodeG` 打包；`explicitWriter_iff_explicitWriterOf`
  证二者定义等价。
* `compiledFamilyG_eq_postInstrs_append_of_explicitWriter`：
  `.explicit` 码 + 写入器 ⇒ `compiledFamilyG c m = postInstrs c m ++ F m`。
* `PCompilesG_of_explicitWriter`：
  `.explicit` 码 + 时间界 + 写入器 ⇒ `PCompilesG c (postFamily c F)`；
  `PCompilesG_of_explicitWriter_nil` 在 `c.post = []` 时直接给 `PCompilesG c F`。
* `DecodedWriter c F`（弱条件：`decodeGen` 还原出 `F`）、
  `PCompilesG_iff_decodedWriter`（对 `.explicit` 码的无条件精确 `↔`）、
  `PCompilesG_iff_explicitWriter`（在 `ExplicitTapeOnly c` 下、
  `PCompilesG c F ↔ TimeBounded ∧ ∃ body, ExplicitWriter c body ∧ F = postFamily c body`）、
  `PCompilesG_iff_explicitWriter_nil`（`post = []` + `ExplicitTapeOnly` 下字面强 `↔`
  `PCompilesG c F ↔ TimeBounded ∧ ExplicitWriter c F`）。
* `orCodeG_not_explicitWriter`、`not_PCompilesG_iff_explicitWriter`、`not_ExplicitTapeOnly_orCodeG`：
  机检反例说明**无条件的字面强 `↔` 为假**：`orCodeG` 是 `fmt = .explicit` 且
  `PCompilesG orCodeG orFamily`，但磁带为 `orCode 0`（以 `11` 开头）而非 `encodeExplicit`。

### 2. 第 2 级（均匀族刻画，全部机检）

* `UniformExplicitFamily`：`c : CompilerCodeG`、`fmtExplicit : c.fmt = .explicit`、
  `body : FamilyG c`、`timeBounded : c.TimeBounded`、`writes : ExplicitWriter c body`；
  `compiledFamily := postFamily c body`。
* `UniformExplicitFamily.body_length_le`：`|body m| ≤ timePoly m`（由时间界推出）；
  `UniformExplicitFamily.compiledFamily_length_le`：
  `|compiledFamily m| ≤ (|post| + timeCoeff)*(m+1)^timeDeg`。
  **因此“多项式 size 界”不是额外假设，而是时间界的推论**；`UniformBQP` 定义中不需要它。
* `UniformBQP L`：存在 `U : UniformExplicitFamily`，其 `compiledFamily` 在 `IsSymbolAligned`
  域上满足 2/3–1/3 gap。
* `BQP_atm_gen_explicit L`：显式写入器子类，写法与 `BQP_atm_gen` 平行：
  `c, body`、`fmt = .explicit`、`PCompilesG c (postFamily c body)`、
  `ExplicitWriter c body`、`size` 界与 gap；其成员恰可打包为 `UniformExplicitFamily`。
* `BQP_atm_gen_fmt_explicit L`：`BQP_atm_gen` 的自然 `fmt = .explicit` 限制
  （`PCompilesG` + `size` + gap；允许 `decodeBitsA` 回退）。
* `uniform_iff_explicit_gen : UniformBQP L ↔ BQP_atm_gen_explicit L`。
* `BQP_atm_gen_explicit_subset_gen`、`UniformBQP_subset_BQP_atm_gen`、
  `BQP_atm_gen_fmt_explicit_subset_gen`、`BQP_atm_gen_explicit_subset_fmt_explicit`、
  `UniformBQP_subset_BQP_atm_gen_fmt_explicit`。
* `UniformBQP_ne_top`、`UniformBQP_neq_univ`、`BQP_atm_gen_explicit_ne_top`。
* `UniformBQP_empty`、`UniformBQP_univ`、`UniformBQP_nonempty`、
  `BQP_atm_gen_explicit_empty`、`BQP_atm_gen_explicit_univ`（具体写入器见证）。
* `containsImTrueAligned_in_BQP_atm_gen_fmt_explicit`：α-见证属于自然 `fmt = .explicit`
  限制（经 `orCodeG` 的回退分支）；这不声称它属于写入器子类 `BQP_atm_gen_explicit`。

### 3. 第 3 级（具体写入器：已做部分 / 未做部分）

* **已做（空电路族）**：`emptyWriterTM`（4 状态、3 字母）把第 0 格写成 `true`、
  右移两格到第 3 格停机；机检 `emptyWriter_run3`、`emptyWriter_halts`、
  `tapeBits_emptyWriter_run3 : tapeBits = [true,false,false]`。
  `emptyCodeG`（`timeDeg=0, timeCoeff=3, anc=0, fmt=.explicit, post=[]`）满足
  `emptyCodeG_timeBounded` 与 `emptyCodeG_explicitWriter : ExplicitWriter emptyCodeG emptyBody`
  （即停机磁带恰为 `encodeExplicit m [] = 100`）。
  由此得 `UniformBQP_empty`、`UniformBQP_univ`；后者用 `emptyXCodeG`（`post=[X]`）和
  `emptyXCodeG_compiledFamily`、`bornAcceptA_xInstr`。
* **已做（条件形式）**：`parityFamilyOf anc`（广义 parity 族；`anc=0` 时
  `parityFamilyOf_zero : parityFamilyOf (fun _ => 0) = parityFamily`）；
  `PCompilesG_parity_of_explicitWriter` 与 `PCompilesG_parity_of_explicitWriter_nil`：
  **若**某 `.explicit` 码的写入器写出 parity 族，**则**它被 `PCompilesG` 编译。
* **未做（如实报告）**：**没有**为 `parityFamily` 或 `orFamily` 构造实际写出
  `encodeExplicit` 的 TM。需要从输入 `false^m` 计算 `w = posWidth (m+anc m)`、
  位置二进制与块边界；这是与 `orTM`/`parityTM` 同量级或更大的显式状态机工程。
  因而 `reParity_in_BQP_atm_gen_explicit` / `containsImTrueAligned_in_BQP_atm_gen_explicit`
  **未证**；α-见证目前仍经 `orCodeG` 的回退分支进入 `BQP_atm_gen`
  （`containsImTrueAligned_in_BQP_atm_gen`）与自然 explicit 限制
  （`containsImTrueAligned_in_BQP_atm_gen_fmt_explicit`），**没有**走显式写入器分支。

### 4. 诚实边界（必读）

1. **没有通用 TM 模拟器/编译定理**：本文件给的是“TM 写显式码”的接口与类的刻画；
   **未**构造从任意 TM 程序（或任意门级均匀电路描述）到显式码的编译器，
   因而**不声称** `UniformBQP` 等于“所有多项式大小门级均匀电路族”对应的类。
   `uniform_iff_explicit_gen` 只是把 `UniformBQP` 识别为 `BQP_atm_gen` 的显式写入器子类。
2. **explicit 回退分支未消除**：`BQP_atm_gen_fmt_explicit` 严格按 `fmt = .explicit` 取限制，
   包含 `orCodeG` 这类走 `decodeBitsA` 回退的码；`BQP_atm_gen_explicit` 要求真正写出
   `encodeExplicit`。`BQP_atm_gen_fmt_explicit = BQP_atm_gen_explicit` **未证**；
   一般 `.explicit` 码的“回退消除 / structured→explicit 转码”未做。
   注意：`BQP_atm_gen_explicit` 是本文件定义的写入器子类（非自然格式限制），
   自然格式限制名为 `BQP_atm_gen_fmt_explicit`。
3. **字面强 `↔` 为假**：`PCompilesG c F ↔ TimeBounded c ∧ ExplicitWriter c F`
   对任意 `.explicit` 码不成立（`orCodeG` 反例，机检）。
   精确无条件版本是 `PCompilesG_iff_decodedWriter`；强写入器版本需 `ExplicitTapeOnly`
   （或 `post = []` 时的 `PCompilesG_iff_explicitWriter_nil`）。
4. **`post` 语义**：写入器只写体族；编译族前面有 `post` 门。因此
   `PCompilesG_of_explicitWriter` 的结论是 `PCompilesG c (postFamily c F)`，
   不是 `PCompilesG c F`；`post = []` 时二者一致。
5. **legacy/structured → explicit 的通用转码未做**：本文件未把旧 `.legacy`/`.structured`
   编译码转成显式写入器；`BQP_atm_wide ⊆ BQP_atm_gen` 的旧包含关系仍由
   `QC/BQPAtmGen.lean` 提供，与本文件无关。
6. **具体族**：仅空电路族有显式写入器（平凡、码恒为 `100`）。parity/or 的显式写入器
   未构造；`PCompilesG_parity_of_explicitWriter` 只是条件形式。
7. **Toffoli 为原语**：`QGateA.TOFFOLI` 未分解为 H/T/CNOT。
8. **Shor/P/BPP/放大/经典 `{0,1}*` 未做**：未接入 Shor；未证 P/BPP ⊆ BQP；
   未证误差放大；语言域是 `List F4`，无经典比特串桥接。
9. **gap 对齐域**：`UniformBQP` / `BQP_atm_gen_explicit` 的 2/3–1/3 gap 只在
   `IsSymbolAligned` 上断言；未构造对齐检查电路。
10. **size 界**：`UniformBQP` 定义中未单列 size 界；它由
    `UniformExplicitFamily.compiledFamily_length_le` 从时间界推出。
    `BQP_atm_gen_explicit` 保留 size 字段以贴合 `BQP_atm_gen` 的定义。
11. **`ExplicitTapeOnly` 的必要性**：`not_ExplicitTapeOnly_orCodeG` 表明它并非自动成立；
    但也不声称它是最弱条件（只是足以让强 `↔` 成立的一个自然假设）。
12. **非退化性**：`UniformBQP_ne_top` 由 `BQP_atm_gen_ne_top` + 子集得到，
    与 `QC/BQPAtmGen` 相同，是计数/对角化非退化，不涉及停机问题或显式分离语言。
-/

#print axioms compiledFamilyG_eq_postInstrs_append_of_explicitWriter
#print axioms PCompilesG_of_explicitWriter
#print axioms PCompilesG_of_explicitWriter_nil
#print axioms PCompilesG_iff_decodedWriter
#print axioms PCompilesG_iff_explicitWriter
#print axioms PCompilesG_iff_explicitWriter_nil
#print axioms orCodeG_not_explicitWriter
#print axioms not_PCompilesG_iff_explicitWriter
#print axioms not_ExplicitTapeOnly_orCodeG
#print axioms UniformExplicitFamily.compiledFamily_length_le
#print axioms uniform_iff_explicit_gen
#print axioms BQP_atm_gen_explicit_subset_gen
#print axioms UniformBQP_subset_BQP_atm_gen
#print axioms BQP_atm_gen_fmt_explicit_subset_gen
#print axioms BQP_atm_gen_explicit_subset_fmt_explicit
#print axioms UniformBQP_subset_BQP_atm_gen_fmt_explicit
#print axioms BQP_atm_gen_explicit_ne_top
#print axioms UniformBQP_ne_top
#print axioms emptyWriter_run3
#print axioms tapeBits_emptyWriter_run3
#print axioms emptyCodeG_explicitWriter
#print axioms emptyCodeG_timeBounded
#print axioms bornAccept_emptyU
#print axioms emptyXCodeG_compiledFamily
#print axioms bornAccept_emptyXU
#print axioms UniformBQP_empty
#print axioms UniformBQP_univ
#print axioms containsImTrueAligned_in_BQP_atm_gen_fmt_explicit
#print axioms parityFamilyOf_zero
#print axioms PCompilesG_parity_of_explicitWriter
#print axioms PCompilesG_parity_of_explicitWriter_nil

end

end QC.BQPAtmUniform
