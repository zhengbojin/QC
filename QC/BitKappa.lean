/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Decision
import QC.BitParam
import Mathlib.Order.Lattice.Nat

/-!
# QC：Boolean 层的 κ（`BitKappa`）——"每 bit 是长度 1 的参数"路线的钉死

本文件把"每 bit 是长度 1 的参数"这条路线在 **Boolean 层**精确化，并机检其边界：

* 证书验证器 `Verifier := List Bool → List Bool → Bool`（抽象，**不建模时间**）；
* `CertLen L k`：`L` 存在长度恰为 `k` 的证书验证器；
* `KappaBLe L k`：`CertLen L k` 的 `Prop` 形式别名（任务规范中的备选陈述形式）；
* `kappaB L := sInf {k | CertLen L k}`：Boolean 层的最小证书长度（κ_B）。

## 主结果（全部机检；无 `sorry`/`admit`/自造 `axiom`/`native_decide`）

**第 1 级（证书长度的基本性质）**

* `certLen_zero_iff`：`CertLen L 0 ↔ ∃ V, ∀ x, L x ↔ V x [] = true`
  （0 位证书 ⟺ 存在忽略证书的判定函数）；
* `certLen_mono`：`CertLen L k → k ≤ k' → CertLen L k'`（证书可填充，验证器只看前 `k` 位）；
* `certLen_zero_of_decidable`：若 `L` 可由函数 `f : List Bool → Bool` 判定，则 `CertLen L 0`
  （取 `V x _ := f x`）。

**第 2 级（核心等价）**

* `kappaB_zero_iff_decidable`：`CertLen L 0 ↔ ∃ f : List Bool → Bool, ∀ x, L x ↔ f x = true`；
* `kappaB_ge_one_iff_not_zero`：
  `¬ CertLen L 0 ↔ ∀ V, ∃ x, ¬(L x ↔ ∃ π, π.length = 0 ∧ V x π = true)`；
* `kappaB_zero_iff`、`kappaB_pos_iff`（`kappaB` 定义后）；
* `kappaB_eq_zero`：`kappaB L = 0`（见下面的塌缩）。

**第 2 级附（关键塌缩：`certLen_zero_universal`）**

`CertLen L 0` 对**任意** `L` 都成立：由命题的经典可判定性取
`V x _ := if L x then true else false`（或 `decide (L x)`）。于是

* `certLen_zero_universal : ∀ L, CertLen L 0`；
* `decidable_universal : ∀ L, ∃ f : List Bool → Bool, ∀ x, L x ↔ f x = true`；
* `certLen_universal` / `KappaBLe_universal`：`CertLen L k` 对一切 `L, k` 成立；
* `certLen_mono` 推出 `kappaB L = 0`（`kappaB_eq_zero`），`κ_B ≥ 1` **恒假**
  （`not_kappaB_pos`），且**不存在** `κ_B ≥ 1` 的语言（`no_language_kappaB_pos`）。

**即：不限制验证器的可计算性时，Boolean 层的 κ_B 塌缩为零，下界不可能有内容。**
这与 `QC.BitParam.bitparam_no_separation`（逐位读法的位参数计数塌缩）是同一现象在
"证书长度"层面的体现：计数/证书约定本身不能产生不对称。

**第 3 级（与 P 的衔接；时间界作为显式假设）**

* `IsPolyTimeComputable V p`：显式假设"`V` 可由某台 CBTM 在多项式时间 `p` 内计算"
  （内容见其文档注释；本文件不证明任何实例，也不建模时间）；
* `PolyVerifier`：验证器 + 显式多项式界 `CBTMPoly.IsPolynomial p` + 上述可计算性假设；
* `CertLenPoly L k`：带时间界的证书长度；`PolyDecidable L`：0 位证书 + 多项式时间
  验证器（即 P 的证书形式）；
* `certLenPoly_zero_iff_polyDecidable`：`CertLenPoly L 0 ↔ PolyDecidable L`；
* `certLenPoly_ge_one_iff_not_polyDecidable`：`¬ CertLenPoly L 0 ↔ ¬ PolyDecidable L`
  —— 这正是"加上时间界即 `L ∉ P`"的形式化形状；
* `exists_decider_of_decidesLang`、`decidable_of_P`、`certLen_zero_of_P`：
  `QC.Decision.InP_CBTM L → CertLen L 0`（从多项式时间判定器构造 0 位验证器）；
* `kappaB_ge_one_iff_not_decidable`（主结论）：
  `¬ CertLen L 0 ↔ ¬ ∃ f : List Bool → Bool, ∀ x, L x ↔ f x = true`。

**第 4 级（结论与引用）**

"每 bit 是长度 1 的参数"的语义使 κ 在 Boolean 层**可定义**：逐位读法把长度 `N` 的
输入无损地投影为 `N` 个长度 1 的参数（投影无损），且零位证书就是"忽略证书的判定
函数"。但 κ_B 的**下界**等价于**排除确定性判定**（`kappaB_ge_one_iff_not_decidable`）；
加上时间界后该下界即"`L` 不能由多项式时间算法判定"，也就是 `L ∉ P`——公开问题。
因此**该路线止步于公开问题**。更准确地说，本文件机检到两个层次的事实：

1. **无时间界**时 Boolean 层 κ_B ≡ 0（`certLen_zero_universal`）：不仅下界是公开问题，
   而且在抽象验证器层下界根本不可满足；
2. **加时间界**（`CertLenPoly`）后下界才有内容，且其内容正是排除多项式时间判定
   （`certLenPoly_ge_one_iff_not_polyDecidable`），即 `L ∉ P`。

两个引用（机检包装，见第 4 级）：

* `QC.BitParam.bitparam_no_separation`（逐位读法塌缩）——`bitparam_collapse_citation`；
* `QC.KappaEncoding.encoding_relativity`（分组读法编码相对）——`encoding_relativity_citation`。

## 实现说明

* 依赖：`QC.Decision`（`Word`、`InP_CBTM`、`DecidesLang`、`AcceptsFrom`、`start`、
  `accepts_rejects_not_both_start`）、`QC.BitParam`（`BitParamCount`、`readSet`、
  `bitparam_no_separation`，并传递引入 `QC.KappaEncoding` 的 `encoding_relativity`）；
  `Mathlib.Order.Lattice.Nat` 只为 `ℕ` 上的 `sInf`（`Nat.sInf` 系列引理）。
* `boolOfProp` / `certLen_zero_universal` 使用经典可判定性（`classical`），故标
  `noncomputable`；不引入新公理，`#print axioms` 只会显示 Lean 核心公理
  `propext`、`Classical.choice`、`Quot.sound`（部分定理更少）。
* `QC.Decision.Word` 是 `List Bool` 的 `def`，与 `List Bool` 定义等价，因此以
  `List Bool` 陈述的 `CertLen` 可以和以 `Word` 陈述的 `QC.Decision.InP_CBTM`
  直接衔接（`certLen_zero_of_P`）。
* 全部证明已机检完成，文件末尾 `#print axioms` 给出审计。
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace QC
namespace BitKappa

/-! ## 第 0 级：抽象证书验证器与证书长度 -/

/-- 证书验证器：`x` 为输入、`π` 为证书，返回 `Bool`。

这是**抽象**定义：不建模运行时间，也不要求可计算。时间/可计算性在第三级用
`IsPolyTimeComputable` 作为显式假设加入。 -/
def Verifier := List Bool → List Bool → Bool

/-- `CertLen L k`：`L` 存在一个"只读长度恰为 `k` 的证书"的验证器。

即：存在 `V : Verifier`，使对每个输入 `x`，`L x` 成立当且仅当存在长度为 `k` 的
证书 `π` 被 `V` 接受。 -/
def CertLen (L : List Bool → Prop) (k : ℕ) : Prop :=
  ∃ V : Verifier, ∀ x : List Bool, L x ↔ ∃ π : List Bool, π.length = k ∧ V x π = true

/-- `KappaBLe L k`：`CertLen L k` 的 `Prop` 形式别名（"存在长度 `k` 的证书"）。 -/
def KappaBLe (L : List Bool → Prop) (k : ℕ) : Prop := CertLen L k

/-- `KappaBLe` 与 `CertLen` 是同一个命题。 -/
theorem KappaBLe_iff (L : List Bool → Prop) (k : ℕ) : KappaBLe L k ↔ CertLen L k :=
  Iff.rfl

/-! ## 第 1 级：证书长度的基本性质 -/

/-- 长度为 `0` 的证书只能是空串。 -/
theorem cert_eq_nil {π : List Bool} (h : π.length = 0) : π = [] :=
  List.eq_nil_of_length_eq_zero h

/-- 长度 0 的证书存在性退化为"验证器在空证书上接受"。 -/
theorem exists_cert_zero (V : Verifier) (x : List Bool) :
    (∃ π : List Bool, π.length = 0 ∧ V x π = true) ↔ V x [] = true := by
  constructor
  · rintro ⟨π, hlen, hv⟩
    rw [cert_eq_nil hlen] at hv
    exact hv
  · intro hv
    exact ⟨[], rfl, hv⟩

/-- **第 1 级**：0 位证书等价于"存在忽略证书的判定函数"。 -/
theorem certLen_zero_iff (L : List Bool → Prop) :
    CertLen L 0 ↔ ∃ V : Verifier, ∀ x : List Bool, L x ↔ V x [] = true := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨V, fun x => (hV x).trans (exists_cert_zero V x)⟩
  · rintro ⟨V, hV⟩
    exact ⟨V, fun x => (hV x).trans (exists_cert_zero V x).symm⟩

/-- **第 1 级（单调性 / 证书填充）**：若 `L` 有长度 `k` 的证书、且 `k ≤ k'`，则 `L` 有
长度 `k'` 的证书。

构造：给定长度 `k` 的验证器 `V`，定义 `V' x π := V x (π.take k)`——只看证书的前 `k` 位。
正向把短证书用 `false` 补齐，反向截断。**不需要任何可判定性**。 -/
theorem certLen_mono {L : List Bool → Prop} {k k' : ℕ} (h : CertLen L k) (hk : k ≤ k') :
    CertLen L k' := by
  obtain ⟨V, hV⟩ := h
  refine ⟨fun x π => V x (π.take k), ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨π, hlen, hv⟩ := (hV x).mp hx
    refine ⟨π ++ List.replicate (k' - k) false, ?_, ?_⟩
    · rw [List.length_append, hlen, List.length_replicate, Nat.add_sub_of_le hk]
    · show V x (List.take k (π ++ List.replicate (k' - k) false)) = true
      rw [List.take_append_of_le_length (le_of_eq hlen.symm),
        List.take_of_length_le (le_of_eq hlen)]
      exact hv
  · rintro ⟨π, hlen, hv⟩
    refine (hV x).mpr ⟨π.take k, ?_, hv⟩
    rw [List.length_take, hlen, Nat.min_eq_left hk]

/-- 由命题的经典可判定性得到的判定函数：`L x` 为真时返回 `true`。 -/
noncomputable def boolOfProp (L : List Bool → Prop) : List Bool → Bool := by
  classical
  exact fun x => if L x then true else false

/-- `boolOfProp` 恰好判定 `L`。 -/
theorem boolOfProp_iff (L : List Bool → Prop) (x : List Bool) :
    L x ↔ boolOfProp L x = true := by
  unfold boolOfProp
  by_cases h : L x
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

/-- **第 1 级**：若 `L` 可由函数判定，则 `L` 有 0 位证书（取忽略证书的验证器
`V x _ := f x`）。 -/
theorem certLen_zero_of_decidable (L : List Bool → Prop)
    (h : ∃ f : List Bool → Bool, ∀ x : List Bool, L x ↔ f x = true) : CertLen L 0 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun x _ => f x, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], rfl, (hf x).mp hx⟩
  · rintro ⟨π, _, hv⟩
    exact (hf x).mpr hv

/-! ## 第 2 级：核心等价与塌缩 -/

/-- **第 2 级（核心等价）**：0 位证书等价于"`L` 可由某个 Bool 函数判定"。 -/
theorem kappaB_zero_iff_decidable (L : List Bool → Prop) :
    CertLen L 0 ↔ ∃ f : List Bool → Bool, ∀ x : List Bool, L x ↔ f x = true := by
  constructor
  · rw [certLen_zero_iff]
    rintro ⟨V, hV⟩
    exact ⟨fun x => V x [], hV⟩
  · intro h
    exact certLen_zero_of_decidable L h

/-- **第 2 级（`κ_B ≥ 1` 的逐字形式）**：`¬ CertLen L 0` 等价于"对每个验证器都存在
输入，使它不是正确的 0 位证书验证器"。 -/
theorem kappaB_ge_one_iff_not_zero (L : List Bool → Prop) :
    ¬ CertLen L 0 ↔
      ∀ V : Verifier, ∃ x : List Bool,
        ¬ (L x ↔ ∃ π : List Bool, π.length = 0 ∧ V x π = true) := by
  classical
  constructor
  · intro h V
    by_contra hcon
    have hall : ∀ x : List Bool, L x ↔ ∃ π : List Bool, π.length = 0 ∧ V x π = true := by
      intro x
      by_contra hx
      exact hcon ⟨x, hx⟩
    exact h ⟨V, hall⟩
  · rintro h ⟨V, hV⟩
    obtain ⟨x, hx⟩ := h V
    exact hx (hV x)

/-- **第 2 级附（关键塌缩）**：**任意**语言都有 0 位证书验证器。

证明：由经典可判定性，`V x _ := boolOfProp L x` 忽略证书、直接判定 `L x`。
这条定理说明：不限制验证器的可计算性时，`CertLen` 层没有内容——`κ_B ≥ 1` 不可能
成立（见 `not_kappaB_pos`）。 -/
theorem certLen_zero_universal (L : List Bool → Prop) : CertLen L 0 := by
  refine certLen_zero_of_decidable L ⟨boolOfProp L, fun x => boolOfProp_iff L x⟩

/-- **第 2 级附**：每个语言都有判定函数（经典可判定性）。 -/
theorem decidable_universal (L : List Bool → Prop) :
    ∃ f : List Bool → Bool, ∀ x : List Bool, L x ↔ f x = true :=
  ⟨boolOfProp L, fun x => boolOfProp_iff L x⟩

/-- **第 2 级附（任意长度）**：`CertLen L k` 对一切 `k` 成立（由 0 位证书填充）。 -/
theorem certLen_universal (L : List Bool → Prop) (k : ℕ) : CertLen L k :=
  certLen_mono (certLen_zero_universal L) (Nat.zero_le k)

/-- **第 2 级附**：`Prop` 形式的最小 κ 界对所有长度成立。 -/
theorem KappaBLe_universal (L : List Bool → Prop) (k : ℕ) : KappaBLe L k :=
  certLen_universal L k

/-- **κ_B**：Boolean 层的最小证书长度（存在证书长度时）。 -/
noncomputable def kappaB (L : List Bool → Prop) : ℕ :=
  sInf {k : ℕ | CertLen L k}

/-- κ_B 的定义等式：`kappaB L` 是"存在长度 `k` 的证书"的 `k` 的下确界。 -/
theorem kappaB_def (L : List Bool → Prop) :
    kappaB L = sInf {k : ℕ | CertLen L k} :=
  rfl

/-- **塌缩**：Boolean 层的最小证书长度恒为 `0`。 -/
theorem kappaB_eq_zero (L : List Bool → Prop) : kappaB L = 0 := by
  unfold kappaB
  rw [Nat.sInf_eq_zero]
  exact Or.inl (certLen_zero_universal L)

/-- κ_B 是最小证书长度：任何长度 `k` 的证书都给出 `kappaB L ≤ k`。 -/
theorem kappaB_le_certLen {L : List Bool → Prop} {k : ℕ} (h : CertLen L k) :
    kappaB L ≤ k := by
  unfold kappaB
  exact Nat.sInf_le h

/-- **塌缩（下界形式）**：Boolean 层不存在 `κ_B ≥ 1` 的语言。 -/
theorem not_kappaB_pos (L : List Bool → Prop) : ¬ 0 < kappaB L := by
  rw [kappaB_eq_zero L]
  exact Nat.lt_irrefl 0

/-- **钉子（不存在需要非零长度证书的语言）**：`∃ L, 0 < kappaB L` 在 Boolean 层为假。 -/
theorem no_language_kappaB_pos : ¬ ∃ L : List Bool → Prop, 0 < kappaB L := by
  rintro ⟨L, h⟩
  exact not_kappaB_pos L h

/-- `kappaB` 的 0 判定与 0 位证书等价。 -/
theorem kappaB_zero_iff (L : List Bool → Prop) : kappaB L = 0 ↔ CertLen L 0 :=
  ⟨fun _ => certLen_zero_universal L, fun _ => kappaB_eq_zero L⟩

/-- **`κ_B ≥ 1` 的 `kappaB` 形式**：`0 < kappaB L ↔ ¬ CertLen L 0`。

（在 Boolean 层两侧对每个 `L` 都为假——见 `certLen_zero_universal`；该等价仍机检成立，
它的非空内容只在加了时间界/可计算性限制后出现。） -/
theorem kappaB_pos_iff (L : List Bool → Prop) : 0 < kappaB L ↔ ¬ CertLen L 0 :=
  ⟨fun h => absurd h (not_kappaB_pos L), fun h => absurd (certLen_zero_universal L) h⟩

/-- **第 2 级（`Prop` 形式的最小性刻画）**：`kappaB L ≤ k` 等价于 `L` 有长度 `k` 的
证书（`KappaBLe L k`）。 -/
theorem kappaB_le_iff_KappaBLe (L : List Bool → Prop) (k : ℕ) :
    kappaB L ≤ k ↔ KappaBLe L k := by
  constructor
  · intro _
    exact certLen_universal L k
  · intro h
    exact kappaB_le_certLen h

/-! ## 第 3 级：带时间界的证书层与 P 的衔接 -/

/-- `IsPolyTimeComputable V p`：**显式假设**——验证器 `V` 可由某台 CBTM 在多项式时间
`p` 内计算。

内容：存在机器 `M` 与接受谓词 `F`，使对每对输入/证书 `(x, π)`，`V x π = true`
当且仅当 `M` 从 `Decision.start (x ++ π)` 出发接受，并且从该初始格局出发的每条
run 长度都不超过 `p (x ++ π).length`。（多项式性单独由 `PolyVerifier.isPoly` 断言。）

本文件不证明任何验证器满足该谓词，也不建模时间；它只是"带时间界的证书层"的
显式前提（任务规范：把"`V` 可在时间 `p` 内计算"作为显式假设 `IsPolyTimeComputable V p`）。 -/
def IsPolyTimeComputable (V : Verifier) (p : ℕ → ℕ) : Prop :=
  ∃ (M : Machine) (F : Config → Prop),
    ∀ x π : List Bool,
      (V x π = true ↔ Decision.AcceptsFrom M F (Decision.start (x ++ π))) ∧
        CBTMPoly.TimeBoundedFrom M (Decision.start (x ++ π)) (p (x ++ π).length)

/-- 多项式时间验证器：验证器 + 显式多项式时间界 + 可计算性假设。 -/
structure PolyVerifier where
  /-- 底层验证器 -/
  verifier : Verifier
  /-- 显式时间界多项式 -/
  p : ℕ → ℕ
  /-- `p` 确实是多项式 -/
  isPoly : CBTMPoly.IsPolynomial p
  /-- `V` 可在时间 `p` 内计算（显式假设） -/
  computable : IsPolyTimeComputable verifier p

/-- 带时间界的证书长度：0 位证书 + 多项式时间验证器即"多项式时间判定"。 -/
def CertLenPoly (L : List Bool → Prop) (k : ℕ) : Prop :=
  ∃ V : PolyVerifier,
    ∀ x : List Bool, L x ↔ ∃ π : List Bool, π.length = k ∧ V.verifier x π = true

/-- `PolyDecidable L`：`L` 可由多项式时间验证器以 0 位证书判定（P 的证书形式）。 -/
def PolyDecidable (L : List Bool → Prop) : Prop :=
  ∃ V : PolyVerifier, ∀ x : List Bool, L x ↔ V.verifier x [] = true

/-- 带时间界的证书蕴含一般证书（忘记时间界）。 -/
theorem certLen_of_certLenPoly {L : List Bool → Prop} {k : ℕ} (h : CertLenPoly L k) :
    CertLen L k := by
  obtain ⟨V, hV⟩ := h
  exact ⟨V.verifier, hV⟩

/-- 带时间界版本的长度 0 证书刻画。 -/
theorem certLenPoly_zero_iff (L : List Bool → Prop) :
    CertLenPoly L 0 ↔ ∃ V : PolyVerifier, ∀ x : List Bool, L x ↔ V.verifier x [] = true := by
  constructor
  · rintro ⟨V, hV⟩
    exact ⟨V, fun x => (hV x).trans (exists_cert_zero V.verifier x)⟩
  · rintro ⟨V, hV⟩
    exact ⟨V, fun x => (hV x).trans (exists_cert_zero V.verifier x).symm⟩

/-- **第 3 级（与 P 的衔接）**：0 位证书 + 多项式时间验证器 ⟺ 多项式时间判定。 -/
theorem certLenPoly_zero_iff_polyDecidable (L : List Bool → Prop) :
    CertLenPoly L 0 ↔ PolyDecidable L :=
  certLenPoly_zero_iff L

/-- **第 3 级（下界形式）**：`¬ CertLenPoly L 0 ↔ ¬ PolyDecidable L`——加上时间界后，
`κ_B ≥ 1` 就是"`L` 不能由多项式时间算法判定"，即 `L ∉ P`。 -/
theorem certLenPoly_ge_one_iff_not_polyDecidable (L : List Bool → Prop) :
    ¬ CertLenPoly L 0 ↔ ¬ PolyDecidable L := by
  constructor
  · intro h hpd
    exact h ((certLenPoly_zero_iff_polyDecidable L).mpr hpd)
  · intro h hcl
    exact h ((certLenPoly_zero_iff_polyDecidable L).mp hcl)

/-- 若已有多项式时间验证器在空证书上判定 `L`，则 `L` 有 0 位带时间界证书
（显式假设路线的直接形式）。 -/
theorem certLenPoly_zero_of_polyDecider {L : List Bool → Prop} (V : PolyVerifier)
    (hV : ∀ x : List Bool, L x ↔ V.verifier x [] = true) : CertLenPoly L 0 :=
  (certLenPoly_zero_iff_polyDecidable L).mpr ⟨V, hV⟩

/-- 由判定机器（`DecidesLang`）构造判定函数。

证明要点：`L x` 与"从 `start x` 接受"等价——反向用输入编码上的自动确定性
（`Decision.accepts_rejects_not_both_start`：接受与拒绝不能同时成立）。 -/
theorem exists_decider_of_decidesLang {L : List Bool → Prop} {M : Machine}
    {F : Config → Prop} (h : Decision.DecidesLang M F L) :
    ∃ f : List Bool → Bool, ∀ x : List Bool, L x ↔ f x = true := by
  classical
  have hiff : ∀ x : List Bool, L x ↔ Decision.AcceptsFrom M F (Decision.start x) := by
    intro x
    constructor
    · intro hx
      exact h.1 x hx
    · intro hA
      by_contra hx
      exact Decision.accepts_rejects_not_both_start M F x ⟨hA, h.2 x hx⟩
  refine ⟨fun x => if Decision.AcceptsFrom M F (Decision.start x) then true else false, ?_⟩
  intro x
  have hone : (if Decision.AcceptsFrom M F (Decision.start x) then true else false) = true ↔
      Decision.AcceptsFrom M F (Decision.start x) := by
    by_cases hA : Decision.AcceptsFrom M F (Decision.start x)
    · rw [if_pos hA]
      simp [hA]
    · rw [if_neg hA]
      simp [hA]
  exact (hiff x).trans hone.symm

/-- **第 3 级**：`InP_CBTM L` 蕴含 `L` 可由 Bool 函数判定。 -/
theorem decidable_of_P {L : List Bool → Prop} (h : Decision.InP_CBTM L) :
    ∃ f : List Bool → Bool, ∀ x : List Bool, L x ↔ f x = true := by
  obtain ⟨M, F, _, hdec⟩ := h
  exact exists_decider_of_decidesLang hdec

/-- **第 3 级**：若 `QC.Decision.InP_CBTM L`，则 `L` 有 0 位证书。

即：多项式时间判定器可以直接当作忽略证书的 0 位验证器。

注：这里只得到**无时间界**的 `CertLen L 0`。要升级到带时间界的 `CertLenPoly L 0`，
还需要额外的"判定器 → 满足 `IsPolyTimeComputable` 的验证器"显式假设：`InP_CBTM` 的
多项式界只作用在全零输入 `start (List.replicate n false)` 上，且不给出 `IsPolyTimeComputable`
所要求的机器实现。因此该升级在本文件里保持为显式假设（`certLenPoly_zero_of_polyDecider`），
而不是定理。 -/
theorem certLen_zero_of_P {L : List Bool → Prop} (h : Decision.InP_CBTM L) : CertLen L 0 :=
  certLen_zero_of_decidable L (decidable_of_P h)

/-- **第 3 级（主结论）**：`¬ CertLen L 0` 等价于"`L` 不能由任何函数判定"。

注：在 Boolean 层，该等价的两侧对每个 `L` 都为假（`certLen_zero_universal`）；
把它读成有内容的断言必须加时间界/可计算性限制
（见 `certLenPoly_ge_one_iff_not_polyDecidable`）。 -/
theorem kappaB_ge_one_iff_not_decidable (L : List Bool → Prop) :
    ¬ CertLen L 0 ↔ ¬ ∃ f : List Bool → Bool, ∀ x : List Bool, L x ↔ f x = true := by
  constructor
  · intro h hf
    exact h ((kappaB_zero_iff_decidable L).mpr hf)
  · intro h hc
    exact h ((kappaB_zero_iff_decidable L).mp hc)

/-! ## 第 4 级：总结与引用 -/

/-- **钉子（总结）**：Boolean 层的 κ 塌缩——最小证书长度恒为 0，且每个语言都有判定
函数。因此"每 bit 是长度 1 的参数"路线在无时间界的 Boolean 层上不能给出任何下界，
κ_B 下界的内容只可能来自把验证器限制为可计算/多项式时间可计算（彼时即 `L ∉ P`）。 -/
theorem kappaB_collapse :
    (∀ L : List Bool → Prop, kappaB L = 0) ∧
      (∀ L : List Bool → Prop, ∃ f : List Bool → Bool, ∀ x : List Bool, L x ↔ f x = true) :=
  ⟨kappaB_eq_zero, decidable_universal⟩

/-- **引用（逐位读法塌缩）**：`QC.BitParam.bitparam_no_separation` 的直接包装——
对读遍 `[0, N)` 的机器，不存在超过输入长度 `N` 的位参数下界。 -/
theorem bitparam_collapse_citation (M : Machine) (c₀ : Config) (N : ℕ)
    (hread : ∀ i < N, i ∈ BitParam.readSet M c₀) :
    ¬ ∃ f : ℕ → ℕ, N < f N ∧ f N ≤ BitParam.BitParamCount M c₀ N :=
  BitParam.bitparam_no_separation M c₀ N hread

/-- **引用（分组读法编码相对）**：`QC.KappaEncoding.encoding_relativity` 的直接包装——
同一判定问题在 token 前缀编码与纯数据编码下的相对最小 κ 分别为 `1` 与 `0`。 -/
theorem encoding_relativity_citation :
    KappaEncoding.MinKappaRelative KappaEncoding.e1 1 ∧
      KappaEncoding.MinKappaRelative KappaEncoding.e2 0 ∧
        KappaEncoding.MinKappaGlobal KappaEncoding.e1 1 ∧
          KappaEncoding.MinKappaGlobal KappaEncoding.e2 1 :=
  KappaEncoding.encoding_relativity

/-! ## 公理审计 -/

#print axioms certLen_zero_iff
#print axioms certLen_mono
#print axioms certLen_zero_of_decidable
#print axioms kappaB_zero_iff_decidable
#print axioms kappaB_ge_one_iff_not_zero
#print axioms certLen_zero_universal
#print axioms decidable_universal
#print axioms certLen_universal
#print axioms KappaBLe_universal
#print axioms kappaB_def
#print axioms kappaB_eq_zero
#print axioms kappaB_le_certLen
#print axioms not_kappaB_pos
#print axioms no_language_kappaB_pos
#print axioms kappaB_zero_iff
#print axioms kappaB_pos_iff
#print axioms kappaB_le_iff_KappaBLe
#print axioms certLenPoly_zero_iff_polyDecidable
#print axioms certLenPoly_ge_one_iff_not_polyDecidable
#print axioms certLenPoly_zero_of_polyDecider
#print axioms exists_decider_of_decidesLang
#print axioms decidable_of_P
#print axioms certLen_zero_of_P
#print axioms kappaB_ge_one_iff_not_decidable
#print axioms kappaB_collapse
#print axioms bitparam_collapse_citation
#print axioms encoding_relativity_citation

end BitKappa
end QC
