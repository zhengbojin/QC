/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Basic
import QC.CBTM

/-!
# 编码不变性：padding 后的输入对受限机可读

框架的 P 侧机器是**受限机**（只读 `im = false` 的符号）。经典机器可以读任意符号。

用户的观察：**若框架在输入 bit 后加一个 padding 0**——把每一位 `b` 编码成
`b, 0`（两个符号，虚部均为 `false`）——则整个输入的所有符号都满足 `im = false`，
受限机可以完整读入；而 P 类在多项式时间编码下不变。因此二者在**编码意义下相等**。

本模块机检该论证的可形式化核心：

* `encodeBit` / `pad`：每 bit 后跟一个 padding 0 的编码；
* `pad_im_false`：**padding 后每个符号的虚部均为 `false`**——受限机可读（核心事实）；
* `pad_inj`：`pad` 是单射（编码无损）；
* `padImg` / `padImg_inj`：按 padding 映射语言类时**类不塌缩**（编码不变性的类级表述）。

边界：本模块只机检编码不变性的代数事实。**未加 padding 的**受限类仍有反例
（含 `im = true` 符号的对齐语言不在其中，见 `QC/Choice.lean` 的
`containsImTrueAligned_not_in_P_F`）；若要把"框架 P = 经典 P"做成定理，
须两侧同时采用 padding 输入约定（此时注意：α 见证语言在 padding 域中不存在，
框架内 P ≠ BQP 的见证需要另找）。
-/

set_option autoImplicit false

namespace QC
namespace Padding

/-- 输入 bit 的编码：`b ↦ (b, false)`（实部为 0/1 的有理数，虚部为零）。 -/
def encodeBit (b : Bool) : Symbol := ⟨if b then 1 else 0, false⟩

/-- **padding 编码**：每一位后跟一个 padding `0`（即 `b, 0, b', 0, …`）。 -/
def pad : List Bool → List Symbol
  | [] => []
  | b :: t => encodeBit b :: encodeBit false :: pad t

/-- **核心事实**：padding 后每个符号的虚部均为 `false`——受限机可读。 -/
theorem pad_im_false (w : List Bool) : ∀ s ∈ pad w, s.im = false := by
  induction w with
  | nil => intro s hs; cases hs
  | cons b t ih =>
      intro s hs
      simp only [pad, List.mem_cons] at hs
      rcases hs with h | h | h
      · subst h; rfl
      · subst h; rfl
      · exact ih s h

/-- 长度：`|pad w| = 2|w|`。 -/
theorem pad_length (w : List Bool) : (pad w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b t ih => simp [pad, ih]; omega

/-- bit 编码是单射。 -/
theorem encodeBit_inj : Function.Injective encodeBit := by
  intro a b h
  have hv : (if a then (1 : Q) else 0) = (if b then (1 : Q) else 0) := by
    have := congrArg Symbol.re h
    simpa [encodeBit] using this
  cases a <;> cases b <;> simp_all

/-- `pad` 无损（单射）。 -/
theorem pad_inj : Function.Injective pad := by
  intro w
  induction w with
  | nil =>
      intro v h
      cases v with
      | nil => rfl
      | cons b t =>
          have hl := congrArg List.length h
          simp [pad] at hl
  | cons a t ih =>
      intro v h
      cases v with
      | nil =>
          have hl := congrArg List.length h
          simp [pad] at hl
      | cons b v' =>
          simp only [pad] at h
          injection h with h1 h2
          have hab : a = b := encodeBit_inj h1
          have ht : t = v' := ih (by simpa using h2)
          rw [hab, ht]

/-- 按 padding 映射语言（像）：`padImg L = {pad w | w ∈ L}`。 -/
def padImg (L : List Bool → Prop) : List Symbol → Prop :=
  fun y => ∃ w, y = pad w ∧ L w

/-- 成员关系：`L w ↔ padImg L (pad w)`。 -/
theorem mem_padImg_iff (L : List Bool → Prop) (w : List Bool) :
    L w ↔ padImg L (pad w) := by
  constructor
  · intro hw
    exact ⟨w, rfl, hw⟩
  · rintro ⟨w', hw', hw''⟩
    have hx : w = w' := pad_inj hw'
    rw [hx]
    exact hw''

/-- **类不塌缩**：padding 是单射，故不同语言类映射后仍不同（编码不变性的类级表述）。 -/
theorem padImg_inj {L₁ L₂ : List Bool → Prop} (h : padImg L₁ = padImg L₂) : L₁ = L₂ := by
  funext w
  have e1 : L₁ w ↔ padImg L₁ (pad w) := mem_padImg_iff L₁ w
  have e2 : L₂ w ↔ padImg L₂ (pad w) := mem_padImg_iff L₂ w
  have e3 : padImg L₁ (pad w) ↔ padImg L₂ (pad w) := by rw [h]
  exact propext (e1.trans (e3.trans e2.symm))


/-! ## 类级编码不变性：padding 保持类之间的包含与分离 -/

/-- 语言类：以语言谓词为参数的类。 -/
abbrev LangClass := (List Bool → Prop) → Prop

/-- 语言类的 padding 像：`padClass C M` 表示 `M` 是某个 `C`-语言经 padding 的像。 -/
def padClass (C : LangClass) : (List Symbol → Prop) → Prop :=
  fun M => ∃ L, C L ∧ M = padImg L

/-- 成员关系：`C L → padClass C (padImg L)`。 -/
theorem mem_padClass (C : LangClass) (L : List Bool → Prop) (hC : C L) :
    padClass C (padImg L) := ⟨L, hC, rfl⟩

/-- **padding 不改变类之间的包含**：`C ⊆ D` 当且仅当它们的 padding 像包含。 -/
theorem padClass_subset_iff {C D : LangClass} :
    (∀ M, padClass C M → padClass D M) ↔ (∀ L, C L → D L) := by
  constructor
  · intro h L hC
    obtain ⟨L', hD, hEq⟩ := h (padImg L) (mem_padClass C L hC)
    have : L = L' := padImg_inj hEq
    rw [← this] at hD
    exact hD
  · intro h M hM
    obtain ⟨L, hC, rfl⟩ := hM
    exact mem_padClass D L (h L hC)

/-- **padding 不改变类之间的分离**：存在 padding 语言离开类 `P`，当且仅当存在原语言离开。 -/
theorem padClass_sep_iff {B P : LangClass} :
    (∃ M, padClass B M ∧ ¬ padClass P M) ↔ (∃ L, B L ∧ ¬ P L) := by
  constructor
  · rintro ⟨M, ⟨L, hB, rfl⟩, hP⟩
    refine ⟨L, hB, ?_⟩
    intro hPL
    exact hP (mem_padClass P L hPL)
  · rintro ⟨L, hB, hP⟩
    refine ⟨padImg L, mem_padClass B L hB, ?_⟩
    intro hM
    obtain ⟨L', hP', hEq⟩ := hM
    have : L = L' := padImg_inj hEq
    rw [← this] at hP'
    exact hP hP'

/-- **padding 不改变类的相等**。 -/
theorem padClass_eq_iff {C D : LangClass} :
    (∀ M, padClass C M ↔ padClass D M) ↔ (∀ L, C L ↔ D L) := by
  constructor
  · intro h L
    refine ⟨?_, ?_⟩
    · intro hC
      have hsub : ∀ M, padClass C M → padClass D M := fun M hM => (h M).1 hM
      exact (padClass_subset_iff (C := C) (D := D)).1 hsub L hC
    · intro hD
      have hsub : ∀ M, padClass D M → padClass C M := fun M hM => (h M).2 hM
      exact (padClass_subset_iff (C := D) (D := C)).1 hsub L hD
  · intro h M
    exact ⟨(padClass_subset_iff (C := C) (D := D)).2 (fun L hC => (h L).1 hC) M,
           (padClass_subset_iff (C := D) (D := C)).2 (fun L hD => (h L).2 hD) M⟩

/-! ## 受限域：CBTM|_0 的输入域 -/

/-- 受限域：串中每个符号的虚部为零——即 CBTM|_0 自己的字母表（`zero`/`one`）上的串。 -/
def Domain0 (w : List Symbol) : Prop := ∀ s ∈ w, s.im = false

/-- padding 后的输入落在受限域中（受限机可读，域内）。 -/
theorem domain0_pad (w : List Bool) : Domain0 (pad w) := pad_im_false w

/-- **含标记的符号不在受限域中**：CBTM|_0 的字母表里没有 `im = true` 的符号，
    故含标记的串根本不是它的输入（α 情形无需考虑）。 -/
theorem not_domain0_marker : ¬ Domain0 [⟨0, true⟩] := by
  intro h
  have := h ⟨0, true⟩ (by simp)
  simp at this

/-- 受限域对拼接封闭。 -/
theorem domain0_append {u v : List Symbol} (hu : Domain0 u) (hv : Domain0 v) :
    Domain0 (u ++ v) := by
  intro s hs
  simp only [List.mem_append] at hs
  rcases hs with h | h
  · exact hu s h
  · exact hv s h


/-- 判定关系：判定器 `accepts` 与语言 `L` 在受限域上一致（域外输入不是机器的输入）。 -/
def DecidesOn (accepts L : List Symbol → Prop) : Prop :=
  ∀ w, Domain0 w → (accepts w ↔ L w)

/-- **受限域约定下的 P 类**（判定器层面）：`L` 在受限域上等于某个判定器。
    机器层由 `QC.CBTM.Machine`（自带投影约束，即"受限机"）承载；
    本定义机检的是域语义：域外输入不参与判定。 -/
def IsP_0 (L : List Symbol → Prop) : Prop := ∃ accepts : List Symbol → Prop, DecidesOn accepts L

/-- 受限域上不存在含标记的串：旧反例（"含 α"语言）在受限域内为假。 -/
theorem marker_free_on_domain0 (w : List Symbol) (h : Domain0 w) :
    ¬ ∃ s ∈ w, s.im = true := by
  rintro ⟨s, hs, him⟩
  have := h s hs
  rw [this] at him
  simp at him

/-- **`IsP_0` 只看域内行为**：若两个语言在受限域上一致，则同属一类。 -/
theorem isP_0_congr {L L' : List Symbol → Prop}
    (h : ∀ w, Domain0 w → (L w ↔ L' w)) : IsP_0 L ↔ IsP_0 L' := by
  constructor
  · rintro ⟨acc, hacc⟩
    exact ⟨acc, fun w hw => (hacc w hw).trans (h w hw)⟩
  · rintro ⟨acc, hacc⟩
    exact ⟨acc, fun w hw => (hacc w hw).trans (h w hw).symm⟩


/-! ## 两种域约定的语义比较 -/

/-- **语义一致的一面**：对"只在受限域内取值"的语言（域外为假），且机器域外拒绝、
    受限域落在对齐域内，则按受限域量化与按对齐域量化等价——即 P 的语义相同。 -/
theorem classes_agree_on_domain_languages
    (Aligned : List Symbol → Prop) (acc L : List Symbol → Prop)
    (hL : ∀ w, ¬ Domain0 w → ¬ L w)
    (hacc : ∀ w, ¬ Domain0 w → ¬ acc w)
    (hcover : ∀ w, Domain0 w → Aligned w) :
    (∀ w, Domain0 w → (acc w ↔ L w)) ↔ (∀ w, Aligned w → (acc w ↔ L w)) := by
  constructor
  · intro h w hw
    by_cases hD : Domain0 w
    · exact h w hD
    · exact ⟨fun ha => absurd ha (hacc w hD), fun hl => absurd hl (hL w hD)⟩
  · intro h w hw
    exact h w (hcover w hw)

/-- **形式差异的一面**：若对齐域真包含受限域，则两个判定类作为"F4 语言类"不同——
    见证语言只在非输入串（含标记的对齐串）上为真，在受限域上为空，故无计算内容。 -/
theorem decider_classes_differ
    (Aligned : List Symbol → Prop) (h : ∃ w, Aligned w ∧ ¬ Domain0 w) :
    ∃ (acc L : List Symbol → Prop),
      (∀ w, Domain0 w → (acc w ↔ L w)) ∧
      ¬ (∀ w, Aligned w → (acc w ↔ L w)) := by
  obtain ⟨w₀, hA, hD⟩ := h
  refine ⟨fun _ => False, fun w => Aligned w ∧ ¬ Domain0 w, ?_, ?_⟩
  · intro w hw
    constructor
    · intro hf; exact absurd hf (by simp)
    · rintro ⟨_, hnd⟩; exact absurd hw hnd
  · intro hall
    exact (hall w₀ hA).mpr ⟨hA, hD⟩


/-- 旧分离的见证语言："（受限域内）含标记的串"——在受限域上为空。 -/
def MarkerLang : List Symbol → Prop := fun w => Domain0 w ∧ ∃ s ∈ w, s.im = true

/-- **该见证属于受限域 P 类**：它在受限域上为空语言，因此没有计算内容，
    不能作为"$\mathbf BQP_F\setminus\mathbf P$ 实例"去传递经典分离。 -/
theorem markerLang_in_P_0 : IsP_0 MarkerLang := by
  refine ⟨fun _ => False, ?_⟩
  intro w hw
  constructor
  · intro hf; exact absurd hf (by simp)
  · rintro ⟨_, h⟩
    exact (marker_free_on_domain0 w hw h).elim

end Padding
end QC
