/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import Mp.CBTM
import Mp.SubsetSumInNP

/-!
# 框架内"一次选择"模型：BQP_F 与 P_F 的分离（QC 收纳版）

本文件原属 MP 工程（P vs NP 伴生工程），现并入 QC 项目的 Quantum 子项目。
它建立在 MP 框架（`Mp.CBTM`/`Mp.SubsetSumInNP`）之上，因此其构建需要 MP 框架的已编译产物：
联网环境经 `lakefile.toml` 中对 mp 的路径依赖获得；离线环境可用 `LEAN_PATH` 指向 MP 工程的
`.lake/build/lib/lean`（见 `Quantum/README.md`）。

定理均为**框架内**结论（CBTM/F4 符号对齐语义、磁带语义），不是经典
$\mathbf P \ne \mathbf{BQP}$；引用时必须连同语义限定一并引用。

主要内容：
* `QChoiceMachine`、`IsBQP_F`/`BQP_F`、`IsP_restricted`/`P_restricted`（列表语义）；
* 对齐域版本：`IsBQP_aligned`/`BQP_F_aligned`、`p_F_subset_bqp`、`subsetSum_in_bqp`；
* 框架内分离：`bqp_ne_P_F`（见证 = 含 α 的符号对齐串）、`bqp_not_subset_p_restricted`。
-/
namespace Mp
namespace QChoice

open CBTM

-- ============================================================================
-- §1 编码
-- ============================================================================

/-- F4 串 → 比特串：每个符号 → `(re, im)` 两比特。 -/
def toBits : List F4 → List Bool
  | [] => []
  | s :: rest => [F4.re s, F4.im s] ++ toBits rest

/-- 比特串 → F4 串（toBits 的左逆；奇数长度时忽略最后一个比特）。 -/
def fromBits : List Bool → List F4
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: fromBits rest

/-- 编码往返：`fromBits (toBits w) = w`。 -/
lemma fromBits_toBits (w : List F4) : fromBits (toBits w) = w := by
  induction w with
  | nil => rfl
  | cons s t ih =>
      rcases s with ⟨r, im⟩
      simp [toBits, fromBits, ih]

/-- n 比特见证编码：`v : Fin (2^n)` → n 个比特（高位在前）。 -/
def bitsOf : (n : ℕ) → Fin (2 ^ n) → List Bool
  | 0, _ => []
  | k + 1, v => ((v.1 / 2 ^ k) % 2 = 1) ::
      bitsOf k ⟨v.1 % 2 ^ k, Nat.mod_lt _ (pow_pos (by decide : (0 : ℕ) < 2) k)⟩

-- ============================================================================
-- §2 一次选择机与框架内 BQP 类
-- ============================================================================

/-- 一次选择机（用户的 BQP 模型）：
    `check (toBits w) (bitsOf |w| v)` 是确定性验证；`cost` 携带多项式界声明。 -/
structure QChoiceMachine where
  check : List Bool → List Bool → Bool
  cost : ℕ → ℕ
  h_poly : IsPolynomialBound cost
  h_cost : ∀ w v : List Bool, cost (w.length + v.length) ≤ (w.length + v.length) ^ 2 + 1

/-- 框架内 BQP：一次选择 + 多项式时间确定性验证。 -/
def IsBQP_F (L : Set (List F4)) : Prop :=
  ∃ Q : QChoiceMachine, ∀ w : List F4,
    (L w ↔ ∃ v : Fin (2 ^ w.length), Q.check (toBits w) (bitsOf w.length v) = true)

def BQP_F : Set (Set (List F4)) := { L | IsBQP_F L }

/-- 框架内 P（受限机，全域判定口径；对齐域版本待 SubsetSumReal 对接）。 -/
def IsP_restricted (L : Set (List F4)) : Prop :=
  ∃ M : CBTM, CBTM.IsRestricted M ∧ ∀ w : List F4, M.accepts w ↔ L w

def P_restricted : Set (Set (List F4)) := { L | IsP_restricted L }

-- ============================================================================
-- §3 基础引理：受限机读不到 Im=true 的符号
-- ============================================================================

/-- 转移非空 ⇒ 读符号在字母表中（h_transition_outside 的逆否）。 -/
lemma mem_alphabet_of_transition_nonempty (M : CBTM) (q : ℕ) (s : F4) (i : ℤ) :
    (M.transition (q, s, i)).Nonempty → s ∈ M.alphabet := by
  intro h
  classical
  by_contra hs
  rw [M.h_transition_outside q s i hs] at h
  rcases h with ⟨x, hx⟩
  simp at hx

/-- 可达路径的读符号序列恰为输入，且每个读符号都在字母表中。 -/
lemma reachable_readSym_mem_alphabet (M : CBTM) {x : List F4} {pos : ℤ} {π : ComputationPath}
    (hr : ReachablePath M x pos π) : ∀ s, s ∈ x → s ∈ M.alphabet := by
  induction hr with
  | nil =>
      intro s hs
      cases hs
  | cons xs a p π₀ step hprev hfrom hread hres ih =>
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact ih s hs
      · have hsa : s = a := by simpa using hs
        rw [hsa]
        exact mem_alphabet_of_transition_nonempty M (ComputationPath.endState M π₀) a p
          ⟨step.result, hres⟩

/-- 受限机不接受任何含 Im=true 符号的输入。 -/
theorem no_restricted_accepts_im_true (M : CBTM) (hM : CBTM.IsRestricted M)
    (w : List F4) (hs : ∃ s ∈ w, F4.im s = true) : ¬ M.accepts w := by
  rintro ⟨π, pos, hr, _ha⟩
  rcases hs with ⟨s, hs_mem, him⟩
  have hs_alph : s ∈ M.alphabet := reachable_readSym_mem_alphabet M hr s hs_mem
  have hs_sub : s = F4.zero ∨ s = F4.one := by
    have hsub := hM.h_alphabet_subset hs_alph
    simpa [F4.zero, F4.one] using hsub
  rcases hs_sub with rfl | rfl
  · have : F4.im F4.zero = true := him
    simp [F4.im] at this
  · have : F4.im F4.one = true := him
    simp [F4.im] at this

-- ============================================================================
-- §4 见证语言：含虚部标记（出现 α/β 即为真）
-- ============================================================================

/-- 含 Im=true 符号的 F4 串。 -/
def ContainsImTrue : Set (List F4) := { w | ∃ s ∈ w, F4.im s = true }

/-- 含虚部标记的语言不在 P_restricted。 -/
theorem containsImTrue_not_in_P_restricted_class : ¬ IsP_restricted ContainsImTrue := by
  rintro ⟨M, hrest, hcorr⟩
  let w : List F4 := [F4.alpha]
  have hmem : ContainsImTrue w :=
    ⟨F4.alpha, by simp [w], by simp [F4.im]⟩
  have hacc : M.accepts w := (hcorr w).2 hmem
  have hno : ¬ M.accepts w :=
    no_restricted_accepts_im_true M hrest w ⟨F4.alpha, by simp [w], by simp [F4.im]⟩
  exact hno hacc

-- ============================================================================
-- §5 一次选择判定 ContainsImTrue
-- ============================================================================

/-- toBits 中奇数位上的比特是否有真值（即某个符号的 im 比特）。 -/
def anyImBit : List Bool → Bool
  | [] => false
  | [_] => false
  | _ :: b :: rest => b || anyImBit rest

/-- `anyImBit (toBits w) = true ⟺ w 含 Im=true 的符号`。 -/
lemma anyImBit_toBits_iff (w : List F4) :
    anyImBit (toBits w) = true ↔ ∃ s ∈ w, F4.im s = true := by
  induction w with
  | nil => simp [toBits, anyImBit]
  | cons s t ih =>
      rcases s with ⟨r, im⟩
      by_cases him : im = true
      · simp [toBits, anyImBit, F4.im, him]
      · simp [toBits, anyImBit, ih, F4.im, him]

/-- ContainsImTrue 的一次选择验证器（见证 v 任意即可，选择退化为存在一个 v）。 -/
def checkContainsImTrue (w _v : List Bool) : Bool := anyImBit w

/-- ContainsImTrue 的一次选择机。 -/
def qContainsImTrue : QChoiceMachine where
  check := checkContainsImTrue
  cost := fun n => n + 1
  h_poly := by
    refine ⟨2, ?_⟩
    intro n
    nlinarith
  h_cost := by
    intro w v
    nlinarith

/-- 含虚部标记的语言在 BQP_F。 -/
theorem containsImTrue_in_bqp : IsBQP_F ContainsImTrue := by
  refine ⟨qContainsImTrue, ?_⟩
  intro w
  constructor
  · intro hw
    refine ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) w.length⟩, ?_⟩
    change anyImBit (toBits w) = true
    rw [anyImBit_toBits_iff]
    exact hw
  · rintro ⟨v, hv⟩
    change anyImBit (toBits w) = true at hv
    rw [anyImBit_toBits_iff] at hv
    exact hv

-- ============================================================================
-- §6 框架内分离与 P 侧包含
-- ============================================================================

/-- **框架内分离：BQP_F ≠ P_restricted**。 -/
theorem bqp_not_subset_p_restricted : BQP_F ≠ P_restricted := by
  intro h
  have hnotP : ¬ IsP_restricted ContainsImTrue := containsImTrue_not_in_P_restricted_class
  have hinB : IsBQP_F ContainsImTrue := containsImTrue_in_bqp
  have hP : IsP_restricted ContainsImTrue := by
    have hmem : ContainsImTrue ∈ P_restricted := by
      rw [← h]
      exact hinB
    exact hmem
  exact hnotP hP

/-- 受限判定器视为忽略见证的一次选择机。 -/
noncomputable def qOfRestricted (M : CBTM) : QChoiceMachine where
  check := fun w _v => @decide (M.accepts (fromBits w)) (Classical.propDecidable _)
  cost := fun _ => 1
  h_poly := by
    refine ⟨1, ?_⟩
    intro n
    exact Nat.le_add_left 1 (n ^ 1)
  h_cost := by
    intro w v
    exact Nat.le_add_left 1 _

/-- `P_restricted ⊆ BQP_F`：受限判定器视为忽略见证的一次选择机。 -/
theorem p_restricted_subset_bqp : P_restricted ⊆ BQP_F := by
  intro L hL
  rcases hL with ⟨M, hrest, hcorr⟩
  refine ⟨qOfRestricted M, ?_⟩
  intro w
  classical
  constructor
  · intro hLw
    refine ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) w.length⟩, ?_⟩
    change decide (M.accepts (fromBits (toBits w))) = true
    rw [fromBits_toBits]
    exact decide_eq_true ((hcorr w).2 hLw)
  · rintro ⟨v, hv⟩
    have hacc : M.accepts w := by
      change decide (M.accepts (fromBits (toBits w))) = true at hv
      rw [fromBits_toBits] at hv
      exact of_decide_eq_true hv
    exact (hcorr w).1 hacc

-- ============================================================================
-- §7 对齐域版本（与仓库 `IsP_F`/`IsNP_F` 同口径：判定域 = 符号对齐串，磁带语义）
-- ============================================================================

/-- 对齐域 BQP：一次选择 + 多项式时间确定性验证（仅在符号对齐串上断言）。 -/
def IsBQP_aligned (L : Set (List F4)) : Prop :=
  ∃ Q : QChoiceMachine, ∀ w : List F4, IsSymbolAligned w →
    (L w ↔ ∃ v : Fin (2 ^ w.length), Q.check (toBits w) (bitsOf w.length v) = true)

/-- 对齐域 BQP 类。 -/
def BQP_F_aligned : Set (Set (List F4)) := { L | IsBQP_aligned L }

/-- 用磁带语义判定器构造一次选择验证器。 -/
noncomputable def qTapeOf (M : CBTM) : QChoiceMachine where
  check := fun w _v => @decide (M.tapeAccepts (fromBits w)) (Classical.propDecidable _)
  cost := fun _ => 1
  h_poly := by
    refine ⟨1, ?_⟩
    intro n
    exact Nat.le_add_left 1 (n ^ 1)
  h_cost := by
    intro w v
    exact Nat.le_add_left 1 _

/-- 含虚部标记的语言在对齐域 BQP 中。 -/
theorem containsImTrue_in_bqp_aligned : IsBQP_aligned ContainsImTrue := by
  refine ⟨qContainsImTrue, ?_⟩
  intro w _hal
  constructor
  · intro hw
    refine ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) w.length⟩, ?_⟩
    change anyImBit (toBits w) = true
    rw [anyImBit_toBits_iff]
    exact hw
  · rintro ⟨v, hv⟩
    change anyImBit (toBits w) = true at hv
    rw [anyImBit_toBits_iff] at hv
    exact hv

/-- **子集和 ∈ 对齐域 BQP**（一次选择模型）：用仓库的 NP 验证机作确定性验证器。 -/
theorem subsetSum_in_bqp : IsBQP_aligned subsetSumLanguageF4Real := by
  obtain ⟨M, _hpoly, hcorr⟩ := subsetSum_in_NP_F
  refine ⟨qTapeOf M, ?_⟩
  intro w hal
  constructor
  · intro hLw
    refine ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) w.length⟩, ?_⟩
    classical
    change decide (M.tapeAccepts (fromBits (toBits w))) = true
    rw [fromBits_toBits]
    exact decide_eq_true ((hcorr w hal).2 hLw)
  · rintro ⟨v, hv⟩
    classical
    have hacc : M.tapeAccepts w := by
      change decide (M.tapeAccepts (fromBits (toBits w))) = true at hv
      rw [fromBits_toBits] at hv
      exact of_decide_eq_true hv
    exact (hcorr w hal).1 hacc

/-- **P_F ⊆ BQP（对齐域，以仓库 P_F 为准）**：受限磁带语义判定器可视为忽略见证的一次选择机。 -/
theorem p_F_subset_bqp : P_F ⊆ BQP_F_aligned := by
  intro L hL
  rcases hL with ⟨M, _hrest, _hpoly, hcorr⟩
  refine ⟨qTapeOf M, ?_⟩
  intro w hal
  classical
  constructor
  · intro hLw
    refine ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) w.length⟩, ?_⟩
    change decide (M.tapeAccepts (fromBits (toBits w))) = true
    rw [fromBits_toBits]
    exact decide_eq_true ((hcorr w hal).2 hLw)
  · rintro ⟨v, hv⟩
    have hacc : M.tapeAccepts w := by
      change decide (M.tapeAccepts (fromBits (toBits w))) = true at hv
      rw [fromBits_toBits] at hv
      exact of_decide_eq_true hv
    exact (hcorr w hal).1 hacc

-- ============================================================================
-- §8 对齐域 P 侧：含虚部标记的语言不在 P_F
-- ============================================================================

/-- 含虚部标记的符号对齐串。 -/
def ContainsImTrueAligned : Set (List F4) :=
  { w | IsSymbolAligned w ∧ ∃ s ∈ w, F4.im s = true }

/-- 零串（对齐、不含虚部标记）。 -/
def qFourZero : List F4 := [F4.zero, F4.zero, F4.zero, F4.zero]

/-- 末格为 α 的串（对齐、含虚部标记）。 -/
def qFourAlpha : List F4 := [F4.zero, F4.zero, F4.zero, F4.alpha]

lemma qFourZero_aligned : IsSymbolAligned qFourZero :=
  ⟨[Sym.data0], by decide⟩

lemma qFourAlpha_aligned : IsSymbolAligned qFourAlpha :=
  ⟨[Sym.alpha], by decide⟩

lemma qFourAlpha_mem : ContainsImTrueAligned qFourAlpha :=
  ⟨qFourAlpha_aligned, F4.alpha, by simp [qFourAlpha], by simp [F4.im]⟩

lemma qFourZero_not_mem : ¬ ContainsImTrueAligned qFourZero := by
  rintro ⟨_, s, hs, him⟩
  simp [qFourZero] at hs
  subst hs
  simp [F4.zero, F4.im] at him

/-- 从不访问位置 i 的路径：位置 i 的磁带内容保持初始值。 -/
lemma configAt_tapeAt_of_no_visit {M : CBTM} {input : List F4} {π : ComputationPath} {i : ℤ}
    (t : ℕ) (ht : t ≤ π.length)
    (hskip : ∀ u, u < t → (CBTM.configAt M input π u).headPos ≠ i) :
    (CBTM.configAt M input π t).tapeAt i = (initialConfig M input).tapeAt i := by
  induction t with
  | zero =>
      have h0 : CBTM.configAt M input π 0 = initialConfig M input := by
        cases π <;> rfl
      rw [h0]
  | succ k ih =>
      have hkp : k < π.length := by omega
      have hskip' : ∀ u, u < k → (CBTM.configAt M input π u).headPos ≠ i :=
        fun u hu => hskip u (by omega)
      have hprev := ih (by omega) hskip'
      have hne := hskip k (by omega)
      rw [configAt_succ_stepConfig M input π k hkp]
      rw [stepConfig_tapeAt_ne (cfg := (CBTM.configAt M input π k))
        (r := (π.get ⟨k, hkp⟩).result) (j := i) (by exact fun h => hne h.symm)]
      exact hprev

/-- 第 t 步的转移结果 ∈ 第 t 步格局下的转移（磁带语义与格局链的一致性）。 -/
lemma tapeSteps_result_at {M : CBTM} {input : List F4} {π : ComputationPath}
    {cfg : CBTMConfig M input}
    (h : SymToF4.TapeSteps M input (initialConfig M input) π cfg)
    (t : ℕ) (ht : t < π.length) :
    (π.get ⟨t, ht⟩).result ∈
      M.transition ((CBTM.configAt M input π t).state,
        (CBTM.configAt M input π t).tapeAt (CBTM.configAt M input π t).headPos,
        (CBTM.configAt M input π t).headPos) := by
  let P (π' : ComputationPath) (cfg' : CBTMConfig M input) : Prop :=
    ∀ t (ht : t < π'.length), (π'.get ⟨t, ht⟩).result ∈
      M.transition ((CBTM.configAt M input π' t).state,
        (CBTM.configAt M input π' t).tapeAt (CBTM.configAt M input π' t).headPos,
        (CBTM.configAt M input π' t).headPos)
  revert t ht
  change P π cfg
  induction h with
  | nil => intro t ht; simp at ht
  | cons π₀ step cfg₀ h_ind h_from h_read h_trans ih =>
      intro t ht
      by_cases hte : t = π₀.length
      · subst t
        have hget : ((π₀ ++ [step]).get ⟨π₀.length, by simp⟩) = step := by
          simp [List.getElem_append_right, List.getElem_cons_zero]
        rw [hget]
        have hcfg : cfg₀ = CBTM.configAt M input (π₀ ++ [step]) π₀.length := by
          have h1 : cfg₀ = CBTM.configAt M input π₀ π₀.length := tapeSteps_cfg_eq_configAt h_ind
          rw [h1]
          rw [configAt_append_left π₀ step (by omega)]
        rw [hcfg] at h_trans
        exact h_trans
      · have ht₀ : t < π₀.length := by
          simp [List.length_append] at ht
          omega
        have hget : ((π₀ ++ [step]).get ⟨t, by simp; omega⟩) = π₀.get ⟨t, ht₀⟩ := by
          exact List.getElem_append_left (α := TransitionStep) (as := π₀) (bs := [step])
            (i := t) ht₀
        rw [hget]
        have hpre : (π₀ ++ [step]).take t = π₀.take t := by
          rw [List.take_append_of_le_length (by exact Nat.le_of_lt ht₀)]
        simpa only [configAt_eq_of_take_eq (M := M) (input := input) (t := t) hpre] using ih t ht₀

/-- **对齐域 P 侧分离核心**：含虚部标记的语言不在 P_F。

证明：若受限机 M 正确且接受含 α 的 qFourAlpha，取其接受路径。若路径访问位置 3，
则首次访问时该格仍为 α（持久性引理），该步读 α 且转移非空 ⇒ α ∈ 字母表，
与受限机字母表 ⊆ {zero, one} 矛盾；若从不访问位置 3，则由"未读位置翻转不改
接受性"（`tapeAccepts_insensitive_to_unread_update`）得 M 接受 qFourZero，
与 M 在 qFourZero 上的正确性（qFourZero 不含虚部标记）矛盾。 -/
theorem containsImTrueAligned_not_in_P_F : ¬ IsP_F ContainsImTrueAligned := by
  classical
  rintro ⟨M, hrest, _hpoly, hcorr⟩
  have hacc : M.tapeAccepts qFourAlpha :=
    (hcorr qFourAlpha qFourAlpha_aligned).2 qFourAlpha_mem
  rcases hacc with ⟨π, cfg, hr, ha⟩
  have hsteps : SymToF4.TapeSteps M qFourAlpha (initialConfig M qFourAlpha) π cfg :=
    (SymToF4.tapeSteps_initial_iff M qFourAlpha π cfg).2 hr
  by_cases hvisit : ∃ t, t < π.length ∧ (CBTM.configAt M qFourAlpha π t).headPos = (3 : ℤ)
  · -- 访问 ⇒ 首次访问时读到 α ⇒ α ∈ 字母表 ⇒ 矛盾
    obtain ⟨t, ht, hpos⟩ := hvisit
    let P : ℕ → Prop := fun u =>
      u < π.length ∧ (CBTM.configAt M qFourAlpha π u).headPos = (3 : ℤ)
    have hP : ∃ u, P u := ⟨t, ht, hpos⟩
    let t₀ := Nat.find hP
    have ht₀ : P t₀ := Nat.find_spec hP
    have hmin : ∀ u, u < t₀ → ¬ P u := fun u hu => Nat.find_min hP hu
    have hskip₀ : ∀ u, u < t₀ → (CBTM.configAt M qFourAlpha π u).headPos ≠ (3 : ℤ) := by
      intro u hu h3
      exact hmin u hu ⟨by omega, h3⟩
    have hpers := configAt_tapeAt_of_no_visit (M := M) (input := qFourAlpha) (π := π)
      (i := (3 : ℤ)) t₀ (by omega) hskip₀
    have hread := tapeSteps_readSym_at hsteps t₀ ht₀.1
    have hα : (π.get ⟨t₀, ht₀.1⟩).readSym = F4.alpha := by
      rw [hread, ht₀.2, hpers]
      simp [CBTMConfig.tapeAt, initialConfig, initialTapeOf, qFourAlpha, F4.zero, F4.alpha]
    have hres := tapeSteps_result_at hsteps t₀ ht₀.1
    have hcell : (CBTM.configAt M qFourAlpha π t₀).tapeAt
        (CBTM.configAt M qFourAlpha π t₀).headPos = F4.alpha := by
      rw [← hread]
      exact hα
    have homega : F4.alpha ∈ M.alphabet := by
      have hn : (M.transition ((CBTM.configAt M qFourAlpha π t₀).state,
          (CBTM.configAt M qFourAlpha π t₀).tapeAt
            (CBTM.configAt M qFourAlpha π t₀).headPos,
          (CBTM.configAt M qFourAlpha π t₀).headPos)).Nonempty := ⟨_, hres⟩
      rw [hcell, ht₀.2] at hn
      exact mem_alphabet_of_transition_nonempty M _ F4.alpha _ hn
    have hsub : F4.alpha ∈ ({F4.zero, F4.one} : Finset F4) := hrest.h_alphabet_subset homega
    simp [F4.zero, F4.one] at hsub
    rcases hsub with h | h <;> exact absurd h (by decide)
  · -- 不访问 ⇒ 翻转位置 3 得 qFourZero ⇒ 矛盾
    have hskip : ∀ t, t < π.length → (CBTM.configAt M qFourAlpha π t).headPos ≠ (3 : ℤ) := by
      intro t ht h3
      exact hvisit ⟨t, ht, h3⟩
    have hinit : ∀ j : ℤ, j ≠ (3 : ℤ) →
        (initialConfig M qFourAlpha).tapeAt j = (initialConfig M qFourZero).tapeAt j := by
      intro j hj
      simp only [CBTMConfig.tapeAt, initialConfig, initialTapeOf]
      by_cases hb : 0 ≤ j ∧ j.toNat < qFourAlpha.length
      · rw [dif_pos hb]
        have hb' : 0 ≤ j ∧ j.toNat < qFourZero.length :=
          ⟨hb.1, by simpa [qFourAlpha, qFourZero] using hb.2⟩
        rw [dif_pos hb']
        have hne : j.toNat ≠ 3 := by
          intro h3
          exact hj (by omega)
        have hlt : j.toNat < 4 := by simpa [qFourAlpha] using hb.2
        have hcases : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 := by omega
        rcases hcases with h | h | h
        · simp [h, qFourAlpha, qFourZero, F4.zero]
        · simp [h, qFourAlpha, qFourZero, F4.zero]
        · simp [h, qFourAlpha, qFourZero, F4.zero]
      · rw [dif_neg hb]
        have hb' : ¬ (0 ≤ j ∧ j.toNat < qFourZero.length) := by
          intro h
          exact hb ⟨h.1, by simpa [qFourAlpha, qFourZero] using h.2⟩
        rw [dif_neg hb']
    have hacc₁ : M.tapeAccepts qFourZero :=
      tapeAccepts_insensitive_to_unread_update hr ha hinit hskip
    exact qFourZero_not_mem ((hcorr qFourZero qFourZero_aligned).1 hacc₁)

/-- 含虚部标记的对齐语言在对齐域 BQP 中。 -/
theorem containsImTrueAligned_in_bqp : IsBQP_aligned ContainsImTrueAligned := by
  refine ⟨qContainsImTrue, ?_⟩
  intro w hal
  constructor
  · intro hw
    obtain ⟨_, hex⟩ := hw
    refine ⟨⟨0, pow_pos (by decide : (0 : ℕ) < 2) w.length⟩, ?_⟩
    change anyImBit (toBits w) = true
    rw [anyImBit_toBits_iff]
    exact hex
  · rintro ⟨v, hv⟩
    change anyImBit (toBits w) = true at hv
    rw [anyImBit_toBits_iff] at hv
    exact ⟨hal, hv⟩

/-- **框架内分离（以仓库 P_F 为准）：BQP_F ⊄ P_F**（见证 = 含 α 的符号对齐串）。 -/
theorem bqp_ne_P_F : ∃ L : Set (List F4), IsBQP_aligned L ∧ ¬ IsP_F L :=
  ⟨ContainsImTrueAligned, containsImTrueAligned_in_bqp, containsImTrueAligned_not_in_P_F⟩

/-- **框架内严格包含**：`P_F ⊆ BQP_F` 且 `BQP_F ⊄ P_F`，即 `P_F ⊊ BQP_F`。 -/
theorem p_F_lt_bqp : P_F ⊆ BQP_F_aligned ∧ ¬ (BQP_F_aligned ⊆ P_F) := by
  refine ⟨p_F_subset_bqp, ?_⟩
  intro hsub
  obtain ⟨L, hB, hP⟩ := bqp_ne_P_F
  exact hP (hsub hB)

/-- **框架内的 P ≠ BQP**（以仓库 `P_F` 与一次选择 `BQP_F` 语义为准）。 -/
theorem framework_p_neq_bqp : P_F ≠ BQP_F_aligned := by
  intro h
  have hnot : ¬ (BQP_F_aligned ⊆ P_F) := p_F_lt_bqp.2
  apply hnot
  intro L hL
  rw [h]
  exact hL

/-- `BQP_F` 的判定语义恰含**一层**选择（κ = 1）：一次对 `Fin (2^|w|)` 的存在量词加确定性验证。 -/
theorem bqp_aligned_one_choice (L : Set (List F4)) (h : IsBQP_aligned L) :
    ∃ Q : QChoiceMachine, ∀ w : List F4, IsSymbolAligned w →
      (L w ↔ ∃ v : Fin (2 ^ w.length), Q.check (toBits w) (bitsOf w.length v) = true) := h

end QChoice
end Mp
