/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.CBTM

/-!
# QC：选择层数 κ 的演算（纲领 1）

本文件把"判决所需的选择层数"（κ）在 ACC₀-CBTM 上形式化为一层可达关系：

* `BranchStep M c c'`：一步**分支步**——`M.next c c'` 且当前读到符号的虚部为 `1`；
* `QuietStep M c c'`：一步**确定性步**——`M.next c c'` 且当前读到符号的虚部为 `0`；
* `RunsWith M c k c'`：从 `c` 到 `c'` 存在一条**分支步数不超过 `k`** 的计算；
* `KappaLe M k`：`M` 的所有可达格局都能用不超过 `k` 层选择到达。

主要机检结论：

* `kappa_le_zero_iff`：**κ ≤ 0 当且仅当机器是确定性的**（每个格局至多一个后继）；
* `zero_kappa_no_branch`：`KappaLe M 0` 的机器**不可能**发生分支步；
* `runsWith_mono` / `runsWith_trans` / `kappaLe_mono` / `kappaLe_trans`：
  层数的单调性与合成律；
* `runsWith_quiet_prefix` / `runsWith_quiet_suffix` / `runsWith_branch_suffix`：
  确定性步不改变层数，分支步使层数加一；
* `runsWith_zero_comparable`：同一格局出发的两条 0 层计算**路径相同**（终点互为后缀），
  这是"0 层 = 确定性"的精确内容；
* `runsWith_zero_of_mark`：若当前格局读到分支标记，则 0 层计算只能原地不动。

## 与原始提法的两处必要修正（均为机检结论的强制要求）

**修正 A（`k` 是上界而非精确计数）。** 原始提法要求 `refl (c) : RunsWith M c 0 c`（只允许
`k = 0`）。在这样的精确计数版本下，`runsWith_mono`（`k ≤ k'` 时 `k` 层 run 也是 `k'` 层 run）
**不成立**：机器可以没有任何分支步（例如 `Machine` 中所有读到符号虚部恒为 `false` 的纯确定性
机器），此时不存在 `RunsWith M c 1 c'`，于是无法从 `RunsWith M c 0 c'` 得到
`RunsWith M c 1 c'`。因此本文件取标准的上界形式：`refl` 对任意 `k` 成立，于是
`RunsWith M c k c'` 恰恰读作"分支步数 ≤ k"。层数语义（κ = 所需选择层数的上界）不变。

**修正 B（`runsWith_zero_det` 的陈述）。** 原始提法的
`RunsWith M c 0 c'` 与 `RunsWith M c 0 c''` ⇒ `c' = c''` **在一般情况下为假**：确定性静默步
的链可以有不同长度，两条 0 层 run 会停在确定性链的不同位置（见本文件末尾的机检反例
`runsWith_zero_det_counterexample`，它给出一个真实 `Machine` 上的 `c' ≠ c''`）。
0 层确定性的正确表述是本文件的：

* `runsWith_zero_comparable`：两条 0 层 run 的终点在同一条确定性链上（互为后缀）——
  计算**路径**唯一，只有长度不定；
* `runsWith_zero_of_mark`：读到分支标记的格局没有非平凡的 0 层 run（这正是
  `zero_kappa_no_branch` 所需的引理）；
* 推论 `runsWith_zero_det_of_terminal`：两条 0 层 run 若都停在**终止格局**，则终点相同
  （这是原始提法在"跑到停"语义下的正确版本）。
-/

set_option autoImplicit false

namespace QC
namespace Kappa

/-! ## 定义：分支步、确定性步、κ 层可达、κ 上界 -/

/-- 分支步：读到虚部 `1` 的一步（公理 2.1 的触发点）。 -/
def BranchStep (M : Machine) (c c' : Config) : Prop := M.next c c' ∧ (Read c).im = true

/-- 确定性步：读到虚部 `0` 的一步（公理 2.1 对偶的"格局不分裂"点）。 -/
def QuietStep (M : Machine) (c c' : Config) : Prop := M.next c c' ∧ (Read c).im = false

/-- `RunsWith M c k c'`：从 `c` 到 `c'` 存在一条**分支步数不超过 `k`** 的计算。

三个构造子分别是：空计算（任意 `k` 都算 0 层，`k` 是上界）、前缀一条确定性步
（层数不变）、前缀一条分支步（层数加一）。 -/
inductive RunsWith (M : Machine) : Config → Nat → Config → Prop
  | refl (c) (k) : RunsWith M c k c
  | quiet {c c' c'' k} : QuietStep M c c' → RunsWith M c' k c'' → RunsWith M c k c''
  | branch {c c' c'' k} : BranchStep M c c' → RunsWith M c' k c'' → RunsWith M c (k+1) c''

/-- `KappaLe M k`：`M` 的所有可达格局都能用不超过 `k` 层选择到达，即机器 `M` 的选择层数
`κ(M) ≤ k`。 -/
def KappaLe (M : Machine) (k : Nat) : Prop := ∀ c c', Reach M.next c c' → RunsWith M c k c'

/-! ## 基本投影 -/

/-- 定理 8：分支步蕴含读到虚部 `1`（定义级）。 -/
theorem branch_step_has_mark {M : Machine} {c c' : Config} (h : BranchStep M c c') :
    (Read c).im = true := h.2

/-- 确定性步读到虚部 `0`（定义级）。 -/
theorem quiet_step_no_mark {M : Machine} {c c' : Config} (h : QuietStep M c c') :
    (Read c).im = false := h.2

/-! ## 单步单项引理：确定性步不改变层数，分支步使层数加一 -/

/-- 定理 5a：**确定性步前缀**不改变层数（构造子直接给出）。 -/
theorem runsWith_quiet_prefix {M : Machine} {c c' c'' : Config} {k : Nat}
    (hs : QuietStep M c c') (h : RunsWith M c' k c'') : RunsWith M c k c'' :=
  RunsWith.quiet hs h

/-- 定理 5b：**确定性步后缀**不改变层数。 -/
theorem runsWith_quiet_suffix {M : Machine} {c c' c'' : Config} {k : Nat}
    (h : RunsWith M c k c') (hs : QuietStep M c' c'') : RunsWith M c k c'' := by
  revert hs
  induction h with
  | refl c k => intro hs; exact RunsWith.quiet hs (RunsWith.refl c'' k)
  | quiet hstep hsub ih => intro hs; exact RunsWith.quiet hstep (ih hs)
  | branch hstep hsub ih => intro hs; exact RunsWith.branch hstep (ih hs)

/-- 分支步后缀使层数加一（与 `runsWith_quiet_suffix` 对称）。 -/
theorem runsWith_branch_suffix {M : Machine} {c c' c'' : Config} {k : Nat}
    (h : RunsWith M c k c') (hb : BranchStep M c' c'') : RunsWith M c (k+1) c'' := by
  revert hb
  induction h with
  | refl c k => intro hb; exact RunsWith.branch hb (RunsWith.refl c'' k)
  | quiet hstep hsub ih => intro hb; exact RunsWith.quiet hstep (ih hb)
  | branch hstep hsub ih => intro hb; exact RunsWith.branch hstep (ih hb)

/-! ## 层数的单调性（定理 3）与合成律（定理 4） -/

/-- 层数 +1 仍是同一计算（上界语义下唯一需要的填充引理）。 -/
theorem runsWith_mono_succ {M : Machine} {c c' : Config} {k : Nat}
    (h : RunsWith M c k c') : RunsWith M c (k+1) c' := by
  induction h with
  | refl c k => exact RunsWith.refl c (k+1)
  | quiet hstep _ ih => exact RunsWith.quiet hstep ih
  | branch hstep _ ih => exact RunsWith.branch hstep ih

/-- 定理 3：`k ≤ k'` 时，`k` 层的计算也是 `k'` 层的计算。 -/
theorem runsWith_mono {M : Machine} {c c' : Config} {k k' : Nat}
    (h : RunsWith M c k c') (hk : k ≤ k') : RunsWith M c k' c' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact runsWith_mono_succ ih

/-- 定理 4：层数合成律——先 `k` 层再 `l` 层是 `k + l` 层。 -/
theorem runsWith_trans {M : Machine} {c c₁ c' : Config} {k l : Nat}
    (h₁ : RunsWith M c k c₁) (h₂ : RunsWith M c₁ l c') : RunsWith M c (k + l) c' := by
  revert h₂
  induction h₁ with
  | refl c k => intro h₂; exact runsWith_mono h₂ (Nat.le_add_left l k)
  | quiet hstep hsub ih => intro h₂; exact RunsWith.quiet hstep (ih h₂)
  | branch hstep hsub ih =>
      intro h₂
      rw [Nat.add_right_comm]
      exact RunsWith.branch hstep (ih h₂)

/-! ## 0 层计算：唯一路径（原始 `runsWith_zero_det` 的正确版本） -/

/-- 0 层计算里的每一步都是确定性步；特别地，若当前格局读到分支标记，则 0 层计算只能
原地不动。 -/
theorem runsWith_zero_of_mark {M : Machine} {c c' : Config}
    (hm : (Read c).im = true) (h : RunsWith M c 0 c') : c' = c := by
  cases h with
  | refl c k => rfl
  | quiet hstep _ => exact Bool.noConfusion (hm.symm.trans hstep.2)

/-- 确定性链（只由确定性步构成的计算，步数不定）。 -/
inductive QuietChain (M : Machine) : Config → Config → Prop
  | refl (c) : QuietChain M c c
  | step {c c' c''} : QuietStep M c c' → QuietChain M c' c'' → QuietChain M c c''

/-- 0 层计算就是确定性链（对任意层数上界 `k` 的版本：`k = 0` 时全部步都是确定性步）。 -/
theorem quietChain_of_runsWith_aux {M : Machine} :
    ∀ {c c' : Config} {k : Nat}, RunsWith M c k c' → k = 0 → QuietChain M c c' := by
  intro c c' k h
  induction h with
  | refl c k => intro _; exact QuietChain.refl c
  | quiet hstep _ ih => intro hk; exact QuietChain.step hstep (ih hk)
  | branch _ _ ih => intro hk; exact Nat.noConfusion hk

/-- 0 层计算就是确定性链。 -/
theorem quietChain_of_runsWith {M : Machine} {c c' : Config}
    (h : RunsWith M c 0 c') : QuietChain M c c' :=
  quietChain_of_runsWith_aux h rfl

/-- 确定性链是 0 层计算。 -/
theorem runsWith_of_quietChain {M : Machine} {c c' : Config}
    (h : QuietChain M c c') : RunsWith M c 0 c' := by
  induction h with
  | refl c => exact RunsWith.refl c 0
  | step hstep _ ih => exact RunsWith.quiet hstep ih

/-- 确定性链的**路径唯一性**：从同一格局出发的两条确定性链，终点互为后缀。 -/
theorem quietChain_comparable {M : Machine} {c c' c'' : Config}
    (h₁ : QuietChain M c c') (h₂ : QuietChain M c c'') :
    QuietChain M c' c'' ∨ QuietChain M c'' c' := by
  revert h₂
  induction h₁ with
  | refl c => intro h₂; exact Or.inl h₂
  | step hstep hsub ih =>
      intro h₂
      cases h₂ with
      | refl => exact Or.inr (QuietChain.step hstep hsub)
      | step hstep₂ hsub₂ =>
          have hd : _ = _ := M.quiet _ hstep.2 _ _ hstep.1 hstep₂.1
          subst hd
          exact ih hsub₂

/-- **`runsWith_zero_det` 的正确版本**：同一格局出发的两条 0 层计算，终点在同一条
确定性链上（互为后缀）——计算路径唯一，长度不定。

原始提法断言两条 0 层 run 的终点相等；该断言一般为假，见
`runsWith_zero_det_counterexample`。 -/
theorem runsWith_zero_comparable {M : Machine} {c c' c'' : Config}
    (h₁ : RunsWith M c 0 c') (h₂ : RunsWith M c 0 c'') :
    RunsWith M c' 0 c'' ∨ RunsWith M c'' 0 c' := by
  rcases quietChain_comparable (quietChain_of_runsWith h₁) (quietChain_of_runsWith h₂)
    with h | h
  · exact Or.inl (runsWith_of_quietChain h)
  · exact Or.inr (runsWith_of_quietChain h)

/-- 若格局没有后继，则从它出发的 0 层计算只能原地不动。 -/
theorem runsWith_zero_eq_of_no_next {M : Machine} {c c' : Config}
    (h : RunsWith M c 0 c') (t : ∀ d, ¬ M.next c d) : c' = c := by
  cases h with
  | refl c k => rfl
  | quiet hstep _ => exact absurd hstep.1 (t _)

/-- **原始 `runsWith_zero_det` 在"跑到停"语义下的正确版本**：若两条 0 层计算都停在
终止格局（无后继），则终点相同。 -/
theorem runsWith_zero_det_of_terminal {M : Machine} {c c' c'' : Config}
    (h₁ : RunsWith M c 0 c') (h₂ : RunsWith M c 0 c'')
    (t₁ : ∀ d, ¬ M.next c' d) (t₂ : ∀ d, ¬ M.next c'' d) : c' = c'' := by
  rcases runsWith_zero_comparable h₁ h₂ with h | h
  · exact (runsWith_zero_eq_of_no_next h t₁).symm
  · exact runsWith_zero_eq_of_no_next h t₂

/-! ## κ 上界的性质（定理 2、6、7、9） -/

/-- 定理 6：`KappaLe` 关于层数单调。 -/
theorem kappaLe_mono {M : Machine} {k k' : Nat} (h : KappaLe M k) (hk : k ≤ k') :
    KappaLe M k' := by
  intro c c' hr
  exact runsWith_mono (h c c' hr) hk

/-- 定理 7：`KappaLe` 的合成律 `KappaLe M k → KappaLe M l → KappaLe M (k+l)`。 -/
theorem kappaLe_trans {M : Machine} {k l : Nat} (hk : KappaLe M k) (hl : KappaLe M l) :
    KappaLe M (k + l) := by
  intro c c' hr
  exact runsWith_trans (hk c c (Reach.refl c)) (hl c c' hr)

/-- 若每个格局至多一个后继，则任何后继步都读到虚部 `0`。

否则 `trigger` 会给出两个相异后继，与后继唯一矛盾。 -/
theorem read_eq_false_of_unique_next (M : Machine)
    (hdet : ∀ c c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂)
    {b d : Config} (_ : M.next b d) : (Read b).im = false := by
  cases hb : (Read b).im
  · rfl
  · exfalso
    obtain ⟨d₁, d₂, hd₁, hd₂, hne⟩ := M.trigger b hb
    exact hne (hdet b d₁ d₂ hd₁ hd₂)

/-- 定理 2：**κ ≤ 0 当且仅当机器确定性**（每个格局至多一个后继）。

正向：若存在两个相异后继，`trigger` 给出读到虚部 `1`，而 0 层计算从带标记的格局出发
只能原地不动（`runsWith_zero_of_mark`），矛盾。
反向：确定性机器中任何一步都读到虚部 `0`（`read_eq_false_of_unique_next`），
故可达性沿确定性步分解，层数始终为 0。 -/
theorem kappa_le_zero_iff (M : Machine) :
    KappaLe M 0 ↔ ∀ c c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ := by
  constructor
  · intro hk c c₁ c₂ h₁ h₂
    cases him : (Read c).im
    · exact M.quiet c him c₁ c₂ h₁ h₂
    · have hR₁ : RunsWith M c 0 c₁ := hk c c₁ (Reach.tail (Reach.refl c) h₁)
      have hR₂ : RunsWith M c 0 c₂ := hk c c₂ (Reach.tail (Reach.refl c) h₂)
      exact (runsWith_zero_of_mark him hR₁).trans (runsWith_zero_of_mark him hR₂).symm
  · intro hdet c c' hr
    induction hr with
    | refl => exact RunsWith.refl c 0
    | tail _ hstep ih =>
        exact runsWith_quiet_suffix ih
          ⟨hstep, read_eq_false_of_unique_next M hdet hstep⟩

/-- 定理 9：若 `κ ≤ 0`，则**任何**分支步都不可能发生。 -/
theorem zero_kappa_no_branch {M : Machine} (hk : KappaLe M 0) {c c' : Config} :
    ¬ BranchStep M c c' := by
  intro hb
  have hm : (Read c).im = true := hb.2
  obtain ⟨d₁, d₂, hd₁, hd₂, hne⟩ := M.trigger c hm
  have r₁ : RunsWith M c 0 d₁ := hk c d₁ (Reach.tail (Reach.refl c) hd₁)
  have r₂ : RunsWith M c 0 d₂ := hk c d₂ (Reach.tail (Reach.refl c) hd₂)
  exact hne ((runsWith_zero_of_mark hm r₁).trans (runsWith_zero_of_mark hm r₂).symm)

/-! ## 机检反例：原始 `runsWith_zero_det` 的陈述为假 -/

/-- 反例机器使用的读出符号：实部 `0`、虚部 `false`。 -/
def fresh : Symbol := { re := 0, im := false }

/-- 反例机器的确定性后继：读写头格位写入 `fresh`（虚部 `false`），状态加一。 -/
def quietSucc (c : Config) : Config where
  tape := fun n => if n = c.head then fresh else c.tape n
  head := c.head
  state := c.state + 1

/-- 反例机器的后继关系：读到 `b = 1` 时给两个相异后继（状态相同、读写头位置不同），
读到 `b = 0` 时给唯一后继。 -/
def exNext (c c' : Config) : Prop :=
  ((Read c).im = true ∧
    (c' = quietSucc c ∨ c' = { quietSucc c with head := c.head + 1 })) ∨
  ((Read c).im = false ∧ c' = quietSucc c)

/-- 满足 `Machine` 全部公理的反例机器。 -/
def exMachine : Machine where
  next := exNext
  trigger := by
    intro c h
    refine ⟨quietSucc c, { quietSucc c with head := c.head + 1 }, ?_, ?_, ?_⟩
    · exact Or.inl ⟨h, Or.inl rfl⟩
    · exact Or.inl ⟨h, Or.inr rfl⟩
    · intro heq
      have hhead : c.head = c.head + 1 := congrArg Config.head heq
      exact Nat.succ_ne_self c.head hhead.symm
  quiet := by
    intro c h c₁ c₂ h₁ h₂
    have e₁ : c₁ = quietSucc c := by
      rcases h₁ with ⟨ht, _⟩ | ⟨_, he⟩
      · rw [h] at ht; exact Bool.noConfusion ht
      · exact he
    have e₂ : c₂ = quietSucc c := by
      rcases h₂ with ⟨ht, _⟩ | ⟨_, he⟩
      · rw [h] at ht; exact Bool.noConfusion ht
      · exact he
    rw [e₁, e₂]
  frame := by
    intro c c' h n hn
    rcases h with ⟨_, he⟩ | ⟨_, he⟩
    · rcases he with he | he
      · subst he
        show (if n = c.head then fresh else c.tape n) = c.tape n
        rw [if_neg hn]
      · subst he
        show (if n = c.head then fresh else c.tape n) = c.tape n
        rw [if_neg hn]
    · subst he
      show (if n = c.head then fresh else c.tape n) = c.tape n
      rw [if_neg hn]
  project := by
    intro c c' h him
    rcases h with ⟨ht, _⟩ | ⟨_, he⟩
    · rw [him] at ht; exact Bool.noConfusion ht
    · subst he
      show (if c.head = c.head then fresh else c.tape c.head).im = false
      rw [if_pos rfl]
      rfl

/-- 反例链的起点：带恒为 `fresh`（虚部 `false`）。 -/
def c₀ : Config := { tape := fun _ => fresh, head := 0, state := 0 }

/-- 反例链第二点（由起点确定性一步到达）。 -/
def c₁ : Config := quietSucc c₀

/-- 反例链第三点（由第二点确定性一步到达）。 -/
def c₂ : Config := quietSucc c₁

/-- 反例链第一步是确定性步。 -/
theorem quietStep_c₀_c₁ : QuietStep exMachine c₀ c₁ :=
  ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩

/-- 反例链第二步是确定性步。 -/
theorem quietStep_c₁_c₂ : QuietStep exMachine c₁ c₂ :=
  ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩

/-- 反例链第二、三点互不相同（控制状态不同）。 -/
theorem c₁_ne_c₂ : c₁ ≠ c₂ := by
  intro h
  have hstate : c₁.state = c₂.state := congrArg Config.state h
  have h₁ : c₁.state = 1 := rfl
  have h₂ : c₂.state = 2 := rfl
  rw [h₁, h₂] at hstate
  exact absurd hstate (by decide)

/-- **机检反例（定理 1 的原始陈述为假）**：存在一台合法的 CBTM 与一个格局 `c`，
使得 `c` 有两条 0 层计算分别停在**不同**的格局 `c' ≠ c''`。

这正是原始提法 `runsWith_zero_det`（两条 0 层 run 终点相同）不能成立的原因：
确定性保证的是**路径唯一**（`runsWith_zero_comparable`），不是"终点唯一独立于步数"。 -/
theorem runsWith_zero_det_counterexample :
    ∃ (M : Machine) (c c' c'' : Config),
      RunsWith M c 0 c' ∧ RunsWith M c 0 c'' ∧ c' ≠ c'' :=
  ⟨exMachine, c₀, c₁, c₂,
    RunsWith.quiet quietStep_c₀_c₁ (RunsWith.refl c₁ 0),
    RunsWith.quiet quietStep_c₀_c₁ (RunsWith.quiet quietStep_c₁_c₂ (RunsWith.refl c₂ 0)),
    c₁_ne_c₂⟩

/-- 由上面的反例：原始提法 `runsWith_zero_det` 作为**全称命题**是假的。 -/
theorem runsWith_zero_det_not_true :
    ¬ (∀ (M : Machine) (c c' c'' : Config),
        RunsWith M c 0 c' → RunsWith M c 0 c'' → c' = c'') := by
  intro h
  obtain ⟨M, c, c', c'', h₁, h₂, hne⟩ := runsWith_zero_det_counterexample
  exact hne (h M c c' c'' h₁ h₂)

/-! ## 附录：原始提法（精确计数 `refl`）的两个机检反例

原始提法的 `RunsWith` 只允许 `refl (c) : RunsWith M c 0 c`（层数是精确分支步数）。
本附录机检该版本下**定理 1 与定理 3 都不成立**，因此正文的修正 A、B 是必需的：
即使换回"精确计数"定义，`runsWith_zero_det` 仍然是假的（`runsExact_zero_not_det`），
而 `runsWith_mono` 依然不可证（`runsExact_mono_false`）。 -/

/-- 原始提法的定义：`refl` 只允许 `k = 0`（层数 = 精确分支步数）。 -/
inductive RunsExact (M : Machine) : Config → Nat → Config → Prop
  | refl (c) : RunsExact M c 0 c
  | quiet {c c' c'' k} : QuietStep M c c' → RunsExact M c' k c'' → RunsExact M c k c''
  | branch {c c' c'' k} : BranchStep M c c' → RunsExact M c' k c'' → RunsExact M c (k+1) c''

/-- 在"确定性步的终点仍读到虚部 `0`"这一不变式下，精确计数版的层数必须为 0。 -/
theorem runsExact_eq_zero_of_closed {M : Machine} {c c' : Config} {k : Nat}
    (h : RunsExact M c k c')
    (hclosed : ∀ d d', (Read d).im = false → QuietStep M d d' → (Read d').im = false)
    (h0 : (Read c).im = false) : k = 0 := by
  revert h0
  induction h with
  | refl c => intro _; rfl
  | quiet hstep _ ih => intro h0; exact ih (hclosed _ _ h0 hstep)
  | branch hstep _ ih =>
      intro h0
      exact absurd hstep.2 (by rw [h0]; decide)

/-- 反例机器中确定性步的终点读到虚部 `0`（`quietSucc` 在读写头格位写入 `fresh`）。 -/
theorem exMachine_quietSucc_read_false {d d' : Config} (hs : QuietStep exMachine d d') :
    (Read d').im = false := by
  have hd : d' = quietSucc d := by
    rcases hs.1 with ⟨ht, _⟩ | ⟨_, he⟩
    · rw [hs.2] at ht; exact Bool.noConfusion ht
    · exact he
  subst hd
  show (if d.head = d.head then fresh else d.tape d.head).im = false
  rw [if_pos rfl]
  rfl

/-- `c₀ → c₁` 是精确计数版的 0 层计算。 -/
theorem runsExact_c₀_c₁ : RunsExact exMachine c₀ 0 c₁ :=
  RunsExact.quiet quietStep_c₀_c₁ (RunsExact.refl c₁)

/-- `c₀ → c₁ → c₂` 是精确计数版的 0 层计算。 -/
theorem runsExact_c₀_c₂ : RunsExact exMachine c₀ 0 c₂ :=
  RunsExact.quiet quietStep_c₀_c₁
    (RunsExact.quiet quietStep_c₁_c₂ (RunsExact.refl c₂))

/-- **定理 3 在原始精确计数定义下不成立**：有 `0 ≤ 1`、`RunsExact M c 0 c'`
但没有 `RunsExact M c 1 c'`。 -/
theorem runsExact_mono_false :
    ∃ (M : Machine) (c c' : Config) (k k' : Nat),
      k ≤ k' ∧ RunsExact M c k c' ∧ ¬ RunsExact M c k' c' := by
  refine ⟨exMachine, c₀, c₁, 0, 1, Nat.zero_le 1, runsExact_c₀_c₁, ?_⟩
  intro h
  have hz : (1 : Nat) = 0 :=
    runsExact_eq_zero_of_closed h (fun _ _ _ hs => exMachine_quietSucc_read_false hs) rfl
  exact absurd hz (by decide)

/-- **定理 1 在原始精确计数定义下同样不成立**：两条 0 层精确计算的终点不同。 -/
theorem runsExact_zero_not_det :
    ∃ (M : Machine) (c c' c'' : Config),
      RunsExact M c 0 c' ∧ RunsExact M c 0 c'' ∧ c' ≠ c'' :=
  ⟨exMachine, c₀, c₁, c₂, runsExact_c₀_c₁, runsExact_c₀_c₂, c₁_ne_c₂⟩

/-! ## 公理审计 -/

#print axioms branch_step_has_mark
#print axioms runsWith_quiet_prefix
#print axioms runsWith_quiet_suffix
#print axioms runsWith_branch_suffix
#print axioms runsWith_mono_succ
#print axioms runsWith_mono
#print axioms runsWith_trans
#print axioms runsWith_zero_of_mark
#print axioms runsWith_zero_comparable
#print axioms runsWith_zero_det_of_terminal
#print axioms kappaLe_mono
#print axioms kappaLe_trans
#print axioms read_eq_false_of_unique_next
#print axioms kappa_le_zero_iff
#print axioms zero_kappa_no_branch
#print axioms runsWith_zero_det_counterexample
#print axioms runsWith_zero_det_not_true
#print axioms runsExact_eq_zero_of_closed
#print axioms runsExact_mono_false
#print axioms runsExact_zero_not_det

end Kappa
end QC
