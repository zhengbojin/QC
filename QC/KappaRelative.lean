/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.KappaEncoding

/-!
# QC：κ 的相对全称定义 `KappaLeFrom`（选择层数唯一可用的度量）

## 为什么必须修正

`Kappa.KappaLe M k`（`QC.KappaStructure` 中定义）把 κ 量化为**全局**的：对**一切**
格局、**一切** `Reach M.next c c'` 都要求能用不超过 `k` 层到达。在 ACC₀-CBTM 的四条
公理下，全局 `KappaLe M 0` **恒为空**：

* `Machine.trigger` 是**全局**公理：任何读到虚部 `1` 的格局都必须分裂为两个相异后继；
* 带可以任意含有 token（如 `KappaEncoding.tokenCfg`），因此**任何**机器都存在读到
  token 的格局；
* 于是对**任何** `M : Machine` 都有 `¬ Kappa.KappaLe M 0`
  （`KappaEncoding.not_kappaLe_zero`）。

`KappaEncoding.KappaLeFrom` 已经把量化**相对化**到"从给定初始格局可达"的格局，但它
用的是存在式上界 `Kappa.RunsWith M c k c'`（"**存在一条**分支步数不超过 `k` 的 run"）。
存在式上界太弱：它只保证**某一条**路径便宜，而不保证**最坏**的那条 run 也不超过 `k`
层；非确定性的两条分支可能代价完全不同，用"存在一条便宜路径"定义 κ 会低估最坏分支
所需的选择层数。

## 本文件的定义（第 1 级）

* `RunsExact M c n c'`：从 `c` 到 `c'` 的一条**精确分支计数**的 run——`n` 恰是其中
  分支步的个数（`refl` 只允许 `n = 0`，`quiet` 步层数不变，`branch` 步层数加一）；
* `KappaLeFrom M c₀ k := ∀ c n, RunsExact M c₀ n c → n ≤ k`：**相对初始格局 `c₀`**
  出发的**每一条** run 的分支数都不超过 `k`（相对初始格局 + 全称 run）。

也就是说：κ 不是全局量（全局形式为空），也不是"存在便宜路径"的存在量（太弱），而是
"从初始格局出发的**一切** run 的分支步数之上界"。这是选择层数向量 `κ⃗` **唯一可用**
的定义。

## 主要机检结论

* **第 2 级（0 层刻画）**
  * `kappaLeFrom_zero_iff`：`KappaLeFrom M c₀ 0` 当且仅当从 `c₀` **可达**的每个格局
    的**每一步**都是 quiet 步（读到虚部 `0`）；
  * `kappaLeFrom_zero_det`：因此从 `c₀` 可达的格局后继唯一；
  * `quiet_run_unique`：此时从 `c₀` 出发的一切 run 的终点都落在**同一条**确定性链上
    （互为后缀）——精确计数版的"路径唯一"。
* **第 3 级（演算）**
  * `kappaLeFrom_mono`：`k ≤ k'` 时 `k` 的界也是 `k'` 的界；
  * `kappaLeFrom_trans`：从同一初始格局的两个界 `k`、`l` 合成 `k + l` 的界；
  * `kappaLeFrom_succ`（**真正有内容的合成律**）：若 `c₀` 的每个直接后继都有 `l` 界，
    则 `c₀` 有 `l + 1` 界；`kappaLeFrom_of_im_false` 强化：若 `c₀` 读数为 quiet，
    则 `l` 界已足够（不用加一）；
  * `kappaLeFrom_of_quietStep` / `kappaLeFrom_of_branchStep`：**前缀传递律**——
    quiet 前驱与后继同界，branch 前驱的界对后继减一；
  * `kappaLeFrom_zero_no_branch`：0 层的机器从 `c₀` 可达的格局上不可能发生分支步。
* **第 4 级（与全局形式的对比，说明相对形式不空）**
  * `not_global_kappaLe_zero`：`KappaEncoding.not_kappaLe_zero` 的重述——全局形式为空；
  * `encodingMachine_kappaLeFrom_e2_zero` / `kappaLeFrom_zero_nonempty` /
    `global_empty_relative_nonempty`：相对形式**不空**——在
    `KappaEncoding.encodingMachine` 的 `e2`（纯数据 `KappaEncoding.tape2`）初始格局上
    `KappaLeFrom … 0` 成立，于是"全局为空 vs 相对非空"的对比被机检；
  * `encoding_kappaLeFrom_of_kappaLeFrom`：本文件的全称定义蕴含
    `KappaEncoding.KappaLeFrom` 的存在式定义（前者严格更强、是正确的那一个）。

## 实现说明

* 只依赖工程已有的 `QC.CBTM` / `QC.KappaStructure` / `QC.KappaEncoding`，不引入新公理；
  文件末尾 `#print axioms` 给出审计（全部主定理只依赖 Lean 核心公理 `propext`、
  `Quot.sound`，部分甚至不依赖任何公理）。
* 全部证明均已完成：没有占位式证明，也没有使用编译器信任的判定捷径。
-/

set_option autoImplicit false

namespace QC
namespace KappaRelative

/-! ## 第 1 级：精确分支计数 run 与相对全称度量 -/

/-- `RunsExact M c n c'`：从 `c` 到 `c'` 的一条**精确分支计数**的 run，`n` 恰是其中
分支步的个数。

三个构造子：`refl`（空 run，只允许 `n = 0`——与上界版 `Kappa.RunsWith` 不同，这里是
精确计数）、`quiet`（确定性步，层数不变）、`branch`（分支步，层数加一）。

注：`KappaStructure` 的附录里已为反例机检给出同构的 `Kappa.RunsExact`；本文件在
自己的命名空间内重新给出同一归纳，使相对度量自包含、不依赖反例附录。 -/
inductive RunsExact (M : Machine) : Config → Nat → Config → Prop
  | refl (c) : RunsExact M c 0 c
  | quiet {c c' c'' k} : Kappa.QuietStep M c c' → RunsExact M c' k c'' → RunsExact M c k c''
  | branch {c c' c'' k} : Kappa.BranchStep M c c' → RunsExact M c' k c'' → RunsExact M c (k+1) c''

/-- `KappaLeFrom M c₀ k`：从初始格局 `c₀` 出发的**每一条** run 的分支步数都不超过 `k`。

这是 κ 的**相对初始格局 + 全称 run** 版本：`κ(M; c₀) ≤ k`。与全局的
`Kappa.KappaLe M k` 相比只量化从 `c₀` 可达的那部分计算（全局形式在现有公理下恒空，
见 `KappaEncoding.not_kappaLe_zero`）；与 `KappaEncoding.KappaLeFrom` 的存在式上界相比
量化了**一切** run（而不只是"存在一条便宜路径"）。 -/
def KappaLeFrom (M : Machine) (c₀ : Config) (k : Nat) : Prop :=
  ∀ c n, RunsExact M c₀ n c → n ≤ k

/-! ## 基础投影：run 与可达性、run 的尾部接续 -/

/-- 一步 + 一条链 = 链（"头部接续"版本；`Reach` 自带的 `tail` 是尾部接续）。

核心库没有 `Relation.ReflTransGen`，`QC.CBTM` 就地为 `Reach` 只定义了 `refl` / `tail`，
本引理补上头部接续，供 `runsExact_of_reach` 使用。 -/
theorem reach_cons {C : Type} {r : C → C → Prop} {a b c : C}
    (hstep : r a b) (h : Reach r b c) : Reach r a c := by
  induction h with
  | refl => exact Reach.tail (Reach.refl a) hstep
  | tail _ hstep₂ ih => exact Reach.tail ih hstep₂

/-- 精确计数的 run 是从起点到终点的可达链。 -/
theorem reach_of_runsExact {M : Machine} {c c' : Config} {n : Nat}
    (h : RunsExact M c n c') : Reach M.next c c' := by
  induction h with
  | refl c => exact Reach.refl c
  | quiet hstep _ ih => exact reach_cons hstep.1 ih
  | branch hstep _ ih => exact reach_cons hstep.1 ih

/-- 在 run 尾部接一条确定性步：层数不变。 -/
theorem runsExact_quiet_suffix {M : Machine} {c c' c'' : Config} {n : Nat}
    (h : RunsExact M c n c') (hs : Kappa.QuietStep M c' c'') :
    RunsExact M c n c'' := by
  revert hs
  induction h with
  | refl c => intro hs; exact RunsExact.quiet hs (RunsExact.refl c'')
  | quiet hstep _ ih => intro hs; exact RunsExact.quiet hstep (ih hs)
  | branch hstep _ ih => intro hs; exact RunsExact.branch hstep (ih hs)

/-- 在 run 尾部接一条分支步：层数加一。 -/
theorem runsExact_branch_suffix {M : Machine} {c c' c'' : Config} {n : Nat}
    (h : RunsExact M c n c') (hb : Kappa.BranchStep M c' c'') :
    RunsExact M c (n + 1) c'' := by
  revert hb
  induction h with
  | refl c => intro hb; exact RunsExact.branch hb (RunsExact.refl c'')
  | quiet hstep _ ih => intro hb; exact RunsExact.quiet hstep (ih hb)
  | branch hstep _ ih => intro hb; exact RunsExact.branch hstep (ih hb)

/-- 每条可达链都对应一条精确计数的 run。

证明对链的结构递归：在链尾接上最后一步，若该步读到虚部 `1`（`BranchStep`）则层数
加一，否则是 `QuietStep`、层数不变。中间格局需要用 `Reach.rec` 显式命名才能讨论其
读数（`induction` 会把中间格局变成不可访问名）。 -/
theorem runsExact_of_reach {M : Machine} {c c' : Config} (h : Reach M.next c c') :
    ∃ n, RunsExact M c n c' :=
  Reach.rec (motive := fun b _ => ∃ n, RunsExact M c n b)
    ⟨0, RunsExact.refl c⟩
    (fun {b b'} _pre step ih =>
      match ih with
      | ⟨n, hn⟩ =>
        if him : (Read b).im = true then
          ⟨n + 1, runsExact_branch_suffix hn ⟨step, him⟩⟩
        else
          ⟨n, runsExact_quiet_suffix hn ⟨step, by
            cases hh : (Read b).im
            · rfl
            · exact absurd hh him⟩⟩)
    h

/-! ## 第 2 级：0 层刻画 -/

/-- **第 2 级（0 层刻画）**：从 `c₀` 出发的相对 κ 为 0，当且仅当从 `c₀` 可达的
**每个**格局的**每一步**都读到虚部 `0`（即每一步都是 quiet 步）。

正向：若可达格局 `c` 读到虚部 `1`，任取它的后继 `c'`，把到 `c` 的精确 run 接上
这条分支步，就得到一条分支数 ≥ 1 的 run，与 0 层矛盾。
反向：若可达格局的每一步都 quiet，则归纳证明从可达格局出发的一切 run（从而从 `c₀`
出发的一切 run）的精确分支数都是 0。 -/
theorem kappaLeFrom_zero_iff (M : Machine) (c₀ : Config) :
    KappaLeFrom M c₀ 0 ↔
      ∀ c, Reach M.next c₀ c → ∀ c', M.next c c' → (Read c).im = false := by
  constructor
  · intro hk c hreach c' hnext
    by_cases him : (Read c).im = true
    · obtain ⟨n, hn⟩ := runsExact_of_reach hreach
      have hb : Kappa.BranchStep M c c' := ⟨hnext, him⟩
      have hrun : RunsExact M c₀ (n + 1) c' := runsExact_branch_suffix hn hb
      exact absurd (hk c' (n + 1) hrun) (Nat.not_succ_le_zero n)
    · have hf : (Read c).im = false := by
        cases hh : (Read c).im
        · rfl
        · exact absurd hh him
      exact hf
  · intro hquiet c n hrun
    have key : ∀ c, Reach M.next c₀ c → ∀ c' n, RunsExact M c n c' → n = 0 := by
      intro c hreach c' n hrun
      revert hreach
      induction hrun with
      | refl c => intro _; rfl
      | quiet hstep _ ih =>
          intro hreach
          exact ih (Reach.tail hreach hstep.1)
      | branch hstep _ ih =>
          intro hreach
          have hf : (Read _).im = false := hquiet _ hreach _ hstep.1
          exact absurd hstep.2 (by rw [hf]; decide)
    have hz : n = 0 := key c₀ (Reach.refl c₀) c n hrun
    exact Nat.le_of_eq hz

/-- **第 2 级（确定性推论）**：相对 0 层的机器从 `c₀` 可达的每个格局后继唯一。

这正是"0 层 = 确定性"的精确内容：所有可达步都读到虚部 `0`，由 `Machine.quiet`
公理后继唯一。 -/
theorem kappaLeFrom_zero_det {M : Machine} {c₀ : Config} (hk : KappaLeFrom M c₀ 0) :
    ∀ c, Reach M.next c₀ c → ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ := by
  intro c hreach c₁ c₂ h₁ h₂
  have hf : (Read c).im = false := (kappaLeFrom_zero_iff M c₀).mp hk c hreach c₁ h₁
  exact M.quiet c hf c₁ c₂ h₁ h₂

/-! ### "路径唯一"：所有 run 落在同一条确定性链上 -/

/-- 可达链的逐步分解：终点等于起点，或从起点先走一步再沿链到达终点。 -/
theorem reach_eq_or_step {M : Machine} {a b : Config} (h : Reach M.next a b) :
    b = a ∨ ∃ d, M.next a d ∧ Reach M.next d b :=
  Reach.rec (motive := fun b _ => b = a ∨ ∃ d, M.next a d ∧ Reach M.next d b)
    (Or.inl rfl)
    (fun {b b'} _pre step ih =>
      match ih with
      | Or.inl heq => Or.inr ⟨b', by rw [← heq]; exact step, Reach.refl b'⟩
      | Or.inr ⟨d, hd, hrd⟩ => Or.inr ⟨d, hd, Reach.tail hrd step⟩)
    h

/-- 后继唯一（在从 `c₀` 可达的格局上）时，从 `c₀` 出发的一切可达链的终点互相可比
（一条是另一条的后缀）——即从 `c₀` 出发的可达格局是一条"链"而不是一棵树。 -/
theorem reach_comparable_of_functional {M : Machine} {c₀ : Config}
    (hfun : ∀ c, Reach M.next c₀ c → ∀ d₁ d₂, M.next c d₁ → M.next c d₂ → d₁ = d₂) :
    ∀ {c₁ c₂ : Config}, Reach M.next c₀ c₁ → Reach M.next c₀ c₂ →
      Reach M.next c₁ c₂ ∨ Reach M.next c₂ c₁ :=
  fun {c₁ c₂} h₁ h₂ =>
  Reach.rec
    (motive := fun c₁ _ => ∀ c₂, Reach M.next c₀ c₂ →
      Reach M.next c₁ c₂ ∨ Reach M.next c₂ c₁)
    (fun c₂ h₂ => Or.inl h₂)
    (fun {b b'} pre step ih c₂ h₂ =>
      match ih c₂ h₂ with
      | Or.inl hbc =>
          match reach_eq_or_step hbc with
          | Or.inl heq => by
              have hstep : M.next c₂ b' := by rw [heq]; exact step
              exact Or.inr (Reach.tail (Reach.refl c₂) hstep)
          | Or.inr hd => by
              obtain ⟨d, hdstep, hrd⟩ := hd
              exact Or.inl ((hfun b pre d b' hdstep step) ▸ hrd)
      | Or.inr hcb => Or.inr (Reach.tail hcb step))
    h₁ c₂ h₂

/-- **第 2 级（可选，路径唯一）**：若从 `c₀` 可达的每一步都是 quiet 步，则从 `c₀`
出发的**一切** run 的终点都落在同一条确定性链上（互为后缀）——即"run 的起点链唯一，
只有停止位置不定"。

注意这是**精确计数**版 `RunsExact` 下能做到的最强陈述：如
`Kappa.runsWith_zero_det_counterexample`（`KappaStructure`）所机检，两条 0 层 run 的
终点可以不同。 -/
theorem quiet_run_unique {M : Machine} {c₀ : Config}
    (hquiet : ∀ c, Reach M.next c₀ c → ∀ c', M.next c c' → (Read c).im = false)
    {c₁ c₂ : Config} {n m : Nat}
    (h₁ : RunsExact M c₀ n c₁) (h₂ : RunsExact M c₀ m c₂) :
    Reach M.next c₁ c₂ ∨ Reach M.next c₂ c₁ :=
  reach_comparable_of_functional
    (fun c hrc d₁ d₂ hd₁ hd₂ => M.quiet c (hquiet c hrc d₁ hd₁) d₁ d₂ hd₁ hd₂)
    (reach_of_runsExact h₁) (reach_of_runsExact h₂)

/-! ## 第 3 级：层数演算 -/

/-- **第 3 级（单调性）**：`k ≤ k'` 时，`k` 层的界也是 `k'` 层的界。 -/
theorem kappaLeFrom_mono {M : Machine} {c₀ : Config} {k k' : Nat}
    (h : KappaLeFrom M c₀ k) (hk : k ≤ k') : KappaLeFrom M c₀ k' := by
  intro c n hrun
  exact Nat.le_trans (h c n hrun) hk

/-- **第 3 级（合成律）**：从同一初始格局的两个界 `k`、`l` 合成 `k + l` 的界。

说明：在全称度量下，`KappaLeFrom M c₀ k` 已经是对**一切** run 的界，因此任何一个
单独的界都已是全程界；`k + l` 的"加法合成"于是只能取其中一个界再加放（本定理用
`k` 的界，故 `l` 只起"放大"作用）。真正有内容的合成律是后继递归
`kappaLeFrom_succ`：每一步最多加一，故所有直接后继的界 `l` 给出当前格局的界 `l + 1`；
若当前读数为 quiet（不可能有分支步），则 `l` 即够（`kappaLeFrom_of_im_false`）。 -/
theorem kappaLeFrom_trans {M : Machine} {c₀ : Config} {k l : Nat}
    (hk : KappaLeFrom M c₀ k) (_hl : KappaLeFrom M c₀ l) :
    KappaLeFrom M c₀ (k + l) := by
  intro c n hrun
  exact Nat.le_trans (hk c n hrun) (Nat.le_add_right k l)

/-- **第 3 级（后继递归合成律，真正有内容的合成）**：若 `c₀` 的**每个直接后继**都
满足 `l` 层的相对界，则 `c₀` 满足 `l + 1` 层的相对界。

证明对 run 的第一构造子分类：空 run 贡献 0；quiet 首步不增加层数，其后继界 `l` 直接
给出 `k ≤ l ≤ l + 1`；branch 首步增加一层，其后继界 `l` 给出 `k + 1 ≤ l + 1`。 -/
theorem kappaLeFrom_succ {M : Machine} {c₀ : Config} {l : Nat}
    (h : ∀ c', M.next c₀ c' → KappaLeFrom M c' l) : KappaLeFrom M c₀ (l + 1) := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le (l + 1)
  | quiet hstep hsub =>
      exact Nat.le_trans (h _ hstep.1 _ _ hsub) (Nat.le_succ l)
  | branch hstep hsub =>
      exact Nat.succ_le_succ (h _ hstep.1 _ _ hsub)

/-- **第 3 级（quiet 首步的强化合成律）**：若 `c₀` 读数为 quiet（虚部 `0`），则它的
每一步都是 quiet 步，不加层数；于是所有直接后继的 `l` 界直接给出 `c₀` 的 `l` 界。 -/
theorem kappaLeFrom_of_im_false {M : Machine} {c₀ : Config} {l : Nat}
    (him : (Read c₀).im = false)
    (h : ∀ c', M.next c₀ c' → KappaLeFrom M c' l) : KappaLeFrom M c₀ l := by
  intro c n hrun
  cases hrun with
  | refl => exact Nat.zero_le l
  | quiet hstep hsub => exact h _ hstep.1 _ _ hsub
  | branch hstep _ => exact absurd hstep.2 (by rw [him]; decide)

/-- **第 3 级（前缀传递律，quiet 版）**：quiet 前驱与后继同界。 -/
theorem kappaLeFrom_of_quietStep {M : Machine} {c₀ c₁ : Config} {k : Nat}
    (hs : Kappa.QuietStep M c₀ c₁) (h : KappaLeFrom M c₀ k) :
    KappaLeFrom M c₁ k := by
  intro c n hrun
  exact h c n (RunsExact.quiet hs hrun)

/-- **第 3 级（前缀传递律，branch 版）**：`c₀` 有 `k + 1` 的界且以分支步到达 `c₁`，
则 `c₁` 有 `k` 的界（前缀分支步消耗一层）。 -/
theorem kappaLeFrom_of_branchStep {M : Machine} {c₀ c₁ : Config} {k : Nat}
    (hb : Kappa.BranchStep M c₀ c₁) (h : KappaLeFrom M c₀ (k + 1)) :
    KappaLeFrom M c₁ k := by
  intro c n hrun
  exact Nat.succ_le_succ_iff.mp (h c (n + 1) (RunsExact.branch hb hrun))

/-- **第 3 级（0 层无分支）**：相对 κ ≤ 0 的机器**不可能**发生分支步：从 `c₀` 可达的
任何格局上都不存在 `BranchStep`。

这是 `Kappa.zero_kappa_no_branch`（`KappaStructure`）的相对版本，也是"0 层 = 全程
确定性"的直接内容。 -/
theorem kappaLeFrom_zero_no_branch {M : Machine} {c₀ : Config} (hk : KappaLeFrom M c₀ 0)
    {c c' : Config} (hreach : Reach M.next c₀ c) : ¬ Kappa.BranchStep M c c' := by
  intro hb
  have hf : (Read c).im = false := (kappaLeFrom_zero_iff M c₀).mp hk c hreach c' hb.1
  exact absurd hb.2 (by rw [hf]; decide)

/-! ## 第 4 级：全局形式为空、相对形式不空 -/

/-- **第 4 级（全局形式为空）**：`KappaEncoding.not_kappaLe_zero` 的重述——在
ACC₀-CBTM 的公理下，**任何**机器的全局 `KappaLe M 0` 都不成立。

原因：`trigger` 是全局公理，而带可以任意含 token，故每台机器都有"读到虚部 `1`"的
格局，该格局被迫分裂、不可能跑 0 层计算。 -/
theorem not_global_kappaLe_zero (M : Machine) : ¬ Kappa.KappaLe M 0 :=
  KappaEncoding.not_kappaLe_zero M

/-- 精确计数 run 是上界式 run 的特例（分支数 `n` 也是层数上界 `n`）。 -/
theorem runsWith_of_runsExact {M : Machine} {c c' : Config} {n : Nat}
    (h : RunsExact M c n c') : Kappa.RunsWith M c n c' := by
  induction h with
  | refl c => exact Kappa.RunsWith.refl c 0
  | quiet hstep _ ih => exact Kappa.RunsWith.quiet hstep ih
  | branch hstep _ ih => exact Kappa.RunsWith.branch hstep ih

/-- 精确计数 run 的层数若不超过 `k`，则它也是 `k` 层的上界式 run。 -/
theorem runsWith_of_runsExact_le {M : Machine} {c c' : Config} {n k : Nat}
    (h : RunsExact M c n c') (hk : n ≤ k) : Kappa.RunsWith M c k c' :=
  Kappa.runsWith_mono (runsWith_of_runsExact h) hk

/-- **第 4 级（相对形式不空——`e2` 纯数据编码）**：在 `KappaEncoding.encodingMachine`
的 `e2` 初始格局（`KappaEncoding.tape2`，0 号格位直接是数据位、没有 token）上，
相对 κ 为 **0**：从它可达的一切计算都是确定性的。

证明用 `KappaEncoding.reach_quiet_runsWith` 给出的可达不变式：可达格局要么就是起点
本身，要么 `Stable` 且读到虚部 `0`；两种情形下每一步都读到虚部 `0`，再用
`kappaLeFrom_zero_iff` 的反向。 -/
theorem encodingMachine_kappaLeFrom_e2_zero (b : Bool) :
    KappaLeFrom KappaEncoding.encodingMachine (KappaEncoding.e2Cfg b) 0 := by
  refine (kappaLeFrom_zero_iff _ _).mpr ?_
  intro c hreach c' hnext
  rcases (KappaEncoding.reach_quiet_runsWith (KappaEncoding.e2Cfg_read_im b) hreach).1
    with heq | ⟨_, hread⟩
  · rw [heq]
    exact KappaEncoding.e2Cfg_read_im b
  · exact hread

/-- **第 4 级（相对形式非空）**：存在一台机器与一个初始格局，其相对 κ ≤ 0。

对比 `not_global_kappaLe_zero`：全局形式为空，相对形式不空——这正是必须把 κ
相对化的机检原因。 -/
theorem kappaLeFrom_zero_nonempty :
    ∃ (M : Machine) (c₀ : Config), KappaLeFrom M c₀ 0 :=
  ⟨KappaEncoding.encodingMachine, KappaEncoding.e2Cfg true,
    encodingMachine_kappaLeFrom_e2_zero true⟩

/-- **第 4 级（对比主定理）**：全局 `KappaLe M 0` 对**一切**机器为空，而相对的
`KappaLeFrom M c₀ 0` 至少在一个实例上成立。 -/
theorem global_empty_relative_nonempty :
    (∀ M : Machine, ¬ Kappa.KappaLe M 0) ∧
      ∃ (M : Machine) (c₀ : Config), KappaLeFrom M c₀ 0 :=
  ⟨not_global_kappaLe_zero, kappaLeFrom_zero_nonempty⟩

/-- **第 4 级（与 `KappaEncoding.KappaLeFrom` 的关系）**：本文件的全称定义蕴含
`KappaEncoding.KappaLeFrom` 的存在式定义。

即：新的相对全称度量至少和旧的存在式上界一样强。旧定义只要求"存在一条便宜路径"，
不对最坏分支施加任何约束，因此作为 κ 的定义太弱——这正是本文件改用全称定义的原因。 -/
theorem encoding_kappaLeFrom_of_kappaLeFrom {M : Machine} {c₀ : Config} {k : Nat}
    (h : KappaLeFrom M c₀ k) : KappaEncoding.KappaLeFrom M c₀ k := by
  intro c' hreach
  obtain ⟨n, hn⟩ := runsExact_of_reach hreach
  exact runsWith_of_runsExact_le hn (h c' n hn)

/-! ## 公理审计 -/

#print axioms reach_of_runsExact
#print axioms runsExact_of_reach
#print axioms kappaLeFrom_zero_iff
#print axioms kappaLeFrom_zero_det
#print axioms quiet_run_unique
#print axioms kappaLeFrom_mono
#print axioms kappaLeFrom_trans
#print axioms kappaLeFrom_succ
#print axioms kappaLeFrom_of_im_false
#print axioms kappaLeFrom_of_quietStep
#print axioms kappaLeFrom_of_branchStep
#print axioms kappaLeFrom_zero_no_branch
#print axioms not_global_kappaLe_zero
#print axioms encodingMachine_kappaLeFrom_e2_zero
#print axioms global_empty_relative_nonempty
#print axioms encoding_kappaLeFrom_of_kappaLeFrom

end KappaRelative
end QC
