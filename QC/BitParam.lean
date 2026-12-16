/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.CBTM
import QC.LocalMachine
import QC.FiniteTM
import QC.KappaRelative
import QC.KappaEncoding
import Mathlib.Data.Set.Basic

/-!
# QC：位参数计数（`BitParam`）——"每个 bit 都是一个参数"的塌缩结论

本文件形式化一个**计数约定**层面的概念：位参数计数。若把"参数"理解成
"机器在运行中读到的输入位"（第 `i` 个参数 = 输入的第 `i` 位），那么
P 侧与 NP 侧的计数都被输入长度 `N` 所界，并且读全输入时**两侧都恰为 `N`**，
因此这种计数**不能分离** P 与 NP：

* `bitparam_bounded_by_len`：`BitParamCount M c₀ N ≤ N`（对任何机器、任何初始格局）；
* `bitparam_equal_of_both_read_all`：两侧都读遍 `[0, N)` 时，
  `BitParamCount M₁ c₁ N = BitParamCount M₂ c₂ N = N`；
* `bitparam_no_separation`：不存在 `f : ℕ → ℕ` 使 `f N > N` 且
  `f N ≤ BitParamCount M c₀ N`（对读全输入的机器）；
* `bitparam_no_lower_bound`：更强的无条件形式——即使不假设读全输入，
  `f N > N` 的下界也不可能成立（因为计数 `≤ N` 总成立）。

## 三种读法与各自结论

**（一）逐位读法（第 1–3 级）。** 参数 = 被读到的输入位，计数 = `[0, N)` 中
成为过某可达格局读写头的位数。结论：计数 `≤ N`；读全输入时 `= N`；两侧同值，
故**塌缩**。该前提非空洞：第 3 级附的显式机器 `scanMachine` 从 `0` 号格位出发
会依次读遍 `0, 1, 2, …`（`scanMachine_bitparam_eq`），因此"读全输入"这一假设
是可满足的。

**（二）分组读法（第 4 级）。** 参数 = "字段组"（若干位一组的字段边界、前缀、
token 等），对应 CBTM 中选择层数 κ 的计数。此时"参数数"不是逐位数，而是
解析/编码约定下的组数——它**编码相对**：`QC.KappaEncoding.encoding_relativity`
机检同一有限判定问题在 token 前缀编码 `e1` 与纯数据编码 `e2` 下的相对最小 κ
分别为 `1` 与 `0`。本文件 `groupedParamCount_encoding_relative` 引用该定理，
`groupedParamCount_no_encoding_invariant_min` 机检"不存在同时是两种编码下最小值的
`k`"。结论：分组计数依赖编码，没有编码无关的定值，同样**不能**分离。

**（三）自由选择读法。** 参数 = 任意选定的、可观测/可聚合单位，不固定解析约定。
此时任何函数都可以被解释为"参数计数"：把 `N` 位整体看作 `1` 个参数，计数为
`1`；逐位看，计数为 `N`；按位子集分组可得任意中间值（甚至可以把 `N` 位映射到
多于 `N` 个"参数"）。于是"参数数"不是机器的函数（没有不变量），既无上界也无
下界，更不可能分离。

**结论。** 三种参数计数读法都不能分离 P/NP。能提供不对称的**不是**计数约定，
而只可能是**模型公理**：投影约束（`Machine.project`）与分支触发
（`Machine.trigger`）联合规定了"哪些计算是真的（被投影约束锁定）、哪些选择层
必须计数"，后者正是本仓库的 κ（规范定义：`KappaRelative.KappaLeFrom`）。
计数约定本身不可能产生不对称。

## 分级内容

**第 1 级（位参数计数）**：`readSet`、`readCount`；
`head_mem_readSet`、`readCount_zero`、`readCount_le`、`readCount_mono`、
`readCount_eq_of_read_all`。

**第 2 级（"每 bit 一个参数"的定义）**：`BitParamCount`（逐位读法的计数）；
`BitParamCount_eq_readCount`、`BitParamCount_congr`。

**第 3 级（塌缩定理）**：`bitparam_bounded_by_len`、
`bitparam_eq_len_of_read_all`、`bitparam_equal_of_both_read_all`、
`bitparam_eq_of_both_read_all`、`bitparam_no_separation`、
`bitparam_no_lower_bound`、`bitparam_no_separation_both`；
以及见证"读全输入"前提非空的扫描机 `scanCfg`、`scanNext`、`scanMachine`、
`scan_reach`、`scanMachine_read_all`、`scanMachine_bitparam_eq`。

**第 4 级（与编码相对性的衔接 + 输入长度桥）**：
`GroupedParamBound`（分组读法的计数，即规范的相对 κ 界）、
`groupedParamBound_iff_kappaLeFrom`、`groupedParamBound_unfold`、
`groupedParamBound_to_kappaEncoding`、
`groupedParamCount_encoding_relative`、`groupedParamCount_no_encoding_invariant_min`；
以及 `bitparam_local_input_bounded` / `bitparam_local_input_eq` /
`bitparam_local_input_tape`（接 `QC.Local.encode'` / `start'`）与
`bitparam_finiteTM_input_bounded` / `bitparam_finiteTM_input_eq` /
`bitparam_finiteTM_input_tape`（接 `QC.FiniteTM` 的 `ClassicalTM` / `encodeWord'` /
`start'`）。

## 实现说明

* 依赖链：`QC.CBTM`（`Machine` / `Config` / `Reach`）、
  `QC.LocalMachine`（`Local.start'` / `encode'`）、
  `QC.FiniteTM`（`ClassicalTM` / `Config'` / `encodeWord'`）、
  `QC.KappaRelative`（`RunsExact` / `KappaLeFrom`）、
  `QC.KappaEncoding`（`encoding_relativity`）；另 import
  `Mathlib.Data.Set.Basic` 只为 `Set`（`Finset` 由 `QC.LocalMachine` 引入）。
* `readCount` 需要对可达性存在命题作判定，故用 `classical` 并标 `noncomputable`；
  这是非计算的选择，不引入新公理。
* 全部证明均已机检完成：没有 `sorry` / `admit` / 自造 `axiom` / `native_decide`。
  文件末尾的 `#print axioms` 给出审计。
-/

set_option autoImplicit false

namespace QC
namespace BitParam

/-! ## 第 1 级：位参数计数 -/

/-- **"被读到的位"集合**：位 `i` 属于 `readSet M c₀`，当且仅当存在从 `c₀` 出发
可达的格局，其读写头恰在 `i` 号格位。

这是"位参数"计数的语义基础：第 `i` 个参数被"激活"，当且仅当机器在运行中真的
把读写头移到过第 `i` 位。注意：该集合只记录**位置**，完全不记录读数、控制状态、
可达路径是否分支等信息。 -/
def readSet (M : Machine) (c₀ : Config) : Set ℕ :=
  { i | ∃ c, Reach M.next c₀ c ∧ c.head = i }

/-- **位参数计数**：`[0, N)` 中被机器读到的位数。

用 `Finset.range N` 过滤 `readSet`，因此结果天然 `≤ N`（`readCount_le`）。
`readSet` 的成员判定是可达性存在命题，无一般可判定实例，故定义体用 `classical`
取得可判定性并标 `noncomputable`。 -/
noncomputable def readCount (M : Machine) (c₀ : Config) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun i => i ∈ readSet M c₀)).card

/-- 初始读写头位置总是被读到的（空 run）。 -/
theorem head_mem_readSet (M : Machine) (c₀ : Config) : c₀.head ∈ readSet M c₀ :=
  ⟨c₀, Reach.refl c₀, rfl⟩

/-- `readCount` 在 `N = 0` 时为零。 -/
theorem readCount_zero (M : Machine) (c₀ : Config) : readCount M c₀ 0 = 0 := by
  classical
  unfold readCount
  simp

/-- **第 1 级（界）**：位参数计数不超过输入长度 `N`。 -/
theorem readCount_le (M : Machine) (c₀ : Config) (N : ℕ) : readCount M c₀ N ≤ N := by
  classical
  unfold readCount
  calc ((Finset.range N).filter (fun i => i ∈ readSet M c₀)).card
      ≤ (Finset.range N).card := Finset.card_filter_le _ _
    _ = N := Finset.card_range N

/-- **第 1 级（单调）**：输入前缀越长，位参数计数单调不减。 -/
theorem readCount_mono (M : Machine) (c₀ : Config) {N N' : ℕ} (h : N ≤ N') :
    readCount M c₀ N ≤ readCount M c₀ N' := by
  classical
  unfold readCount
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨by omega, hi.2⟩

/-- **第 1 级（读全输入时计数饱和）**：若 `[0, N)` 中每一位都被读到，
则位参数计数恰为 `N`。 -/
theorem readCount_eq_of_read_all (M : Machine) (c₀ : Config) (N : ℕ)
    (h : ∀ i < N, i ∈ readSet M c₀) : readCount M c₀ N = N := by
  classical
  unfold readCount
  have hfilter : (Finset.range N).filter (fun i => i ∈ readSet M c₀) = Finset.range N := by
    apply Finset.filter_true_of_mem
    intro i hi
    exact h i (Finset.mem_range.mp hi)
  rw [hfilter, Finset.card_range]

/-! ## 第 2 级："每 bit 一个参数"的计数 -/

/-- **"每 bit 一个参数"的计数**：`BitParamCount M c₀ N` 即 `readCount M c₀ N`。

这个定义就是"每个 bit 都是一个参数"这一约定的精确内容：输入位的下标 `i`
同时就是参数的下标；机器读到第 `i` 位，就"激活"第 `i` 个参数（读不到则不激活）。
因此

* 参数个数 `≤` 输入位数 `N`（`bitparam_bounded_by_len`）；
* 机器读全输入时，每个 bit 恰好激活一个参数，计数 `= N`
  （`bitparam_equal_of_both_read_all`）。

注意：该计数只依赖机器的 `readSet`，与机器是否非确定、是否发生分支、κ 多大都
无关——这正是它**不能**承载 P/NP 不对称的原因。 -/
noncomputable def BitParamCount (M : Machine) (c₀ : Config) (N : ℕ) : ℕ :=
  readCount M c₀ N

/-- `BitParamCount` 的定义等式。 -/
theorem BitParamCount_eq_readCount (M : Machine) (c₀ : Config) (N : ℕ) :
    BitParamCount M c₀ N = readCount M c₀ N := rfl

/-- **`BitParamCount` 只依赖"读到哪些位"**：若两台机器（从各自初始格局）读到
`[0, N)` 中的位置完全相同，则位参数计数相同。

这形式化了"位参数计数与机器动力学无关"：它把机器压缩成 `readSet`，
任何超出"读到哪些位"的信息（例如分支结构、选择层数）都被丢弃。 -/
theorem BitParamCount_congr {M₁ M₂ : Machine} {c₁ c₂ : Config} {N : ℕ}
    (h : ∀ i, i ∈ readSet M₁ c₁ ↔ i ∈ readSet M₂ c₂) :
    BitParamCount M₁ c₁ N = BitParamCount M₂ c₂ N := by
  classical
  unfold BitParamCount readCount
  have hfilter : (Finset.range N).filter (fun i => i ∈ readSet M₁ c₁) =
      (Finset.range N).filter (fun i => i ∈ readSet M₂ c₂) := by
    apply Finset.filter_congr
    intro i _
    exact h i
  rw [hfilter]

/-! ## 第 3 级：塌缩定理 -/

/-- **第 3 级（界）**：位参数计数被输入长度所界。 -/
theorem bitparam_bounded_by_len (M : Machine) (c₀ : Config) (N : ℕ) :
    BitParamCount M c₀ N ≤ N :=
  readCount_le M c₀ N

/-- **第 3 级（读全输入时饱和）**：若机器从 `c₀` 出发读遍 `[0, N)`，
则位参数计数恰为 `N`。 -/
theorem bitparam_eq_len_of_read_all (M : Machine) (c₀ : Config) (N : ℕ)
    (h : ∀ i < N, i ∈ readSet M c₀) : BitParamCount M c₀ N = N :=
  readCount_eq_of_read_all M c₀ N h

/-- **第 3 级（两侧读全输入时同值）**：若两台机器（从各自初始格局）都读遍
`[0, N)`，则它们的位参数计数都恰为 `N`，从而相等。

这正是"不能分离"的计数层内容：P 侧与 NP 侧在同一计数下取得**同一个**值 `N`，
任何只依赖该计数的判据都无法区分两侧。 -/
theorem bitparam_equal_of_both_read_all (M₁ M₂ : Machine) (c₁ c₂ : Config) (N : ℕ)
    (h₁ : ∀ i < N, i ∈ readSet M₁ c₁) (h₂ : ∀ i < N, i ∈ readSet M₂ c₂) :
    BitParamCount M₁ c₁ N = BitParamCount M₂ c₂ N ∧ BitParamCount M₁ c₁ N = N := by
  have hN₁ : BitParamCount M₁ c₁ N = N := bitparam_eq_len_of_read_all M₁ c₁ N h₁
  have hN₂ : BitParamCount M₂ c₂ N = N := bitparam_eq_len_of_read_all M₂ c₂ N h₂
  exact ⟨by rw [hN₁, hN₂], hN₁⟩

/-- 两侧读全输入时计数相等（`bitparam_equal_of_both_read_all` 的第一分量）。 -/
theorem bitparam_eq_of_both_read_all (M₁ M₂ : Machine) (c₁ c₂ : Config) (N : ℕ)
    (h₁ : ∀ i < N, i ∈ readSet M₁ c₁) (h₂ : ∀ i < N, i ∈ readSet M₂ c₂) :
    BitParamCount M₁ c₁ N = BitParamCount M₂ c₂ N :=
  (bitparam_equal_of_both_read_all M₁ M₂ c₁ c₂ N h₁ h₂).1

/-- **第 3 级（塌缩：不能分离，规范形式）**：对读遍 `[0, N)` 的机器，
不存在函数 `f` 使 `f N` 超过输入长度 `N` 却仍不超过位参数计数。

直观：若 `f N` 想充当"参数个数的下界"，就必须有 `f N ≤ BitParamCount M c₀ N`；
但位参数计数 `≤ N`，故 `f N > N` 的下界必然与界定理矛盾。位参数计数无法给出
超过输入长度的下界，故不能分离 P/NP。 -/
theorem bitparam_no_separation (M : Machine) (c₀ : Config) (N : ℕ)
    (hread : ∀ i < N, i ∈ readSet M c₀) :
    ¬ ∃ f : ℕ → ℕ, N < f N ∧ f N ≤ BitParamCount M c₀ N := by
  rintro ⟨f, hgt, hle⟩
  have hN : BitParamCount M c₀ N = N := bitparam_eq_len_of_read_all M c₀ N hread
  omega

/-- **第 3 级（更强的无条件形式）**：位参数计数总 `≤ N`，故任何超过 `N` 的
"下界"都不可能成立——连"读全输入"的假设都不需要。 -/
theorem bitparam_no_lower_bound (M : Machine) (c₀ : Config) (N : ℕ) :
    ¬ ∃ f : ℕ → ℕ, N < f N ∧ f N ≤ BitParamCount M c₀ N := by
  rintro ⟨f, hgt, hle⟩
  have hle' : BitParamCount M c₀ N ≤ N := bitparam_bounded_by_len M c₀ N
  omega

/-- **第 3 级（两侧版本）**：同一个 `f N` 不可能同时是 P 侧与 NP 侧读全输入机器的、
超过输入长度的下界。 -/
theorem bitparam_no_separation_both (M₁ M₂ : Machine) (c₁ c₂ : Config) (N : ℕ)
    (h₁ : ∀ i < N, i ∈ readSet M₁ c₁) (h₂ : ∀ i < N, i ∈ readSet M₂ c₂) :
    ¬ ∃ f : ℕ → ℕ, N < f N ∧ f N ≤ BitParamCount M₁ c₁ N ∧
      f N ≤ BitParamCount M₂ c₂ N := by
  rintro ⟨f, hgt, hle, hle₂⟩
  have hN₁ : BitParamCount M₁ c₁ N = N := bitparam_eq_len_of_read_all M₁ c₁ N h₁
  have hN₂ : BitParamCount M₂ c₂ N = N := bitparam_eq_len_of_read_all M₂ c₂ N h₂
  omega

/-! ### 第 3 级附：读全输入的机器存在（"读全输入"前提非空）

上面的塌缩定理以"读全输入"为假设。为避免空洞，本节显式构造一台**单向扫描机**，
它从 `0` 号格位出发依次读遍 `0, 1, 2, …`，因此对任意 `N` 都满足读全输入的假设，
其位参数计数恰为 `N`。 -/

/-- 单向扫描机的第 `k` 步格局：带与状态不变，读写头在 `c.head + k`。 -/
def scanCfg (c : Config) (k : ℕ) : Config :=
  ⟨c.tape, c.head + k, c.state⟩

/-- 单向扫描机的后继关系：

* 读到经典符号时右移一位（唯一后继，满足 `quiet`）；
* 读到 token 符号时，除右移一位外还有"右移两位"这一相异后继（满足 `trigger`）；
* 带永不改写（`frame`、`project` 自动成立）。 -/
def scanNext (c c' : Config) : Prop :=
  c' = scanCfg c 1 ∨ ((Read c).im = true ∧ c' = scanCfg c 2)

/-- **单向扫描机**：从 `0` 号格位出发会依次读遍所有位。 -/
def scanMachine : Machine where
  next := scanNext
  trigger := by
    intro c h
    refine ⟨scanCfg c 1, scanCfg c 2, Or.inl rfl, Or.inr ⟨h, rfl⟩, ?_⟩
    intro heq
    have hhead : c.head + 1 = c.head + 2 := congrArg Config.head heq
    omega
  quiet := by
    intro c h c₁ c₂ h₁ h₂
    rcases h₁ with h₁ | ⟨h₁, _⟩
    · rcases h₂ with h₂ | ⟨h₂, _⟩
      · rw [h₁, h₂]
      · rw [h] at h₂
        cases h₂
    · rw [h] at h₁
      cases h₁
  frame := by
    intro c c' hs n _
    rcases hs with h | ⟨_, h⟩ <;> rw [h] <;> rfl
  project := by
    intro c c' hs h
    rcases hs with h' | ⟨_, h'⟩ <;> rw [h'] <;> exact h

/-- 扫描机的后继关系就是 `scanNext`。 -/
theorem scanMachine_next : scanMachine.next = scanNext := rfl

/-- 扫描机一步右移。 -/
theorem scanNext_step (c : Config) : scanNext c (scanCfg c 1) :=
  Or.inl rfl

/-- 两次 `scanCfg` 合成的位移相加。 -/
theorem scanCfg_step (c : Config) (k : ℕ) :
    scanCfg (scanCfg c k) 1 = scanCfg c (k + 1) := by
  simp [scanCfg, Nat.add_assoc]

/-- **扫描机把读写头移到 `c.head + k`**：经 `k` 步可达。 -/
theorem scan_reach (c : Config) (k : ℕ) : Reach scanNext c (scanCfg c k) := by
  induction k with
  | zero => simpa [scanCfg] using Reach.refl c
  | succ k ih =>
      have hstep : scanNext (scanCfg c k) (scanCfg (scanCfg c k) 1) := scanNext_step _
      have hreach : Reach scanNext c (scanCfg (scanCfg c k) 1) := Reach.tail ih hstep
      simpa [scanCfg_step] using hreach

/-- **扫描机读遍一切位置**：若初始读写头在 `0` 号格位，则每个 `i` 都被读到。 -/
theorem scanMachine_read_all (c₀ : Config) (h0 : c₀.head = 0) (i : ℕ) :
    i ∈ readSet scanMachine c₀ := by
  refine ⟨scanCfg c₀ i, ?_, ?_⟩
  · simpa only [scanMachine_next] using scan_reach c₀ i
  · simp [scanCfg, h0]

/-- **第 3 级附（前提非空）**：扫描机从 `0` 号格位出发的位参数计数恰为 `N`。 -/
theorem scanMachine_bitparam_eq (c₀ : Config) (h0 : c₀.head = 0) (N : ℕ) :
    BitParamCount scanMachine c₀ N = N :=
  bitparam_eq_len_of_read_all scanMachine c₀ N (fun i _ => scanMachine_read_all c₀ h0 i)

/-- **第 3 级附（两侧实例）**：两台扫描机（初始状态/带可以不同，读写头都在 `0`）
读全输入时位参数计数相等（都 `= N`）——塌缩结论的显式实例。 -/
theorem scanMachine_two_sides (c₁ c₂ : Config) (h₁ : c₁.head = 0) (h₂ : c₂.head = 0)
    (N : ℕ) : BitParamCount scanMachine c₁ N = BitParamCount scanMachine c₂ N := by
  rw [scanMachine_bitparam_eq c₁ h₁ N, scanMachine_bitparam_eq c₂ h₂ N]

/-! ## 第 4 级：与编码相对性的衔接 -/

/-- **分组读法的计数（定义）**：把"参数"按**字段分组**而非逐位时，机器消耗的
参数数是"选择层数"——从 `c₀` 出发的一切 run 的分支步数上界，即规范的
`KappaRelative.KappaLeFrom M c₀ k`（相对初始格局 + 全称 run）。

与逐位的 `BitParamCount` 不同：这不是由 `N` 决定的数，而依赖机器与解析/编码约定。 -/
def GroupedParamBound (M : Machine) (c₀ : Config) (k : ℕ) : Prop :=
  KappaRelative.KappaLeFrom M c₀ k

/-- `GroupedParamBound` 与规范 κ 定义（定义级）相同。 -/
theorem groupedParamBound_iff_kappaLeFrom (M : Machine) (c₀ : Config) (k : ℕ) :
    GroupedParamBound M c₀ k ↔ KappaRelative.KappaLeFrom M c₀ k :=
  Iff.rfl

/-- **分组界的精确计数 run 展开**：`GroupedParamBound M c₀ k` 就是
"从 `c₀` 出发的**每一条** `KappaRelative.RunsExact` run 的分支步数都不超过 `k`"。
这里显式出现 `RunsExact`：分组读法数的不是位，而是"每走一步可能产生最多多少
个选择层"，与逐位计数是不同的量。 -/
theorem groupedParamBound_unfold (M : Machine) (c₀ : Config) (k : ℕ) :
    GroupedParamBound M c₀ k ↔
      ∀ c n, KappaRelative.RunsExact M c₀ n c → n ≤ k :=
  Iff.rfl

/-- 规范（相对全称）分组界定蕴含编码相对（存在式）界定
`KappaEncoding.KappaLeFrom`——后者正是 `KappaEncoding.encoding_relativity` 所用的
度量。这是"分组读法"与 `KappaEncoding` 模块的接口。 -/
theorem groupedParamBound_to_kappaEncoding (M : Machine) (c₀ : Config) (k : ℕ)
    (h : GroupedParamBound M c₀ k) : KappaEncoding.KappaLeFrom M c₀ k :=
  KappaRelative.encoding_kappaLeFrom_of_kappaLeFrom h

/-- **第 4 级（分组读法的编码相对性）**：同一有限判定问题在两种编码下，
相对最小 κ 分别为 `1`（token 前缀 `e1`）与 `0`（纯数据 `e2`）。这是
`QC.KappaEncoding.encoding_relativity` 的直接投影。

即：若把参数按字段分组，"参数数"就依赖解析约定；它没有编码无关的定值，
因此同样不能给出能分离 P/NP 的下界。 -/
theorem groupedParamCount_encoding_relative :
    KappaEncoding.MinKappaRelative KappaEncoding.e1 1 ∧
      KappaEncoding.MinKappaRelative KappaEncoding.e2 0 :=
  ⟨KappaEncoding.encoding_relativity.1, KappaEncoding.encoding_relativity.2.1⟩

/-- **第 4 级（分组计数没有编码无关的最小值）**：不存在同一个 `k` 同时是
`e1` 与 `e2` 下的相对最小 κ。这就是"编码相对"的精确内容：分组读法的计数
不能跨编码比较，因而不能作为分离判据。 -/
theorem groupedParamCount_no_encoding_invariant_min :
    ¬ ∃ k : ℕ, KappaEncoding.MinKappaRelative KappaEncoding.e1 k ∧
      KappaEncoding.MinKappaRelative KappaEncoding.e2 k := by
  rintro ⟨k, h₁, h₂⟩
  obtain ⟨M₂, hdec₂, hk₂⟩ := KappaEncoding.e2_minKappaRelative.1
  have hk_le : k ≤ 0 := h₂.2 M₂ 0 hdec₂ hk₂
  obtain ⟨M₁, hdec₁, hk₁⟩ := h₁.1
  have hk_ge : 1 ≤ k := KappaEncoding.e1_minKappaRelative.2 M₁ k hdec₁ hk₁
  omega

/-! ### 第 4 级：输入长度桥（接 `QC.Local` 的编码与 `QC.FiniteTM` 的有限 TM） -/

/-- 修复后初始格局的带就是输入编码 `QC.Local.encode'`（输入长度的载体）。 -/
theorem bitparam_local_input_tape (w : Decision.Word) (s : ℕ) :
    (Local.start' w s).tape = Local.encode' w := rfl

/-- **第 4 级（输入长度桥，`QC.Local` 侧）**：对修复后编码 `encode'` 的输入词 `w`，
从 `start' w s` 出发的位参数计数被输入长度 `w.length` 所界。 -/
theorem bitparam_local_input_bounded (M : Machine) (w : Decision.Word) (s : ℕ) :
    BitParamCount M (Local.start' w s) w.length ≤ w.length :=
  bitparam_bounded_by_len M _ w.length

/-- **第 4 级（输入长度桥，等式版）**：若机器从 `start' w s` 出发读遍全部输入位，
则位参数计数恰为输入长度 `w.length`。 -/
theorem bitparam_local_input_eq (M : Machine) (w : Decision.Word) (s : ℕ)
    (h : ∀ i < w.length, i ∈ readSet M (Local.start' w s)) :
    BitParamCount M (Local.start' w s) w.length = w.length :=
  bitparam_eq_len_of_read_all M _ w.length h

/-- 有限经典图灵机的嵌入初始格局的带就是 `QC.FiniteTM.encodeWord'`。 -/
theorem bitparam_finiteTM_input_tape (T : FiniteTM.ClassicalTM) (w : List (Fin T.k)) :
    (FiniteTM.embCfg T (FiniteTM.start' T w)).tape = FiniteTM.encodeWord' T w := rfl

/-- **第 4 级（输入长度桥，`QC.FiniteTM` 侧）**：对有限经典图灵机 `T` 与输入词 `w`，
从嵌入的输入初始格局出发，位参数计数被输入长度 `w.length` 所界。

注意 `T` 是**真正有限**的经典 TM（`ClassicalTM`：有限字母表 + 有限状态 + 部分转移）；
即便如此，在逐位读法下它的计数也无非 `≤ w.length`。 -/
theorem bitparam_finiteTM_input_bounded (T : FiniteTM.ClassicalTM) (w : List (Fin T.k)) :
    BitParamCount (FiniteTM.localOf_machine T) (FiniteTM.embCfg T (FiniteTM.start' T w))
        w.length ≤ w.length :=
  bitparam_bounded_by_len _ _ _

/-- **第 4 级（输入长度桥，`QC.FiniteTM` 等式版）**：若机器在 `T` 的输入初始格局上
读遍全部输入位，则位参数计数恰为输入长度 `w.length`。 -/
theorem bitparam_finiteTM_input_eq (T : FiniteTM.ClassicalTM) (w : List (Fin T.k))
    (h : ∀ i < w.length, i ∈ readSet (FiniteTM.localOf_machine T)
      (FiniteTM.embCfg T (FiniteTM.start' T w))) :
    BitParamCount (FiniteTM.localOf_machine T) (FiniteTM.embCfg T (FiniteTM.start' T w))
        w.length = w.length :=
  bitparam_eq_len_of_read_all _ _ _ h

end BitParam
end QC

/-! ## 公理审计 -/

#print axioms QC.BitParam.readCount_le
#print axioms QC.BitParam.readCount_mono
#print axioms QC.BitParam.readCount_eq_of_read_all
#print axioms QC.BitParam.BitParamCount_congr
#print axioms QC.BitParam.bitparam_bounded_by_len
#print axioms QC.BitParam.bitparam_equal_of_both_read_all
#print axioms QC.BitParam.bitparam_no_separation
#print axioms QC.BitParam.bitparam_no_lower_bound
#print axioms QC.BitParam.bitparam_no_separation_both
#print axioms QC.BitParam.scanMachine_bitparam_eq
#print axioms QC.BitParam.scanMachine_two_sides
#print axioms QC.BitParam.groupedParamBound_unfold
#print axioms QC.BitParam.groupedParamCount_encoding_relative
#print axioms QC.BitParam.groupedParamCount_no_encoding_invariant_min
#print axioms QC.BitParam.bitparam_local_input_eq
#print axioms QC.BitParam.bitparam_finiteTM_input_eq
