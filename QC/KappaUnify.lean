/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.PCharacterization

/-!
# QC：κ 定义的统一——`KappaCanon.Canon` 是唯一规范定义

## 背景：三套并存的定义

仓库中 κ（选择层数向量）曾有（并将继续保留）三套语义不同的定义：

1. `Kappa.KappaLe M k`（`QC/KappaStructure.lean`）：**全局 × 存在式**——对一切格局对，
   只要可达就**存在一条**分支步数 ≤ `k` 的 run。它有两个问题：(a) 全局量化使 `k = 0`
   成为**空类**（`KappaEncoding.not_kappaLe_zero`：任何机器都不满足 `KappaLe M 0`）；
   (b) 存在式只保证"某一条路径便宜"，不约束最坏的 run。
2. `KappaEncoding.KappaLeFrom M c₀ k`（`QC/KappaEncoding.lean`）：**相对 × 存在式**——
   把量化相对化到从 `c₀` 可达的格局，但仍是"存在一条便宜 run"。相对化解决了空类问题，
   存在式却没有解决"低估最坏分支"的问题。
3. `KappaRelative.KappaLeFrom M c₀ k`（`QC/KappaRelative.lean`）：**相对 × 全称**——
   从 `c₀` 出发的**每一条**精确计数 run 的分支步数都不超过 `k`。这是唯一同时避开
   空类与低估的定义。

本文件把它提升为**唯一规范定义** `KappaCanon.Canon`（第 1 级），机检三者的关系
（第 2 级），并把 `QC/PCharacterization.lean` 的 P 刻画、`QC/KappaRelative.lean` 的
演算结论在 `Canon` 名下重述（第 3 级）。

## 定义层级表

| 定义 | 形式 | `k = 0` 时是否为空 | 用途 |
| --- | --- | --- | --- |
| `KappaCanon.Canon M c₀ k`（= `KappaRelative.KappaLeFrom`） | 相对（固定初始格局 `c₀`）× 全称（一切精确计数 run） | **不空**（`KappaRelative.kappaLeFrom_zero_nonempty`） | **唯一规范定义** |
| `Kappa.KappaLe M k` | 全局（一切可达对）× 存在式（存在一条 ≤ `k` 层的 run） | **空**（`KappaEncoding.not_kappaLe_zero`） | 弱形式，仅历史兼容与反例 |
| `KappaEncoding.KappaLeFrom M c₀ k` | 相对 × 存在式（存在一条 ≤ `k` 层的 run） | 不空但**过弱**（不约束最坏 run） | 更弱形式，仅历史兼容与反例 |

**下游应只使用 `KappaCanon.Canon`；`Kappa.KappaLe` 与 `KappaEncoding.KappaLeFrom`
保留仅为历史兼容与反例用途。**

## 主要机检结论

* **第 1 级（规范定义与别名）**：`Canon`（规范定义）、`canon_iff`（定义级等式）；
* **第 2 级（三者的关系）**：
  * `canon_implies_runsWith`：`Canon` 蕴含相对的存在式上界（转化为 `Kappa.RunsWith`）；
  * `canon_implies_encoding`：`Canon` 蕴含旧的相对存在式定义；
  * `all_canon_implies_global`：`(∀ c₀, Canon M c₀ k) → Kappa.KappaLe M k`；
  * **反方向不成立**（`not_global_implies_all_canon`，机检反例 `cexMachine`）：
    `Kappa.KappaLe M 1` 成立但 `Canon M cexCfg 1` 不成立——存在式上界允许"每个可达终点
    都有一条便宜 run"，却允许从同一初始格局出发的**另一条** run 含 ≥ 2 个分支步。
    因此 `Kappa.KappaLe M k ↔ ∀ c₀, Canon M c₀ k` 的 `→` 方向为假，本文件只证 `←`；
  * `canon_zero_not_global`：全局 `KappaLe M 0` 对一切机器为空，而相对 `Canon c₀ 0`
    有非空实例（`k = 0` 时两者语义分离）；
  * `encoding_not_implies_canon`：`KappaEncoding.KappaLeFrom` **严格弱于** `Canon`
    （同一反例机：相对存在式成立，全称规范定义不成立）；
* **第 3 级（一致性）**：
  * `isP_CBTM_iff_canon`：P 的框架内刻画 = 多项式时间界 ∧ `Canon M c₀ 0`；
  * `canon_mono` / `canon_zero_iff_quiet` / `canon_zero_det` / `canon_zero_no_branch`：
    `KappaRelative` 的结论在 `Canon` 名下的重述，便于下游只依赖本文件。

## 反例机的设计（`cexMachine`）

反例机所有步都保持读写头位置不变、只改写当前格位，因此每一步之后"读到什么"完全由
（当前读数的虚部，控制状态）决定：

* 读到 token（虚部 `true`）且状态 `≤ 1`：分裂为"读到 token、状态 `1`"（`bSucc`，
  **自循环**）与"读到新鲜符号、状态 `2`"（`cSucc`）；
* 读到 token 且状态 `≥ 2`：分裂为两个读到新鲜符号的格局（状态 `4`、`5`）；
* 读到新鲜符号（虚部 `false`）：唯一后继，状态按 `quietNext` 变换（`≤1 ↦ 4`，`2 ↦ 3`，
  否则不变）。

于是从 `cexCfg`（整带 token、状态 0）出发：

* `cexCfg → bSucc → bSucc` 是一条**含 2 个分支步**的精确 run（`cex_branch_run`），故
  `¬ Canon cexMachine cexCfg 1`（`cex_not_canon_one`）；
* 但 `cexCfg` 的全部可达格局 `{cexCfg, bSucc, cSucc, tSucc}` 都能用**至多 1 个分支步**
  到达；对任意初始格局同理，故 `Kappa.KappaLe cexMachine 1` 成立
  （`cex_kappaLe_one`）。

## 实现说明

* 只依赖 `QC.PCharacterization`（从而 `QC.KappaRelative`、`QC.KappaEncoding`、
  `QC.CBTMPoly`），不引入新公理；
* 未使用 `sorry`/`admit`/`native_decide`；文件末尾 `#print axioms` 给出审计。
-/

set_option autoImplicit false

namespace QC
namespace KappaCanon

/-! ## 第 1 级：规范定义与别名 -/

/-- **κ 的唯一规范定义**：`Canon M c₀ k` 表示从初始格局 `c₀` 出发的**每一条**精确计数
run 的分支步数都不超过 `k`——即"相对初始格局 + 全称 run"的 κ 上界 `κ(M; c₀) ≤ k`。

这是 `KappaRelative.KappaLeFrom` 的别名，本文件把它提升为仓库中**唯一可用**的 κ 定义。
规范层级如下：

* `Canon`（相对 × 全称）= **唯一规范定义**；
* `Kappa.KappaLe M k`（全局 × 存在式）= **弱形式**，且 `k = 0` 时是空类
  （`KappaEncoding.not_kappaLe_zero`）；
* `KappaEncoding.KappaLeFrom M c₀ k`（相对 × 存在式）= **更弱**，已被 `Canon` 蕴含
  （`canon_implies_encoding`），但反向不成立（`encoding_not_implies_canon`）。 -/
abbrev Canon (M : Machine) (c₀ : Config) (k : Nat) : Prop :=
  KappaRelative.KappaLeFrom M c₀ k

/-- **第 1 级（别名等式）**：`Canon` 与 `KappaRelative.KappaLeFrom` 是同一个命题
（定义级相等，`Iff.rfl`）。 -/
theorem canon_iff (M : Machine) (c₀ : Config) (k : Nat) :
    Canon M c₀ k ↔ KappaRelative.KappaLeFrom M c₀ k :=
  Iff.rfl

/-! ## 第 2 级：关系定理 -/

/-- **第 2 级（`Canon` ⟹ 存在式上界）**：从 `Canon M c₀ k` 出发，任何从 `c₀` 可达的
格局都能用**一条**分支步数不超过 `k` 的 run（`Kappa.RunsWith`）到达。

即规范的全称定义蕴含 `KappaEncoding.KappaLeFrom` 所使用的存在式上界。证明：由
`KappaRelative.runsExact_of_reach` 取一条精确计数 run，其分支数 `n` 由 `Canon` 界住
（`n ≤ k`），再用 `runsWith_of_runsExact_le` 转成上界式 run。 -/
theorem canon_implies_runsWith {M : Machine} {c₀ : Config} {k : Nat}
    (h : Canon M c₀ k) : ∀ c, Reach M.next c₀ c → Kappa.RunsWith M c₀ k c := by
  intro c hr
  obtain ⟨n, hn⟩ := KappaRelative.runsExact_of_reach hr
  exact KappaRelative.runsWith_of_runsExact_le hn (h c n hn)

/-- **第 2 级（`Canon` ⟹ 旧编码相对定义）**：规范定义蕴含 `KappaEncoding.KappaLeFrom`
（旧的相对存在式上界定义）。

后者只要求"存在一条分支数 ≤ `k` 的 run"，是规范定义的一个弱推论
（`KappaRelative.encoding_kappaLeFrom_of_kappaLeFrom`）。 -/
theorem canon_implies_encoding {M : Machine} {c₀ : Config} {k : Nat}
    (h : Canon M c₀ k) : KappaEncoding.KappaLeFrom M c₀ k :=
  KappaRelative.encoding_kappaLeFrom_of_kappaLeFrom h

/-- **第 2 级（真方向：全称 `Canon` ⟹ 全局 `KappaLe`）**：若**每个**初始格局都满足
`Canon M · k`，则全局 `Kappa.KappaLe M k` 成立。

证明：任取可达对 `c →* c'`，`runsExact_of_reach` 给出一条精确计数 run（分支数 `n`），
`Canon M c k` 给出 `n ≤ k`，再转成上界式 run。 -/
theorem all_canon_implies_global {M : Machine} {k : Nat}
    (h : ∀ c₀, Canon M c₀ k) : Kappa.KappaLe M k := by
  intro c c' hr
  obtain ⟨n, hn⟩ := KappaRelative.runsExact_of_reach hr
  exact KappaRelative.runsWith_of_runsExact_le hn (h c c' n hn)

/-! ## 第 2 级（续）：`→` 方向的反例机

`Kappa.KappaLe M k ↔ ∀ c₀, Canon M c₀ k` 的 `→` 方向**不成立**：全局存在式只要求
"每个可达终点都有一条便宜 run"，并不排除同一初始格局出发的另一条 run 更贵。下面构造
一台具体的 CBTM 机检这一点。 -/

/-- 反例机使用的"新鲜"符号（虚部 `false`）。 -/
def freshSym : Symbol := ⟨0, false⟩

/-- 反例机使用的 token 符号（虚部 `true`）。 -/
def tokenSym : Symbol := ⟨1, true⟩

/-- 只改写读写头所在格位、保持读写头位置不变的写步。 -/
def writeHead (c : Config) (s : Symbol) (st : Nat) : Config where
  tape := fun n => if n = c.head then s else c.tape n
  head := c.head
  state := st

/-- 写步的读数就是写入的符号。 -/
theorem read_writeHead (c : Config) (s : Symbol) (st : Nat) :
    Read (writeHead c s st) = s := by
  simp [Read, writeHead]

/-- 写步不改变读写头之外的格位。 -/
theorem writeHead_tape_of_ne (c : Config) (s : Symbol) (st : Nat) {n : Nat}
    (hn : n ≠ c.head) : (writeHead c s st).tape n = c.tape n := by
  simp [writeHead, hn]

/-- 连续两次写步等价于后一次写步（原地覆盖）。 -/
theorem writeHead_idem (c : Config) (s : Symbol) (st : Nat) (s' : Symbol) (st' : Nat) :
    writeHead (writeHead c s st) s' st' = writeHead c s' st' := by
  apply CBTMPoly.config_ext
  · funext n
    by_cases hn : n = c.head
    · subst hn
      simp [writeHead]
    · simp [writeHead, hn]
  · rfl
  · rfl

/-- token 自循环后继：写入 token、状态 `1`。 -/
def bSucc (c : Config) : Config := writeHead c tokenSym 1

/-- 分支后继：写入新鲜符号、状态 `2`。 -/
def cSucc (c : Config) : Config := writeHead c freshSym 2

/-- 转向终点：写入新鲜符号、状态 `3`。 -/
def tSucc (c : Config) : Config := writeHead c freshSym 3

/-- token 且状态 `≥ 2` 的分支后继之一：写入新鲜符号、状态 `4`。 -/
def f4Succ (c : Config) : Config := writeHead c freshSym 4

/-- token 且状态 `≥ 2` 的分支后继之二：写入新鲜符号、状态 `5`。 -/
def f5Succ (c : Config) : Config := writeHead c freshSym 5

/-- 读到虚部 `0` 的格局的下一状态：`≤ 1` 去 `4`，`2` 去 `3`，其余不变。 -/
def quietNext (s : Nat) : Nat :=
  if s = 2 then 3 else if s ≤ 1 then 4 else s

/-- `quietNext 2 = 3`。 -/
theorem quietNext_two : quietNext 2 = 3 := by
  decide

/-- `quietNext 3 = 3`。 -/
theorem quietNext_three : quietNext 3 = 3 := by
  decide

/-- `quietNext 4 = 4`。 -/
theorem quietNext_four : quietNext 4 = 4 := by
  decide

/-- `quietNext 5 = 5`。 -/
theorem quietNext_five : quietNext 5 = 5 := by
  decide

/-- `quietNext` 幂等。 -/
theorem quietNext_idem (s : Nat) : quietNext (quietNext s) = quietNext s := by
  by_cases h2 : s = 2
  · rw [h2, quietNext_two, quietNext_three]
  · by_cases h1 : s ≤ 1
    · have hs : quietNext s = 4 := by simp [quietNext, h2, h1]
      rw [hs, quietNext_four]
    · have hs : quietNext s = s := by simp [quietNext, h2, h1]
      rw [hs, hs]

/-- 反例机的后继关系（构造性定义，按其四个分支满足 `Machine` 的四条公理）。

* `Read c` 为 token 且状态 `≤ 1`：后继是 `bSucc c`（token、状态 1，自循环）或
  `cSucc c`（新鲜符号、状态 2）；
* `Read c` 为 token 且状态 `≥ 2`：后继是 `f4Succ c` 或 `f5Succ c`（新鲜符号、状态 4/5）；
* `Read c` 为新鲜符号：唯一后继写入新鲜符号、状态 `quietNext c.state`。 -/
def cexNext (c c' : Config) : Prop :=
  ((Read c).im = true ∧ c.state ≤ 1 ∧ (c' = bSucc c ∨ c' = cSucc c)) ∨
  ((Read c).im = true ∧ ¬ c.state ≤ 1 ∧ (c' = f4Succ c ∨ c' = f5Succ c)) ∨
  ((Read c).im = false ∧ c' = writeHead c freshSym (quietNext c.state))

/-- token 符号与新鲜符号相异。 -/
theorem tokenSym_ne_freshSym : tokenSym ≠ freshSym := by
  intro h
  have him : true = false := congrArg Symbol.im h
  cases him

/-- `bSucc c ≠ cSucc c`（一个读到 token，一个读到新鲜符号）。 -/
theorem bSucc_ne_cSucc (c : Config) : bSucc c ≠ cSucc c := by
  intro h
  have hr : Read (bSucc c) = Read (cSucc c) := congrArg Read h
  rw [show Read (bSucc c) = tokenSym from read_writeHead c tokenSym 1,
    show Read (cSucc c) = freshSym from read_writeHead c freshSym 2] at hr
  exact tokenSym_ne_freshSym hr

/-- `f4Succ c ≠ f5Succ c`（控制状态不同）。 -/
theorem f4Succ_ne_f5Succ (c : Config) : f4Succ c ≠ f5Succ c := by
  intro h
  have hs : (f4Succ c).state = (f5Succ c).state := congrArg Config.state h
  have h4 : (f4Succ c).state = 4 := rfl
  have h5 : (f5Succ c).state = 5 := rfl
  rw [h4, h5] at hs
  omega

/-- `bSucc` 读到 token。 -/
theorem read_bSucc (c : Config) : Read (bSucc c) = tokenSym :=
  read_writeHead c tokenSym 1

/-- `bSucc` 读数的虚部为 `true`。 -/
theorem read_bSucc_im (c : Config) : (Read (bSucc c)).im = true := by
  rw [read_bSucc]; rfl

/-- `cSucc` 读到新鲜符号。 -/
theorem read_cSucc (c : Config) : Read (cSucc c) = freshSym :=
  read_writeHead c freshSym 2

/-- `cSucc` 读数的虚部为 `false`。 -/
theorem read_cSucc_im (c : Config) : (Read (cSucc c)).im = false := by
  rw [read_cSucc]; rfl

/-- `tSucc` 读到新鲜符号。 -/
theorem read_tSucc (c : Config) : Read (tSucc c) = freshSym :=
  read_writeHead c freshSym 3

/-- `tSucc` 读数的虚部为 `false`。 -/
theorem read_tSucc_im (c : Config) : (Read (tSucc c)).im = false := by
  rw [read_tSucc]; rfl

/-- `f4Succ` 读到新鲜符号。 -/
theorem read_f4Succ (c : Config) : Read (f4Succ c) = freshSym :=
  read_writeHead c freshSym 4

/-- `f4Succ` 读数的虚部为 `false`。 -/
theorem read_f4Succ_im (c : Config) : (Read (f4Succ c)).im = false := by
  rw [read_f4Succ]; rfl

/-- `f5Succ` 读到新鲜符号。 -/
theorem read_f5Succ (c : Config) : Read (f5Succ c) = freshSym :=
  read_writeHead c freshSym 5

/-- `f5Succ` 读数的虚部为 `false`。 -/
theorem read_f5Succ_im (c : Config) : (Read (f5Succ c)).im = false := by
  rw [read_f5Succ]; rfl

/-- `bSucc` 是自循环后继。 -/
theorem bSucc_bSucc (c : Config) : bSucc (bSucc c) = bSucc c :=
  writeHead_idem c tokenSym 1 tokenSym 1

/-- `cSucc` 在 `bSucc` 之后仍等价于直接在 `c` 之后。 -/
theorem cSucc_bSucc (c : Config) : cSucc (bSucc c) = cSucc c :=
  writeHead_idem c tokenSym 1 freshSym 2

/-- 新鲜符号格局的唯一后继其实是自身（对 `quietNext` 不动点）。 -/
theorem quietSucc_self (c : Config) :
    writeHead (writeHead c freshSym (quietNext c.state)) freshSym
        (quietNext (writeHead c freshSym (quietNext c.state)).state)
      = writeHead c freshSym (quietNext c.state) := by
  have hq : quietNext (writeHead c freshSym (quietNext c.state)).state
      = quietNext c.state := by
    show quietNext (quietNext c.state) = quietNext c.state
    exact quietNext_idem c.state
  rw [hq, writeHead_idem]

/-- `cSucc` 的唯一后继是 `tSucc`。 -/
theorem quietSucc_cSucc (c : Config) :
    writeHead (cSucc c) freshSym (quietNext (cSucc c).state) = tSucc c := by
  have hq : quietNext (cSucc c).state = 3 := by
    show quietNext 2 = 3
    exact quietNext_two
  rw [hq]
  show writeHead (writeHead c freshSym 2) freshSym 3 = writeHead c freshSym 3
  rw [writeHead_idem]

/-- `tSucc` 是新鲜符号格局的自循环。 -/
theorem quietSucc_tSucc (c : Config) :
    writeHead (tSucc c) freshSym (quietNext (tSucc c).state) = tSucc c := by
  have hq : quietNext (tSucc c).state = 3 := by
    show quietNext 3 = 3
    exact quietNext_three
  rw [hq]
  show writeHead (writeHead c freshSym 3) freshSym 3 = writeHead c freshSym 3
  rw [writeHead_idem]

/-- `f4Succ` 是新鲜符号格局的自循环。 -/
theorem quietSucc_f4Succ (c : Config) :
    writeHead (f4Succ c) freshSym (quietNext (f4Succ c).state) = f4Succ c := by
  have hq : quietNext (f4Succ c).state = 4 := by
    show quietNext 4 = 4
    exact quietNext_four
  rw [hq]
  show writeHead (writeHead c freshSym 4) freshSym 4 = writeHead c freshSym 4
  rw [writeHead_idem]

/-- `f5Succ` 是新鲜符号格局的自循环。 -/
theorem quietSucc_f5Succ (c : Config) :
    writeHead (f5Succ c) freshSym (quietNext (f5Succ c).state) = f5Succ c := by
  have hq : quietNext (f5Succ c).state = 5 := by
    show quietNext 5 = 5
    exact quietNext_five
  rw [hq]
  show writeHead (writeHead c freshSym 5) freshSym 5 = writeHead c freshSym 5
  rw [writeHead_idem]

/-- `cexNext` 满足 `trigger` 公理：读到 token 时有两个相异后继。 -/
theorem cexNext_trigger (c : Config) (him : (Read c).im = true) :
    ∃ c₁ c₂ : Config, cexNext c c₁ ∧ cexNext c c₂ ∧ c₁ ≠ c₂ := by
  by_cases hs : c.state ≤ 1
  · refine ⟨bSucc c, cSucc c, Or.inl ⟨him, hs, Or.inl rfl⟩,
      Or.inl ⟨him, hs, Or.inr rfl⟩, bSucc_ne_cSucc c⟩
  · refine ⟨f4Succ c, f5Succ c, Or.inr (Or.inl ⟨him, hs, Or.inl rfl⟩),
      Or.inr (Or.inl ⟨him, hs, Or.inr rfl⟩), f4Succ_ne_f5Succ c⟩

/-- `cexNext` 满足 `quiet` 公理：读到新鲜符号时后继唯一。 -/
theorem cexNext_quiet (c : Config) (him : (Read c).im = false) :
    ∀ c₁ c₂ : Config, cexNext c c₁ → cexNext c c₂ → c₁ = c₂ := by
  intro c₁ c₂ h₁ h₂
  have key : ∀ d : Config, cexNext c d → d = writeHead c freshSym (quietNext c.state) := by
    intro d hd
    rcases hd with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, he⟩
    · rw [him] at ht
      cases ht
    · rw [him] at ht
      cases ht
    · exact he
  rw [key c₁ h₁, key c₂ h₂]

/-- `cexNext` 满足 `frame` 公理：只有读写头格位可能改变。 -/
theorem cexNext_frame {c c' : Config} (h : cexNext c c') {n : Nat}
    (hn : n ≠ c.head) : c'.tape n = c.tape n := by
  rcases h with ⟨_, _, hbc⟩ | ⟨_, _, hbc⟩ | ⟨_, he⟩
  · rcases hbc with rfl | rfl
    · exact writeHead_tape_of_ne c tokenSym 1 hn
    · exact writeHead_tape_of_ne c freshSym 2 hn
  · rcases hbc with rfl | rfl
    · exact writeHead_tape_of_ne c freshSym 4 hn
    · exact writeHead_tape_of_ne c freshSym 5 hn
  · rw [he]
    exact writeHead_tape_of_ne c freshSym (quietNext c.state) hn

/-- `cexNext` 满足 `project` 公理：确定性步骤写回的符号虚部为零。 -/
theorem cexNext_project {c c' : Config} (h : cexNext c c')
    (him : (Read c).im = false) : (c'.tape c.head).im = false := by
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, he⟩
  · rw [him] at ht
    cases ht
  · rw [him] at ht
    cases ht
  · rw [he]
    simp [writeHead, freshSym]

/-- **反例机**：满足 ACC₀-CBTM 四公理的 CBTM。见文件头"反例机的设计"。 -/
def cexMachine : Machine where
  next := cexNext
  trigger := cexNext_trigger
  quiet := cexNext_quiet
  frame := fun _ _ h _ hn => cexNext_frame h hn
  project := fun _ _ h him => cexNext_project h him

/-! ### 反例机的后继事实 -/

/-- token 且状态 `≤ 1` 的格局以 `bSucc` 为后继。 -/
theorem cex_next_bSucc {c : Config} (him : (Read c).im = true) (hs : c.state ≤ 1) :
    cexNext c (bSucc c) :=
  Or.inl ⟨him, hs, Or.inl rfl⟩

/-- token 且状态 `≤ 1` 的格局以 `cSucc` 为后继。 -/
theorem cex_next_cSucc {c : Config} (him : (Read c).im = true) (hs : c.state ≤ 1) :
    cexNext c (cSucc c) :=
  Or.inl ⟨him, hs, Or.inr rfl⟩

/-- token 且状态 `≥ 2` 的格局以 `f4Succ` 为后继。 -/
theorem cex_next_f4Succ {c : Config} (him : (Read c).im = true) (hs : ¬ c.state ≤ 1) :
    cexNext c (f4Succ c) :=
  Or.inr (Or.inl ⟨him, hs, Or.inl rfl⟩)

/-- token 且状态 `≥ 2` 的格局以 `f5Succ` 为后继。 -/
theorem cex_next_f5Succ {c : Config} (him : (Read c).im = true) (hs : ¬ c.state ≤ 1) :
    cexNext c (f5Succ c) :=
  Or.inr (Or.inl ⟨him, hs, Or.inr rfl⟩)

/-- 新鲜符号格局的唯一后继。 -/
theorem cex_next_fresh_step {c : Config} (hf : (Read c).im = false) :
    cexNext c (writeHead c freshSym (quietNext c.state)) :=
  Or.inr (Or.inr ⟨hf, rfl⟩)

/-- `bSucc` 的自循环是一条后继。 -/
theorem cex_next_bSucc_self (c : Config) : cexNext (bSucc c) (bSucc c) :=
  Or.inl ⟨read_bSucc_im c, by show (1 : Nat) ≤ 1; exact Nat.le_refl 1,
    Or.inl (bSucc_bSucc c).symm⟩

/-- `cSucc` 的唯一后继是 `tSucc`。 -/
theorem cex_next_cSucc_tSucc (c : Config) : cexNext (cSucc c) (tSucc c) :=
  Or.inr (Or.inr ⟨read_cSucc_im c, (quietSucc_cSucc c).symm⟩)

/-! ### 后继分类 -/

/-- token 且状态 `≤ 1` 的格局，其后继只能是 `bSucc` 或 `cSucc`。 -/
theorem cexNext_token_le_one {c c' : Config} (him : (Read c).im = true)
    (hs : c.state ≤ 1) : cexNext c c' → c' = bSucc c ∨ c' = cSucc c := by
  intro h
  rcases h with ⟨_, _, hbc⟩ | ⟨_, hns, _⟩ | ⟨hf, _⟩
  · exact hbc
  · exact absurd hs hns
  · rw [him] at hf
    cases hf

/-- token 且状态 `≥ 2` 的格局，其后继只能是 `f4Succ` 或 `f5Succ`。 -/
theorem cexNext_token_gt_one {c c' : Config} (him : (Read c).im = true)
    (hs : ¬ c.state ≤ 1) : cexNext c c' → c' = f4Succ c ∨ c' = f5Succ c := by
  intro h
  rcases h with ⟨_, hs1, _⟩ | ⟨_, _, hbc⟩ | ⟨hf, _⟩
  · exact absurd hs1 hs
  · exact hbc
  · rw [him] at hf
    cases hf

/-- 新鲜符号格局的唯一后继。 -/
theorem cexNext_fresh_cases {c c' : Config} (him : (Read c).im = false) :
    cexNext c c' → c' = writeHead c freshSym (quietNext c.state) := by
  intro h
  rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, he⟩
  · rw [him] at ht
    cases ht
  · rw [him] at ht
    cases ht
  · exact he

/-! ### 可达格局的特征化 -/

/-- token 且状态 `≤ 1` 的格局的可达格局只能是 `{c, bSucc c, cSucc c, tSucc c}`。

证明对 `Reach` 归纳：`c` 的两个后继是 `bSucc c`（token、状态 1，自循环）与 `cSucc c`
（新鲜符号、状态 2，唯一后继 `tSucc c`）；`tSucc c` 是新鲜符号格局的自循环。 -/
theorem cexReach_token_le_one {c : Config} (him : (Read c).im = true) (hs : c.state ≤ 1) :
    ∀ c', Reach cexMachine.next c c' →
      c' = c ∨ c' = bSucc c ∨ c' = cSucc c ∨ c' = tSucc c := by
  intro c' hr
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      rcases ih with rfl | rfl | rfl | rfl
      · rcases cexNext_token_le_one him hs hstep with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · have him' : (Read (bSucc c)).im = true := read_bSucc_im c
        have hs' : (bSucc c).state ≤ 1 := by show (1 : Nat) ≤ 1; exact Nat.le_refl 1
        rcases cexNext_token_le_one him' hs' hstep with h | h
        · exact Or.inr (Or.inl (h.trans (bSucc_bSucc c)))
        · exact Or.inr (Or.inr (Or.inl (h.trans (cSucc_bSucc c))))
      · have hf : (Read (cSucc c)).im = false := read_cSucc_im c
        have hq := cexNext_fresh_cases hf hstep
        exact Or.inr (Or.inr (Or.inr (hq.trans (quietSucc_cSucc c))))
      · have hf : (Read (tSucc c)).im = false := read_tSucc_im c
        have hq := cexNext_fresh_cases hf hstep
        exact Or.inr (Or.inr (Or.inr (hq.trans (quietSucc_tSucc c))))

/-- token 且状态 `≥ 2` 的格局的可达格局只能是 `{c, f4Succ c, f5Succ c}`。 -/
theorem cexReach_token_gt_one {c : Config} (him : (Read c).im = true)
    (hs : ¬ c.state ≤ 1) :
    ∀ c', Reach cexMachine.next c c' → c' = c ∨ c' = f4Succ c ∨ c' = f5Succ c := by
  intro c' hr
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      rcases ih with rfl | rfl | rfl
      · rcases cexNext_token_gt_one him hs hstep with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · have hf : (Read (f4Succ c)).im = false := read_f4Succ_im c
        have hq := cexNext_fresh_cases hf hstep
        exact Or.inr (Or.inl (hq.trans (quietSucc_f4Succ c)))
      · have hf : (Read (f5Succ c)).im = false := read_f5Succ_im c
        have hq := cexNext_fresh_cases hf hstep
        exact Or.inr (Or.inr (hq.trans (quietSucc_f5Succ c)))

/-- 新鲜符号格局的可达格局只能是 `{c, 唯一后继}`（后继是自循环）。 -/
theorem cexReach_fresh {c : Config} (him : (Read c).im = false) :
    ∀ c', Reach cexMachine.next c c' →
      c' = c ∨ c' = writeHead c freshSym (quietNext c.state) := by
  intro c' hr
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (cexNext_fresh_cases him hstep)
      · have hf : (Read (writeHead c freshSym (quietNext c.state))).im = false := by
          rw [read_writeHead]; rfl
        have hq := cexNext_fresh_cases hf hstep
        exact Or.inr (hq.trans (quietSucc_self c))

/-! ### 反例机的主要性质：全局 `KappaLe 1` 成立、某个 `Canon 1` 不成立 -/

/-- **反例机的全局 κ ≤ 1**：从任意格局出发，一切可达格局都能用以至多一个分支步的
run（`Kappa.RunsWith M c 1 c'`）到达。这就是 `Kappa.KappaLe cexMachine 1`。 -/
theorem cex_kappaLe_one : Kappa.KappaLe cexMachine 1 := by
  intro c c' hr
  by_cases him : (Read c).im = true
  · by_cases hs : c.state ≤ 1
    · rcases cexReach_token_le_one him hs c' hr with h | h | h | h
      · rw [h]
        exact Kappa.RunsWith.refl c 1
      · rw [h]
        exact Kappa.RunsWith.branch ⟨cex_next_bSucc him hs, him⟩
          (Kappa.RunsWith.refl (bSucc c) 0)
      · rw [h]
        exact Kappa.RunsWith.branch ⟨cex_next_cSucc him hs, him⟩
          (Kappa.RunsWith.refl (cSucc c) 0)
      · rw [h]
        refine Kappa.RunsWith.branch ⟨cex_next_cSucc him hs, him⟩ ?_
        exact Kappa.RunsWith.quiet ⟨cex_next_cSucc_tSucc c, read_cSucc_im c⟩
          (Kappa.RunsWith.refl (tSucc c) 0)
    · rcases cexReach_token_gt_one him hs c' hr with h | h | h
      · rw [h]
        exact Kappa.RunsWith.refl c 1
      · rw [h]
        exact Kappa.RunsWith.branch ⟨cex_next_f4Succ him hs, him⟩
          (Kappa.RunsWith.refl (f4Succ c) 0)
      · rw [h]
        exact Kappa.RunsWith.branch ⟨cex_next_f5Succ him hs, him⟩
          (Kappa.RunsWith.refl (f5Succ c) 0)
  · have hf : (Read c).im = false := by
      cases hh : (Read c).im with
      | false => rfl
      | true => exact absurd hh him
    rcases cexReach_fresh hf c' hr with h | h
    · rw [h]
      exact Kappa.RunsWith.refl c 1
    · rw [h]
      have hq : Kappa.QuietStep cexMachine c
          (writeHead c freshSym (quietNext c.state)) :=
        ⟨cex_next_fresh_step hf, hf⟩
      exact Kappa.runsWith_mono
        (Kappa.RunsWith.quiet hq
          (Kappa.RunsWith.refl (writeHead c freshSym (quietNext c.state)) 0))
        (Nat.zero_le 1)

/-- 反例机的初始格局：整条带都是 token、读写头在 0 号格位、控制状态为 0。 -/
def cexCfg : Config := { tape := fun _ => tokenSym, head := 0, state := 0 }

/-- `cexCfg` 读到 token。 -/
theorem cexCfg_read : Read cexCfg = tokenSym := rfl

/-- `cexCfg` 读数的虚部为 `true`。 -/
theorem cexCfg_read_im : (Read cexCfg).im = true := rfl

/-- `cexCfg` 的状态 `≤ 1`。 -/
theorem cexCfg_state : cexCfg.state ≤ 1 := Nat.zero_le 1

/-- `cexCfg` 以 `bSucc cexCfg` 为后继。 -/
theorem cex_next_cexCfg_bSucc : cexNext cexCfg (bSucc cexCfg) :=
  cex_next_bSucc cexCfg_read_im cexCfg_state

/-- **机检的关键反例 run**：`cexCfg → bSucc cexCfg → bSucc cexCfg` 是一条**精确计数
为 2 个分支步**的 run（第二条边是 `bSucc` 的自循环，也是分支步）。

于是从 `cexCfg` 出发存在分支数为 2 的精确 run，而 `k = 1` 的规范界要求一切 run 的
分支数 ≤ 1。 -/
theorem cex_branch_run :
    KappaRelative.RunsExact cexMachine cexCfg 2 (bSucc cexCfg) :=
  KappaRelative.RunsExact.branch
    ⟨cex_next_cexCfg_bSucc, cexCfg_read_im⟩
    (KappaRelative.RunsExact.branch
      ⟨cex_next_bSucc_self cexCfg, read_bSucc_im cexCfg⟩
      (KappaRelative.RunsExact.refl (bSucc cexCfg)))

/-- **规范定义在反例机上的失效**：`¬ Canon cexMachine cexCfg 1`——存在分支数为 2 的
精确 run，超过 `k = 1` 的界。 -/
theorem cex_not_canon_one : ¬ Canon cexMachine cexCfg 1 := by
  intro h
  have hle : 2 ≤ 1 := h (bSucc cexCfg) 2 cex_branch_run
  omega

/-- **第 2 级（反例）：存在式全局定义与全称规范定义不等价**。

存在一台 CBTM 与 `k = 1`，使全局 `Kappa.KappaLe M 1` 成立，但存在初始格局 `c₀`
不满足 `Canon M c₀ 1`。这就是 `Kappa.KappaLe M k → ∀ c₀, Canon M c₀ k` 不成立的原因。 -/
theorem global_implies_all_canon_counterexample :
    ∃ (M : Machine) (k : Nat), Kappa.KappaLe M k ∧ ∃ c₀ : Config, ¬ Canon M c₀ k :=
  ⟨cexMachine, 1, cex_kappaLe_one, cexCfg, cex_not_canon_one⟩

/-- **第 2 级（`→` 方向为假）**：命题
`∀ M k, Kappa.KappaLe M k → ∀ c₀, Canon M c₀ k` 不成立。

因此 `Kappa.KappaLe M k ↔ ∀ c₀, Canon M c₀ k` 不能作为等价关系使用；正确的关系只有
`←` 方向 `all_canon_implies_global`。 -/
theorem not_global_implies_all_canon :
    ¬ (∀ (M : Machine) (k : Nat), Kappa.KappaLe M k → ∀ c₀ : Config, Canon M c₀ k) := by
  intro h
  obtain ⟨M, k, hk, c₀, hc⟩ := global_implies_all_canon_counterexample
  exact hc (h M k hk c₀)

/-- **第 2 级（`k = 0` 时全局与规范形式的分离）**：

* 全局 `Kappa.KappaLe M 0` 对**一切**机器为空（`KappaEncoding.not_kappaLe_zero`）；
* 但相对规范的 `Canon M c₀ 0` **有非空实例**（`KappaRelative.kappaLeFrom_zero_nonempty`）。

这机检了两者在 `k = 0` 时的语义分离，也是规范化（相对化 + 全称化）不可回避的理由。 -/
theorem canon_zero_not_global :
    (∀ M : Machine, ¬ Kappa.KappaLe M 0) ∧ ∃ (M : Machine) (c₀ : Config), Canon M c₀ 0 :=
  ⟨KappaEncoding.not_kappaLe_zero, KappaRelative.kappaLeFrom_zero_nonempty⟩

/-- **第 2 级（旧编码相对定义严格弱于 `Canon`）**：存在反例机与初始格局，使
`KappaEncoding.KappaLeFrom`（相对存在式）成立而 `Canon`（相对全称）不成立。

这是 `canon_implies_encoding` 的严格性：规范定义蕴含旧定义，但旧定义不能替代规范定义。 -/
theorem encoding_not_implies_canon :
    ∃ (M : Machine) (c₀ : Config) (k : Nat),
      KappaEncoding.KappaLeFrom M c₀ k ∧ ¬ Canon M c₀ k :=
  ⟨cexMachine, cexCfg, 1, fun c' hr => cex_kappaLe_one cexCfg c' hr, cex_not_canon_one⟩

/-! ## 第 3 级：与 P 刻画的一致性、`KappaRelative` 结论的重述 -/

/-- **第 3 级（P 的单一 κ 刻画，`Canon` 版）**：
`CBTMPoly.IsP_CBTM M c₀ n` 当且仅当"多项式时间界 ∧ `Canon M c₀ 0`"。

由 `QC/PCharacterization.lean` 的 `isP_CBTM_iff` 直接转写（`Canon` 是
`KappaRelative.KappaLeFrom` 的别名，定义级相等）。 -/
theorem isP_CBTM_iff_canon (M : Machine) (c₀ : Config) (n : Nat) :
    CBTMPoly.IsP_CBTM M c₀ n ↔ CBTMPoly.PolyTimeOnInput M c₀ n ∧ Canon M c₀ 0 :=
  PChar.isP_CBTM_iff M c₀ n

/-- **第 3 级（单调性）**：`k ≤ k'` 时，`k` 层的规范界也是 `k'` 层的界
（`KappaRelative.kappaLeFrom_mono` 的重述）。 -/
theorem canon_mono {M : Machine} {c₀ : Config} {k k' : Nat}
    (h : Canon M c₀ k) (hk : k ≤ k') : Canon M c₀ k' :=
  KappaRelative.kappaLeFrom_mono h hk

/-- **第 3 级（0 层刻画）**：`Canon M c₀ 0` 当且仅当从 `c₀` 可达的每个格局的每一步都
读到虚部 `0`（即都是确定性步）（`KappaRelative.kappaLeFrom_zero_iff` 的重述）。 -/
theorem canon_zero_iff_quiet (M : Machine) (c₀ : Config) :
    Canon M c₀ 0 ↔
      ∀ c, Reach M.next c₀ c → ∀ c', M.next c c' → (Read c).im = false :=
  KappaRelative.kappaLeFrom_zero_iff M c₀

/-- **第 3 级（0 层的确定性推论）**：`Canon M c₀ 0` 时，从 `c₀` 可达的每个格局后继唯一
（`KappaRelative.kappaLeFrom_zero_det` 的重述）。 -/
theorem canon_zero_det {M : Machine} {c₀ : Config} (h : Canon M c₀ 0) :
    ∀ c, Reach M.next c₀ c → ∀ c₁ c₂, M.next c c₁ → M.next c c₂ → c₁ = c₂ :=
  KappaRelative.kappaLeFrom_zero_det h

/-- **第 3 级（0 层无分支）**：`Canon M c₀ 0` 时，从 `c₀` 可达的任何格局上都没有
分支步（`KappaRelative.kappaLeFrom_zero_no_branch` 的重述）。 -/
theorem canon_zero_no_branch {M : Machine} {c₀ : Config} (h : Canon M c₀ 0)
    {c c' : Config} (hr : Reach M.next c₀ c) : ¬ Kappa.BranchStep M c c' :=
  KappaRelative.kappaLeFrom_zero_no_branch h hr

/-! ## 公理审计 -/

#print axioms canon_iff
#print axioms canon_implies_runsWith
#print axioms canon_implies_encoding
#print axioms all_canon_implies_global
#print axioms cexNext_trigger
#print axioms cexNext_quiet
#print axioms cexNext_frame
#print axioms cexNext_project
#print axioms cexReach_token_le_one
#print axioms cexReach_token_gt_one
#print axioms cexReach_fresh
#print axioms cex_kappaLe_one
#print axioms cex_branch_run
#print axioms cex_not_canon_one
#print axioms global_implies_all_canon_counterexample
#print axioms not_global_implies_all_canon
#print axioms canon_zero_not_global
#print axioms encoding_not_implies_canon
#print axioms isP_CBTM_iff_canon
#print axioms canon_mono
#print axioms canon_zero_iff_quiet
#print axioms canon_zero_det
#print axioms canon_zero_no_branch

end KappaCanon
end QC
