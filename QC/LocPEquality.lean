/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.RestrictedNext
import QC.PEquality
import QC.PTime

/-!
# QC.LocPEquality：局部 P 类的反驳、修复模型与经典模拟

本文件机检三件事：

1. **反驳（第 1 级）**：当前 `QC.Restricted.LocTM` 的确定性多项式时间 P 类包含**全部语言**
   （`locTM_P_all`），因为其状态空间是 `ℕ`（无界），可以把已读前缀编码进控制状态，并在读到
   终止符 `Local.endSym` 时按 `L w` 进入接受/拒绝停机态。结合现有反例
   `Decision.not_InP_CBTM_singleton_nil`（`{[]}` 不在 `InP_CBTM` 中，从而不在
   `QC.PEq.InP_Classical` 中），得到
   `locTM_P_not_classical_P : ¬ ∀ L, LocDetPolyDecidesAt Local.start' L ↔ InP_Classical L`。
   这**不代表**真实 P 类；它是模型定义退化（状态无界 + δ 任意）的产物。

2. **修复模型（第 2 级）**：`FinLocTM`——有限状态（`Fin stateCount`）、双向移动
   （`Move = left | stay | right`）。本文件同时显式加入**有限字母表**条件
   `FinAlphabet M`（见下）：仅有有限状态与双向移动**不足以**修复模型，因为字母表仍是无限的
   `QC.Symbol = ℚ × Bool`，且 `δ` 是任意函数。本文件把“有限状态 + 有限字母表”的模型记作
   `InP_LocalFin`（`FiniteAlphabet M` 是定义的一部分），并另保留原始（未加有限字母表）
   版本 `InP_LocalFinRaw` 供反例使用。已机检：`{[]}` 属于原始版（`inP_LocalFinRaw_singleton_nil`），
   而原始版与 `QC.PEq.InP_Classical` 不相等（`inP_LocalFinRaw_not_PEq`）。

3. **模拟与主定理（第 3、4 级）**：在有限字母表下，`FinLocTM` 与一台**有限经典图灵机**
   （同一单射终止符编码 `Local.start'`、强多项式时间界、`left/stay/right` 移动）逐语言
   等价：`InP_LocalFin_iff_InP_Classical`。两个方向分别机检为
   `FinAlphabet.InP_LocalFin_to_InP_Classical` 与 `InP_Classical_to_InP_LocalFin`。

   这里的 `InP_Classical` 是**本文件在 `QC.LocP` 中定义的匹配版经典 P 类**（有限经典 TM +
   单射终止符编码 + **所有输入**上的多项式时间界），它不同于 `QC.PEq.InP_Classical`
   （后者使用有损编码 `Decision.encode` 且时间界只在全零输入上）。两者不相等：`{[]}`
   属于本文件的 `InP_Classical`（以及 `InP_LocalFin`），但不属于 `QC.PEq.InP_Classical`
   （`not_inP_Classical_singleton_nil`）；因此 `inP_Classical_not_PEq` 机检了
   `¬ ∀ L, InP_Classical L ↔ QC.PEq.InP_Classical L`。也就是说，**旧经典类不能直接作为
   本模型的对照**；本文件给出的等式是与严格匹配的经典类之间的等式。

## 5. 诚实边界与卡点

1. **`QC.PEq.InP_Classical` 与本模型不匹配（已机检）**：旧类使用有损编码
   `Decision.encode`（`[]` 与 `[false]` 编码相同），时间界只在全零输入上（`PTime`
   已说明弱时间界不足）。`{[]}` 反例表明旧类甚至不包含 `{[]}`。因此把旧类当作
   “经典 P”会得到字面不等价；本文件改用匹配版 `InP_Classical` 并明确区分
   （`inP_Classical_not_PEq`）。
2. **有限字母表是必要的，但原始 `FinLocTM` 的普遍塌缩未完整机检**：当字母表仍是无限
   `QC.Symbol`、`δ` 任意时，原则上仍可用“在带上逐步累积已读前缀编码”的扫掠机器在
   多项式时间判定任意语言。本文只机检了原始版与旧经典类不等（`{[]}` 反例）以及原始版
   包含 `{[]}`；这一“任意语言都可判定”的完整构造（需要 `O(n²)` 扫掠与位置不变式）**未在
   本文件中机检**，是本文的主要卡点。`InP_LocalFin` 因此采用有限字母表定义；在有限字母表
   下两方向模拟均已完整机检。
3. **经典侧 `stay` 的消去未机检**：本文件的匹配版经典机器允许 `stay` 移动。标准模拟
   （右移再左移、用辅助状态保持位置）可将 `stay` 消去且只增加常数因子时间；
   本文直接采用带 `stay` 的经典模型（与 `FinLocTM` 的 `Move` 对齐），未形式化消去步骤。
4. **与 `PTime.InPUniform`/标准 P 的桥接未机检**：`InP_Classical` 使用单射终止符编码、
   强时间界；它与 `PTime.InPUniform`（有损 `Decision.start` 编码）及标准 P 的等式不在
   本文范围内。`QC.PEq.InP_Classical` 的规范化假设（`q0 = 0`、二元字母表）在本文件也
   作为 `InP_Classical` 的一部分（`T.q0.val = 0` 用于 `finOfC_cStart`）。
5. **`InP_LocalFin` 定义包含有限字母表**：任务字面定义的
   `InP_LocalFin := ∃ M F T, LocDeterministic M ∧ ...` 在本文中对应 `InP_LocalFinRaw`；
   修复版 `InP_LocalFin` 额外要求 `FiniteAlphabet M`。这是为了让“P_local = P_经典”可证
   且非退化；若不加此条件，原始版的 P 类至少包含 `{[]}` 且与旧类不等，其是否仍包含
   所有语言见第 2 条。
6. **`Word` 可约性技术说明**：`QC.Decision.Word` 是 `def Word := List Bool`。为消除它在
   `rw`/类型类搜索中的半可约摩擦，本文件局部把 `Word` 标记为 reducible
   （`allowUnsafeReducibility` 仅改变可约性标记，不引入任何公理，也不改变任何已有定义）；
   所有定义与定理仍可在默认模式下使用。

本文件只修改 `QC/LocPEquality.lean`；不修改 `lakefile.toml`、`QC.lean`、`Main.lean`，
不 commit。全文无 `sorry` / `admit` / 自造 `axiom` / `native_decide`；文末 `#print axioms`
显示所有主定理只依赖 `propext`、`choice`、`Quot.sound`（`prefixEnc_injective`、
`prefixDec_enc` 不依赖 `choice`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option allowUnsafeReducibility true
attribute [local reducible] QC.Decision.Word

namespace QC
namespace LocP

open QC.Decision
open QC.Restricted
open Classical

/-! ## 第 1 级：当前 `LocTM` 的 P 类包含所有语言 -/

/-! ### 1.1 前缀编码与解码 -/

/-- 把有限二进制串编码为自然数：从左到右按
`enc (p ++ [b]) = 2 * enc p + 1 + bit b` 递推。该编码的直观含义是把前缀 `p` 写成
"前导哨兵 `1` + 各位" 的二进制数；`0` 对应空前缀。 -/
def prefixEnc (w : List Bool) : Nat :=
  w.foldl (fun s b => 2 * s + 1 + (if b then 1 else 0)) 0

/-- 在尾部添加一位时编码的递推。 -/
theorem prefixEnc_append (p : List Bool) (b : Bool) :
    prefixEnc (p ++ [b]) = 2 * prefixEnc p + 1 + (if b then 1 else 0) := by
  simp [prefixEnc, List.foldl_append]

/-- `prefixEnc` 的右逆（解码）：按奇偶性逐位还原。 -/
def prefixDec : Nat → List Bool
  | 0 => []
  | n + 1 => prefixDec (n / 2) ++ [decide ((n + 2) % 2 = 1)]
termination_by n => n
decreasing_by omega

/-- 解码 `2e+1`：末位是 `false`。 -/
theorem prefixDec_two_mul_add_one (e : Nat) : prefixDec (2 * e + 1) = prefixDec e ++ [false] := by
  have h : 2 * e + 1 = (2 * e) + 1 := rfl
  rw [h, prefixDec]
  have h1 : (2 * e) / 2 = e := by omega
  have h2 : ((2 * e) + 2) % 2 = 0 := by omega
  rw [h1, h2]
  simp

/-- 解码 `2e+2`：末位是 `true`。 -/
theorem prefixDec_two_mul_add_two (e : Nat) : prefixDec (2 * e + 2) = prefixDec e ++ [true] := by
  have h : 2 * e + 2 = (2 * e + 1) + 1 := by omega
  rw [h, prefixDec]
  have h1 : (2 * e + 1) / 2 = e := by omega
  have h2 : ((2 * e + 1) + 2) % 2 = 1 := by omega
  rw [h1, h2]
  simp

/-- **解码恢复原串**：`prefixDec (prefixEnc w) = w`。 -/
theorem prefixDec_enc (w : Word) : prefixDec (prefixEnc w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp [prefixEnc, prefixDec]
  | append_singleton p b ih =>
      rw [prefixEnc_append]
      cases b
      · have h1 : 2 * prefixEnc p + 1 + (if false = true then 1 else 0) = 2 * prefixEnc p + 1 := by
          simp
        rw [h1, prefixDec_two_mul_add_one, ih]
      · have h1 : 2 * prefixEnc p + 1 + (if true = true then 1 else 0) = 2 * prefixEnc p + 2 := by
          simp
        rw [h1, prefixDec_two_mul_add_two, ih]

/-- `prefixEnc` 单射（由右逆直接得到）。 -/
theorem prefixEnc_injective : Function.Injective prefixEnc := by
  intro w w' h
  rw [← prefixDec_enc w, ← prefixDec_enc w', h]

/-- 状态编码：用偶数 `2 * prefixEnc w` 表示已读前缀 `w`，把奇数 `1`、`3` 留给接受/拒绝
停机态。 -/
def prefixCode (w : Word) : Nat := 2 * prefixEnc w

/-- 尾部添加一位时状态编码的递推：`false` 加 2、`true` 加 4。 -/
theorem prefixCode_append (p : Word) (b : Bool) :
    prefixCode (p ++ [b]) = 2 * prefixCode p + 2 + (if b then 2 else 0) := by
  unfold prefixCode
  rw [prefixEnc_append]
  cases b <;> simp <;> omega

theorem prefixCode_div_two (p : Word) : prefixCode p / 2 = prefixEnc p := by
  unfold prefixCode
  omega

/-- 接受停机态（奇数 `1`）。 -/
def prefixAccept : Nat := 1

/-- 拒绝停机态（奇数 `3`）。 -/
def prefixReject : Nat := 3

theorem prefixCode_ne_accept (p : Word) : prefixCode p ≠ prefixAccept := by
  unfold prefixCode prefixAccept
  omega

theorem prefixCode_ne_reject (p : Word) : prefixCode p ≠ prefixReject := by
  unfold prefixCode prefixReject
  omega

theorem prefixCode_even (p : Word) : prefixCode p % 2 = 0 := by
  unfold prefixCode
  omega

/-! ### 1.2 前缀机 `prefixMachine L` -/

/-- **前缀机**：状态是已读前缀的编码（偶数），终止符 `endSym` 处按 `L w` 进入接受/拒绝。
转移全部是单值的，故机器是确定的；读写头只右移或不动，符合 `LocTM` 的局部转移限制。 -/
noncomputable def prefixMachine (L : Word → Prop) : LocTM where
  stateCount := 4
  δ := fun s sym =>
    if s = prefixAccept ∨ s = prefixReject then []
    else if s % 2 = 0 then
      if sym = Decision.bitSym true then [(2 * s + 4, sym, true)]
      else if sym = Decision.bitSym false then [(2 * s + 2, sym, true)]
      else if sym = Local.endSym then
        [(if h : L (prefixDec (s / 2)) then prefixAccept else prefixReject, sym, false)]
      else []
    else []

/-- **`prefixMachine_det`**：每条 `(状态, 符号)` 的转移列表长度 ≤ 1。 -/
theorem prefixMachine_det (L : Word → Prop) : LocDeterministic (prefixMachine L) := by
  intro s sym
  unfold prefixMachine
  dsimp only
  split_ifs <;> simp

theorem bitSym_true_ne_false : Decision.bitSym true ≠ Decision.bitSym false := by decide

theorem bitSym_true_ne_end : Decision.bitSym true ≠ Local.endSym := by
  intro h
  have hre := congrArg QC.Symbol.re h
  exact absurd hre (by decide : (1 : QC.Q) ≠ 2)

theorem bitSym_false_ne_true : Decision.bitSym false ≠ Decision.bitSym true :=
  fun h => bitSym_true_ne_false h.symm

theorem bitSym_false_ne_end : Decision.bitSym false ≠ Local.endSym := by
  intro h
  have hre := congrArg QC.Symbol.re h
  exact absurd hre (by decide : (0 : QC.Q) ≠ 2)

theorem end_ne_bitSym_true : Local.endSym ≠ Decision.bitSym true :=
  fun h => bitSym_true_ne_end h.symm

theorem end_ne_bitSym_false : Local.endSym ≠ Decision.bitSym false :=
  fun h => bitSym_false_ne_end h.symm

/-- 读到位 `b` 时，从偶数状态 `2*prefixEnc p` 转移到 `2*prefixEnc (p ++ [b])`。 -/
theorem prefixMachine_delta_bit (L : Word → Prop) (p : Word) (b : Bool) :
    (prefixMachine L).δ (prefixCode p) (Decision.bitSym b) =
      [(2 * prefixCode p + 2 + (if b then 2 else 0), Decision.bitSym b, true)] := by
  cases b
  · have h : (prefixMachine L).δ (prefixCode p) (Decision.bitSym false) =
        [(2 * prefixCode p + 2, Decision.bitSym false, true)] := by
      unfold prefixMachine
      dsimp only
      rw [if_neg (by simp [prefixCode_ne_accept, prefixCode_ne_reject])]
      rw [if_pos (prefixCode_even p)]
      rw [if_neg bitSym_false_ne_true, if_pos rfl]
    simpa using h
  · have h : (prefixMachine L).δ (prefixCode p) (Decision.bitSym true) =
        [(2 * prefixCode p + 4, Decision.bitSym true, true)] := by
      unfold prefixMachine
      dsimp only
      rw [if_neg (by simp [prefixCode_ne_accept, prefixCode_ne_reject])]
      rw [if_pos (prefixCode_even p)]
      rw [if_pos rfl]
    simpa using h

/-- 读到终止符时，按当前状态解码出的前缀 `p` 决定进入接受还是拒绝。 -/
theorem prefixMachine_delta_end (L : Word → Prop) (p : Word) :
    (prefixMachine L).δ (prefixCode p) Local.endSym =
      [(if h : L p then prefixAccept else prefixReject, Local.endSym, false)] := by
  unfold prefixMachine
  dsimp only
  rw [if_neg (by simp [prefixCode_ne_accept, prefixCode_ne_reject])]
  rw [if_pos (prefixCode_even p)]
  rw [if_neg end_ne_bitSym_true, if_neg end_ne_bitSym_false, if_pos rfl]
  rw [prefixCode_div_two, prefixDec_enc]

theorem prefixMachine_halt_accept (L : Word → Prop) :
    HaltState (prefixMachine L) prefixAccept := by
  intro sym
  unfold prefixMachine
  dsimp only
  rw [if_pos (Or.inl rfl)]

theorem prefixMachine_halt_reject (L : Word → Prop) :
    HaltState (prefixMachine L) prefixReject := by
  intro sym
  unfold prefixMachine
  dsimp only
  rw [if_pos (Or.inr rfl)]

/-! ### 1.3 唯一运行 `prefixRun` -/

/-- 从 `Local.start' w` 出发的规范运行：前 `|w|` 步逐位读入（头位置 = 步数），第 `|w|+1`
步读终止符并进入接受/拒绝停机态。 -/
noncomputable def prefixRun (L : Word → Prop) (w : Word) (k : Nat) : Config :=
  if hk : k ≤ w.length then
    { tape := Local.encode' w, head := k, state := prefixCode (w.take k) }
  else
    { tape := Local.encode' w, head := w.length,
      state := if h : L w then prefixAccept else prefixReject }

theorem prefixRun_zero (L : Word → Prop) (w : Word) : prefixRun L w 0 = Local.start' w := by
  unfold prefixRun Local.start' prefixCode prefixEnc
  simp

theorem prefixRun_read_lt (L : Word → Prop) (w : Word) {k : Nat} (hk : k < w.length) :
    Read (prefixRun L w k) = Decision.bitSym (w.get ⟨k, hk⟩) := by
  have hle : k ≤ w.length := Nat.le_of_lt hk
  simp only [prefixRun, dif_pos hle, Read]
  exact Local.encode'_get hk

theorem prefixRun_read_end (L : Word → Prop) (w : Word) :
    Read (prefixRun L w w.length) = Local.endSym := by
  simp only [prefixRun, dif_pos (Nat.le_refl w.length), Read]
  exact Local.encode'_end w

theorem prefixRun_state_le (L : Word → Prop) (w : Word) {k : Nat} (hk : k ≤ w.length) :
    (prefixRun L w k).state = prefixCode (w.take k) := by
  simp [prefixRun, hk]

theorem prefixRun_head_le (L : Word → Prop) (w : Word) {k : Nat} (hk : k ≤ w.length) :
    (prefixRun L w k).head = k := by
  simp [prefixRun, hk]

theorem prefixRun_tape_le (L : Word → Prop) (w : Word) {k : Nat} (hk : k ≤ w.length) :
    (prefixRun L w k).tape = Local.encode' w := by
  simp [prefixRun, hk]

/-- 读入下一位：`prefixRun k → prefixRun (k+1)`。 -/
theorem prefixRun_step_lt (L : Word → Prop) (w : Word) {k : Nat} (hk : k < w.length) :
    LocStep (prefixMachine L) (prefixRun L w k) (prefixRun L w (k + 1)) := by
  have hle : k ≤ w.length := Nat.le_of_lt hk
  have hk1 : k + 1 ≤ w.length := Nat.succ_le_of_lt hk
  have htake : w.take (k + 1) = w.take k ++ [w.get ⟨k, hk⟩] := by
    rw [List.take_succ_eq_append_getElem hk, List.get_eq_getElem]
  have hread : Read (prefixRun L w k) = Decision.bitSym (w.get ⟨k, hk⟩) :=
    prefixRun_read_lt L w hk
  have hstate : (prefixRun L w k).state = prefixCode (w.take k) :=
    prefixRun_state_le L w hle
  refine ⟨prefixCode (w.take (k + 1)), Decision.bitSym (w.get ⟨k, hk⟩), true, ?_, ?_⟩
  · rw [hstate, hread, prefixMachine_delta_bit, htake, prefixCode_append]
    simp
  · rw [prefixRun, dif_pos hk1]
    apply CBTMPoly.config_ext
    · funext n
      show Local.encode' w n = Function.update (prefixRun L w k).tape
        (prefixRun L w k).head (Decision.bitSym (w.get ⟨k, hk⟩)) n
      rw [prefixRun_tape_le L w hle, prefixRun_head_le L w hle]
      have hkread : Local.encode' w k = Decision.bitSym (w.get ⟨k, hk⟩) := by
        have h := prefixRun_read_lt L w hk
        rw [Read, prefixRun_tape_le L w hle, prefixRun_head_le L w hle] at h
        exact h
      rw [← hkread, Function.update_eq_self]
    · show k + 1 = (if true then (prefixRun L w k).head + 1 else (prefixRun L w k).head)
      rw [if_pos rfl, prefixRun_head_le L w hle]
    · rfl

/-- 读到终止符：`prefixRun |w| → prefixRun (|w|+1)`（进入接受/拒绝）。 -/
theorem prefixRun_step_end (L : Word → Prop) (w : Word) :
    LocStep (prefixMachine L) (prefixRun L w w.length) (prefixRun L w (w.length + 1)) := by
  have hle : w.length ≤ w.length := Nat.le_refl _
  have hread : Read (prefixRun L w w.length) = Local.endSym := prefixRun_read_end L w
  have hstate : (prefixRun L w w.length).state = prefixCode (w.take w.length) :=
    prefixRun_state_le L w hle
  refine ⟨(if h : L w then prefixAccept else prefixReject), Local.endSym, false, ?_, ?_⟩
  · rw [hstate, hread, prefixMachine_delta_end, List.take_length]
    simp
  · rw [prefixRun, dif_neg (by omega)]
    apply CBTMPoly.config_ext
    · funext n
      show Local.encode' w n = Function.update (prefixRun L w w.length).tape
        (prefixRun L w w.length).head Local.endSym n
      rw [prefixRun_tape_le L w hle, prefixRun_head_le L w hle]
      have hendread : Local.encode' w w.length = Local.endSym := by
        have h := prefixRun_read_end L w
        rw [Read, prefixRun_tape_le L w hle, prefixRun_head_le L w hle] at h
        exact h
      rw [← hendread, Function.update_eq_self]
    · show w.length =
        (if false then (prefixRun L w w.length).head + 1 else (prefixRun L w w.length).head)
      rw [if_neg (by decide), prefixRun_head_le L w hle]
    · rfl

/-- 运行中第 `k` 步的可能后继唯一。 -/
theorem prefixRun_only_step_lt (L : Word → Prop) (w : Word) {k : Nat} (hk : k < w.length)
    {c' : Config} (h : LocStep (prefixMachine L) (prefixRun L w k) c') :
    c' = prefixRun L w (k + 1) :=
  locDetAt_of_deterministic (prefixMachine_det L) (prefixRun L w k) c' (prefixRun L w (k + 1))
    h (prefixRun_step_lt L w hk)

theorem prefixRun_only_step_end (L : Word → Prop) (w : Word) {c' : Config}
    (h : LocStep (prefixMachine L) (prefixRun L w w.length) c') :
    c' = prefixRun L w (w.length + 1) :=
  locDetAt_of_deterministic (prefixMachine_det L) (prefixRun L w w.length) c'
    (prefixRun L w (w.length + 1)) h (prefixRun_step_end L w)

theorem prefixRun_state_succ (L : Word → Prop) (w : Word) :
    (prefixRun L w (w.length + 1)).state =
      (if h : L w then prefixAccept else prefixReject) := by
  rw [prefixRun, dif_neg (by omega)]

/-- 停机后的规范格局没有后继。 -/
theorem prefixRun_no_step_succ (L : Word → Prop) (w : Word) :
    ∀ c' : Config, ¬ LocStep (prefixMachine L) (prefixRun L w (w.length + 1)) c' := by
  intro c' hs
  obtain ⟨ns, ws, mv, ht, _⟩ := hs
  have hstate := prefixRun_state_succ L w
  have hhalt : HaltState (prefixMachine L) (prefixRun L w (w.length + 1)).state := by
    rw [hstate]
    by_cases h : L w
    · rw [dif_pos h]; exact prefixMachine_halt_accept L
    · rw [dif_neg h]; exact prefixMachine_halt_reject L
  have hnil : (prefixMachine L).δ (prefixRun L w (w.length + 1)).state
      (Read (prefixRun L w (w.length + 1))) = [] := hhalt _
  rw [hnil] at ht
  exact List.not_mem_nil ht

/-- `prefixRun (|w|+1)` 是状态级停机格局。 -/
theorem prefixRun_halted_succ (L : Word → Prop) (w : Word) :
    LocHalted (prefixMachine L) (prefixRun L w (w.length + 1)) := by
  show HaltState (prefixMachine L) (prefixRun L w (w.length + 1)).state
  rw [prefixRun_state_succ]
  by_cases h : L w
  · rw [dif_pos h]; exact prefixMachine_halt_accept L
  · rw [dif_neg h]; exact prefixMachine_halt_reject L

/-! ### 1.4 运行刻画与时间界 -/

/-- 在 run 尾部接一步。 -/
theorem locRunSteps_snoc {M : LocTM} {a b c : Config} {k : Nat}
    (h : LocRunSteps M a k b) (hs : LocStep M b c) : LocRunSteps M a (k + 1) c := by
  induction h with
  | refl a => exact LocRunSteps.step hs (LocRunSteps.refl c)
  | step hstep hrest ih => exact LocRunSteps.step hstep (ih hs)

theorem locRunSteps_zero_cases {M : LocTM} {a c : Config}
    (h : LocRunSteps M a 0 c) : c = a := by
  cases h with
  | refl => rfl

theorem locRunSteps_succ_cases {M : LocTM} {a c : Config} {k : Nat}
    (h : LocRunSteps M a (k + 1) c) :
    ∃ c', LocStep M a c' ∧ LocRunSteps M c' k c := by
  cases h with
  | step hstep hrest => exact ⟨_, hstep, hrest⟩

/-- 可达性 ⇔ 存在精确步数的 run。 -/
theorem locReach_iff_exists_runSteps {M : LocTM} {a b : Config} :
    Reach (LocStep M) a b ↔ ∃ k : Nat, LocRunSteps M a k b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, LocRunSteps.refl _⟩
    | tail _ hs ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, locRunSteps_snoc hk hs⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | refl => exact Reach.refl _
    | step hs hrest ih => exact Reach.trans (Reach.tail (Reach.refl _) hs) ih

/-- **规范运行刻画**：从 `prefixRun j` 出发的任意 `k` 步 run 都到达 `prefixRun (j+k)`，
且总步数不超过 `|w|+1`。 -/
theorem prefixRunSteps_from (L : Word → Prop) (w : Word) :
    ∀ (k : Nat) (j : Nat) (c : Config), j ≤ w.length + 1 →
      LocRunSteps (prefixMachine L) (prefixRun L w j) k c →
        c = prefixRun L w (j + k) ∧ j + k ≤ w.length + 1 := by
  intro k
  induction k with
  | zero =>
      intro j c hj h
      have hc : c = prefixRun L w j := locRunSteps_zero_cases h
      subst hc
      exact ⟨by simp, by omega⟩
  | succ k ih =>
      intro j c hj h
      obtain ⟨c', hstep, hrest⟩ := locRunSteps_succ_cases h
      by_cases hlt : j < w.length
      · have hc' : c' = prefixRun L w (j + 1) := prefixRun_only_step_lt L w hlt hstep
        subst hc'
        have hrec := ih (j + 1) c (by omega) hrest
        refine ⟨?_, ?_⟩
        · rw [hrec.1]
          congr 1
          omega
        · omega
      · by_cases hjeq : j = w.length
        · have hstep' : LocStep (prefixMachine L) (prefixRun L w w.length) c' := by
            rwa [hjeq] at hstep
          have hc' : c' = prefixRun L w (j + 1) := by
            rw [hjeq]
            exact prefixRun_only_step_end L w hstep'
          subst hc'
          have hrec := ih (j + 1) c (by omega) hrest
          refine ⟨?_, ?_⟩
          · rw [hrec.1]
            congr 1
            omega
          · omega
        · have hjsucc : j = w.length + 1 := by omega
          subst hjsucc
          exact absurd hstep (prefixRun_no_step_succ L w c')

/-- 从 `Local.start' w` 出发的每条 run 都沿规范轨迹，长度恰为 `|w|+1` 时停机。 -/
theorem prefixRunSteps_start (L : Word → Prop) (w : Word) {k : Nat} {c : Config}
    (h : LocRunSteps (prefixMachine L) (Local.start' w) k c) :
    c = prefixRun L w k ∧ k ≤ w.length + 1 := by
  have h0 : prefixRun L w 0 = Local.start' w := prefixRun_zero L w
  rw [← h0] at h
  have hres := prefixRunSteps_from L w k 0 c (Nat.zero_le _) h
  simpa using hres

/-- **时间界**：从 `Local.start' w` 出发的所有 run 长度 ≤ `|w|+1`。 -/
theorem prefixMachine_timeBounded (L : Word → Prop) (w : Word) :
    LocTimeBoundedFrom (prefixMachine L) (Local.start' w) (w.length + 1) := by
  intro c k hr
  exact (prefixRunSteps_start L w hr).2

/-- 可达格局都是某个 `prefixRun k`（`k ≤ |w|+1`）。 -/
theorem prefixRun_reach_char (L : Word → Prop) (w : Word) {c : Config}
    (hr : Reach (LocStep (prefixMachine L)) (Local.start' w) c) :
    ∃ k : Nat, c = prefixRun L w k ∧ k ≤ w.length + 1 := by
  obtain ⟨k, hk⟩ := (locReach_iff_exists_runSteps).mp hr
  exact ⟨k, prefixRunSteps_start L w hk⟩

/-- 前 `|w|` 步（尚未读终止符）都不停机。 -/
theorem prefixRun_not_halted_le (L : Word → Prop) (w : Word) {k : Nat} (hk : k ≤ w.length) :
    ¬ LocHalted (prefixMachine L) (prefixRun L w k) := by
  by_cases hlt : k < w.length
  · intro h
    have hread := prefixRun_read_lt L w hlt
    have hstate := prefixRun_state_le L w hk
    have hnil : (prefixMachine L).δ (prefixRun L w k).state
        (Read (prefixRun L w k)) = [] := h _
    rw [hstate, hread, prefixMachine_delta_bit] at hnil
    simp at hnil
  · have hkeq : k = w.length := by omega
    subst hkeq
    intro h
    have hread := prefixRun_read_end L w
    have hstate := prefixRun_state_le L w (Nat.le_refl _)
    have hnil : (prefixMachine L).δ (prefixRun L w w.length).state
        (Read (prefixRun L w w.length)) = [] := h _
    rw [hstate, hread, prefixMachine_delta_end] at hnil
    simp at hnil

/-- 可达的停机格局只能是 `prefixRun (|w|+1)`。 -/
theorem prefixRun_halted_of_reach (L : Word → Prop) (w : Word) {c : Config}
    (hr : Reach (LocStep (prefixMachine L)) (Local.start' w) c)
    (hh : LocHalted (prefixMachine L) c) :
    c = prefixRun L w (w.length + 1) := by
  obtain ⟨k, rfl, hk⟩ := prefixRun_reach_char L w hr
  by_cases hkle : k ≤ w.length
  · exact absurd hh (prefixRun_not_halted_le L w hkle)
  · have hk' : k = w.length + 1 := by omega
    subst hk'
    rfl

/-- 从 `prefixRun j`（`j ≤ |w|`）出发可到达停机格局 `prefixRun (|w|+1)`。 -/
theorem prefixRun_reach_halted (L : Word → Prop) (w : Word) :
    ∀ j : Nat, j ≤ w.length →
      Reach (LocStep (prefixMachine L)) (prefixRun L w j) (prefixRun L w (w.length + 1)) := by
  have hmain : ∀ d j : Nat, w.length - j = d → j ≤ w.length →
      Reach (LocStep (prefixMachine L)) (prefixRun L w j) (prefixRun L w (w.length + 1)) := by
    intro d
    induction d with
    | zero =>
        intro j hd hj
        have hjeq : j = w.length := by omega
        subst hjeq
        exact Reach.tail (Reach.refl _) (prefixRun_step_end L w)
    | succ d ih =>
        intro j hd hj
        have hlt : j < w.length := by omega
        have hstep := prefixRun_step_lt L w hlt
        have hrec := ih (j + 1) (by omega) (by omega)
        exact Reach.trans (Reach.tail (Reach.refl _) hstep) hrec
  intro j hj
  exact hmain (w.length - j) j rfl hj

/-! ### 1.5 第 1 级主定理 -/

/-- 状态谓词：控制状态为接受态。 -/
def prefixAcceptSet : Config → Prop := fun c => c.state = prefixAccept

theorem prefixAcceptSet_stateInvariant : StateInvariant prefixAcceptSet := by
  intro c c' h
  unfold prefixAcceptSet
  rw [h]

/-- 停机格局上，接受谓词与 `L w` 一致。 -/
theorem prefixRun_succ_accept_iff (L : Word → Prop) (w : Word) :
    prefixAcceptSet (prefixRun L w (w.length + 1)) ↔ L w := by
  unfold prefixAcceptSet
  rw [prefixRun_state_succ]
  by_cases h : L w
  · simp [h]
  · simp [h, prefixAccept, prefixReject]

/-- **`prefixMachine_poly`**：`prefixMachine L` 在 `Local.start'` 编码下以多项式
`T(n) = n+1` 判定 `L`。 -/
theorem prefixMachine_poly (L : Word → Prop) :
    LocDecidesInPolyTimeAt Local.start' (prefixMachine L) prefixAcceptSet
      (fun n => n + 1) L := by
  refine ⟨prefixAcceptSet_stateInvariant, ?_, ?_, ?_⟩
  · refine ⟨1, 1, ?_⟩
    intro n
    simp
  · intro w c k hr
    exact prefixMachine_timeBounded L w c k hr
  · intro w
    constructor
    · refine ⟨prefixRun L w (w.length + 1), ?_, prefixRun_halted_succ L w⟩
      have hreach := prefixRun_reach_halted L w 0 (Nat.zero_le _)
      rw [prefixRun_zero L w] at hreach
      simpa using hreach
    · intro c hr hh
      rw [prefixRun_halted_of_reach L w hr hh]
      exact (prefixRun_succ_accept_iff L w).symm

/-- **`locTM_P_all`**：当前 `LocTM` 的确定性多项式时间 P 类（在 `Local.start'` 编码下）
包含**所有**语言。 -/
theorem locTM_P_all : ∀ L : Word → Prop, LocDetPolyDecidesAt Local.start' L := by
  intro L
  exact ⟨prefixMachine L, prefixAcceptSet, fun n => n + 1,
    prefixMachine_det L, prefixMachine_poly L⟩

/-- **`locTM_P_not_classical_P`**：当前 `LocTM` 的局部 P 类不等于 `QC.PEq.InP_Classical`。
反例语言 `{[]}`：它属于局部 P（由 `locTM_P_all`），但不属于 `InP_CBTM`，从而不属于
`InP_Classical`（`PEquality_forward` + `Decision.not_InP_CBTM_singleton_nil`）。 -/
theorem locTM_P_not_classical_P :
    ¬ (∀ L : Word → Prop,
      LocDetPolyDecidesAt Local.start' L ↔ QC.PEq.InP_Classical L) := by
  intro h
  have hlocal : LocDetPolyDecidesAt Local.start' (fun w : Word => w = []) :=
    locTM_P_all (fun w : Word => w = [])
  have hclass : QC.PEq.InP_Classical (fun w : Word => w = []) := (h _).mp hlocal
  exact QC.Decision.not_InP_CBTM_singleton_nil (QC.PEq.PEquality_forward hclass)

/-! ## 第 2 级：修复模型 `FinLocTM`（有限状态、有限字母表、双向移动） -/

/-- 读写头移动方向：左、不动、右。 -/
inductive Move where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- 按方向移动读写头；左移在 `0` 处截断（`Nat` 减法）。 -/
def moveHead : Move → ℕ → ℕ
  | Move.left, h => h - 1
  | Move.stay, h => h
  | Move.right, h => h + 1

@[simp] theorem moveHead_left (h : ℕ) : moveHead Move.left h = h - 1 := rfl
@[simp] theorem moveHead_stay (h : ℕ) : moveHead Move.stay h = h := rfl
@[simp] theorem moveHead_right (h : ℕ) : moveHead Move.right h = h + 1 := rfl

/-- **修复版局部机器**：有限状态（`Fin stateCount`）、双向移动。
`δ q sym` 是在读到 `sym` 时的有限候选转移列表；空列表表示在该 `(状态, 符号)` 处停机。 -/
structure FinLocTM where
  /-- 状态数（严格为正） -/
  stateCount : ℕ
  /-- 状态集非空 -/
  hpos : 0 < stateCount
  /-- 有限状态转移表：每个 `(状态, 符号)` 给出有限候选列表 -/
  δ : Fin stateCount → QC.Symbol → List (Fin stateCount × QC.Symbol × Move)

/-- `FinLocTM` 的格局：带、读写头位置、有限状态。 -/
structure FinConfig (M : FinLocTM) where
  /-- 工作带 -/
  tape : QC.Tape
  /-- 读写头位置 -/
  head : ℕ
  /-- 有限控制状态 -/
  state : Fin M.stateCount

/-- 当前格位读到的符号。 -/
def FinRead {M : FinLocTM} (c : FinConfig M) : QC.Symbol := c.tape c.head

/-- 格局的 `QC.Config` 视图（状态取 `state.val`）。 -/
def FinConfig.toQC {M : FinLocTM} (c : FinConfig M) : QC.Config :=
  ⟨c.tape, c.head, c.state.val⟩

@[ext] theorem finConfig_ext {M : FinLocTM} {c d : FinConfig M}
    (htape : c.tape = d.tape) (hhead : c.head = d.head) (hstate : c.state = d.state) : c = d := by
  cases c
  cases d
  simp_all

/-- **`FinStep`**：一步关系。读 `FinRead c`，选转移表里的一条规则并执行。 -/
def FinStep (M : FinLocTM) (c c' : FinConfig M) : Prop :=
  ∃ t ∈ M.δ c.state (FinRead c),
    c' = { tape := Function.update c.tape c.head t.2.1,
           head := moveHead t.2.2 c.head,
           state := t.1 }

/-- **`FinReach`**：`FinStep` 的自反传递闭包。 -/
def FinReach (M : FinLocTM) : FinConfig M → FinConfig M → Prop :=
  Reach (FinStep M)

/-- **`FinHalted`**：当前 `(状态, 读到符号)` 的转移列表为空（`δ` 为空列表），即无一步后继。 -/
def FinHalted (M : FinLocTM) (c : FinConfig M) : Prop :=
  M.δ c.state (FinRead c) = []

/-- **状态级停机**：状态 `q` 对所有符号的转移列表都为空。 -/
def FinHaltState (M : FinLocTM) (q : Fin M.stateCount) : Prop :=
  ∀ sym : QC.Symbol, M.δ q sym = []

/-- 状态级停机蕴含 `FinHalted`。 -/
theorem finHalted_of_haltState {M : FinLocTM} {c : FinConfig M}
    (h : FinHaltState M c.state) : FinHalted M c :=
  h (FinRead c)

/-- **`FinHalted` ⇔ 无一步后继**。 -/
theorem finHalted_iff_no_step (M : FinLocTM) (c : FinConfig M) :
    FinHalted M c ↔ ∀ c' : FinConfig M, ¬ FinStep M c c' := by
  constructor
  · intro h c' hs
    obtain ⟨t, ht, _⟩ := hs
    rw [h] at ht
    simp at ht
  · intro h
    by_contra hne
    cases hlist : M.δ c.state (FinRead c) with
    | nil => exact hne hlist
    | cons t ts =>
        have ht : t ∈ M.δ c.state (FinRead c) := by rw [hlist]; simp
        have hs : FinStep M c
            { tape := Function.update c.tape c.head t.2.1,
              head := moveHead t.2.2 c.head, state := t.1 } := ⟨t, ht, rfl⟩
        exact h _ hs

/-- **`FinDeterministic`**：每个 `(状态, 符号)` 的转移列表长度 ≤ 1。 -/
def FinDeterministic (M : FinLocTM) : Prop :=
  ∀ (q : Fin M.stateCount) (sym : QC.Symbol), (M.δ q sym).length ≤ 1

/-- 任务记法 `LocDeterministic` 的 `FinLocTM` 版本（与 `QC.Restricted.LocDeterministic`
同名但属于 `QC.LocP` 命名空间）。 -/
abbrev LocDeterministic (M : FinLocTM) : Prop := FinDeterministic M

/-- 长度 ≤ 1 的列表里任意两个元素相等。 -/
private theorem fin_mem_unique_of_length_le_one {α : Type} {l : List α} (hlen : l.length ≤ 1)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  cases l with
  | nil => simp at hx
  | cons a as =>
      cases as with
      | nil =>
          simp at hx hy
          rw [hx, hy]
      | cons b bs =>
          have h2 : 2 ≤ (a :: b :: bs).length := by simp
          omega

/-- **`finStep_det_unique`**：确定性机器的同一起始格局至多一个一步后继。 -/
theorem finStep_det_unique {M : FinLocTM} (hdet : FinDeterministic M) {c c₁ c₂ : FinConfig M}
    (h₁ : FinStep M c c₁) (h₂ : FinStep M c c₂) : c₁ = c₂ := by
  obtain ⟨t₁, ht₁, rfl⟩ := h₁
  obtain ⟨t₂, ht₂, rfl⟩ := h₂
  have hlen : (M.δ c.state (FinRead c)).length ≤ 1 := hdet _ _
  have ht : t₁ = t₂ := fin_mem_unique_of_length_le_one hlen ht₁ ht₂
  rw [ht]

/-- 精确步数的有限 run。 -/
inductive FinRunSteps (M : FinLocTM) : FinConfig M → ℕ → FinConfig M → Prop
  | refl (c : FinConfig M) : FinRunSteps M c 0 c
  | step {c c' c'' : FinConfig M} {k : ℕ} :
      FinStep M c c' → FinRunSteps M c' k c'' → FinRunSteps M c (k + 1) c''

/-- 有限 run 的长度界。 -/
def FinTimeBoundedFrom (M : FinLocTM) (c₀ : FinConfig M) (T : ℕ) : Prop :=
  ∀ c k, FinRunSteps M c₀ k c → k ≤ T

/-- 接受谓词只依赖有限状态。 -/
def FinStateInvariant {M : FinLocTM} (F : FinConfig M → Prop) : Prop :=
  ∀ c c' : FinConfig M, c.state = c'.state → (F c ↔ F c')

/-- 修复模型的输入起始格局：带为 `Local.encode' w`，头在 `0`，状态为 `0`。 -/
noncomputable def FinStart (M : FinLocTM) (w : Word) : FinConfig M :=
  { tape := Local.encode' w, head := 0, state := ⟨0, M.hpos⟩ }

theorem finStart_toQC (M : FinLocTM) (w : Word) :
    (FinStart M w).toQC = Local.start' w := rfl

/-- **`FinLocDecidesInPolyTime`**：`M` 从 `Local.start'` 编码的输入出发，以状态谓词 `F`、
`FinHalted` 停机、多项式时间界 `T` 判定 `L`。 -/
def FinLocDecidesInPolyTime (M : FinLocTM) (F : FinConfig M → Prop) (T : ℕ → ℕ)
    (L : Word → Prop) : Prop :=
  FinStateInvariant F ∧ CBTMPoly.IsPolynomial T ∧
    (∀ w : Word, FinTimeBoundedFrom M (FinStart M w) (T w.length)) ∧
    (∀ w : Word,
      (∃ c : FinConfig M, FinReach M (FinStart M w) c ∧ FinHalted M c) ∧
      (∀ c : FinConfig M, FinReach M (FinStart M w) c → FinHalted M c → (L w ↔ F c)))

/-- 任务记法：`LocDecidesInPolyTime` 的修复模型版本。 -/
abbrev LocDecidesInPolyTime (M : FinLocTM) (F : FinConfig M → Prop) (T : ℕ → ℕ)
    (L : Word → Prop) : Prop :=
  FinLocDecidesInPolyTime M F T L

/-! ### 有限字母表条件 -/

/-- **有限字母表**：`FinLocTM` 的转移表只涉及有限多个符号，且输入编码用到的位符号与终止符
都在其中。

`QC.Symbol = ℚ × Bool` 是无限类型。若不加此条件，`δ` 的任意性仍可把任意语言编码进无穷字母表
（把已读前缀写进一个符号），从而"有限状态 + 双向移动"依然不能修复模型。 -/
structure FinAlphabet (M : FinLocTM) where
  /-- 字母表大小 -/
  K : ℕ
  /-- 字母表非空 -/
  hK : 0 < K
  /-- 字母表到 `QC.Symbol` 的枚举（单射） -/
  α : Fin K → QC.Symbol
  /-- 枚举单射 -/
  hα_inj : Function.Injective α
  /-- 位 `false`（即空白）在字母表中 -/
  bit_false : ∃ i : Fin K, α i = Decision.bitSym false
  /-- 位 `true` 在字母表中 -/
  bit_true : ∃ i : Fin K, α i = Decision.bitSym true
  /-- 终止符在字母表中 -/
  end_mem : ∃ i : Fin K, α i = Local.endSym
  /-- 闭包：从字母表内符号出发，所有写回符号仍在字母表内 -/
  closed : ∀ (q : Fin M.stateCount) (i : Fin K)
    (t : Fin M.stateCount × QC.Symbol × Move),
      t ∈ M.δ q (α i) → ∃ j : Fin K, α j = t.2.1

/-- 机器具有有限字母表。 -/
def FiniteAlphabet (M : FinLocTM) : Prop := Nonempty (FinAlphabet M)

namespace FinAlphabet

variable {M : FinLocTM}

/-- 在有限字母表中查找一个符号（不在像中时返回默认下标）。 -/
noncomputable def indexOf (A : FinAlphabet M) (sym : QC.Symbol) : Fin A.K :=
  if h : ∃ j : Fin A.K, A.α j = sym then Classical.choose h else ⟨0, A.hK⟩

/-- 字母表内符号的查找恢复其下标。 -/
theorem indexOf_alpha (A : FinAlphabet M) (i : Fin A.K) : A.indexOf (A.α i) = i := by
  unfold indexOf
  have hex : ∃ j : Fin A.K, A.α j = A.α i := ⟨i, rfl⟩
  rw [dif_pos hex]
  have hspec : A.α (Classical.choose hex) = A.α i := Classical.choose_spec hex
  exact A.hα_inj hspec

end FinAlphabet

/-- **修复后的局部 P 类**：存在有限状态、**有限字母表**、确定性的 `FinLocTM`，它在
`Local.start'` 编码下以多项式时间判定 `L`。 -/
def InP_LocalFin (L : Word → Prop) : Prop :=
  ∃ (M : FinLocTM) (F : FinConfig M → Prop) (T : ℕ → ℕ),
    FinDeterministic M ∧ FiniteAlphabet M ∧ FinLocDecidesInPolyTime M F T L

/-- **原始（未加有限字母表）定义**：仅要求有限状态与双向移动，字母表仍为无限 `QC.Symbol`。
本文件保留它以机检"仅有有限状态 + 双向移动仍不充分"（见 `inP_localFinRaw_singleton_nil`）。 -/
def InP_LocalFinRaw (L : Word → Prop) : Prop :=
  ∃ (M : FinLocTM) (F : FinConfig M → Prop) (T : ℕ → ℕ),
    FinDeterministic M ∧ FinLocDecidesInPolyTime M F T L

theorem InP_LocalFin_iff (L : Word → Prop) :
    InP_LocalFin L ↔
      ∃ (M : FinLocTM) (F : FinConfig M → Prop) (T : ℕ → ℕ),
        FinDeterministic M ∧ FiniteAlphabet M ∧ FinLocDecidesInPolyTime M F T L :=
  Iff.rfl

theorem InP_LocalFinRaw_iff (L : Word → Prop) :
    InP_LocalFinRaw L ↔
      ∃ (M : FinLocTM) (F : FinConfig M → Prop) (T : ℕ → ℕ),
        FinDeterministic M ∧ FinLocDecidesInPolyTime M F T L :=
  Iff.rfl

theorem InP_LocalFin_to_raw {L : Word → Prop} (h : InP_LocalFin L) : InP_LocalFinRaw L := by
  obtain ⟨M, F, T, hdet, _, hdec⟩ := h
  exact ⟨M, F, T, hdet, hdec⟩

theorem finLocDecidesInPolyTime_iff (M : FinLocTM) (F : FinConfig M → Prop) (T : ℕ → ℕ)
    (L : Word → Prop) :
    FinLocDecidesInPolyTime M F T L ↔
      FinStateInvariant F ∧ CBTMPoly.IsPolynomial T ∧
        (∀ w : Word, FinTimeBoundedFrom M (FinStart M w) (T w.length)) ∧
        (∀ w : Word,
          (∃ c : FinConfig M, FinReach M (FinStart M w) c ∧ FinHalted M c) ∧
          (∀ c : FinConfig M, FinReach M (FinStart M w) c → FinHalted M c → (L w ↔ F c))) :=
  Iff.rfl

/-! ## 第 3 级：与经典图灵机的多项式模拟

本节的"经典图灵机"是有限字母表、有限状态、可停机的确定性图灵机，允许 `left/stay/right`
三种移动（`stay` 可用两次左右移动模拟，见文件末尾说明）。输入编码与修复后的局部模型完全
一致：使用单射终止符编码 `Local.start'` 的模式（位串 + 终止符 + 空白）。 -/

/-- 有限经典图灵机（与局部模型匹配的版本）：有限字母表、有限状态、部分转移函数、
`left/stay/right` 移动。 -/
structure ClassicalLocTM where
  /-- 字母表大小 -/
  k : ℕ
  /-- 状态数 -/
  m : ℕ
  /-- 字母表非空 -/
  hk : 0 < k
  /-- 状态集非空 -/
  hm : 0 < m
  /-- 有限转移函数（`none` = 停机） -/
  delta : Fin m → Fin k → Option (Fin k × Move × Fin m)
  /-- 初始状态 -/
  q0 : Fin m

/-- 经典格局：带（`ℕ → Fin k`）、头位置、状态。 -/
abbrev Cfg (T : ClassicalLocTM) := (ℕ → Fin T.k) × ℕ × Fin T.m

/-- 一条经典规则作用于格局上的候选后继。 -/
def cStepTarget (T : ClassicalLocTM) (c : Cfg T) (r : Fin T.k × Move × Fin T.m) : Cfg T :=
  (Function.update c.1 c.2.1 r.1, moveHead r.2.1 c.2.1, r.2.2)

/-- 经典部分一步关系。 -/
def CStep (T : ClassicalLocTM) (c c' : Cfg T) : Prop :=
  ∃ r : Fin T.k × Move × Fin T.m,
    T.delta c.2.2 (c.1 c.2.1) = some r ∧ c' = cStepTarget T c r

/-- 经典一步是部分函数。 -/
theorem cStep_functional (T : ClassicalLocTM) {c c₁ c₂ : Cfg T}
    (h₁ : CStep T c c₁) (h₂ : CStep T c c₂) : c₁ = c₂ := by
  obtain ⟨r₁, hr₁, hc₁⟩ := h₁
  obtain ⟨r₂, hr₂, hc₂⟩ := h₂
  rw [hr₁] at hr₂
  cases hr₂
  exact hc₁.trans hc₂.symm

/-- 经典停机：当前 `(状态, 读到字母)` 的转移未定义。 -/
def CHalting (T : ClassicalLocTM) (c : Cfg T) : Prop :=
  T.delta c.2.2 (c.1 c.2.1) = none

/-- 停机 ⇔ 无一步后继。 -/
theorem cHalting_iff_no_step (T : ClassicalLocTM) (c : Cfg T) :
    CHalting T c ↔ ∀ c' : Cfg T, ¬ CStep T c c' := by
  constructor
  · intro h c' hs
    obtain ⟨r, hr, _⟩ := hs
    rw [h] at hr
    cases hr
  · intro h
    cases hd : T.delta c.2.2 (c.1 c.2.1) with
    | none => exact hd
    | some r =>
        have hs : CStep T c (cStepTarget T c r) := ⟨r, hd, rfl⟩
        exact absurd hs (h _)

/-- 经典可达性。 -/
def CReach (T : ClassicalLocTM) : Cfg T → Cfg T → Prop := Reach (CStep T)

/-- 经典精确步数 run。 -/
inductive CRunSteps (T : ClassicalLocTM) : Cfg T → ℕ → Cfg T → Prop
  | refl (c : Cfg T) : CRunSteps T c 0 c
  | step {c c' c'' : Cfg T} {k : ℕ} :
      CStep T c c' → CRunSteps T c' k c'' → CRunSteps T c (k + 1) c''

/-- 经典 run 的时间界。 -/
def CTimeBoundedFrom (T : ClassicalLocTM) (c₀ : Cfg T) (T' : ℕ) : Prop :=
  ∀ c k, CRunSteps T c₀ k c → k ≤ T'

/-- 经典输入编码数据：位 `false`、位 `true`、终止符在有限字母表中的下标（两两不同）。 -/
structure CInit (T : ClassicalLocTM) where
  /-- 位 `false` 的字母（同时用作空白） -/
  bitFalse : Fin T.k
  /-- 位 `true` 的字母 -/
  bitTrue : Fin T.k
  /-- 终止符字母 -/
  endSym : Fin T.k
  hFT : bitFalse ≠ bitTrue
  hFE : bitFalse ≠ endSym
  hTE : bitTrue ≠ endSym

/-- 与 `Local.encode'` 同构的单射终止符编码：`w` 的位，随后终止符，再往后为空白
（空白字母取 `bitFalse`）。 -/
def cEncode (T : ClassicalLocTM) (e : CInit T) (w : Word) : ℕ → Fin T.k :=
  fun n =>
    if hn : n < w.length then
      (if w.get ⟨n, hn⟩ then e.bitTrue else e.bitFalse)
    else if n = w.length then e.endSym
    else e.bitFalse

/-- 经典初始格局。 -/
def cStart (T : ClassicalLocTM) (e : CInit T) (w : Word) : Cfg T :=
  (cEncode T e w, 0, T.q0)

/-- **本文件的经典 P 类**（与局部模型同编码、同时间语义的匹配版）。

存在有限经典图灵机 `T`、单射终止符输入编码 `e`、接受状态集 `acceptStates` 与多项式 `poly`，
使 `T.q0 = 0`，在所有输入 `w` 上 run 长度 ≤ `poly |w|`，且对每个 `w`：存在可达停机格局；
所有可达停机格局的接受状态隶属关系都与 `L w` 一致。

注意：这**不是** `QC.PEq.InP_Classical`。后者使用有损编码 `Decision.encode` 且时间界只在
全零输入上；本定义与修复后的 `FinLocTM` 使用相同的单射编码与强时间界。 -/
def InP_Classical (L : Word → Prop) : Prop :=
  ∃ (T : ClassicalLocTM) (e : CInit T) (acceptStates : Finset ℕ) (poly : ℕ → ℕ),
    CBTMPoly.IsPolynomial poly ∧
      T.q0.val = 0 ∧
      (∀ w : Word, CTimeBoundedFrom T (cStart T e w) (poly w.length)) ∧
      (∀ w : Word,
        (∃ c' : Cfg T,
          CReach T (cStart T e w) c' ∧ CHalting T c' ∧
            (c'.2.2.val ∈ acceptStates ↔ L w)) ∧
        (∀ c' : Cfg T,
          CReach T (cStart T e w) c' → CHalting T c' →
            (c'.2.2.val ∈ acceptStates ↔ L w)))

/-- `InP_Classical` 的定义展开。 -/
theorem InP_Classical_iff (L : Word → Prop) :
    InP_Classical L ↔
      ∃ (T : ClassicalLocTM) (e : CInit T) (acceptStates : Finset ℕ) (poly : ℕ → ℕ),
        CBTMPoly.IsPolynomial poly ∧
          T.q0.val = 0 ∧
          (∀ w : Word, CTimeBoundedFrom T (cStart T e w) (poly w.length)) ∧
          (∀ w : Word,
            (∃ c' : Cfg T,
              CReach T (cStart T e w) c' ∧ CHalting T c' ∧
                (c'.2.2.val ∈ acceptStates ↔ L w)) ∧
            (∀ c' : Cfg T,
              CReach T (cStart T e w) c' → CHalting T c' →
                (c'.2.2.val ∈ acceptStates ↔ L w))) :=
  Iff.rfl

/-! ### 3.1 经典一侧的基本 run 引理 -/

theorem cRunSteps_snoc {T : ClassicalLocTM} {a b c : Cfg T} {k : ℕ}
    (h : CRunSteps T a k b) (hs : CStep T b c) : CRunSteps T a (k + 1) c := by
  induction h with
  | refl a => exact CRunSteps.step hs (CRunSteps.refl c)
  | step hstep hrest ih => exact CRunSteps.step hstep (ih hs)

theorem cRunSteps_zero_cases {T : ClassicalLocTM} {a c : Cfg T}
    (h : CRunSteps T a 0 c) : c = a := by
  cases h with
  | refl => rfl

theorem cRunSteps_succ_cases {T : ClassicalLocTM} {a c : Cfg T} {k : ℕ}
    (h : CRunSteps T a (k + 1) c) :
    ∃ c', CStep T a c' ∧ CRunSteps T c' k c := by
  cases h with
  | step hstep hrest => exact ⟨_, hstep, hrest⟩

theorem cReach_iff_exists_runSteps {T : ClassicalLocTM} {a b : Cfg T} :
    CReach T a b ↔ ∃ k : ℕ, CRunSteps T a k b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, CRunSteps.refl _⟩
    | tail _ hs ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, cRunSteps_snoc hk hs⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | refl => exact Reach.refl _
    | step hs hrest ih => exact Reach.trans (Reach.tail (Reach.refl _) hs) ih

theorem finRunSteps_snoc {M : FinLocTM} {a b c : FinConfig M} {k : ℕ}
    (h : FinRunSteps M a k b) (hs : FinStep M b c) : FinRunSteps M a (k + 1) c := by
  induction h with
  | refl a => exact FinRunSteps.step hs (FinRunSteps.refl c)
  | step hstep hrest ih => exact FinRunSteps.step hstep (ih hs)

theorem finReach_iff_exists_runSteps {M : FinLocTM} {a b : FinConfig M} :
    FinReach M a b ↔ ∃ k : ℕ, FinRunSteps M a k b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, FinRunSteps.refl _⟩
    | tail _ hs ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, finRunSteps_snoc hk hs⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | refl => exact Reach.refl _
    | step hs hrest ih => exact Reach.trans (Reach.tail (Reach.refl _) hs) ih

/-! ### 3.2 有限字母表 → 经典图灵机 -/

namespace FinAlphabet

variable {M : FinLocTM}

/-- 若 `sym` 在字母表像中，则查找下标后枚举回去得到 `sym`。 -/
theorem alpha_indexOf_of_mem (A : FinAlphabet M) {sym : QC.Symbol}
    (h : ∃ j : Fin A.K, A.α j = sym) : A.α (A.indexOf sym) = sym := by
  unfold indexOf
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- 位 `false` 在字母表中的下标。 -/
noncomputable def bitFalseIdx (A : FinAlphabet M) : Fin A.K :=
  Classical.choose A.bit_false

theorem bitFalseIdx_spec (A : FinAlphabet M) :
    A.α A.bitFalseIdx = Decision.bitSym false :=
  Classical.choose_spec A.bit_false

/-- 位 `true` 在字母表中的下标。 -/
noncomputable def bitTrueIdx (A : FinAlphabet M) : Fin A.K :=
  Classical.choose A.bit_true

theorem bitTrueIdx_spec (A : FinAlphabet M) :
    A.α A.bitTrueIdx = Decision.bitSym true :=
  Classical.choose_spec A.bit_true

/-- 终止符在字母表中的下标。 -/
noncomputable def endIdx (A : FinAlphabet M) : Fin A.K :=
  Classical.choose A.end_mem

theorem endIdx_spec (A : FinAlphabet M) :
    A.α A.endIdx = Local.endSym :=
  Classical.choose_spec A.end_mem

theorem indexOf_bitSym_false (A : FinAlphabet M) :
    A.indexOf (Decision.bitSym false) = A.bitFalseIdx := by
  rw [← A.bitFalseIdx_spec]
  exact A.indexOf_alpha _

theorem indexOf_bitSym_true (A : FinAlphabet M) :
    A.indexOf (Decision.bitSym true) = A.bitTrueIdx := by
  rw [← A.bitTrueIdx_spec]
  exact A.indexOf_alpha _

theorem indexOf_endSym (A : FinAlphabet M) :
    A.indexOf Local.endSym = A.endIdx := by
  rw [← A.endIdx_spec]
  exact A.indexOf_alpha _

theorem indexOf_blank (A : FinAlphabet M) :
    A.indexOf Decision.blank = A.bitFalseIdx := by
  have h : Decision.blank = Decision.bitSym false := rfl
  rw [h, A.indexOf_bitSym_false]

/-- 由有限字母表构造的经典图灵机：状态即 `FinLocTM` 的有限状态，字母表即 `A.K`；
转移表逐行照抄 `M.δ`（确定性保证每行至多一条）。 -/
noncomputable def machineOf (A : FinAlphabet M) : ClassicalLocTM where
  k := A.K
  m := M.stateCount
  hk := A.hK
  hm := M.hpos
  delta := fun q i =>
    match M.δ q (A.α i) with
    | [] => none
    | t :: _ => some (A.indexOf t.2.1, t.2.2, t.1)
  q0 := ⟨0, M.hpos⟩

/-- 构造出的经典机器的初始编码数据（使用字母表中位与终止符的下标）。 -/
noncomputable def initOf (A : FinAlphabet M) : CInit A.machineOf where
  bitFalse := A.bitFalseIdx
  bitTrue := A.bitTrueIdx
  endSym := A.endIdx
  hFT := by
    intro h
    have h' : A.α A.bitFalseIdx = A.α A.bitTrueIdx := by rw [h]
    rw [A.bitFalseIdx_spec, A.bitTrueIdx_spec] at h'
    exact bitSym_false_ne_true h'
  hFE := by
    intro h
    have h' : A.α A.bitFalseIdx = A.α A.endIdx := by rw [h]
    rw [A.bitFalseIdx_spec, A.endIdx_spec] at h'
    exact bitSym_false_ne_end h'
  hTE := by
    intro h
    have h' : A.α A.bitTrueIdx = A.α A.endIdx := by rw [h]
    rw [A.bitTrueIdx_spec, A.endIdx_spec] at h'
    exact bitSym_true_ne_end h'

/-- `ImageA A c`：格局 `c` 的带只使用字母表 `A` 中的符号。 -/
def ImageA (A : FinAlphabet M) (c : FinConfig M) : Prop :=
  ∀ n : ℕ, ∃ j : Fin A.K, A.α j = c.tape n

/-- 把 `ImageA` 的有限局部格局嵌入经典格局。 -/
noncomputable def finToC (A : FinAlphabet M) (c : FinConfig M) : Cfg A.machineOf :=
  (fun n => A.indexOf (c.tape n), c.head, c.state)

theorem finToC_tape (A : FinAlphabet M) (c : FinConfig M) (n : ℕ) :
    (finToC A c).1 n = A.indexOf (c.tape n) := rfl

theorem cEncode_lt (T : ClassicalLocTM) (e : CInit T) (w : Word) {n : ℕ}
    (hn : n < w.length) :
    cEncode T e w n = (if w.get ⟨n, hn⟩ then e.bitTrue else e.bitFalse) := by
  unfold cEncode
  rw [dif_pos hn]

theorem cEncode_end (T : ClassicalLocTM) (e : CInit T) (w : Word) :
    cEncode T e w w.length = e.endSym := by
  unfold cEncode
  rw [dif_neg (by omega)]
  rw [if_pos rfl]

theorem cEncode_blank (T : ClassicalLocTM) (e : CInit T) (w : Word) {n : ℕ}
    (hn : w.length < n) : cEncode T e w n = e.bitFalse := by
  unfold cEncode
  rw [dif_neg (by omega)]
  rw [if_neg (by omega)]

/-- **起始格局一致**：`finToC` 把 `FinStart` 送到经典 `cStart`。 -/
theorem finToC_finStart (A : FinAlphabet M) (w : Word) :
    finToC A (FinStart M w) = cStart A.machineOf A.initOf w := by
  apply Prod.ext
  · funext n
    show A.indexOf (Local.encode' w n) = cEncode A.machineOf A.initOf w n
    by_cases h : n < w.length
    · rw [Local.encode'_get h, cEncode_lt A.machineOf A.initOf w h]
      cases hb : w.get ⟨n, h⟩
      · simp [A.indexOf_bitSym_false, initOf]
      · simp [A.indexOf_bitSym_true, initOf]
    · by_cases heq : n = w.length
      · subst heq
        rw [Local.encode'_end, cEncode_end A.machineOf A.initOf w, A.indexOf_endSym]
        rfl
      · have hgt : w.length < n := by omega
        rw [Local.encode'_blank w hgt, cEncode_blank A.machineOf A.initOf w hgt, A.indexOf_blank]
        rfl
  · rfl

end FinAlphabet

/-! ### 3.3 有限局部机器 → 经典图灵机：转移与 run 的对应 -/

/-- 确定性机器中，属于转移列表的规则唯一确定整行：`δ q sym = [t]`。 -/
theorem delta_eq_singleton_of_mem {M : FinLocTM} (hdet : FinDeterministic M)
    {q : Fin M.stateCount} {sym : QC.Symbol} {t : Fin M.stateCount × QC.Symbol × Move}
    (ht : t ∈ M.δ q sym) : M.δ q sym = [t] := by
  cases hlist : M.δ q sym with
  | nil => rw [hlist] at ht; simp at ht
  | cons t' ts =>
      have hlen : (t' :: ts).length ≤ 1 := by
        rw [← hlist]
        exact hdet q sym
      have hts : ts = [] := by
        cases ts with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst hts
      have ht' : t ∈ [t'] := by simpa [hlist] using ht
      have htt : t = t' := by simpa using ht'
      subst htt
      rfl

theorem finRunSteps_zero_cases {M : FinLocTM} {a c : FinConfig M}
    (h : FinRunSteps M a 0 c) : c = a := by
  cases h with
  | refl => rfl

theorem finRunSteps_succ_cases {M : FinLocTM} {a c : FinConfig M} {k : ℕ}
    (h : FinRunSteps M a (k + 1) c) :
    ∃ c', FinStep M a c' ∧ FinRunSteps M c' k c := by
  cases h with
  | step hstep hrest => exact ⟨_, hstep, hrest⟩

namespace FinAlphabet

variable {M : FinLocTM}

/-- 初始格局只使用字母表 `A` 中的符号。 -/
theorem imageA_finStart (A : FinAlphabet M) (w : Word) : ImageA A (FinStart M w) := by
  intro n
  change ∃ j : Fin A.K, A.α j = Local.encode' w n
  by_cases h : n < w.length
  · refine ⟨if w.get ⟨n, h⟩ then A.bitTrueIdx else A.bitFalseIdx, ?_⟩
    rw [Local.encode'_get h]
    cases hb : w.get ⟨n, h⟩
    · simpa [hb] using A.bitFalseIdx_spec
    · simpa [hb] using A.bitTrueIdx_spec
  · by_cases heq : n = w.length
    · subst heq
      refine ⟨A.endIdx, ?_⟩
      rw [Local.encode'_end]
      exact A.endIdx_spec
    · have hgt : w.length < n := by omega
      refine ⟨A.bitFalseIdx, ?_⟩
      rw [Local.encode'_blank w hgt]
      exact A.bitFalseIdx_spec

/-- `machineOf` 的转移表展开。 -/
theorem machineOf_delta_apply (A : FinAlphabet M) (q : Fin M.stateCount) (i : Fin A.K) :
    A.machineOf.delta q i =
      (match M.δ q (A.α i) with
        | [] => none
        | t :: _ => some (A.indexOf t.2.1, t.2.2, t.1)) :=
  rfl

/-- `ImageA` 在 `FinStep` 下保持：写回符号仍在有限字母表内。 -/
theorem imageA_of_finStep (A : FinAlphabet M) {c c' : FinConfig M}
    (hc : ImageA A c) (hs : FinStep M c c') : ImageA A c' := by
  obtain ⟨t, ht, rfl⟩ := hs
  intro n
  by_cases hn : n = c.head
  · subst hn
    obtain ⟨i, hi⟩ := hc c.head
    have hmem : t ∈ M.δ c.state (A.α i) := by rwa [hi]
    obtain ⟨j, hj⟩ := A.closed c.state i t hmem
    refine ⟨j, ?_⟩
    simpa [Function.update_self] using hj
  · obtain ⟨j, hj⟩ := hc n
    refine ⟨j, ?_⟩
    simpa [Function.update_of_ne hn] using hj

/-- `ImageA` 在可达性下保持。 -/
theorem imageA_of_finReach (A : FinAlphabet M) {a c : FinConfig M}
    (ha : ImageA A a) (hr : FinReach M a c) : ImageA A c := by
  induction hr with
  | refl => exact ha
  | tail _ hs ih => exact imageA_of_finStep A ih hs

/-- 从 `ImageA` 的有限格局出发的一步，对应经典机器的一步。 -/
theorem cStep_of_finStep (A : FinAlphabet M) (hdet : FinDeterministic M) {c c' : FinConfig M}
    (hc : ImageA A c) (hs : FinStep M c c') :
    CStep A.machineOf (finToC A c) (finToC A c') := by
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨i, hi⟩ := hc c.head
  have hindex : A.indexOf (c.tape c.head) = i := by
    rw [← hi]
    exact A.indexOf_alpha i
  have hmem : t ∈ M.δ c.state (A.α i) := by rwa [hi]
  have hlist := delta_eq_singleton_of_mem hdet hmem
  refine ⟨(A.indexOf t.2.1, t.2.2, t.1), ?_, ?_⟩
  · change A.machineOf.delta c.state (A.indexOf (c.tape c.head)) = _
    rw [machineOf_delta_apply, hindex, hlist]
  · apply Prod.ext
    · funext n
      show A.indexOf (Function.update c.tape c.head t.2.1 n) =
        Function.update (fun n => A.indexOf (c.tape n)) c.head (A.indexOf t.2.1) n
      rw [Function.update_apply, Function.update_apply]
      by_cases hn : n = c.head
      · subst hn
        simp
      · simp [hn]
    · rfl

/-- 两个 `ImageA` 格局若嵌入后相等，则原格局相等（`finToC` 在 `ImageA` 上是单射）。 -/
theorem eq_of_finToC_eq (A : FinAlphabet M) {c d : FinConfig M}
    (hc : ImageA A c) (hd : ImageA A d) (h : finToC A c = finToC A d) : c = d := by
  have htape : c.tape = d.tape := by
    funext n
    have hval : (finToC A c).1 n = (finToC A d).1 n := by rw [h]
    have hcα := A.alpha_indexOf_of_mem (hc n)
    have hdα := A.alpha_indexOf_of_mem (hd n)
    calc c.tape n = A.α ((finToC A c).1 n) := hcα.symm
      _ = A.α ((finToC A d).1 n) := by rw [hval]
      _ = d.tape n := hdα
  have hhead : c.head = d.head := congrArg (fun x : Cfg A.machineOf => x.2.1) h
  have hstate : c.state = d.state := congrArg (fun x : Cfg A.machineOf => x.2.2) h
  exact finConfig_ext htape hhead hstate

/-- 从 `ImageA` 格局出发的经典一步，可以拉回为有限局部机器的一步。 -/
theorem cStep_finToC_inv (A : FinAlphabet M) (hdet : FinDeterministic M) {c : FinConfig M}
    (hc : ImageA A c) {d : Cfg A.machineOf}
    (hs : CStep A.machineOf (finToC A c) d) :
    ∃ c' : FinConfig M, ImageA A c' ∧ d = finToC A c' ∧ FinStep M c c' := by
  obtain ⟨r, hr, rfl⟩ := hs
  obtain ⟨i, hi⟩ := hc c.head
  have hindex : A.indexOf (c.tape c.head) = i := by
    rw [← hi]
    exact A.indexOf_alpha i
  have hr0 : A.machineOf.delta c.state (A.indexOf (c.tape c.head)) = some r := hr
  rw [machineOf_delta_apply, hindex] at hr0
  cases hlist : M.δ c.state (A.α i) with
  | nil =>
      rw [hlist] at hr0
      simp at hr0
  | cons t ts =>
      have hlen : (t :: ts).length ≤ 1 := by
        rw [← hlist]
        exact hdet c.state (A.α i)
      have hts : ts = [] := by
        cases ts with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst hts
      rw [hlist] at hr0
      dsimp only at hr0
      have hr_eq : r = (A.indexOf t.2.1, t.2.2, t.1) := by
        have h := Option.some.inj hr0
        exact h.symm
      have hmem : t ∈ M.δ c.state (A.α i) := by
        rw [hlist]
        exact List.mem_cons_self
      have hmem' : t ∈ M.δ c.state (FinRead c) := by
        rw [FinRead, ← hi]
        exact hmem
      let b : FinConfig M :=
        { tape := Function.update c.tape c.head t.2.1,
          head := moveHead t.2.2 c.head,
          state := t.1 }
      have hstep : FinStep M c b := ⟨t, hmem', rfl⟩
      have himgb : ImageA A b := A.imageA_of_finStep hc hstep
      have hdeq : cStepTarget A.machineOf (finToC A c) r = finToC A b := by
        rw [hr_eq]
        apply Prod.ext
        · funext n
          show Function.update (finToC A c).1 (finToC A c).2.1 (A.indexOf t.2.1) n =
            A.indexOf (Function.update c.tape c.head t.2.1 n)
          simp only [finToC, Function.update_apply]
          by_cases hn : n = c.head
          · subst hn
            simp
          · simp [hn]
        · rfl
      exact ⟨b, himgb, hdeq, hstep⟩

/-- 停机对应：`ImageA` 格局在经典侧停机，当且仅当有限局部侧 `FinHalted`。 -/
theorem cHalting_finToC_iff (A : FinAlphabet M) {c : FinConfig M} (hc : ImageA A c) :
    CHalting A.machineOf (finToC A c) ↔ FinHalted M c := by
  have hα := A.alpha_indexOf_of_mem (hc c.head)
  show A.machineOf.delta c.state (A.indexOf (c.tape c.head)) = none ↔
    M.δ c.state (c.tape c.head) = []
  rw [machineOf_delta_apply, hα]
  cases M.δ c.state (c.tape c.head) with
  | nil => simp
  | cons t ts => simp

/-- **有限 run → 经典 run**：从 `ImageA` 格局出发的每条有限 run 都是经典 run。 -/
theorem finRunToC (A : FinAlphabet M) (hdet : FinDeterministic M) :
    ∀ (k : ℕ) {a c : FinConfig M}, FinRunSteps M a k c → ImageA A a →
      ImageA A c ∧ CRunSteps A.machineOf (finToC A a) k (finToC A c) := by
  intro k
  induction k with
  | zero =>
      intro a c h ha
      have hc : c = a := finRunSteps_zero_cases h
      subst hc
      exact ⟨ha, CRunSteps.refl _⟩
  | succ k ih =>
      intro a c h ha
      obtain ⟨b, hstep, hrest⟩ := finRunSteps_succ_cases h
      have hbimg : ImageA A b := A.imageA_of_finStep ha hstep
      have hcstep : CStep A.machineOf (finToC A a) (finToC A b) :=
        A.cStep_of_finStep hdet ha hstep
      have hrec := ih hrest hbimg
      exact ⟨hrec.1, CRunSteps.step hcstep hrec.2⟩

/-- **经典 run → 有限 run**：从 `ImageA` 格局的嵌入出发的每条经典 run 都可拉回。 -/
theorem cRunToFin (A : FinAlphabet M) (hdet : FinDeterministic M) :
    ∀ (k : ℕ) {a : FinConfig M} {d : Cfg A.machineOf},
      CRunSteps A.machineOf (finToC A a) k d → ImageA A a →
      ∃ c : FinConfig M, d = finToC A c ∧ ImageA A c ∧ FinRunSteps M a k c := by
  intro k
  induction k with
  | zero =>
      intro a d h ha
      have hd : d = finToC A a := cRunSteps_zero_cases h
      exact ⟨a, hd, ha, FinRunSteps.refl a⟩
  | succ k ih =>
      intro a d h ha
      obtain ⟨b, hstep, hrest⟩ := cRunSteps_succ_cases h
      obtain ⟨bF, hbFimg, hbFeq, hfstep⟩ := A.cStep_finToC_inv hdet ha hstep
      rw [hbFeq] at hrest
      obtain ⟨c, hc_eq, hc_img, hrun⟩ := ih hrest hbFimg
      exact ⟨c, hc_eq, hc_img, FinRunSteps.step hfstep hrun⟩

/-! ### 3.4 接受状态集与 `InP_LocalFin → InP_Classical` -/

/-- 用于接受状态集的代表格局：带全为空白字母，头在 `0`。 -/
noncomputable def repCfg (A : FinAlphabet M) (q : Fin M.stateCount) : FinConfig M :=
  { tape := fun _ => A.α A.bitFalseIdx, head := 0, state := q }

/-- 由状态谓词 `F` 得到的有限接受状态集。 -/
noncomputable def acceptStatesOf (A : FinAlphabet M) (F : FinConfig M → Prop) : Finset ℕ :=
  (Finset.univ.filter (fun q : Fin M.stateCount => F (A.repCfg q))).image (fun q => q.val)

theorem mem_acceptStatesOf_iff (A : FinAlphabet M) (F : FinConfig M → Prop)
    (q : Fin M.stateCount) :
    q.val ∈ A.acceptStatesOf F ↔ F (A.repCfg q) := by
  classical
  unfold acceptStatesOf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q', hq', hval⟩
    have hqeq : q' = q := Fin.ext hval
    subst hqeq
    exact (Finset.mem_filter.mp hq').2
  · intro hF
    refine ⟨q, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hF⟩

/-- 状态不变的接受谓词 `F` 与接受状态集隶属关系一致。 -/
theorem F_iff_acceptStatesOf (A : FinAlphabet M) {F : FinConfig M → Prop}
    (hF : FinStateInvariant F) (c : FinConfig M) :
    F c ↔ c.state.val ∈ A.acceptStatesOf F := by
  rw [A.mem_acceptStatesOf_iff]
  exact hF c (A.repCfg c.state) rfl

/-- **方向 A（第 3 级）：`InP_LocalFin → InP_Classical`**（有限字母表模型 → 经典）。

由有限字母表枚举 `A` 构造经典机器 `A.machineOf`，其状态与符号均有限，转移表逐行照抄
`M.δ`；`Local.start'` 编码在 `A.indexOf` 下与 `cStart` 一致。有限 run 与经典 run 一一对应
（`finRunToC` / `cRunToFin`），故时间界与判定行为都搬运过去。 -/
theorem InP_LocalFin_to_InP_Classical {L : Word → Prop} (h : InP_LocalFin L) :
    InP_Classical L := by
  obtain ⟨M, F, poly, hdet, ⟨A⟩, hdec⟩ := h
  obtain ⟨hF, hp, htime, hdec⟩ := hdec
  refine ⟨A.machineOf, A.initOf, A.acceptStatesOf F, poly, hp, rfl, ?_, ?_⟩
  · intro w c k hr
    rw [← A.finToC_finStart w] at hr
    obtain ⟨cF, -, -, hrun⟩ := A.cRunToFin hdet k hr (A.imageA_finStart w)
    exact htime w cF k hrun
  · intro w
    constructor
    · obtain ⟨cF, hreachF, hhaltF⟩ := (hdec w).1
      obtain ⟨k, hrunF⟩ := (finReach_iff_exists_runSteps).mp hreachF
      have himg : ImageA A cF := A.imageA_of_finReach (A.imageA_finStart w) hreachF
      have hrunC := A.finRunToC hdet k hrunF (A.imageA_finStart w)
      refine ⟨finToC A cF, ?_, ?_, ?_⟩
      · rw [← A.finToC_finStart w]
        exact (cReach_iff_exists_runSteps).mpr ⟨k, hrunC.2⟩
      · exact (A.cHalting_finToC_iff himg).mpr hhaltF
      · have hL := (hdec w).2 cF hreachF hhaltF
        have hmem := A.F_iff_acceptStatesOf hF cF
        exact (hL.trans hmem).symm
    · intro c' hreachC hhaltC
      have hreachC' : CReach A.machineOf (finToC A (FinStart M w)) c' := by
        rwa [A.finToC_finStart w]
      obtain ⟨k, hrunC⟩ := (cReach_iff_exists_runSteps).mp hreachC'
      obtain ⟨cF, hc_eq, himg, hrunF⟩ := A.cRunToFin hdet k hrunC (A.imageA_finStart w)
      have hhaltF : FinHalted M cF := by
        rw [hc_eq] at hhaltC
        exact (A.cHalting_finToC_iff himg).mp hhaltC
      have hreachF : FinReach M (FinStart M w) cF :=
        (finReach_iff_exists_runSteps).mpr ⟨k, hrunF⟩
      have hL := (hdec w).2 cF hreachF hhaltF
      have hmem := A.F_iff_acceptStatesOf hF cF
      rw [hc_eq]
      exact (hL.trans hmem).symm

end FinAlphabet

/-! ### 3.5 经典图灵机 → 有限局部机器 -/

/-- 把经典字母表嵌入 `QC.Symbol`：三个特殊字母分别对应位 `false`、位 `true` 与终止符，
其余字母对应虚部为 `true` 的新符号 `⟨i, true⟩`。 -/
def cAlpha (T : ClassicalLocTM) (e : CInit T) : Fin T.k → QC.Symbol :=
  fun i =>
    if i = e.bitFalse then Decision.bitSym false
    else if i = e.bitTrue then Decision.bitSym true
    else if i = e.endSym then Local.endSym
    else ⟨(i.val : Q), true⟩

theorem cAlpha_bitFalse (T : ClassicalLocTM) (e : CInit T) :
    cAlpha T e e.bitFalse = Decision.bitSym false := by
  simp [cAlpha]

theorem cAlpha_bitTrue (T : ClassicalLocTM) (e : CInit T) :
    cAlpha T e e.bitTrue = Decision.bitSym true := by
  simp [cAlpha, e.hFT.symm]

theorem cAlpha_endSym (T : ClassicalLocTM) (e : CInit T) :
    cAlpha T e e.endSym = Local.endSym := by
  simp [cAlpha, e.hFE.symm, e.hTE.symm]

/-- `cAlpha` 的右逆查找：先识别三个特殊符号，再识别 `⟨i, true⟩` 形式的新符号。 -/
noncomputable def cAlphaInv (T : ClassicalLocTM) (e : CInit T) (sym : QC.Symbol) :
    Option (Fin T.k) :=
  if sym = Decision.bitSym false then some e.bitFalse
  else if sym = Decision.bitSym true then some e.bitTrue
  else if sym = Local.endSym then some e.endSym
  else if h : ∃ n : ℕ, n < T.k ∧ sym.re = (n : Q) ∧ sym.im = true then
    some ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  else none

/-- 右逆查找在 `cAlpha` 的像上恢复下标。 -/
theorem cAlphaInv_cAlpha (T : ClassicalLocTM) (e : CInit T) (i : Fin T.k) :
    cAlphaInv T e (cAlpha T e i) = some i := by
  by_cases hiF : i = e.bitFalse
  · subst hiF
    simp [cAlphaInv, cAlpha]
  · by_cases hiT : i = e.bitTrue
    · subst hiT
      simp [cAlphaInv, cAlpha, hiF, bitSym_true_ne_false]
    · by_cases hiE : i = e.endSym
      · subst hiE
        simp [cAlphaInv, cAlpha, hiF, hiT, end_ne_bitSym_false, end_ne_bitSym_true]
      · have hsym : cAlpha T e i = (⟨(i.val : Q), true⟩ : QC.Symbol) := by
          simp [cAlpha, hiF, hiT, hiE]
        rw [hsym]
        unfold cAlphaInv
        have hF : (⟨(i.val : Q), true⟩ : QC.Symbol) ≠ Decision.bitSym false := by
          intro h
          have him := congrArg QC.Symbol.im h
          exact Bool.noConfusion him
        have hT : (⟨(i.val : Q), true⟩ : QC.Symbol) ≠ Decision.bitSym true := by
          intro h
          have him := congrArg QC.Symbol.im h
          exact Bool.noConfusion him
        have hE : (⟨(i.val : Q), true⟩ : QC.Symbol) ≠ Local.endSym := by
          intro h
          have him := congrArg QC.Symbol.im h
          exact Bool.noConfusion him
        rw [if_neg hF, if_neg hT, if_neg hE]
        have hex : ∃ n : ℕ, n < T.k ∧ (⟨(i.val : Q), true⟩ : QC.Symbol).re = (n : Q) ∧
            (⟨(i.val : Q), true⟩ : QC.Symbol).im = true :=
          ⟨i.val, i.isLt, rfl, rfl⟩
        rw [dif_pos hex]
        have hchoose : Classical.choose hex = i.val := by
          have hspec := Classical.choose_spec hex
          exact (Nat.cast_inj.mp hspec.2.1).symm
        have hfin : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ : Fin T.k) = i := by
          apply Fin.ext
          exact hchoose
        rw [hfin]

/-- 查找下标（不在像中时返回 `0`）。 -/
noncomputable def cAlphaIdx (T : ClassicalLocTM) (e : CInit T) (sym : QC.Symbol) : Fin T.k :=
  match cAlphaInv T e sym with
  | some i => i
  | none => ⟨0, T.hk⟩

theorem cAlphaIdx_cAlpha (T : ClassicalLocTM) (e : CInit T) (i : Fin T.k) :
    cAlphaIdx T e (cAlpha T e i) = i := by
  unfold cAlphaIdx
  rw [cAlphaInv_cAlpha]

/-- `cAlpha` 单射（由右逆得到）。 -/
theorem cAlpha_injective (T : ClassicalLocTM) (e : CInit T) :
    Function.Injective (cAlpha T e) := by
  intro i j h
  have h' := congrArg (cAlphaIdx T e) h
  simpa [cAlphaIdx_cAlpha] using h'

/-- 由经典机器构造的有限局部机器：状态与经典状态相同；读经典字母时按 `T.delta` 转移，
其余符号上的行为任意（从 `Local.start'` 输入不可达）。 -/
noncomputable def cToFinMachine (T : ClassicalLocTM) (e : CInit T) : FinLocTM where
  stateCount := T.m
  hpos := T.hm
  δ := fun q sym =>
    match T.delta q (cAlphaIdx T e sym) with
    | none => []
    | some r => [(r.2.2, cAlpha T e r.1, r.2.1)]

theorem cToFinMachine_delta (T : ClassicalLocTM) (e : CInit T) (q : Fin T.m)
    (sym : QC.Symbol) :
    (cToFinMachine T e).δ q sym =
      match T.delta q (cAlphaIdx T e sym) with
      | none => []
      | some r => [(r.2.2, cAlpha T e r.1, r.2.1)] :=
  rfl

/-- 构造出的局部机器具有有限字母表（字母表为 `cAlpha T e` 的像）。 -/
noncomputable def cToFinAlphabet (T : ClassicalLocTM) (e : CInit T) :
    FinAlphabet (cToFinMachine T e) where
  K := T.k
  hK := T.hk
  α := cAlpha T e
  hα_inj := cAlpha_injective T e
  bit_false := ⟨e.bitFalse, cAlpha_bitFalse T e⟩
  bit_true := ⟨e.bitTrue, cAlpha_bitTrue T e⟩
  end_mem := ⟨e.endSym, cAlpha_endSym T e⟩
  closed := by
    intro q i t ht
    rw [cToFinMachine_delta, cAlphaIdx_cAlpha] at ht
    cases h : T.delta q i with
    | none =>
        rw [h] at ht
        simp at ht
    | some r =>
        rw [h] at ht
        simp only [List.mem_singleton] at ht
        subst ht
        exact ⟨r.1, rfl⟩

theorem finiteAlphabet_cToFinMachine (T : ClassicalLocTM) (e : CInit T) :
    FiniteAlphabet (cToFinMachine T e) :=
  ⟨cToFinAlphabet T e⟩

/-- 经典格局嵌入到有限局部格局：每个字母 `i` 变成 `cAlpha T e i`。 -/
def finOfC (T : ClassicalLocTM) (e : CInit T) (c : Cfg T) :
    FinConfig (cToFinMachine T e) :=
  { tape := fun n => cAlpha T e (c.1 n), head := c.2.1, state := c.2.2 }

/-- 反向视图：把局部格局的符号用 `cAlphaIdx` 还原为经典字母。 -/
noncomputable def cOfFin (T : ClassicalLocTM) (e : CInit T)
    (c : FinConfig (cToFinMachine T e)) : Cfg T :=
  (fun n => cAlphaIdx T e (c.tape n), c.head, c.state)

theorem cOfFin_finOfC (T : ClassicalLocTM) (e : CInit T) (c : Cfg T) :
    cOfFin T e (finOfC T e c) = c := by
  apply Prod.ext
  · funext n
    show cAlphaIdx T e (cAlpha T e (c.1 n)) = c.1 n
    exact cAlphaIdx_cAlpha T e (c.1 n)
  · rfl

theorem finOfC_injective (T : ClassicalLocTM) (e : CInit T) :
    Function.Injective (finOfC T e) := by
  intro c d h
  have htape : c.1 = d.1 := by
    funext n
    have h' := congrFun (congrArg (fun x : FinConfig (cToFinMachine T e) => x.tape) h) n
    exact cAlpha_injective T e h'
  have hhead : c.2.1 = d.2.1 := congrArg (fun x : FinConfig (cToFinMachine T e) => x.head) h
  have hstate : c.2.2 = d.2.2 := congrArg (fun x : FinConfig (cToFinMachine T e) => x.state) h
  exact Prod.ext htape (Prod.ext hhead hstate)

/-- `cAlpha` 把 `cEncode` 送回 `Local.encode'`。 -/
theorem cAlpha_cEncode (T : ClassicalLocTM) (e : CInit T) (w : Word) (n : ℕ) :
    cAlpha T e (cEncode T e w n) = Local.encode' w n := by
  by_cases h : n < w.length
  · rw [FinAlphabet.cEncode_lt T e w h, Local.encode'_get h]
    cases hb : w.get ⟨n, h⟩
    · simp [cAlpha_bitFalse]
    · simp [cAlpha_bitTrue]
  · by_cases heq : n = w.length
    · subst heq
      rw [FinAlphabet.cEncode_end T e w, Local.encode'_end, cAlpha_endSym]
    · have hgt : w.length < n := by omega
      rw [FinAlphabet.cEncode_blank T e w hgt, Local.encode'_blank w hgt, cAlpha_bitFalse]
      rfl

/-- **经典起始格局对应**：`finOfC` 把 `cStart` 送到 `FinStart`（需要 `T.q0 = 0`）。 -/
theorem finOfC_cStart (T : ClassicalLocTM) (e : CInit T) (w : Word) (hq0 : T.q0.val = 0) :
    finOfC T e (cStart T e w) = FinStart (cToFinMachine T e) w := by
  apply finConfig_ext
  · funext n
    exact cAlpha_cEncode T e w n
  · rfl
  · apply Fin.ext
    show T.q0.val = 0
    exact hq0

/-- 经典一步对应有限局部一步。 -/
theorem cStep_to_finStep (T : ClassicalLocTM) (e : CInit T) {c c' : Cfg T}
    (h : CStep T c c') :
    FinStep (cToFinMachine T e) (finOfC T e c) (finOfC T e c') := by
  obtain ⟨r, hr, rfl⟩ := h
  refine ⟨(r.2.2, cAlpha T e r.1, r.2.1), ?_, ?_⟩
  · show (r.2.2, cAlpha T e r.1, r.2.1) ∈
      (cToFinMachine T e).δ (finOfC T e c).state (FinRead (finOfC T e c))
    have hread : FinRead (finOfC T e c) = cAlpha T e (c.1 c.2.1) := rfl
    have hstate : (finOfC T e c).state = c.2.2 := rfl
    rw [hread, hstate, cToFinMachine_delta, cAlphaIdx_cAlpha, hr]
    exact List.mem_cons_self
  · apply finConfig_ext
    · funext n
      show cAlpha T e (Function.update c.1 c.2.1 r.1 n) =
        Function.update (fun n => cAlpha T e (c.1 n)) c.2.1 (cAlpha T e r.1) n
      rw [Function.update_apply]
      by_cases hn : n = c.2.1
      · subst hn
        simp
      · simp [hn]
    · rfl
    · rfl

/-- 有限局部一步（从 `finOfC` 出发）拉回为经典一步。 -/
theorem finStep_to_cStep (T : ClassicalLocTM) (e : CInit T) {c : Cfg T}
    {c' : FinConfig (cToFinMachine T e)}
    (h : FinStep (cToFinMachine T e) (finOfC T e c) c') :
    ∃ cT' : Cfg T, CStep T c cT' ∧ c' = finOfC T e cT' := by
  obtain ⟨t, ht, rfl⟩ := h
  have hread : FinRead (finOfC T e c) = cAlpha T e (c.1 c.2.1) := rfl
  have hstate : (finOfC T e c).state = c.2.2 := rfl
  rw [hread, hstate, cToFinMachine_delta, cAlphaIdx_cAlpha] at ht
  cases hT : T.delta c.2.2 (c.1 c.2.1) with
  | none =>
      rw [hT] at ht
      simp at ht
  | some r =>
      rw [hT] at ht
      simp only [List.mem_singleton] at ht
      subst ht
      refine ⟨cStepTarget T c r, ⟨r, hT, rfl⟩, ?_⟩
      apply finConfig_ext
      · funext n
        show Function.update (finOfC T e c).tape (finOfC T e c).head (cAlpha T e r.1) n =
          cAlpha T e (Function.update c.1 c.2.1 r.1 n)
        rw [Function.update_apply]
        simp only [finOfC]
        by_cases hn : n = c.2.1
        · subst hn
          simp
        · simp [hn]
      · rfl
      · rfl

/-- 一步等价：经典一步 ⇔ 有限局部一步（在嵌入下）。 -/
theorem cStep_iff_finStep (T : ClassicalLocTM) (e : CInit T) {c c' : Cfg T} :
    CStep T c c' ↔ FinStep (cToFinMachine T e) (finOfC T e c) (finOfC T e c') := by
  constructor
  · exact cStep_to_finStep T e
  · intro h
    obtain ⟨cT', hcT, hc'⟩ := finStep_to_cStep T e h
    have : c' = cT' := finOfC_injective T e hc'
    subst this
    exact hcT

/-- 停机对应。 -/
theorem finHalted_finOfC_iff (T : ClassicalLocTM) (e : CInit T) (c : Cfg T) :
    FinHalted (cToFinMachine T e) (finOfC T e c) ↔ CHalting T c := by
  have hread : FinRead (finOfC T e c) = cAlpha T e (c.1 c.2.1) := rfl
  have hstate : (finOfC T e c).state = c.2.2 := rfl
  show (cToFinMachine T e).δ c.2.2 (cAlpha T e (c.1 c.2.1)) = [] ↔
    T.delta c.2.2 (c.1 c.2.1) = none
  rw [cToFinMachine_delta, cAlphaIdx_cAlpha]
  cases T.delta c.2.2 (c.1 c.2.1) with
  | none => simp
  | some r => simp

/-- 经典 run 嵌入为有限 run（逐步对应）。 -/
theorem cRunToFin_finOfC (T : ClassicalLocTM) (e : CInit T) :
    ∀ (k : ℕ) {a b : Cfg T}, CRunSteps T a k b →
      FinRunSteps (cToFinMachine T e) (finOfC T e a) k (finOfC T e b) := by
  intro k
  induction k with
  | zero =>
      intro a b h
      have hb : b = a := cRunSteps_zero_cases h
      subst hb
      exact FinRunSteps.refl _
  | succ k ih =>
      intro a b h
      obtain ⟨b', hstep, hrest⟩ := cRunSteps_succ_cases h
      exact FinRunSteps.step (cStep_to_finStep T e hstep) (ih hrest)

/-- 有限 run（从嵌入出发）拉回为经典 run。 -/
theorem finRunToC_of_finOfC (T : ClassicalLocTM) (e : CInit T) :
    ∀ (k : ℕ) {a : Cfg T} {c : FinConfig (cToFinMachine T e)},
      FinRunSteps (cToFinMachine T e) (finOfC T e a) k c →
        ∃ b : Cfg T, c = finOfC T e b ∧ CRunSteps T a k b := by
  intro k
  induction k with
  | zero =>
      intro a c h
      have hc : c = finOfC T e a := finRunSteps_zero_cases h
      exact ⟨a, hc, CRunSteps.refl a⟩
  | succ k ih =>
      intro a c h
      obtain ⟨c', hstep, hrest⟩ := finRunSteps_succ_cases h
      obtain ⟨b, hcstep, hb_eq⟩ := finStep_to_cStep T e hstep
      rw [hb_eq] at hrest
      obtain ⟨b', hb'_eq, hrun⟩ := ih hrest
      exact ⟨b', hb'_eq, CRunSteps.step hcstep hrun⟩

/-- 经典可达性嵌入为有限可达性。 -/
theorem cReach_to_finReach (T : ClassicalLocTM) (e : CInit T) {a b : Cfg T}
    (h : CReach T a b) :
    FinReach (cToFinMachine T e) (finOfC T e a) (finOfC T e b) := by
  induction h with
  | refl => exact Reach.refl _
  | tail _ hs ih => exact Reach.tail ih (cStep_to_finStep T e hs)

/-- **方向 B（第 3 级）：`InP_Classical → InP_LocalFin`**（经典 → 有限字母表局部模型）。 -/
theorem InP_Classical_to_InP_LocalFin {L : Word → Prop} (h : InP_Classical L) :
    InP_LocalFin L := by
  obtain ⟨T, e, acceptStates, poly, hp, hq0, htime, hdec⟩ := h
  let M := cToFinMachine T e
  let F : FinConfig M → Prop := fun c => c.state.val ∈ acceptStates
  refine ⟨M, F, poly, ?_, ?_, ?_⟩
  · -- 确定性
    intro q sym
    show ((cToFinMachine T e).δ q sym).length ≤ 1
    rw [cToFinMachine_delta]
    cases T.delta q (cAlphaIdx T e sym) <;> simp
  · exact finiteAlphabet_cToFinMachine T e
  · refine ⟨?_, hp, ?_, ?_⟩
    · -- 状态不变
      intro c c' hst
      show c.state.val ∈ acceptStates ↔ c'.state.val ∈ acceptStates
      rw [hst]
    · -- 时间界
      intro w c k hr
      have hstart : FinStart M w = finOfC T e (cStart T e w) :=
        (finOfC_cStart T e w hq0).symm
      rw [hstart] at hr
      obtain ⟨b, -, hrunC⟩ := finRunToC_of_finOfC T e k hr
      exact htime w b k hrunC
    · -- 判定
      intro w
      constructor
      · obtain ⟨cT, hreachC, hhaltC, -⟩ := (hdec w).1
        have hstart : FinStart M w = finOfC T e (cStart T e w) :=
          (finOfC_cStart T e w hq0).symm
        have hreachF : FinReach M (FinStart M w) (finOfC T e cT) := by
          rw [hstart]
          exact cReach_to_finReach T e hreachC
        have hhaltF : FinHalted M (finOfC T e cT) :=
          (finHalted_finOfC_iff T e cT).mpr hhaltC
        exact ⟨finOfC T e cT, hreachF, hhaltF⟩
      · intro c hreachF hhaltF
        have hstart : FinStart M w = finOfC T e (cStart T e w) :=
          (finOfC_cStart T e w hq0).symm
        rw [hstart] at hreachF
        obtain ⟨k, hrunF⟩ := (finReach_iff_exists_runSteps).mp hreachF
        obtain ⟨cT, hc_eq, hrunC⟩ := finRunToC_of_finOfC T e k hrunF
        have hhaltC : CHalting T cT := by
          rw [hc_eq] at hhaltF
          exact (finHalted_finOfC_iff T e cT).mp hhaltF
        have hreachC : CReach T (cStart T e w) cT :=
          (cReach_iff_exists_runSteps).mpr ⟨k, hrunC⟩
        have hmem := (hdec w).2 cT hreachC hhaltC
        rw [hc_eq]
        exact hmem.symm

/-! ## 第 4 级：主定理、`{[]}` 反例与与旧经典类的关系 -/

/-- **主定理（修复后的有限字母表局部模型）**：

`InP_LocalFin L ↔ InP_Classical L`。

这里 `InP_LocalFin` 要求有限状态、**有限字母表**与双向移动；`InP_Classical` 是本文件的
匹配版经典 P 类（有限经典 TM、同一单射终止符编码、强多项式时间界）。两方向分别在
`InP_LocalFin_to_InP_Classical` 与 `InP_Classical_to_InP_LocalFin` 机检。 -/
theorem InP_LocalFin_iff_InP_Classical (L : Word → Prop) :
    InP_LocalFin L ↔ InP_Classical L :=
  ⟨FinAlphabet.InP_LocalFin_to_InP_Classical, InP_Classical_to_InP_LocalFin⟩

/-- **与旧经典类的条件桥接**：若某个语言 `L` 在 `QC.PEq.InP_Classical` 与本文件的匹配版
`InP_Classical` 中一致，则 `L ∈ P_localFin` 当且仅当 `L ∈ QC.PEq.InP_Classical`。

全局形式不成立：`inP_Classical_not_PEq` 机检了
`¬ ∀ L, InP_Classical L ↔ QC.PEq.InP_Classical L`（反例 `{[]}`）。 -/
theorem InP_LocalFin_iff_PEq_Classical_of_agree {L : Word → Prop}
    (h : QC.PEq.InP_Classical L ↔ InP_Classical L) :
    InP_LocalFin L ↔ QC.PEq.InP_Classical L :=
  (InP_LocalFin_iff_InP_Classical L).trans h.symm

/-! ### 4.1 反例语言 `{[]}` 与原始（未加有限字母表）模型 -/

/-- `Local.encode' w 0 = endSym` 当且仅当 `w = []`。 -/
theorem encode'_zero_end_iff (w : Word) : Local.encode' w 0 = Local.endSym ↔ w = [] := by
  cases w with
  | nil =>
      constructor
      · intro _; rfl
      · intro _; exact Local.encode'_end []
  | cons b rest =>
      have h0 : 0 < (b :: rest).length := Nat.succ_pos _
      rw [Local.encode'_get h0]
      constructor
      · intro h
        exact absurd h (QC.Local.bitSym_ne_endSym b)
      · intro h
        exact absurd h (by simp)

/-- 判定 `{[]}` 的三状态有限局部机器：状态 `0` 为初始态；读到终止符进入接受态 `1`，
否则进入拒绝态 `2`；状态 `1`、`2` 停机。 -/
def singletonNilMachine : FinLocTM where
  stateCount := 3
  hpos := by decide
  δ := fun q sym =>
    if q.val = 0 then
      if sym = Local.endSym then [(⟨1, by decide⟩, sym, Move.stay)]
      else [(⟨2, by decide⟩, sym, Move.stay)]
    else []

/-- `singletonNilMachine` 的有限字母表：三个符号 `bitSym false`、`bitSym true`、`endSym`。 -/
def singletonNilAlpha (i : Fin 3) : QC.Symbol :=
  if i.val = 0 then Decision.bitSym false
  else if i.val = 1 then Decision.bitSym true
  else Local.endSym

noncomputable def singletonNilAlphabet : FinAlphabet singletonNilMachine where
  K := 3
  hK := by decide
  α := singletonNilAlpha
  hα_inj := by decide
  bit_false := ⟨⟨0, by decide⟩, by decide⟩
  bit_true := ⟨⟨1, by decide⟩, by decide⟩
  end_mem := ⟨⟨2, by decide⟩, by decide⟩
  closed := by
    intro q i t ht
    fin_cases q
    · fin_cases i
      · simp [singletonNilMachine, singletonNilAlpha, bitSym_false_ne_end] at ht
        have ht' : t = (⟨2, by decide⟩, Decision.bitSym false, Move.stay) :=
          List.mem_singleton.mp ht
        subst ht'
        exact ⟨⟨0, by decide⟩, by decide⟩
      · simp [singletonNilMachine, singletonNilAlpha, bitSym_true_ne_end] at ht
        have ht' : t = (⟨2, by decide⟩, Decision.bitSym true, Move.stay) :=
          List.mem_singleton.mp ht
        subst ht'
        exact ⟨⟨1, by decide⟩, by decide⟩
      · simp [singletonNilMachine, singletonNilAlpha] at ht
        have ht' : t = (⟨1, by decide⟩, Local.endSym, Move.stay) :=
          List.mem_singleton.mp ht
        subst ht'
        exact ⟨⟨2, by decide⟩, by decide⟩
    · have hnil : t ∈ ([] : List (Fin singletonNilMachine.stateCount × QC.Symbol × Move)) := by
        simpa [singletonNilMachine] using ht
      exact (List.not_mem_nil hnil).elim
    · have hnil : t ∈ ([] : List (Fin singletonNilMachine.stateCount × QC.Symbol × Move)) := by
        simpa [singletonNilMachine] using ht
      exact (List.not_mem_nil hnil).elim

theorem singletonNil_finiteAlphabet : FiniteAlphabet singletonNilMachine :=
  ⟨singletonNilAlphabet⟩

theorem singletonNil_deterministic : FinDeterministic singletonNilMachine := by
  intro q sym
  unfold singletonNilMachine
  dsimp only
  split_ifs <;> simp

/-- 状态 `1`、`2`（值为 `1`/`2`）上的转移列表为空。 -/
theorem singletonNil_delta_state_one (sym : QC.Symbol) :
    singletonNilMachine.δ (⟨1, by decide⟩ : Fin 3) sym = [] := by
  simp [singletonNilMachine]

theorem singletonNil_delta_state_two (sym : QC.Symbol) :
    singletonNilMachine.δ (⟨2, by decide⟩ : Fin 3) sym = [] := by
  simp [singletonNilMachine]

theorem singletonNil_halted_of_state_one {c : FinConfig singletonNilMachine}
    (h : c.state = ⟨1, by decide⟩) : FinHalted singletonNilMachine c := by
  unfold FinHalted
  rw [h]
  exact singletonNil_delta_state_one _

theorem singletonNil_halted_of_state_two {c : FinConfig singletonNilMachine}
    (h : c.state = ⟨2, by decide⟩) : FinHalted singletonNilMachine c := by
  unfold FinHalted
  rw [h]
  exact singletonNil_delta_state_two _

/-- 状态 `0` 的一步：读到终止符进入 `1`，否则进入 `2`。 -/
theorem singletonNil_delta_state_zero (sym : QC.Symbol) :
    singletonNilMachine.δ ⟨0, singletonNilMachine.hpos⟩ sym =
      if sym = Local.endSym then [(⟨1, by decide⟩, sym, Move.stay)]
      else [(⟨2, by decide⟩, sym, Move.stay)] := by
  simp [singletonNilMachine]

/-- 从 `FinStart` 出发的一步唯一，且目标由输入是否为空决定。 -/
theorem singletonNil_step_start_iff (w : Word) (c' : FinConfig singletonNilMachine) :
    FinStep singletonNilMachine (FinStart singletonNilMachine w) c' ↔
      c' = { tape := Local.encode' w, head := 0,
             state := if w = [] then ⟨1, by decide⟩ else ⟨2, by decide⟩ } := by
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := hs
    have hread : FinRead (FinStart singletonNilMachine w) = Local.encode' w 0 := rfl
    have hstate0 : (FinStart singletonNilMachine w).state = ⟨0, singletonNilMachine.hpos⟩ := rfl
    rw [hread, hstate0, singletonNil_delta_state_zero] at ht
    by_cases he : Local.encode' w 0 = Local.endSym
    · rw [if_pos he] at ht
      have ht' : t = (⟨1, by decide⟩, Local.encode' w 0, Move.stay) :=
        List.mem_singleton.mp ht
      subst ht'
      have hw : w = [] := (encode'_zero_end_iff w).mp he
      apply finConfig_ext
      · funext n
        show Function.update (FinStart singletonNilMachine w).tape
            (FinStart singletonNilMachine w).head (Local.encode' w 0) n = Local.encode' w n
        rw [show (FinStart singletonNilMachine w).tape = Local.encode' w from rfl,
            show (FinStart singletonNilMachine w).head = 0 from rfl,
            Function.update_eq_self]
      · show moveHead Move.stay (FinStart singletonNilMachine w).head = 0
        simp [FinStart]
      · show (⟨1, by decide⟩ : Fin singletonNilMachine.stateCount) =
          if w = [] then ⟨1, by decide⟩ else ⟨2, by decide⟩
        rw [if_pos hw]
    · rw [if_neg he] at ht
      have ht' : t = (⟨2, by decide⟩, Local.encode' w 0, Move.stay) :=
        List.mem_singleton.mp ht
      subst ht'
      have hw : w ≠ [] := fun h => he ((encode'_zero_end_iff w).mpr h)
      apply finConfig_ext
      · funext n
        show Function.update (FinStart singletonNilMachine w).tape
            (FinStart singletonNilMachine w).head (Local.encode' w 0) n = Local.encode' w n
        rw [show (FinStart singletonNilMachine w).tape = Local.encode' w from rfl,
            show (FinStart singletonNilMachine w).head = 0 from rfl,
            Function.update_eq_self]
      · show moveHead Move.stay (FinStart singletonNilMachine w).head = 0
        simp [FinStart]
      · show (⟨2, by decide⟩ : Fin singletonNilMachine.stateCount) =
          if w = [] then ⟨1, by decide⟩ else ⟨2, by decide⟩
        rw [if_neg hw]
  · intro hc
    subst hc
    by_cases hw : w = []
    · refine ⟨(⟨1, by decide⟩, Local.endSym, Move.stay), ?_, ?_⟩
      · have hread : FinRead (FinStart singletonNilMachine w) = Local.endSym := by
          show Local.encode' w 0 = Local.endSym
          rw [hw]
          exact Local.encode'_end []
        have hstate0 : (FinStart singletonNilMachine w).state = ⟨0, singletonNilMachine.hpos⟩ := rfl
        rw [hread, hstate0, singletonNil_delta_state_zero, if_pos rfl]
        exact List.mem_cons_self
      · apply finConfig_ext
        · funext n
          show Local.encode' w n =
            Function.update (FinStart singletonNilMachine w).tape
              (FinStart singletonNilMachine w).head Local.endSym n
          rw [show (FinStart singletonNilMachine w).tape = Local.encode' w from rfl,
              show (FinStart singletonNilMachine w).head = 0 from rfl]
          have h0 : Local.encode' w 0 = Local.endSym := (encode'_zero_end_iff w).mpr hw
          rw [← h0, Function.update_eq_self]
        · show (0 : ℕ) = moveHead Move.stay (FinStart singletonNilMachine w).head
          simp [FinStart]
        · show (if w = [] then (⟨1, by decide⟩ : Fin singletonNilMachine.stateCount)
              else ⟨2, by decide⟩) = ⟨1, by decide⟩
          rw [if_pos hw]
    · have hread : FinRead (FinStart singletonNilMachine w) = Local.encode' w 0 := rfl
      have hne : Local.encode' w 0 ≠ Local.endSym := fun h => hw ((encode'_zero_end_iff w).mp h)
      refine ⟨(⟨2, by decide⟩, Local.encode' w 0, Move.stay), ?_, ?_⟩
      · have hstate0 : (FinStart singletonNilMachine w).state = ⟨0, singletonNilMachine.hpos⟩ := rfl
        rw [hread, hstate0, singletonNil_delta_state_zero, if_neg hne]
        exact List.mem_cons_self
      · apply finConfig_ext
        · funext n
          show Local.encode' w n =
            Function.update (FinStart singletonNilMachine w).tape
              (FinStart singletonNilMachine w).head (Local.encode' w 0) n
          rw [show (FinStart singletonNilMachine w).tape = Local.encode' w from rfl,
              show (FinStart singletonNilMachine w).head = 0 from rfl,
              Function.update_eq_self]
        · show (0 : ℕ) = moveHead Move.stay (FinStart singletonNilMachine w).head
          simp [FinStart]
        · show (if w = [] then ⟨1, by decide⟩ else ⟨2, by decide⟩) =
              (⟨2, by decide⟩ : Fin singletonNilMachine.stateCount)
          rw [if_neg hw]

/-- `FinStart` 本身不停机（状态 `0` 的转移列表非空）。 -/
theorem singletonNil_start_not_halted (w : Word) :
    ¬ FinHalted singletonNilMachine (FinStart singletonNilMachine w) := by
  intro h
  have hread : FinRead (FinStart singletonNilMachine w) = Local.encode' w 0 := rfl
  have hstate0 : (FinStart singletonNilMachine w).state = ⟨0, singletonNilMachine.hpos⟩ := rfl
  have hnil : singletonNilMachine.δ ⟨0, singletonNilMachine.hpos⟩ (Local.encode' w 0) = [] := by
    simpa [FinHalted, hread, hstate0] using h
  rw [singletonNil_delta_state_zero] at hnil
  by_cases he : Local.encode' w 0 = Local.endSym
  · rw [if_pos he] at hnil
    simp at hnil
  · rw [if_neg he] at hnil
    simp at hnil

/-- 从 `FinStart` 一步到达的规范格局：空输入进入接受态 `1`，非空输入进入拒绝态 `2`。 -/
noncomputable def singletonNilTarget (w : Word) : FinConfig singletonNilMachine :=
  { tape := Local.encode' w, head := 0,
    state := if w = [] then ⟨1, by decide⟩ else ⟨2, by decide⟩ }

theorem singletonNil_step_target (w : Word) :
    FinStep singletonNilMachine (FinStart singletonNilMachine w) (singletonNilTarget w) :=
  (singletonNil_step_start_iff w (singletonNilTarget w)).mpr rfl

theorem singletonNil_target_halted (w : Word) :
    FinHalted singletonNilMachine (singletonNilTarget w) := by
  by_cases hw : w = []
  · apply singletonNil_halted_of_state_one
    simp [singletonNilTarget, hw]
  · apply singletonNil_halted_of_state_two
    simp [singletonNilTarget, hw]

theorem singletonNil_target_accept_iff (w : Word) :
    (singletonNilTarget w).state = ⟨1, by decide⟩ ↔ w = [] := by
  unfold singletonNilTarget
  by_cases hw : w = []
  · simp [hw]
  · simp [hw]

/-- 从 `FinStart` 可达的格局只有 `FinStart` 自身（零步）与 `singletonNilTarget w`（一步）。 -/
theorem singletonNil_reach_char (w : Word) {c : FinConfig singletonNilMachine}
    (hr : FinReach singletonNilMachine (FinStart singletonNilMachine w) c) :
    c = FinStart singletonNilMachine w ∨ c = singletonNilTarget w := by
  induction hr with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
      rcases ih with h1 | h2
      · subst h1
        exact Or.inr ((singletonNil_step_start_iff w _).mp hs)
      · subst h2
        exact absurd hs ((finHalted_iff_no_step singletonNilMachine _).mp
          (singletonNil_target_halted w) _)

/-- 时间界：从 `FinStart` 出发的 run 长度不超过 1。 -/
theorem singletonNil_timeBounded (w : Word) :
    FinTimeBoundedFrom singletonNilMachine (FinStart singletonNilMachine w) 1 := by
  intro c k hr
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ k' =>
          obtain ⟨c1, hstep1, hrest⟩ := finRunSteps_succ_cases hr
          have hc1 : c1 = singletonNilTarget w := (singletonNil_step_start_iff w c1).mp hstep1
          subst hc1
          obtain ⟨c2, hstep2, _⟩ := finRunSteps_succ_cases hrest
          exact absurd hstep2 ((finHalted_iff_no_step singletonNilMachine _).mp
            (singletonNil_target_halted w) c2)

/-- **`{[]}` 属于修复版局部 P 类**（有限字母表见证）。 -/
theorem inP_LocalFin_singleton_nil : InP_LocalFin (fun w : Word => w = []) := by
  let F : FinConfig singletonNilMachine → Prop := fun c => c.state = ⟨1, by decide⟩
  refine ⟨singletonNilMachine, F, fun _ => 1, singletonNil_deterministic,
    singletonNil_finiteAlphabet, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c c' hst
    show c.state = ⟨1, by decide⟩ ↔ c'.state = ⟨1, by decide⟩
    rw [hst]
  · exact CBTMPoly.isPolynomial_const 1
  · intro w c k hr
    exact singletonNil_timeBounded w c k hr
  · intro w
    constructor
    · refine ⟨singletonNilTarget w, ?_, singletonNil_target_halted w⟩
      exact Reach.tail (Reach.refl _) (singletonNil_step_target w)
    · intro c hr hh
      rcases singletonNil_reach_char w hr with hstart | htarget
      · rw [hstart] at hh
        exact absurd hh (singletonNil_start_not_halted w)
      · rw [htarget]
        exact (singletonNil_target_accept_iff w).symm

/-- `{[]}` 属于原始（未加有限字母表）的 `FinLocTM` P 类。 -/
theorem inP_LocalFinRaw_singleton_nil : InP_LocalFinRaw (fun w : Word => w = []) :=
  InP_LocalFin_to_raw inP_LocalFin_singleton_nil

/-- `{[]}` 属于本文件的匹配版经典 P 类（由主定理搬运）。 -/
theorem inP_Classical_singleton_nil : InP_Classical (fun w : Word => w = []) :=
  (InP_LocalFin_iff_InP_Classical _).mp inP_LocalFin_singleton_nil

/-- **`{[]}` 不属于 `QC.PEq.InP_Classical`**：旧经典类使用有损编码
`Decision.encode`（`[]` 与 `[false]` 同带），因此无法区分二者。 -/
theorem not_inP_Classical_singleton_nil :
    ¬ QC.PEq.InP_Classical (fun w : Word => w = []) := by
  intro h
  exact QC.Decision.not_InP_CBTM_singleton_nil (QC.PEq.PEquality_forward h)

/-- **本文件的匹配版经典 P 类不同于 `QC.PEq.InP_Classical`**：反例 `{[]}`。 -/
theorem inP_Classical_not_PEq :
    ¬ (∀ L : Word → Prop, InP_Classical L ↔ QC.PEq.InP_Classical L) := by
  intro h
  exact not_inP_Classical_singleton_nil ((h (fun w : Word => w = [])).mp inP_Classical_singleton_nil)

/-- **原始 `FinLocTM` 类（未加有限字母表）不等于 `QC.PEq.InP_Classical`**：反例 `{[]}`。 -/
theorem inP_LocalFinRaw_not_PEq :
    ¬ (∀ L : Word → Prop, InP_LocalFinRaw L ↔ QC.PEq.InP_Classical L) := by
  intro h
  exact not_inP_Classical_singleton_nil
    ((h (fun w : Word => w = [])).mp inP_LocalFinRaw_singleton_nil)

/-! ## 公理审计 -/

#print axioms QC.LocP.prefixEnc_injective
#print axioms QC.LocP.prefixDec_enc
#print axioms QC.LocP.prefixMachine_det
#print axioms QC.LocP.prefixMachine_poly
#print axioms QC.LocP.locTM_P_all
#print axioms QC.LocP.locTM_P_not_classical_P
#print axioms QC.LocP.finStep_det_unique
#print axioms QC.LocP.finHalted_iff_no_step
#print axioms QC.LocP.FinAlphabet.InP_LocalFin_to_InP_Classical
#print axioms QC.LocP.InP_Classical_to_InP_LocalFin
#print axioms QC.LocP.InP_LocalFin_iff_InP_Classical
#print axioms QC.LocP.inP_LocalFin_singleton_nil
#print axioms QC.LocP.inP_LocalFinRaw_singleton_nil
#print axioms QC.LocP.inP_Classical_singleton_nil
#print axioms QC.LocP.not_inP_Classical_singleton_nil
#print axioms QC.LocP.inP_Classical_not_PEq
#print axioms QC.LocP.inP_LocalFinRaw_not_PEq

end LocP
end QC
