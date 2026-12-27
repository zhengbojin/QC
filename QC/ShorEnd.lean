/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorSeparate
import QC.ShorCombine

/-!
# QC.ShorEnd：Shor 链的端到端合成（计划 S3）

本模块（计划 S3）把 Shor 链已机检的各个组件**合成一条端到端定理**：

* **真实 Born 窗口质量下界**（`QC.ShorSeparate.cfWindow_mass_ge_scaled`）：
  `2r² ≤ 2^n` 时，真实 Born 分布 `measProbNat (ψ3')` 在连分数可恢复窗口
  `cfWindow (2^n) r` 上的质量 `≥ (1/(3π²))·φ(r)/r`；
* **可恢复性**（`QC.ShorBridge.recover_of_mem_cfWindow`）：窗口内每个测量值
  `k` 都能经连分数恢复出分母恰为 `r` 的收敛项；
* **好样本 → 因子**（`QC.ShorOrder2.GoodSample`、`factor_from_even_order`）：
  阶为偶数且半幂 `a^(r/2) ≠ ±1` 的底数 `a` 给出 `N` 的非平凡真因子；
* **随机底数好样本比例**（`QC.ShorHalf.half_good_unconditional`）：
  `N = p·q`（`p, q` 互不相同奇素数）时，随机 `a : (ZMod N)ˣ` 是好样本的概率 `≥ 1/2`。

## 分级内容

**第 1 级（真实 Born 质量的 Strassen 分解）**

* `mass n N a`：给定 `a`（故 `r = orderOf a`）时真实 Born 测量落入可恢复窗口的概率，
  即 `∑_{k ∈ cfWindow (2^n) (orderOf a)} measProbNat n N (ψ3' n N a) k`
  （与 `CircuitEnd.windowMass` 一致：`mass_eq_windowMass`）；
* `mass_nonneg`、`mass_le_one`：它是概率事件的质量；
* **`mass_ge_phi_over_r`（第 1 级主定理）**：`0 < orderOf a`、`2·(orderOf a)² ≤ 2^n` 时
  `(φ(r) : ℝ) / (3π²·r) ≤ mass n N a`（由 `cfWindow_mass_ge_scaled` 直接得到）。

**第 2 级（质量 → 成功事件）**

* `mass_imp_success`：`0 < mass n N a → 0 < ∑_{k∈cfWindow} measProbNat … k`（桥接形式）；
* `HasNontrivialFactor N := ∃ d, 1 < d ∧ d < N ∧ d ∣ N`；
* `SuccessEvent' n N a k := GoodSample a ∧ k ∈ cfWindow (2^n) (orderOf a)`
  （与 `ShorCombine.SuccessEvent` 同一事件的逐 `a`/`k` 形式）；
* `successEvent'_imp_recover`：成功事件中的 `k` 可恢复（分母恰为 `orderOf a`）；
* `successEvent'_imp_nontrivial_factor`：成功事件蕴含非平凡因子（用
  `factor_from_even_order`，只需 `1 < N`）；
* **`success_event_of_mass`**：`1 < N`、好样本 `hgood : GoodSample a`、`0 < mass` 时，
  **存在**落在窗口内的 `k`，它可恢复且此时非平凡因子存在。

**第 3 级（随机底数）**

* `half_good`：引用 `ShorHalf.half_good_unconditional`（`N = p·q`，`p, q` 互不相同奇素数）
  得"好样本 ≥ 1/2"（`ℚ` 计数形式）；
* `goodProb_ge_half`：同一事实的实数形式 `(1/2 : ℝ) ≤ goodProb (p·q)`
  （引用 `ShorCombine.goodProb_ge_half`）；
* **`end_to_end`（主定理 1，给定好样本）**：`p, q` 为奇素数（`2 < p`、`2 < q`）、
  `hgood : GoodSample a`、`2·(orderOf a)² ≤ 2^n` 时，
  `(φ(r) : ℝ) / (3π²·r) ≤ mass n (p·q) a` **且**存在可恢复的窗口测量值 `k`，
  并存在 `p·q` 的非平凡真因子；
* **`end_to_end_unconditional`（主定理 2，含好样本比例）**：
  `(1/2)·(φ(r)/(3π²·r)) ≤ goodProb (p·q) · mass n (p·q) a`
  且同样的可恢复性 + 非平凡因子结论（`1/2` 因子来自无条件的
  `half_good_unconditional`）。
* **非空洞性（机检）**：`exists_goodSample`（好样本存在，由好样本比例 `≥ 1/2 > 0`
  推出计数为正）、`end_to_end_assumptions_satisfiable`（主定理的假设可同时满足：
  取 `n = 2·(orderOf a)² + 1`，由 `Nat.lt_two_pow_self` 得标度条件）、
  `end_to_end_nonvacuous`（`end_to_end` 的质量下界在具体实例上成立且左侧为正）。

## 第 4 级：假设清单及与 `ShorWindow` / `ShorWindowGeneral` 的对照（如实说明）

**本文件端到端定理的假设只有两类：**

1. **数论部分**：`N = p·q`，其中 `p, q` 为奇素数（机检形式 `hp : p.Prime`、`hq : q.Prime`、
   `hp2 : 2 < p`、`hq2 : 2 < q`；`end_to_end_unconditional` 另需 `hpq : p ≠ q` 供
   `half_good_unconditional` 的计数使用）；
2. **标度部分**：`2·(orderOf a)² ≤ 2^n`（即 Shor 本身的 `r ≤ 2^{n/2}` 量级；
   精确形式是 `2r² ≤ 2^n`，`r = orderOf a`）。

**一般 `r` 的端到端不再有其他标度条件**，这与之前两个模块的条件形式形成对照：

* `ShorWindow.mass_cfWindow_ge_phi_div_of_scale` 需要
  `0 < A`、`0 < Q`、`0 < r`、`2r² ≤ Q`、`2A(r-1) ≤ Q`、`Q ≤ 2Ar`（`A` 是梳状态项数）；
* `ShorWindow.mass_cfWindow_ge_phi_div_scaled` 需要理想标度 `A·r = Q`；
* `ShorWindowGeneral.two_pow_self_scale_false` 机检了 `A = Q = 2^n`（错误标度）下
  "只需 `2r² ≤ Q`"为假；`ShorWindowGeneral.small_Q_counterexample` 机检了去掉
  `2r² ≤ Q` 后 `cfWindow` 可以为空（`φ(r)`-下界不可能成立），故某个标度下界是本质的。

本文件走的是 `ShorSeparate` 的**纤维分解**路线（`AmpGeneral.measProb_eq_sum_fibers_qftAmpR`）：
真实 Born 质量中每条纤维的长度自动落在 `[⌊Q/r⌋, ⌊Q/r⌋+1]` 内，因此 `A` 不再是自由参数，
**`2r² ≤ 2^n` 是唯一需要的标度条件**；不需要理想标度 `A·r = Q`，也不需要 `A` 的上界
`2A(r-1) ≤ Q`。这是本模块相对 `ShorWindow` / `ShorWindowGeneral` 条件形式的实质改进。

**如实说明：**

* 常数 `1/(3π²)` 来自 `cfWindow_mass_ge_scaled` 的"每类近峰值代表点"逐点估计；
  `ShorCombine` / `ShorWindow` 的 `qftAmpR` 质量界给出的是 `(2/π²)`，但它约束的是
  **振幅质量** `∑_{k∈cfWindow} ‖qftAmpR A r Q k‖²`，而本文件的 `mass` 是**真实 Born 质量**
  `∑ measProbNat (ψ3')`。两者约束不同的量，不构成矛盾；本文件采用更保守的常数。
* `end_to_end_unconditional` 的乘积形式 `goodProb N · mass n N a` 中，`goodProb` 因子来自
  对 `a` 均匀的**无条件计数**（`ShorHalf.half_good_unconditional`），`mass` 因子是**同一个**
  `a` 的真实 Born 窗口质量（它经由 `orderOf a = r` 依赖 `a`）。本文件按 `ShorCombine`
  的接口惯例把二者写成乘积下界，但**不声称**它们来自同一个联合概率空间，也**不做**
  按阶 `r` 分层的概率混合——这与 `ShorCombine` 文件头中如实标注的接口限制一致。
* 本模块只新增 `QC/ShorEnd.lean`，不修改 lakefile / `QC.lean` / `Main.lean`。

## 公理依赖

全文无 `sorry`/`admit`/自造公理/`native_decide`；文末 `#print axioms` 显示顶层定理只依赖
`propext`、`Classical.choice`、`Quot.sound`。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace ShorEnd

open scoped BigOperators

noncomputable section

/-! ## 第 0 节：真实 Born 窗口质量的定义与基本性质 -/

/-- **真实 Born 窗口质量**：给定底数 `a`（故 `r = orderOf a`），一次真实测量
（按 Born 规则 `measProbNat n N (ψ3' n N a)`）落入连分数可恢复窗口
`cfWindow (2^n) (orderOf a)` 的概率。

这是"真实 Born 窗口质量下界 + 可恢复 + 可因子化"这条端到端链的交汇点：质量由
`QC.ShorSeparate.cfWindow_mass_ge_scaled` 给出下界，窗口成员由
`QC.ShorBridge.recover_of_mem_cfWindow` 保证可恢复，而好样本由
`QC.ShorOrder2.factor_from_even_order` 化为因子。 -/
noncomputable def mass (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : ℝ :=
  ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
    CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k

/-- `mass` 就是 `CircuitEnd.windowMass` 在 `r = orderOf a` 处的实例
（真实 Born 测量落入可恢复窗口的概率）。 -/
theorem mass_eq_windowMass (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    mass n N a = CircuitEnd.windowMass n N (CircuitEnd.ψ3' n N a) (orderOf a) :=
  rfl

/-- **质量非负**：`mass` 是 Born 概率在窗口上的和。 -/
theorem mass_nonneg (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : 0 ≤ mass n N a :=
  Finset.sum_nonneg fun k _ => CircuitEnd.measProbNat_nonneg n N _ k

/-- **质量 ≤ 1**：`mass` 是一个概率事件的质量。 -/
theorem mass_le_one (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : mass n N a ≤ 1 := by
  rw [mass_eq_windowMass]
  exact CircuitEnd.windowMass_ψ3'_le_one n N a (orderOf a)

/-! ## 第 1 级：真实 Born 质量的 Strassen 分解 -/

/-- `φ(r)/(3π²r)` 为正（`0 < r`）。 -/
theorem phi_div_three_pi_sq_pos {r : ℕ} (hr : 0 < r) :
    (0 : ℝ) < (r.totient : ℝ) / (3 * Real.pi ^ 2 * (r : ℝ)) := by
  have hφ : (0 : ℝ) < (r.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hr)
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have h3 : (0 : ℝ) < 3 * Real.pi ^ 2 := by positivity
  exact div_pos hφ (mul_pos h3 hrR)

/-- **第 1 级主定理（真实 Born 质量的 `φ/r` 下界）**：
`0 < orderOf a`、`2·(orderOf a)² ≤ 2^n` 时，
`(φ(r) : ℝ) / (3π²·r) ≤ mass n N a`，其中 `r = orderOf a`。

直接由 `QC.ShorSeparate.cfWindow_mass_ge_scaled`（真实 Born 质量的窗口下界
`(φ(r)/r)·(1/(3π²)) ≤ ∑_{k∈cfWindow} measProbNat … k`）与 `mass` 的定义得到。 -/
theorem mass_ge_phi_over_r (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) ≤ mass n N a := by
  have h := ShorSep.cfWindow_mass_ge_scaled n N a hr h2r2
  have hrR : (0 : ℝ) < (orderOf a : ℝ) := by exact_mod_cast hr
  have heq : ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
      = ((orderOf a).totient : ℝ) / (orderOf a : ℝ) * (1 / (3 * Real.pi ^ 2)) := by
    have h3 : (3 : ℝ) * Real.pi ^ 2 ≠ 0 := by positivity
    have hr0 : (orderOf a : ℝ) ≠ 0 := hrR.ne'
    field_simp
  rw [heq]
  exact h

/-- **第 1 级推论（质量为正）**：在 `mass_ge_phi_over_r` 的假设下 `mass` 严格为正，
故窗口非空、且成功事件（好样本 + 窗口测量）存在。 -/
theorem mass_pos_of_phi_over_r (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hr : 0 < orderOf a) (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    0 < mass n N a := by
  have hge := mass_ge_phi_over_r n N a hr h2r2
  have hpos : (0 : ℝ) < ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) :=
    phi_div_three_pi_sq_pos hr
  linarith

/-! ## 第 2 级：质量 → 成功事件 -/

/-- **第 2 级（质量 → 成功求和）**：`0 < mass` 就是窗口上的 Born 质量和为正。
这是把第 1 级主定理的结论接到"窗口非空"的最直接的桥。 -/
theorem mass_imp_success {n N : ℕ} [NeZero N] {a : (ZMod N)ˣ}
    (hmass : 0 < mass n N a) :
    0 < ∑ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
      CircuitEnd.measProbNat n N (CircuitEnd.ψ3' n N a) k := by
  simpa only [mass] using hmass

/-- `N` 存在非平凡真因子（与 `ShorCombine.HasNontrivialFactor` 相同的命题）。 -/
def HasNontrivialFactor (N : ℕ) : Prop :=
  ∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N

/-- 本文件的 `HasNontrivialFactor` 与 `ShorCombine.HasNontrivialFactor` 是同一命题。 -/
theorem hasNontrivialFactor_iff_shorCombine (N : ℕ) :
    HasNontrivialFactor N ↔ ShorCombine.HasNontrivialFactor N :=
  Iff.rfl

/-- **成功事件（逐 `a`/`k` 形式）**：`a` 是好样本（阶为偶数、半幂 `≠ ±1`），且测量值
`k` 落在阶 `r = orderOf a` 的连分数可恢复窗口内。

对应 `ShorCombine.SuccessEvent`（那里 `Q, r` 是显式参数），这里把 `r` 取为 `orderOf a`
并保留 `Q = 2^n`。 -/
def SuccessEvent' (n N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (k : ℕ) : Prop :=
  ShorOrder2.GoodSample a ∧ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a)

/-- **第 2 级（成功事件 ⇒ 可恢复）**：`k` 在 `orderOf a` 的可恢复窗口内，故经连分数
恢复出分母恰为 `orderOf a` 的收敛项（`ShorBridge.recover_of_mem_cfWindow`）。 -/
theorem successEvent'_imp_recover {n N : ℕ} [NeZero N] {a : (ZMod N)ˣ} {k : ℕ}
    (hk : SuccessEvent' n N a k) :
    ∃ s : ℕ, s < orderOf a ∧ Nat.Coprime s (orderOf a) ∧ ∃ m : ℕ,
      ((s : ℚ) / (orderOf a : ℚ)) =
        ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
        ((s : ℚ) / (orderOf a : ℚ)).den = orderOf a :=
  ShorBridge.recover_of_mem_cfWindow hk.2

/-- **第 2 级（成功事件 ⇒ 非平凡因子）**：成功事件的第一分量 `GoodSample a`
经 `ShorOrder2.factor_from_even_order` 给出 `N` 的非平凡真因子（需 `1 < N`）。 -/
theorem successEvent'_imp_nontrivial_factor {n N : ℕ} [NeZero N] (hN : 1 < N)
    {a : (ZMod N)ˣ} {k : ℕ} (hk : SuccessEvent' n N a k) :
    HasNontrivialFactor N :=
  ShorOrder2.factor_from_even_order hN a (r := orderOf a) rfl hk.1.1 hk.1.2.1 hk.1.2.2

/-- **第 2 级主定理（质量 → 成功事件）**：若 `1 < N`、`a` 是好样本、且真实 Born 窗口
质量为正（`0 < mass`），则**存在**窗口内的测量值 `k`，它可经连分数恢复出
分母恰为 `orderOf a` 的收敛项，并且此时 `N` 存在非平凡真因子。

（窗口非空由质量为正推出；`k` 的可恢复性来自窗口定义，非平凡因子来自好样本。） -/
theorem success_event_of_mass {n N : ℕ} [NeZero N] {a : (ZMod N)ˣ}
    (hN : 1 < N) (hgood : ShorOrder2.GoodSample a) (hmass : 0 < mass n N a) :
    ∃ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
      (∃ s : ℕ, s < orderOf a ∧ Nat.Coprime s (orderOf a) ∧ ∃ m : ℕ,
        ((s : ℚ) / (orderOf a : ℚ)) =
          ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
          ((s : ℚ) / (orderOf a : ℚ)).den = orderOf a) ∧
      HasNontrivialFactor N := by
  have hne : (ShorBridge.cfWindow (2 ^ n) (orderOf a)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [mass, hemp] at hmass
    simp at hmass
  obtain ⟨k, hk⟩ := hne
  exact ⟨k, hk, ShorBridge.recover_of_mem_cfWindow hk,
    ShorOrder2.factor_from_even_order hN a (r := orderOf a) rfl
      hgood.1 hgood.2.1 hgood.2.2⟩

/-! ## 第 3 级：随机底数（好样本比例）与端到端主定理 -/

/-- **第 3 级（随机底数，计数形式）**：`N = p·q`（`p, q` 互不相同奇素数）时，
随机取 `a : (ZMod N)ˣ` 是 `GoodSample` 的概率至少 `1/2`。
引用 `QC.ShorHalf.half_good_unconditional`。 -/
theorem half_good {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    (Nat.card {a : (ZMod (p * q))ˣ // ShorOrder2.GoodSample a} : ℚ) /
      (Nat.card ((ZMod (p * q))ˣ) : ℚ) ≥ 1 / 2 :=
  ShorHalf.half_good_unconditional hp hq hpq hp2 hq2

/-- **第 3 级（随机底数，实数形式）**：`(1/2 : ℝ) ≤ goodProb (p·q)`。
引用 `QC.ShorCombine.goodProb_ge_half`（它把上面的 `ℚ` 形式提升到 `goodProb = goodCount/unitCard`）。 -/
theorem goodProb_ge_half {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    (1 : ℝ) / 2 ≤ ShorCombine.goodProb (p * q) :=
  ShorCombine.goodProb_ge_half hp hq hpq hp2 hq2

/-- **第 3 级主定理 1（端到端，给定好样本）**：设 `N = p·q`（`p, q` 为奇素数），
`a : (ZMod N)ˣ` 是好样本，且 `2·(orderOf a)² ≤ 2^n`。则

1. 真实 Born 窗口质量满足 `φ(r)/(3π²·r) ≤ mass n N a`（`r = orderOf a`）；
2. **存在**窗口内的测量值 `k`，它可经连分数恢复出分母为 `r` 的收敛项，
   并且 `N` 存在非平凡真因子。

这就是"真实 Born 质量下界 + 可恢复 + 非平凡因子"的端到端合成。 -/
theorem end_to_end {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
        ≤ mass n (p * q) a ∧
      ∃ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
        (∃ s : ℕ, s < orderOf a ∧ Nat.Coprime s (orderOf a) ∧ ∃ m : ℕ,
          ((s : ℚ) / (orderOf a : ℚ)) =
            ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (orderOf a : ℚ)).den = orderOf a) ∧
        HasNontrivialFactor (p * q) := by
  have hr : 0 < orderOf a := ShorOrder2.orderOf_pos a
  have hmass := mass_ge_phi_over_r n (p * q) a hr h2r2
  have hN : 1 < p * q := by nlinarith [hp.two_le, hq.two_le]
  have hmasspos := mass_pos_of_phi_over_r n (p * q) a hr h2r2
  exact ⟨hmass, success_event_of_mass hN hgood hmasspos⟩

/-- **第 3 级主定理 2（端到端，含好样本比例，无条件形式）**：设 `N = p·q`
（`p, q` 互不相同奇素数），`a` 是好样本，且 `2·(orderOf a)² ≤ 2^n`。则

1. `(1/2)·(φ(r)/(3π²·r)) ≤ goodProb (p·q) · mass n (p·q) a`
   （`1/2` 来自无条件的 `half_good_unconditional`，`mass` 是同一个 `a` 的真实 Born
   窗口质量）；
2. 存在可恢复的窗口测量值 `k`，并存在 `p·q` 的非平凡真因子。

这是把"随机底数有好样本 ≥ 1/2"与第 1/2 级结论相乘的最终端到端定理。 -/
theorem end_to_end_unconditional {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)]
    (a : (ZMod (p * q))ˣ) (hgood : ShorOrder2.GoodSample a)
    (h2r2 : 2 * (orderOf a * orderOf a) ≤ 2 ^ n) :
    (1 / 2 : ℝ) * (((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)))
        ≤ ShorCombine.goodProb (p * q) * mass n (p * q) a ∧
      ∃ k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a),
        (∃ s : ℕ, s < orderOf a ∧ Nat.Coprime s (orderOf a) ∧ ∃ m : ℕ,
          ((s : ℚ) / (orderOf a : ℚ)) =
            ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (orderOf a : ℚ)).den = orderOf a) ∧
        HasNontrivialFactor (p * q) := by
  have hr : 0 < orderOf a := ShorOrder2.orderOf_pos a
  have hg : (1 : ℝ) / 2 ≤ ShorCombine.goodProb (p * q) :=
    goodProb_ge_half hp hq hpq hp2 hq2
  have hmass := mass_ge_phi_over_r n (p * q) a hr h2r2
  have hcpos := phi_div_three_pi_sq_pos (r := orderOf a) hr
  have hc0 : (0 : ℝ) ≤ ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) :=
    le_of_lt hcpos
  have hg0 : (0 : ℝ) ≤ ShorCombine.goodProb (p * q) := le_trans (by norm_num) hg
  refine ⟨mul_le_mul hg hmass hc0 hg0, ?_⟩
  exact (end_to_end hp hq hp2 hq2 a hgood h2r2).2

/-! ## 非空洞性实例（机检：主定理的假设可满足、下界非空洞）

第 3 级主定理的假设是 **(i) `N = p·q`（`p, q` 互不相同奇素数）**、
**(ii) `a` 是好样本**、**(iii) `2·(orderOf a)² ≤ 2^n`**。前面 `half_good` 只说明
好样本比例 `≥ 1/2`；这里进一步机检**好样本确实存在**（比例 `≥ 1/2 > 0` 推出计数为正），
并对每个好样本 `a` 取 `n = 2·(orderOf a)² + 1`（此时 `2·(orderOf a)² < 2^n` 由
`Nat.lt_two_pow_self` 得到），从而主定理的假设可同时满足。 -/

/-- **非空洞性（好样本存在）**：`N = p·q`（`p, q` 互不相同奇素数）时存在好样本
`a : (ZMod N)ˣ`。

证明：`half_good` 给好样本比例 `≥ 1/2 > 0`，故好样本计数为正，取一个即可。 -/
theorem exists_goodSample {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    ∃ a : (ZMod (p * q))ˣ, ShorOrder2.GoodSample a := by
  have hpos : (0 : ℝ) < ShorCombine.goodProb (p * q) :=
    lt_of_lt_of_le (by norm_num) (goodProb_ge_half hp hq hpq hp2 hq2)
  have hcount : 0 < ShorCombine.goodCount (p * q) := by
    by_contra hle
    have h0 : ShorCombine.goodCount (p * q) = 0 := Nat.eq_zero_of_not_pos hle
    have hprob0 : ShorCombine.goodProb (p * q) = 0 := by
      unfold ShorCombine.goodProb
      rw [h0, Nat.cast_zero, zero_div]
    rw [hprob0] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  rw [ShorCombine.goodCount_eq_filter_card] at hcount
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcount
  exact ⟨a, (Finset.mem_filter.mp ha).2⟩

/-- **非空洞性（主定理假设可同时满足）**：存在好样本 `a` 与某个 `n` 使
`2·(orderOf a)² ≤ 2^n`。

证明：取 `n = 2·(orderOf a)² + 1`，由 `Nat.lt_two_pow_self` 得
`2·(orderOf a)² + 1 < 2^n`，故标度条件成立。 -/
theorem end_to_end_assumptions_satisfiable {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    ∃ (a : (ZMod (p * q))ˣ) (n : ℕ),
      ShorOrder2.GoodSample a ∧ 2 * (orderOf a * orderOf a) ≤ 2 ^ n := by
  obtain ⟨a, hgood⟩ := exists_goodSample hp hq hpq hp2 hq2
  refine ⟨a, 2 * (orderOf a * orderOf a) + 1, hgood, ?_⟩
  have hlt := (2 * (orderOf a * orderOf a) + 1).lt_two_pow_self
  omega

/-- **非空洞性（主定理 1 的结论在具体实例上非空）**：存在 `a` 与 `n`，使得
`end_to_end` 的假设成立，且其质量下界结论
`(φ(r) : ℝ)/(3π²·r) ≤ mass n (p·q) a` 成立（左侧为正，故 `mass` 严格为正）。 -/
theorem end_to_end_nonvacuous {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    ∃ (a : (ZMod (p * q))ˣ) (n : ℕ),
      ShorOrder2.GoodSample a ∧ 2 * (orderOf a * orderOf a) ≤ 2 ^ n ∧
        0 < ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a)) ∧
        ((orderOf a).totient : ℝ) / (3 * Real.pi ^ 2 * (orderOf a))
          ≤ mass n (p * q) a := by
  obtain ⟨a, n, hgood, h2r2⟩ := end_to_end_assumptions_satisfiable hp hq hpq hp2 hq2
  have hr : 0 < orderOf a := ShorOrder2.orderOf_pos a
  exact ⟨a, n, hgood, h2r2, phi_div_three_pi_sq_pos hr,
    (end_to_end hp hq hp2 hq2 a hgood h2r2).1⟩

/-! ## 公理依赖检查（`#print axioms`） -/

#print axioms mass_eq_windowMass
#print axioms mass_nonneg
#print axioms mass_le_one
#print axioms phi_div_three_pi_sq_pos
#print axioms mass_ge_phi_over_r
#print axioms mass_pos_of_phi_over_r
#print axioms mass_imp_success
#print axioms hasNontrivialFactor_iff_shorCombine
#print axioms successEvent'_imp_recover
#print axioms successEvent'_imp_nontrivial_factor
#print axioms success_event_of_mass
#print axioms half_good
#print axioms goodProb_ge_half
#print axioms end_to_end
#print axioms end_to_end_unconditional
#print axioms exists_goodSample
#print axioms end_to_end_assumptions_satisfiable
#print axioms end_to_end_nonvacuous

end

end ShorEnd
end QC
