/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.CircuitEnd
import QC.QFTPeakGeneral

/-!
# QC, Part AmpBridge: 振幅桥（电路 Born 分布 = 理想 QFT 振幅质量）

本模块补上 Shor 分析中最后一块**解析内容**——"振幅桥"：

把真实电路（工作寄存器初态取 `|1⟩`，即 `QC.CircuitEnd.ψ3'`）的**测量边缘分布**
`QC.CircuitEnd.measProb` 与 `QC.QFTPeak` 中理想化 QFT 振幅 `QC.QFTPeak.qftAmpR`
的**质量** `Complex.normSq (qftAmpR A r Q k)` 精确对应起来，在**理想情形
`r ∣ Q`**（`r = orderOf a`、`Q = 2^n`、`A = Q / r`）下证明

`measProb n N (ψ3' n N a) k = Complex.normSq (qftAmpR (Q / r) r Q k)`。

这正是 `QC.CircuitEnd` 中作为显式假设 `hconc` 的"峰值质量桥"的解析部分：
有了它，`QC.ShorWindow`/`QC.QFTPeak` 的峰值质量下界（例如
`QC.QFTPeak.total_prob_eq_one`、`QC.QFTPeak.peak_prob_sum`）就可以直接转成
电路测量分布上的结论，而不再需要把桥当作假设。

## 数学路线（机检分级）

记 `r = orderOf a`、`Q = 2^n`、`A = Q / r`，并假设 `r ∣ Q`（理想情形）。

**第 1 级（纤维结构）**
* `fiber a Q j = {x < Q | a^x = j}`：模幂轨道纤维；
* **`pow_eq_iff_modEq`**：`a^x = a^y ↔ x ≡ y [MOD r]`（单位群中幂相等的判定）；
* **`fiber_eq_arith`**：若 `x₀ < r`、`a^{x₀} = j`，则
  `fiber a Q j = {x₀ + t·r | t < A}`——非空纤维恰是等差数列（含 `r ∣ Q` 假设）。

**第 2 级（纤维上的求和）**
* `fiberSum a Q k j = ∑_{x ∈ fiber j} ω_Q^{k·x}`；
* `qftInner A r Q k = ∑_{t<A} ω_Q^{t·r·k}`（`qftAmpR` 的内层和）；
* **`fiber_sum_eq`**：`fiberSum j = ω_Q^{k·x₀} · qftInner A r Q k`；
* **`fiber_sum_norm_eq`**：模平方与代表元 `x₀` 无关，
  `‖fiberSum j‖² = ‖qftInner A r Q k‖²`。

**第 3 级（纤维数）**
* `imageSet a r = {a^m | m < r}`；
* `fiber_nonempty_iff`：`fiber j` 非空当且仅当 `j ∈ imageSet a r`；
* **`card_fibers`**：非空纤维恰有 `r` 个。

**第 4 级（主定理，振幅桥）**
* **`measProb_ψ3'_eq_qftAmpR`**：
  `measProb n N (ψ3' n N a) k = Complex.normSq (qftAmpR (2^n / r) r (2^n) k)`；
* 推论：`measProb_ψ3'_eq_zero_of_not_dvd`（非峰值处质量为 `0`）、
  `measProb_ψ3'_eq_of_dvd`（峰值处质量为 `A/Q`）、
  `sum_measProb_ψ3'_eq`（质量总和为 `1`，与 `measProb_sum_one'` 一致）。

## 关键说明（依赖条件与范围）

* **本模块的桥依赖理想条件 `r ∣ Q`（`Q = 2^n`）**。此时每个非空纤维恰含
  `A = Q/r` 个点、共有 `r` 个非空纤维，振幅质量精确集中在 `r` 个峰值上。
  一般情形（`r ∤ Q`）由 `QC.QFTPeakGeneral` 的峰值窗口分析处理（其结论是
  条件形式、常数标度）；本模块**不声称**一般情形的精确等式。
* 归一化常数核对：`ψ3'(k,j) = qftCoeff·hMat n 0 0·∑_{x: a^x=j} ω^{kx}`，
  其中 `‖qftCoeff n‖² = ‖hMat n 0 0‖² = 1/Q`（`normSq_qftCoeff`、
  `normSq_hMat_zero_zero`），故
  `measProb = (1/Q²)·∑_j ‖∑_{x∈fiber j} ω^{kx}‖² = (1/Q²)·r·‖qftInner‖²`；
  而 `‖qftAmpR A r Q k‖² = (1/(A·Q))·‖qftInner‖²`，由 `A·r = Q` 得两者相等。
  这与 `QC.QFTPeak` 的振幅归一化（`1/√(A·Q)`）完全一致。

## 公理审计

全部证明完整：无 `sorry`/`admit`/自造公理、未使用 `native_decide`；
文末 `#print axioms` 显示主定理只依赖标准公理（`propext`、`Classical.choice`、
`Quot.sound`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace QC
namespace AmpBridge

open scoped BigOperators
open QC.CircuitEnd QC.QFTPeak

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ## 0. 基本定义：纤维、像集、纤维相位和、QFT 内层和 -/

/-- 纤维：满足 `x < Q` 且 `a^x = j` 的指数 `x` 的集合。 -/
def fiber (a : (ZMod N)ˣ) (Q : ℕ) (j : ZMod N) : Finset ℕ :=
  (Finset.range Q).filter (fun x => ((a ^ x : (ZMod N)ˣ) : ZMod N) = j)

/-- `a` 的前 `r` 个幂构成的像集 `{a^m | m < r}`。 -/
def imageSet (a : (ZMod N)ˣ) (r : ℕ) : Finset (ZMod N) :=
  (Finset.range r).image (fun m => ((a ^ m : (ZMod N)ˣ) : ZMod N))

/-- 纤维上的相位和 `∑_{x ∈ fiber j} ω_Q^{k·x}`（`ψ3'` 在固定 `j` 处的内层和）。 -/
def fiberSum (a : (ZMod N)ˣ) (Q : ℕ) (k : ℕ) (j : ZMod N) : ℂ :=
  ∑ x ∈ fiber a Q j, omegaQ Q ^ (k * x)

/-- `qftAmpR` 的内层和 `∑_{t<A} ω_Q^{t·r·k}`（去掉归一化系数 `1/√(A·Q)`）。 -/
def qftInner (A r Q k : ℕ) : ℂ :=
  ∑ t ∈ Finset.range A, omegaQ Q ^ (t * (r * k))

/-- 纤维的成员刻画。 -/
theorem mem_fiber {a : (ZMod N)ˣ} {Q : ℕ} {j : ZMod N} {x : ℕ} :
    x ∈ fiber a Q j ↔ x < Q ∧ ((a ^ x : (ZMod N)ˣ) : ZMod N) = j := by
  unfold fiber
  rw [Finset.mem_filter, Finset.mem_range]

/-- 像集的成员刻画。 -/
theorem mem_imageSet {a : (ZMod N)ˣ} {r : ℕ} {j : ZMod N} :
    j ∈ imageSet a r ↔ ∃ m, m < r ∧ ((a ^ m : (ZMod N)ˣ) : ZMod N) = j := by
  unfold imageSet
  rw [Finset.mem_image]
  exact ⟨fun ⟨m, hm, h⟩ => ⟨m, Finset.mem_range.mp hm, h⟩,
    fun ⟨m, hm, h⟩ => ⟨m, Finset.mem_range.mpr hm, h⟩⟩

/-! ## 第 1 级：幂相等的判定与纤维的等差数列结构 -/

/-- **第 1 级**：单位群中的幂相等当且仅当指数模阶同余。 -/
theorem pow_eq_iff_modEq (a : (ZMod N)ˣ) (x y : ℕ) :
    ((a ^ x : (ZMod N)ˣ) : ZMod N) = ((a ^ y : (ZMod N)ˣ) : ZMod N)
      ↔ x ≡ y [MOD orderOf a] := by
  rw [← Units.ext_iff]
  exact pow_eq_pow_iff_modEq

/-- **第 1 级（纤维 = 等差数列）**：设 `r = orderOf a`，`r ∣ Q`，`x₀ < r` 且
`a^{x₀} = j`，则纤维恰为等差数列 `{x₀ + t·r | t < Q/r}`。 -/
theorem fiber_eq_arith (a : (ZMod N)ˣ) {Q : ℕ} (hQ : orderOf a ∣ Q)
    {j : ZMod N} {x₀ : ℕ} (hx₀ : x₀ < orderOf a)
    (hj : ((a ^ x₀ : (ZMod N)ˣ) : ZMod N) = j) :
    fiber a Q j = (Finset.range (Q / orderOf a)).image (fun t => x₀ + t * orderOf a) := by
  classical
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hQA : Q / orderOf a * orderOf a = Q := Nat.div_mul_cancel hQ
  ext x
  rw [mem_fiber, Finset.mem_image]
  constructor
  · rintro ⟨hxQ, hxj⟩
    have hmod : x ≡ x₀ [MOD orderOf a] :=
      (pow_eq_iff_modEq a x x₀).mp (hxj.trans hj.symm)
    have hxmod : x % orderOf a = x₀ := by
      rw [hmod, Nat.mod_eq_of_lt hx₀]
    have hxeq : x = x₀ + x / orderOf a * orderOf a := by
      have h1 := Nat.div_add_mod x (orderOf a)
      rw [hxmod] at h1
      calc x = orderOf a * (x / orderOf a) + x₀ := h1.symm
        _ = x₀ + x / orderOf a * orderOf a := by ring
    have ht : x / orderOf a < Q / orderOf a := by
      have hle : x / orderOf a * orderOf a ≤ x :=
        calc x / orderOf a * orderOf a ≤ x₀ + x / orderOf a * orderOf a :=
              Nat.le_add_left _ _
          _ = x := hxeq.symm
      have hlt : x / orderOf a * orderOf a < Q / orderOf a * orderOf a := by
        rw [hQA]
        exact lt_of_le_of_lt hle hxQ
      exact Nat.lt_of_mul_lt_mul_right hlt
    exact ⟨x / orderOf a, Finset.mem_range.mpr ht, hxeq.symm⟩
  · rintro ⟨t, ht, hx⟩
    rw [Finset.mem_range] at ht
    rw [← hx]
    constructor
    · have h1 : x₀ + t * orderOf a < (t + 1) * orderOf a := by
        have h2 : x₀ + t * orderOf a < orderOf a + t * orderOf a :=
          add_lt_add_of_lt_of_le hx₀ (le_refl (t * orderOf a))
        calc x₀ + t * orderOf a < orderOf a + t * orderOf a := h2
          _ = (t + 1) * orderOf a := by ring
      have h3 : (t + 1) * orderOf a ≤ Q / orderOf a * orderOf a :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht)
      calc x₀ + t * orderOf a < (t + 1) * orderOf a := h1
        _ ≤ Q / orderOf a * orderOf a := h3
        _ = Q := hQA
    · have hstep : ((a ^ (t * orderOf a) : (ZMod N)ˣ)) = 1 := by
        rw [Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      have hpow : ((a ^ (x₀ + t * orderOf a) : (ZMod N)ˣ) : ZMod N)
          = ((a ^ x₀ : (ZMod N)ˣ) : ZMod N) := by
        rw [pow_add, hstep, mul_one]
      rw [hpow, hj]

/-! ## 第 2 级：纤维上的相位和与 `qftInner` -/

/-- **第 2 级（纤维求和）**：纤维上的相位和等于相位因子乘以内层和
`∑_{t<A} ω_Q^{t·r·k}`（其中 `A = Q / orderOf a`）。 -/
theorem fiber_sum_eq (a : (ZMod N)ˣ) {Q k : ℕ} (hQ : orderOf a ∣ Q)
    {j : ZMod N} {x₀ : ℕ} (hx₀ : x₀ < orderOf a)
    (hj : ((a ^ x₀ : (ZMod N)ˣ) : ZMod N) = j) :
    fiberSum a Q k j
      = omegaQ Q ^ (k * x₀) * qftInner (Q / orderOf a) (orderOf a) Q k := by
  classical
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hS : fiberSum a Q k j
      = ∑ t ∈ Finset.range (Q / orderOf a),
          omegaQ Q ^ (k * (x₀ + t * orderOf a)) := by
    rw [fiberSum, fiber_eq_arith a hQ hx₀ hj]
    refine Finset.sum_image ?_
    intro x _ y _ hxy
    have h2 : x * orderOf a = y * orderOf a := Nat.add_left_cancel hxy
    exact Nat.eq_of_mul_eq_mul_right hrpos h2
  calc fiberSum a Q k j
      = ∑ t ∈ Finset.range (Q / orderOf a),
          omegaQ Q ^ (k * (x₀ + t * orderOf a)) := hS
    _ = ∑ t ∈ Finset.range (Q / orderOf a),
          omegaQ Q ^ (k * x₀) * omegaQ Q ^ (t * (orderOf a * k)) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [show k * (x₀ + t * orderOf a) = k * x₀ + t * (orderOf a * k) from by ring,
          pow_add]
    _ = omegaQ Q ^ (k * x₀) * ∑ t ∈ Finset.range (Q / orderOf a),
          omegaQ Q ^ (t * (orderOf a * k)) := by
        rw [Finset.mul_sum]
    _ = omegaQ Q ^ (k * x₀) * qftInner (Q / orderOf a) (orderOf a) Q k := rfl

/-- **第 2 级（模与代表元无关）**：纤维相位和的模平方与纤维中代表元 `x₀`
的选择无关，等于 `‖qftInner (Q/r) r Q k‖²`。 -/
theorem fiber_sum_norm_eq (a : (ZMod N)ˣ) {Q k : ℕ} (hQ : orderOf a ∣ Q)
    {j : ZMod N} {x₀ : ℕ} (hx₀ : x₀ < orderOf a)
    (hj : ((a ^ x₀ : (ZMod N)ˣ) : ZMod N) = j) :
    Complex.normSq (fiberSum a Q k j)
      = Complex.normSq (qftInner (Q / orderOf a) (orderOf a) Q k) := by
  rw [fiber_sum_eq a hQ hx₀ hj, Complex.normSq_mul]
  have h1 : Complex.normSq (omegaQ Q ^ (k * x₀)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_pow, norm_omegaQ, one_pow]
    norm_num
  rw [h1, one_mul]

/-! ## 第 3 级：纤维数 = 阶 `r` -/

/-- 像集 `{a^m | m < r}` 中 `m ↦ a^m` 是单射（`r = orderOf a`）。 -/
theorem imageSet_injOn (a : (ZMod N)ˣ) :
    Set.InjOn (fun m => ((a ^ m : (ZMod N)ˣ) : ZMod N))
      ↑(Finset.range (orderOf a)) := by
  intro x hx y hy hxy
  rw [Finset.mem_coe, Finset.mem_range] at hx hy
  exact (pow_eq_iff_modEq a x y).mp hxy |>.eq_of_lt_of_lt hx hy

/-- 像集的基数恰为阶 `r`。 -/
theorem card_imageSet (a : (ZMod N)ˣ) :
    (imageSet a (orderOf a)).card = orderOf a := by
  unfold imageSet
  rw [Finset.card_image_of_injOn (imageSet_injOn a), Finset.card_range]

/-- 纤维中的元素给出像集中的元素（`a^x = j` 且 `x % r < r`）。 -/
theorem mem_imageSet_of_fiber_mem (a : (ZMod N)ˣ) {Q : ℕ} {j : ZMod N} {x : ℕ}
    (hx : x ∈ fiber a Q j) : j ∈ imageSet a (orderOf a) := by
  rw [mem_fiber] at hx
  rw [mem_imageSet]
  refine ⟨x % orderOf a, Nat.mod_lt x (orderOf_pos a), ?_⟩
  have hmod : x % orderOf a ≡ x [MOD orderOf a] := Nat.mod_modEq x (orderOf a)
  rw [(pow_eq_iff_modEq a (x % orderOf a) x).mpr hmod]
  exact hx.2

/-- 不在像集中的 `j` 的纤维为空。 -/
theorem fiber_eq_empty_of_not_mem_imageSet (a : (ZMod N)ˣ) {Q : ℕ} {j : ZMod N}
    (hj : j ∉ imageSet a (orderOf a)) : fiber a Q j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx => hj (mem_imageSet_of_fiber_mem a hx)

/-- 纤维非空当且仅当 `j` 在像集中（`r ∣ Q`、`Q > 0`）。 -/
theorem fiber_nonempty_iff (a : (ZMod N)ˣ) {Q : ℕ} (hQ : orderOf a ∣ Q)
    (hQpos : 0 < Q) (j : ZMod N) :
    (fiber a Q j).Nonempty ↔ j ∈ imageSet a (orderOf a) := by
  constructor
  · rintro ⟨x, hx⟩
    exact mem_imageSet_of_fiber_mem a hx
  · rw [mem_imageSet]
    rintro ⟨m, hm, hmem⟩
    refine ⟨m, ?_⟩
    rw [mem_fiber]
    exact ⟨lt_of_lt_of_le hm (Nat.le_of_dvd hQpos hQ), hmem⟩

/-- **第 3 级（纤维数）**：在 `r ∣ Q` 的理想情形下，恰有 `r = orderOf a` 个非空纤维
（即 `a` 的像的大小等于阶）。 -/
theorem card_fibers (a : (ZMod N)ˣ) {Q : ℕ} (hQ : orderOf a ∣ Q) (hQpos : 0 < Q) :
    (Finset.univ.filter (fun j : ZMod N => (fiber a Q j).Nonempty)).card = orderOf a := by
  classical
  have hset : Finset.univ.filter (fun j : ZMod N => (fiber a Q j).Nonempty)
      = imageSet a (orderOf a) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [fiber_nonempty_iff a hQ hQpos]
  rw [hset, card_imageSet]

/-- 按像集重排求和：`∑_{j ∈ imageSet} f j = ∑_{m < r} f (a^m)`（对任意加法交换幺半群取值）。 -/
theorem sum_imageSet_eq {M : Type*} [AddCommMonoid M] (a : (ZMod N)ˣ) (f : ZMod N → M) :
    ∑ j ∈ imageSet a (orderOf a), f j
      = ∑ m ∈ Finset.range (orderOf a), f ((a ^ m : (ZMod N)ˣ) : ZMod N) := by
  unfold imageSet
  exact Finset.sum_image (imageSet_injOn a)

/-- 把 `Fin (2^n)` 上带指示函数的和化为纤维上的和（并换到 `omegaQ (2^n)`）。 -/
theorem sum_fin_ite_eq_fiberSum (n : ℕ) (a : (ZMod N)ˣ) (k : ℕ) (j : ZMod N) :
    (∑ x : Fin (2 ^ n), if ((a ^ x.val : (ZMod N)ˣ) : ZMod N) = j
        then QFT.omega n ^ (k * x.val) else 0)
      = fiberSum a (2 ^ n) k j := by
  rw [Fin.sum_univ_eq_sum_range
    (fun x => if ((a ^ x : (ZMod N)ˣ) : ZMod N) = j then QFT.omega n ^ (k * x) else 0)
    (2 ^ n)]
  rw [← Finset.sum_filter, ← omegaQ_two_pow]
  rfl

/-! ## 归一化常数：`‖qftCoeff n‖² = 1/Q`、`‖hMat n 0 0‖² = 1/Q` -/

/-- `QFT.qftCoeff n` 的模平方为 `1/2^n = 1/Q`。 -/
theorem normSq_qftCoeff (n : ℕ) :
    Complex.normSq (QFT.qftCoeff n) = (((2 ^ n : ℕ) : ℝ))⁻¹ := by
  unfold QFT.qftCoeff
  rw [Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by positivity)]

/-- `hMat` 在 `(0,0)` 处的递归展开：等于 `hMat n 0 0 · h`。 -/
theorem hMat_succ_zero_zero (n : ℕ) :
    ShorCircuit.hMat (n + 1) 0 0
      = ShorCircuit.hMat n 0 0 * Quantum.H (0 : Fin 2) 0 := by
  rw [hMat_succ_entry n 0 0]
  have h0e : ((finProdFinEquiv : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))).symm
      (0 : Fin (2 ^ (n + 1)))) = ((0 : Fin (2 ^ n)), (0 : Fin 2)) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    simp [finProdFinEquiv]
  rw [h0e]
  exact Matrix.kronecker_apply (ShorCircuit.hMat n) Quantum.H 0 0 0 0

/-- **Hadamard 张量幂的 `(0,0)` 元**：`‖hMat n 0 0‖² = 1/2^n = 1/Q`。 -/
theorem normSq_hMat_zero_zero (n : ℕ) :
    Complex.normSq (ShorCircuit.hMat n 0 0) = (((2 ^ n : ℕ) : ℝ))⁻¹ := by
  induction n with
  | zero => simp [ShorCircuit.hMat]
  | succ n ih =>
      rw [hMat_succ_zero_zero n, Complex.normSq_mul, ih]
      have hH : Quantum.H (0 : Fin 2) 0 = Quantum.h := rfl
      rw [hH, Quantum.normSq_h]
      have hpow : ((2 ^ (n + 1) : ℕ) : ℝ) = ((2 : ℝ) ^ n) * 2 := by push_cast; ring
      have hcast : (((2 ^ n : ℕ)) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
      rw [hcast, hpow, mul_inv]
      norm_num

/-- 前置因子 `qftCoeff·hMat n 0 0` 的模平方为 `(1/Q)²`。 -/
theorem normSq_qftCoeff_mul_hMat (n : ℕ) :
    Complex.normSq (QFT.qftCoeff n * ShorCircuit.hMat n 0 0)
      = (((2 ^ n : ℕ) : ℝ))⁻¹ * (((2 ^ n : ℕ) : ℝ))⁻¹ := by
  rw [Complex.normSq_mul, normSq_qftCoeff, normSq_hMat_zero_zero]

/-- `qftAmpR` 是归一化系数乘以内层和 `qftInner`（定义展开）。 -/
theorem qftAmpR_eq_coeff_mul_qftInner (A r Q k : ℕ) :
    qftAmpR A r Q k = ((normCoeff A Q : ℝ) : ℂ)⁻¹ * qftInner A r Q k := rfl

/-- **`qftAmpR` 的概率分解**：`‖qftAmpR A r Q k‖² = (A·Q)⁻¹ · ‖qftInner A r Q k‖²`。 -/
theorem normSq_qftAmpR (A r Q k : ℕ) :
    Complex.normSq (qftAmpR A r Q k)
      = (((A * Q : ℕ) : ℝ))⁻¹ * Complex.normSq (qftInner A r Q k) := by
  rw [qftAmpR_eq_coeff_mul_qftInner, Complex.normSq_mul]
  have h1 : Complex.normSq (((normCoeff A Q : ℝ) : ℂ)⁻¹) = (((A * Q : ℕ) : ℝ))⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, ← pow_two, normCoeff_sq]
  rw [h1]

/-! ## 第 4 级：主定理（振幅桥） -/

/-- **第 4 级（纤维质量求和）**：
`∑_j ‖fiberSum j‖² = r · ‖qftInner (Q/r) r Q k‖²`。

证明：不在像集上的 `j` 纤维为空（贡献 `0`），像集可重排为 `m < r`，
每个 `m` 处纤维相位和的模平方都等于 `‖qftInner (Q/r) r Q k‖²`（第 2 级），
共 `r` 项。 -/
theorem sum_fiber_normSq (a : (ZMod N)ˣ) {Q : ℕ} (hQ : orderOf a ∣ Q)
    (hQpos : 0 < Q) (k : ℕ) :
    (∑ j : ZMod N, Complex.normSq (fiberSum a Q k j))
      = (orderOf a : ℝ) * Complex.normSq (qftInner (Q / orderOf a) (orderOf a) Q k) := by
  classical
  have h1 : (∑ j : ZMod N, Complex.normSq (fiberSum a Q k j))
      = ∑ j ∈ imageSet a (orderOf a), Complex.normSq (fiberSum a Q k j) :=
    (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
      unfold fiberSum
      rw [fiber_eq_empty_of_not_mem_imageSet a hj]
      simp)).symm
  rw [h1, sum_imageSet_eq]
  have h3 : ∀ m ∈ Finset.range (orderOf a),
      Complex.normSq (fiberSum a Q k ((a ^ m : (ZMod N)ˣ) : ZMod N))
        = Complex.normSq (qftInner (Q / orderOf a) (orderOf a) Q k) := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact fiber_sum_norm_eq a hQ hm rfl
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **标度恒等式**（理想情形 `A·r = Q` 的核心代数）：
`(1/Q)² · r = 1/(A·Q)`，其中 `A = Q/r`。 -/
theorem final_scale (Q r : ℕ) (hQ : 0 < Q) (hr : 0 < r) (hdiv : r ∣ Q) (W : ℝ) :
    (Q : ℝ)⁻¹ * (Q : ℝ)⁻¹ * ((r : ℝ) * W)
      = (((Q / r) * Q : ℕ) : ℝ)⁻¹ * W := by
  have hrne : (r : ℝ) ≠ 0 := by positivity
  have hQne : (Q : ℝ) ≠ 0 := by positivity
  have hAcast : ((Q / r : ℕ) : ℝ) = (Q : ℝ) / (r : ℝ) := by
    rw [eq_div_iff hrne, ← Nat.cast_mul, Nat.div_mul_cancel hdiv]
  have hAQcast : (((Q / r) * Q : ℕ) : ℝ) = (Q : ℝ) * (Q : ℝ) / (r : ℝ) := by
    rw [Nat.cast_mul, hAcast]
    ring
  have hcoef : (Q : ℝ)⁻¹ * (Q : ℝ)⁻¹ * (r : ℝ)
      = (((Q / r) * Q : ℕ) : ℝ)⁻¹ := by
    rw [hAQcast]
    field_simp
  calc (Q : ℝ)⁻¹ * (Q : ℝ)⁻¹ * ((r : ℝ) * W)
      = ((Q : ℝ)⁻¹ * (Q : ℝ)⁻¹ * (r : ℝ)) * W := by ring
    _ = (((Q / r) * Q : ℕ) : ℝ)⁻¹ * W := by rw [hcoef]

/-- **第 4 级（主定理，振幅桥）**：在理想情形 `orderOf a ∣ 2^n` 下，电路 `ψ3'`
的测量边缘分布**精确等于**理想 QFT 振幅 `qftAmpR` 的质量：

`measProb n N (ψ3' n N a) k = ‖qftAmpR (2^n / r) r (2^n) k‖²`，`r = orderOf a`。

证明组装：
1. `ψ3'(k,j) = qftCoeff·hMat n 0 0 · fiberSum j`（`ψ3'_apply`）；
2. `measProb = ‖qftCoeff·hMat 0 0‖² · ∑_j ‖fiberSum j‖²`；
3. `∑_j ‖fiberSum j‖² = r · ‖qftInner (2^n/r) r (2^n) k‖²`（`sum_fiber_normSq`）；
4. `‖qftAmpR A r Q k‖² = (A·Q)⁻¹ · ‖qftInner A r Q k‖²`（`normSq_qftAmpR`）；
5. `‖qftCoeff·hMat 0 0‖² = (1/Q)²`，且 `A·r = Q`，故两边相等（`final_scale`）。 -/
theorem measProb_ψ3'_eq_qftAmpR (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hdiv : orderOf a ∣ 2 ^ n) (k : Fin (2 ^ n)) :
    measProb n N (ψ3' n N a) k
      = Complex.normSq (qftAmpR (2 ^ n / orderOf a) (orderOf a) (2 ^ n) k.val) := by
  classical
  have hQpos : 0 < 2 ^ n := by positivity
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hterm : ∀ j : ZMod N, ψ3' n N a (k, j)
      = (QFT.qftCoeff n * ShorCircuit.hMat n 0 0) * fiberSum a (2 ^ n) k.val j := by
    intro j
    rw [«ψ3'_apply», sum_fin_ite_eq_fiberSum n a k.val j]
  unfold measProb
  simp only [hterm, Complex.normSq_mul]
  rw [← Finset.mul_sum]
  rw [sum_fiber_normSq a hdiv hQpos k.val, normSq_qftCoeff, normSq_hMat_zero_zero,
    normSq_qftAmpR]
  exact final_scale (2 ^ n) (orderOf a) hQpos hrpos hdiv _

/-- **第 4 级推论（非峰值处质量为 `0`）**：若 `2^n ∤ r·k`（`r = orderOf a`），则
`measProb ψ3' k = 0`——理想情形下测量质量精确集中在 `r` 个峰值上。 -/
theorem measProb_ψ3'_eq_zero_of_not_dvd (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hdiv : orderOf a ∣ 2 ^ n) {k : Fin (2 ^ n)}
    (hk : ¬ 2 ^ n ∣ orderOf a * k.val) :
    measProb n N (ψ3' n N a) k = 0 := by
  have hQpos : 0 < 2 ^ n := by positivity
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hApos : 0 < 2 ^ n / orderOf a :=
    Nat.div_pos (Nat.le_of_dvd hQpos hdiv) hrpos
  have hAr : (2 ^ n / orderOf a) * orderOf a = 2 ^ n := Nat.div_mul_cancel hdiv
  rw [measProb_ψ3'_eq_qftAmpR n N a hdiv k,
    qftAmpR_eq_zero_of_not_dvd (2 ^ n / orderOf a) (orderOf a) (2 ^ n) k.val
      hApos hQpos hAr hk]
  simp

/-- **第 4 级推论（峰值处质量 = `A/Q`）**：若 `2^n ∣ r·k`（`r = orderOf a`），则
`measProb ψ3' k = (2^n/r)/2^n`，即每个峰值的质量为 `A/Q = 1/r`。 -/
theorem measProb_ψ3'_eq_of_dvd (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hdiv : orderOf a ∣ 2 ^ n) {k : Fin (2 ^ n)}
    (hk : 2 ^ n ∣ orderOf a * k.val) :
    measProb n N (ψ3' n N a) k
      = (((2 ^ n / orderOf a : ℕ)) : ℝ) / (((2 ^ n : ℕ)) : ℝ) := by
  have hQpos : 0 < 2 ^ n := by positivity
  have hrpos : 0 < orderOf a := orderOf_pos a
  have hApos : 0 < 2 ^ n / orderOf a :=
    Nat.div_pos (Nat.le_of_dvd hQpos hdiv) hrpos
  rw [measProb_ψ3'_eq_qftAmpR n N a hdiv k, Complex.normSq_eq_norm_sq]
  exact qftAmpR_prob_exact (2 ^ n / orderOf a) (orderOf a) (2 ^ n) k.val hApos hQpos hk

/-- **第 4 级推论（质量守恒一致性）**：理想振幅质量的模平方和在全部 `k` 上等于 `1`，
与电路测量分布 `measProb_sum_one'` 一致。 -/
theorem sum_measProb_ψ3'_eq (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (hdiv : orderOf a ∣ 2 ^ n) :
    (∑ k : Fin (2 ^ n),
        Complex.normSq (qftAmpR (2 ^ n / orderOf a) (orderOf a) (2 ^ n) k.val)) = 1 := by
  rw [← measProb_sum_one' n N a]
  exact Finset.sum_congr rfl fun k _ => (measProb_ψ3'_eq_qftAmpR n N a hdiv k).symm

end

end AmpBridge
end QC

/-! ## 公理审计（`#print axioms`） -/

/-! ### 第 1 级：幂相等的判定与纤维的等差数列结构 -/
#print axioms QC.AmpBridge.pow_eq_iff_modEq
#print axioms QC.AmpBridge.fiber_eq_arith
#print axioms QC.AmpBridge.mem_fiber
#print axioms QC.AmpBridge.mem_imageSet

/-! ### 第 2 级：纤维上的相位和与 `qftInner` -/
#print axioms QC.AmpBridge.fiber_sum_eq
#print axioms QC.AmpBridge.fiber_sum_norm_eq

/-! ### 第 3 级：纤维数 = 阶 `r` -/
#print axioms QC.AmpBridge.card_fibers
#print axioms QC.AmpBridge.card_imageSet
#print axioms QC.AmpBridge.fiber_nonempty_iff
#print axioms QC.AmpBridge.sum_imageSet_eq

/-! ### 归一化常数与 `qftAmpR` 分解 -/
#print axioms QC.AmpBridge.normSq_qftCoeff
#print axioms QC.AmpBridge.normSq_hMat_zero_zero
#print axioms QC.AmpBridge.normSq_qftCoeff_mul_hMat
#print axioms QC.AmpBridge.normSq_qftAmpR
#print axioms QC.AmpBridge.sum_fiber_normSq
#print axioms QC.AmpBridge.final_scale

/-! ### 第 4 级：主定理（振幅桥）与推论 -/
#print axioms QC.AmpBridge.measProb_ψ3'_eq_qftAmpR
#print axioms QC.AmpBridge.measProb_ψ3'_eq_zero_of_not_dvd
#print axioms QC.AmpBridge.measProb_ψ3'_eq_of_dvd
#print axioms QC.AmpBridge.sum_measProb_ψ3'_eq
