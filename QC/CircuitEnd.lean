/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorCircuit
import QC.ShorWindow
import QC.ShorOrder2
import QC.Shor
import QC.ShorHalf

/-!
# Shor 求阶电路的端到端组装：初态 → H → 模幂 → QFT → 测量 → 窗口 → 恢复 → 因子

本模块把 `QC.ShorCircuit`（矩阵层电路与酉性）、`QC.QFT`、`QC.Modexp`、
`QC.ShorBridge`（连分数误差窗口 `cfWindow`）、`QC.ShorWindow`（QFT 峰值质量）
与 `QC.ShorOrder2`（从偶数阶到非平凡因子）组装成一条机检定理链。

## 机检内容（分级）

**第 1 级（态演化与归一化）**
* `Joint n N = Fin (2^n) × ZMod N`：联合空间；
* `ψ0`（题目指定初态 `|0,0⟩`）、`ψ1 = (H^{⊗n} ⊗ 1)ψ0`、`ψ2 = P_{jointModexp} ψ1`、
  `ψ3 = (QFT ⊗ 1)ψ2`；
* `normSq_sum_ψ0/ψ1/ψ2/ψ3`：每步模平方和为 `1`（酉性保持范数，
  `normSq_sum_mulVec_of_unitary`）。

**第 2 级（测量分布）**
* `measProb n N ψ k = ∑ j, ‖ψ (k,j)‖²`：控制寄存器的边缘分布；
* `measProb_nonneg`、**`measProb_sum_one`**：`ψ3` 的测量分布总和为 `1`。

**第 3 级（窗口 → 恢复 → 因子）**
* `windowMass n N ψ r = ∑_{k∈cfWindow (2^n) r} measProb`：可恢复窗口上的总 Born 质量
  （真实单次测量落入窗口的概率），满足 `windowMass_nonneg`、`windowMass_ψ3_le_one`；
* `windowChoice`：以窗口为验证集的一次选择模型 `Shor.ShorOneChoice`，
  `successProb_windowChoice`：`Shor.successProb windowChoice = |窗口|/2^n`；
* **`window_success_ge`**：`window_success_ge` 把 `measProb`（真实 Born 分布）与
  `Shor.successProb`（均匀一次选择模型）对接——其最强真形式需要显式假设
  `UniformWindow`（窗口内 `measProb = 2^{-n}`），见下文"如实说明"；
* `window_recoverable`：窗口内每个测量值都可经连分数恢复出分母为 `r` 的收敛项；
* **`end_to_end_conditional`**：给定 (i) 峰值质量桥 `hconc : p ≤ ∑_{k∈窗口} measProb`
  （QFT 振幅分析的接口）、(ii) 好样本 `a`（偶数阶且 `a^{r/2} ≠ ±1`），得
  `N` 的非平凡真因子 + 窗口成功概率 `≥ p` + 逐点可恢复性；
  `end_to_end_conditional_good`（好样本用 `ShorOrder2.GoodSample` 打包）、
  `good_sample_fraction_ge_half`（好样本比例 `≥ 1/2`，再导出
  `QC.ShorHalf.half_good_unconditional`）；
* `end_to_end_conditional_ψ3`：题目指定 `ψ3` 的特化。

**第 4 级（文档与如实说明）** —— 见下。

## 关键如实说明

**(A) 题目指定的初态 `|0,0⟩` 使模幂步骤退化。** 本仓库的模幂置换是乘法
`(x, y) ↦ (x, y · a^x)`（`ShorCircuit.jointModexp`），它保持 `y = 0` 不动。因此
在 `ψ0 = |0,0⟩` 下模幂是恒等（**`ψ2_eq_ψ1`**），整个电路的输出塌缩到 `|0,0⟩`：
QFT 后**必然**测得 `k = 0`（**`measProb_ψ3_literal`**，`ψ3_apply` 给出精确形式），
而对 `r ≥ 2` 有 `0 ∉ cfWindow`（**`zero_not_mem_cfWindow`**），故窗口质量恒为 `0`
（**`windowMass_ψ3_literal_eq_zero`**）。于是任务的峰值质量桥 (i) 在 `|0,0⟩` 初态下
**不可满足**：对 `r ≥ 2`，`(2/π²)(φ(r)/r) > 0` 而窗口质量为 `0`
（**`literal_peak_bridge_false`**）。这机检了 `end_to_end_conditional` 的假设
在该初态下是空假设——**电路结构没有问题，是初态选择问题**。

**(B) 物理上正确的初态是 `|0,1⟩`（工作寄存器为 `1`）**，因为 `y = 1` 经
`y ↦ y·a^x` 才给出 `a^x`。附注 B 机检了正确的 Shor 态：
* `ψ1'_apply`：`H` 后为 `hMat n x 0 ⊗ |1⟩`；
* **`ψ2'_apply`**：模幂后 `ψ2'(x,y) = [y = a^x] · hMat n x 0`，
  即模幂纠缠态 `∑_x hMat n x 0 · |x⟩|a^x⟩`（振幅为 `hMat` 的常值第 `0` 列，
  见 `hMat_col_zero_const`；物理上即 `∑_x c · |x⟩|a^x⟩`）；
* **`ψ3'_apply`**：QFT 后 `ψ3'(k,j) = qftCoeff·hMat n 0 0·∑_{x : a^x = j} ω^{kx}`；
* 归一化 `normSq_sum_ψ0'/ψ1'/ψ2'/ψ3'`、`measProb_sum_one'`、
  `windowMass_ψ3'_le_one`、**`end_to_end_clean`**（正确初态下的端到端条件定理）。

**(C) `Shor.successProb` 与真实 Born 成功概率是两个不同的量。**
`Shor.successProb S = |S.good| / 2^n` 是**均匀测量模型**下的成功概率
（见 `QC.Shor.shor_is_one_choice`），而真实电路 `ψ3` 的窗口成功概率是 Born 质量
`windowMass`。任务书中"`Shor.successProb S = ∑_{k∈cfWindow} measProb`"**不是**
普遍成立的等式：它要求窗口内边缘分布均匀。最强真形式是 `window_success_ge`
（以 `UniformWindow` 为显式假设）；`literal_uniformWindow_false` 机检了该假设在
`|0,0⟩` 初态下不成立，真实分布是 `k = 0` 处的 δ 分布。

**(D) 唯一未机检的部分是 (i) 的振幅分析桥。** 已机检的是"电路 → 测量 → 窗口 →
恢复 → 因子"整条**结构链**（第 1–3 级、附注 A/B）。仍作为显式假设 `hconc` 的是
**解析部分**：把 `ψ3'` 的测量边缘分布与 `QC.QFTPeak.qftAmpR` 的质量对应起来
（即 `measProb (ψ3') k = Complex.normSq (qftAmpR (2^n/r) r (2^n) k)`，在 `r ∣ 2^n`
的理想情形），从而可用 `QC.ShorWindow.mass_cfWindow_ge_phi_div_scaled`
得到 `hconc`。这需要"模幂轨道纤维"的计数/重排（`x ↦ a^x` 的纤维化为
`φ(r)` 个类、每类大小 `2^n/r`），属于解析估计，不是电路结构部分；
本模块**不声称**已证明它。

## 公理审计

所有证明完整：没有占位证明、没有自造公理、没有使用 native 决策过程；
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
namespace CircuitEnd

open scoped Matrix Kronecker BigOperators

noncomputable section

/-- 联合空间：控制寄存器 `Fin (2^n)` × 工作寄存器 `ZMod N`。 -/
abbrev Joint (n N : ℕ) [NeZero N] : Type := Fin (2 ^ n) × ZMod N

variable {N : ℕ} [NeZero N]

/-! ## 第 1 级：态演化（初态 → H → 模幂 → QFT） -/

/-- 初态 `|0, 0⟩`（题目指定：控制寄存器 `0`，工作寄存器 `0`）。 -/
def ψ0 (n : ℕ) (N : ℕ) [NeZero N] : Joint n N → ℂ :=
  fun p => if p.1 = 0 ∧ p.2 = 0 then (1 : ℂ) else 0

/-- 第 1 步（Hadamard）：`(H^{⊗n} ⊗ 1) |0,0⟩`。 -/
def ψ1 (n : ℕ) (N : ℕ) [NeZero N] : Joint n N → ℂ :=
  ((ShorCircuit.hMat n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) *ᵥ ψ0 n N)

/-- 第 2 步（模幂置换）：`P_{jointModexp a n} (ψ1)`。 -/
def ψ2 (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : Joint n N → ℂ :=
  ((Perm.permMatrix (ShorCircuit.jointModexp a n)) *ᵥ ψ1 n N)

/-- 第 3 步（QFT）：`(QFT ⊗ 1) (ψ2)`。 -/
def ψ3 (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : Joint n N → ℂ :=
  ((QFT.qftMatrix n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) *ᵥ ψ2 n N a)

/-! ### 模平方和归一化 -/

/-- 酉矩阵作用保持模平方和：归一化态经酉演化后仍归一化。 -/
theorem normSq_sum_mulVec_of_unitary {m : Type} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : star U * U = 1) {ψ : m → ℂ}
    (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    ∑ i, Complex.normSq ((U *ᵥ ψ) i) = 1 := by
  have h := ShorCircuit.unitary_preserves_dotProduct hU ψ
  rw [ShorCircuit.dotProduct_star_self_eq_sum_normSq,
    ShorCircuit.dotProduct_star_self_eq_sum_normSq, hψ] at h
  exact Complex.ofReal_injective (by simpa using h)

/-- **第 1 级**：初态 `ψ0` 归一化（`∑ ‖ψ0 i‖² = 1`）。 -/
theorem normSq_sum_ψ0 (n : ℕ) (N : ℕ) [NeZero N] :
    ∑ p : Joint n N, Complex.normSq (ψ0 n N p) = 1 := by
  classical
  rw [Finset.sum_eq_single ((0, 0) : Joint n N)]
  · simp [ψ0]
  · intro b _ hb
    have hne : ¬ (b.1 = 0 ∧ b.2 = 0) := fun h => hb (Prod.ext h.1 h.2)
    simp [ψ0, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **第 1 级**：`ψ1 = (H^{⊗n} ⊗ 1) ψ0` 归一化。 -/
theorem normSq_sum_ψ1 (n : ℕ) (N : ℕ) [NeZero N] :
    ∑ p : Joint n N, Complex.normSq (ψ1 n N p) = 1 := by
  unfold ψ1
  exact normSq_sum_mulVec_of_unitary (ShorCircuit.hJoint_unitary (N := N) n)
    (normSq_sum_ψ0 n N)

/-- **第 1 级**：`ψ2 = P_{jointModexp} ψ1` 归一化（置换是双射）。 -/
theorem normSq_sum_ψ2 (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ∑ p : Joint n N, Complex.normSq (ψ2 n N a p) = 1 := by
  unfold ψ2
  exact normSq_sum_mulVec_of_unitary
    (ShorCircuit.jointModexp_unitary a n) (normSq_sum_ψ1 n N)

/-- **第 1 级**：`ψ3 = (QFT ⊗ 1) ψ2` 归一化。 -/
theorem normSq_sum_ψ3 (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ∑ p : Joint n N, Complex.normSq (ψ3 n N a p) = 1 := by
  unfold ψ3
  exact normSq_sum_mulVec_of_unitary
    (ShorCircuit.qftJoint_unitary (N := N) n) (normSq_sum_ψ2 n N a)

/-! ## 第 2 级：测量分布（按控制寄存器的边缘概率） -/

/-- 测量分布：控制寄存器结果为 `k` 的概率（对工作寄存器取边缘）。 -/
def measProb (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) (k : Fin (2 ^ n)) : ℝ :=
  ∑ j : ZMod N, Complex.normSq (ψ (k, j))

/-- **第 2 级**：边缘概率非负。 -/
theorem measProb_nonneg (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ)
    (k : Fin (2 ^ n)) : 0 ≤ measProb n N ψ k :=
  Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

/-- **第 2 级**：`ψ3` 的测量分布总和为 `1`（Born 规则 + 第 1 级归一化）。 -/
theorem measProb_sum_one (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ∑ k : Fin (2 ^ n), measProb n N (ψ3 n N a) k = 1 := by
  unfold measProb
  rw [← Fintype.sum_prod_type (fun p : Joint n N => Complex.normSq (ψ3 n N a p))]
  exact normSq_sum_ψ3 n N a

/-! ## 第 3 级：窗口 → 恢复 → 因子

`ShorBridge.cfWindow Q r` 是连分数误差窗口（测量值 `k` 与某个互素分数 `s/r`
相差 `< 1/(2r²)`）。本节把它与测量分布 `measProb` 对接：

* `measProbNat`：把 `measProb` 延拓到 `ℕ`（便于对 `Finset ℕ` 求和）；
* `windowMass`：**可恢复窗口上的总 Born 质量**，即"一次真实测量落在窗口内"的概率；
* `windowChoice`：把窗口当作一次选择模型 `Shor.ShorOneChoice` 的验证集；
* `successProb_windowChoice`：该一次选择模型的成功概率 `= |窗口| / 2^n`；
* `window_success_ge`：把 `measProb` 与 `Shor.successProb` 对接的**最强真命题**——
  一次选择模型的成功概率按定义是**均匀模型** `|good|/2^n`，它与窗口上的 Born 质量
  相等**当且仅当**窗口内的边缘分布均匀（显式假设 `UniformWindow`，见下）；
* `end_to_end_conditional`：给定 (i) 峰值质量桥 `hconc`、(ii) 好样本、(iii) 恢复与因子，
  得非平凡因子 + 窗口成功概率下界。

### 关于"一次选择模型"与"真实 Born 概率"的关系（如实说明）

`Shor.successProb S = |S.good| / 2^n` 是**均匀测量模型**下的成功概率
（见 `QC.Shor.shor_is_one_choice`）；而真实电路 `ψ3` 的测量分布由 Born 规则给出，
窗口成功概率是 `windowMass = ∑_{k∈cfWindow} measProb ψ3 k`。两者一般**不相等**：
`window_success_ge` 因此以显式假设 `UniformWindow`（窗口内 `measProb = 2^{-n}`）
为条件。真实链（工作寄存器初态取 `|1⟩`，见文件末的 `ψ3'`）中窗口质量集中在 QFT 峰值上，
远大于 `2^{-n}`，故 `UniformWindow` 不成立；本模块把真实 Born 概率意义下的结论
（`windowMass`）与均匀一次选择模型意义下的计数结论分别机检，并如实标注二者的区别。
-/

/-- 连续下标版 Born 边缘概率：`k ≥ 2^n` 时取 `0`（把 `measProb` 延拓到 `ℕ`）。 -/
def measProbNat (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) (k : ℕ) : ℝ :=
  if h : k < 2 ^ n then measProb n N ψ ⟨k, h⟩ else 0

/-- `k < 2^n` 时 `measProbNat` 就是 `measProb`。 -/
theorem measProbNat_of_lt (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) {k : ℕ}
    (h : k < 2 ^ n) : measProbNat n N ψ k = measProb n N ψ ⟨k, h⟩ :=
  dif_pos h

/-- **可恢复窗口上的总 Born 质量**：一次真实测量落在窗口 `cfWindow (2^n) r` 内的概率。 -/
def windowMass (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) (r : ℕ) : ℝ :=
  ∑ k ∈ ShorBridge.cfWindow (2 ^ n) r, measProbNat n N ψ k

/-- 窗口成员都小于 `2^n`（窗口是 `range (2^n)` 的滤子）。 -/
theorem mem_cfWindow_lt {Q r k : ℕ} (hk : k ∈ ShorBridge.cfWindow Q r) : k < Q := by
  rw [ShorBridge.cfWindow] at hk
  exact Finset.mem_range.mp (Finset.mem_filter.mp hk).1

/-- **第 3 级**：连续下标版边缘概率非负。 -/
theorem measProbNat_nonneg (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) (k : ℕ) :
    0 ≤ measProbNat n N ψ k := by
  unfold measProbNat
  split
  · exact measProb_nonneg n N ψ _
  · exact le_refl 0

/-- **第 3 级**：窗口质量非负。 -/
theorem windowMass_nonneg (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) (r : ℕ) :
    0 ≤ windowMass n N ψ r :=
  Finset.sum_nonneg fun k _ => measProbNat_nonneg n N ψ k

/-- 把 `[0, 2^n)` 上的连续求和化为 `Fin (2^n)` 上的求和。 -/
theorem sum_range_measProbNat (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) :
    ∑ k ∈ Finset.range (2 ^ n), measProbNat n N ψ k = ∑ k : Fin (2 ^ n), measProb n N ψ k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => measProbNat n N ψ k) (2 ^ n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measProbNat_of_lt n N ψ i.isLt]

/-- **第 3 级**：`ψ3` 的窗口质量不超过 `1`（窗口是一个事件）。 -/
theorem windowMass_ψ3_le_one (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (r : ℕ) :
    windowMass n N (ψ3 n N a) r ≤ 1 := by
  have hsub : ShorBridge.cfWindow (2 ^ n) r ⊆ Finset.range (2 ^ n) :=
    fun k hk => Finset.mem_range.mpr (mem_cfWindow_lt hk)
  have hle : windowMass n N (ψ3 n N a) r
      ≤ ∑ k ∈ Finset.range (2 ^ n), measProbNat n N (ψ3 n N a) k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => measProbNat_nonneg n N (ψ3 n N a) k
  rw [sum_range_measProbNat, measProb_sum_one n N a] at hle
  exact hle

/-- 窗口质量等于按窗口事件指示函数加权（`Fin (2^n)` 形式）的 Born 质量之和。 -/
theorem windowMass_eq_sum_fin (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) (r : ℕ) :
    windowMass n N ψ r
      = ∑ k : Fin (2 ^ n),
          if (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r then measProb n N ψ k else 0 := by
  classical
  have hW : ShorBridge.cfWindow (2 ^ n) r
      = (Finset.range (2 ^ n)).filter (fun k => k ∈ ShorBridge.cfWindow (2 ^ n) r) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk => ⟨mem_cfWindow_lt hk, hk⟩, fun h => h.2⟩
  have h1 : windowMass n N ψ r
      = ∑ k ∈ Finset.range (2 ^ n),
          if k ∈ ShorBridge.cfWindow (2 ^ n) r then measProbNat n N ψ k else 0 := by
    rw [windowMass]
    conv_lhs => rw [hW]
    rw [Finset.sum_filter]
  have h2 : ∑ k : Fin (2 ^ n),
        (if (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r then measProb n N ψ k else 0)
      = ∑ k ∈ Finset.range (2 ^ n),
          if k ∈ ShorBridge.cfWindow (2 ^ n) r then measProbNat n N ψ k else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k : ℕ => if k ∈ ShorBridge.cfWindow (2 ^ n) r then measProbNat n N ψ k else 0)
      (2 ^ n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r
    · rw [if_pos hk, if_pos hk, measProbNat_of_lt n N ψ k.isLt]
    · rw [if_neg hk, if_neg hk]
  rw [h1, ← h2]

/-! ### 一次选择模型：把窗口当作验证集 -/

/-- 窗口作为 `Fin (2^n)` 上的判定函数（可判定）。 -/
noncomputable def windowGood (n r : ℕ) : Fin (2 ^ n) → Bool :=
  fun k => by classical exact decide ((k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r)

/-- `windowGood` 为真当且仅当测量值落在可恢复窗口内。 -/
theorem windowGood_eq_true (n r : ℕ) (k : Fin (2 ^ n)) :
    windowGood n r k = true ↔ (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r := by
  classical
  unfold windowGood
  exact decide_eq_true_iff

/-- 一次选择模型：验证集取连分数可恢复窗口 `cfWindow (2^n) r`。 -/
noncomputable def windowChoice (n r : ℕ) : Shor.ShorOneChoice n :=
  ⟨windowGood n r⟩

/-- **第 3 级**：窗口验证集的一次选择模型成功概率 `= |窗口| / 2^n`（均匀模型）。 -/
theorem successProb_windowChoice (n r : ℕ) :
    Shor.successProb (windowChoice n r)
      = (((ShorBridge.cfWindow (2 ^ n) r).card : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  classical
  have hcard : Quantum.successCount n (windowChoice n r).good
      = (ShorBridge.cfWindow (2 ^ n) r).card := by
    have hf : (Finset.univ.filter
          (fun k : Fin (2 ^ n) => (windowChoice n r).good k = true))
        = Finset.univ.filter
          (fun k : Fin (2 ^ n) => (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r) := by
      apply Finset.filter_congr
      intro k _
      exact windowGood_eq_true n r k
    have himg : (Finset.univ.filter
          (fun k : Fin (2 ^ n) => (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r)).image Fin.val
        = ShorBridge.cfWindow (2 ^ n) r := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
        rw [← hkx]
        exact (Finset.mem_filter.mp hk).2
      · intro hx
        refine Finset.mem_image.mpr ⟨⟨x, mem_cfWindow_lt hx⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hx⟩
    unfold Quantum.successCount
    rw [hf]
    exact Eq.trans (Finset.card_image_of_injective _ Fin.val_injective).symm
      (by rw [himg])
  unfold Shor.successProb
  rw [hcard]

/-- 把 `m / 2^n` 写成 `m * (1/2)^n`。 -/
theorem natCast_div_two_pow_eq_mul (m n : ℕ) :
    (m : ℝ) / (2 : ℝ) ^ n = (m : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [div_eq_mul_inv, ← inv_pow]
  norm_num

/-- **第 3 级**：一次选择模型的成功概率也等于 `|窗口| · 2^{-n}`。 -/
theorem successProb_windowChoice_eq_card_mul (n r : ℕ) :
    Shor.successProb (windowChoice n r)
      = (((ShorBridge.cfWindow (2 ^ n) r).card : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [successProb_windowChoice, natCast_div_two_pow_eq_mul]

/-- **均匀窗口接口**：窗口内每个测量结果的 Born 概率都恰为 `2^{-n}`。

这是把 `measProb`（真实 Born 分布）与 `Shor.successProb`（均匀一次选择模型）
对接所需的**额外假设**：`Shor.successProb` 按定义就是均匀模型的 `|good|/2^n`，
只有当窗口内边缘分布均匀时，两种"成功概率"才相等。真实 Shor 电路不满足此假设
（QFT 峰值质量远大于 `2^{-n}`），见文件末的说明。 -/
def UniformWindow (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ) (r : ℕ) : Prop :=
  ∀ k : Fin (2 ^ n), (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r →
    measProb n N ψ k = (1 / 2 : ℝ) ^ n

/-- **第 3 级**：均匀窗口接口下，窗口 Born 质量 `= |窗口| · 2^{-n}`。 -/
theorem windowMass_eq_card_mul_of_uniform (n : ℕ) (N : ℕ) [NeZero N] (ψ : Joint n N → ℂ)
    (r : ℕ) (huni : UniformWindow n N ψ r) :
    windowMass n N ψ r
      = (((ShorBridge.cfWindow (2 ^ n) r).card : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n := by
  classical
  have h1 : ∑ k ∈ ShorBridge.cfWindow (2 ^ n) r, measProbNat n N ψ k
      = ∑ k ∈ ShorBridge.cfWindow (2 ^ n) r, (1 / 2 : ℝ) ^ n := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [measProbNat_of_lt n N ψ (mem_cfWindow_lt hk)]
    exact huni ⟨k, mem_cfWindow_lt hk⟩ hk
  rw [windowMass, h1, Finset.sum_const, nsmul_eq_mul]

/-- **第 3 级（窗口成功概率，一次选择模型）**：把测量分布 `measProb` 与
`Shor.successProb` 对接的最强真命题。

若窗口内的边缘分布均匀（`UniformWindow`，即 `measProb = 2^{-n}`），
则窗口上的 Born 质量恰等于一次选择模型 `windowChoice` 的成功概率；
于是只要 `p ≤ ∑_{k∈窗口} measProb`，就有 `p ≤ Shor.successProb (windowChoice n r)`。

（不加 `UniformWindow` 时该结论不成立：`Shor.successProb` 是均匀模型的计数
`|窗口|/2^n`，与真实 Born 质量是两个不同的量；见 `QC.Shor` 与文件末的说明。） -/
theorem window_success_ge {n N r : ℕ} [NeZero N] (a : (ZMod N)ˣ) {p : ℝ}
    (huni : UniformWindow n N (ψ3 n N a) r)
    (h : p ≤ windowMass n N (ψ3 n N a) r) :
    p ≤ Shor.successProb (windowChoice n r) := by
  rw [windowMass_eq_card_mul_of_uniform (n := n) (N := N) (ψ := ψ3 n N a) (r := r) huni] at h
  rwa [successProb_windowChoice_eq_card_mul]

/-! ### 窗口 → 恢复 -/

/-- **第 3 级（窗口 → 恢复）**：窗口中的每个测量值都能经连分数恢复出分母为 `r`
的收敛项（`ShorBridge.recover_of_mem_cfWindow` 在 `Q = 2^n` 的特化）。 -/
theorem window_recoverable (n r k : ℕ) (hk : k ∈ ShorBridge.cfWindow (2 ^ n) r) :
    ∃ s : ℕ, s < r ∧ Nat.Coprime s r ∧ ∃ m : ℕ,
      ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
        ((s : ℚ) / (r : ℚ)).den = r :=
  ShorBridge.recover_of_mem_cfWindow hk

/-- **第 3 级（窗口 → 恢复，测量值版本）**：`Fin (2^n)` 中的测量值若落在窗口内，
则连分数后处理恢复出分母为 `r` 的收敛项。 -/
theorem window_recoverable_fin (n r : ℕ) (k : Fin (2 ^ n))
    (hk : (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r) :
    ∃ s : ℕ, s < r ∧ Nat.Coprime s r ∧ ∃ m : ℕ,
      ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
        ((s : ℚ) / (r : ℚ)).den = r :=
  window_recoverable n r k hk

/-! ### 端到端条件定理 -/

/-- **第 3 级（端到端，条件形式）**：Shor 求阶电路的成功链。

给定
* (ii) **好样本**：`a` 的阶 `r` 为偶数且 `a^(r/2) ≠ ±1`
  （随机 `a` 满足此条件的概率至少 `1/2`，见 `QC.ShorHalf.half_good_unconditional`）；
* (i) **峰值质量桥**：可恢复窗口上的 Born 质量 `windowMass n N ψ r`（即"一次真实测量
  落在窗口内"的概率）至少为 `p`——这是 QFT 振幅分析给出的接口
  （理想情形 `r ∣ 2^n` 下可由 `QC.ShorWindow.mass_cfWindow_ge_phi_div_scaled`
  与振幅桥给出；见文件末说明）；

则
1. `N` 有非平凡真因子（`ShorOrder2.factor_from_even_order`，不影响概率部分）；
2. 一次运行的窗口成功概率 `≥ p`；
3. 窗口内**每个**测量结果都能经连分数恢复出分母为 `r` 的收敛项
   （`ShorBridge.recover_of_mem_cfWindow`）。 -/
theorem end_to_end_conditional {n N : ℕ} [NeZero N] (hN : 1 < N) (a : (ZMod N)ˣ)
    (ψ : Joint n N → ℂ) {r : ℕ} (hr : r = orderOf a) (he : Even r)
    (hne1 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ 1)
    (hne2 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ -1)
    {p : ℝ} (hconc : p ≤ windowMass n N ψ r) :
    (∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N) ∧
      p ≤ windowMass n N ψ r ∧
      (∀ k : ℕ, k ∈ ShorBridge.cfWindow (2 ^ n) r →
        ∃ s : ℕ, s < r ∧ Nat.Coprime s r ∧ ∃ m : ℕ,
          ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (r : ℚ)).den = r) := by
  refine ⟨?_, hconc, fun k hk => window_recoverable n r k hk⟩
  exact ShorOrder2.factor_from_even_order hN a hr he hne1 hne2

/-- **第 3 级（端到端，`GoodSample` 形式）**：把 (ii) 好样本打包为
`ShorOrder2.GoodSample`；成功概率的接口 (i) 仍显式给出。 -/
theorem end_to_end_conditional_good {n N : ℕ} [NeZero N] (hN : 1 < N) (a : (ZMod N)ˣ)
    (ψ : Joint n N → ℂ) (hgood : ShorOrder2.GoodSample a)
    {p : ℝ} (hconc : p ≤ windowMass n N ψ (orderOf a)) :
    (∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N) ∧
      p ≤ windowMass n N ψ (orderOf a) ∧
      (∀ k : ℕ, k ∈ ShorBridge.cfWindow (2 ^ n) (orderOf a) →
        ∃ s : ℕ, s < orderOf a ∧ Nat.Coprime s (orderOf a) ∧ ∃ m : ℕ,
          ((s : ℚ) / (orderOf a : ℚ))
            = ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (orderOf a : ℚ)).den = orderOf a) := by
  obtain ⟨he, hne1, hne2⟩ := hgood
  exact end_to_end_conditional hN a ψ rfl he hne1 hne2 hconc

/-- **第 3 级**：好样本至少占一半（`QC.ShorHalf.half_good_unconditional` 的再导出）。

即随机取 `a : (ZMod (p*q))ˣ` 时 `GoodSample` 的比例 `≥ 1/2`，这是端到端定理中
"好样本" (ii) 的无条件部分。 -/
theorem good_sample_fraction_ge_half {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hp2 : 2 < p) (hq2 : 2 < q) [NeZero (p * q)] :
    (Nat.card {a : (ZMod (p * q))ˣ // ShorOrder2.GoodSample a} : ℚ) /
        (Nat.card ((ZMod (p * q))ˣ) : ℚ) ≥ 1 / 2 :=
  ShorHalf.half_good_unconditional hp hq hpq hp2 hq2

/-! ## 附注 A：题目指定初态 `|0,0⟩` 下电路的精确行为

题目指定的初态 `ψ0 = |0,0⟩` 的第二寄存器是 `0`。但本仓库的模幂置换是**乘法**
`(x, y) ↦ (x, y · a^x)`（`ShorCircuit.jointModexp`），它保持 `y = 0` 不动。
因此该初态下模幂步骤是**恒等**（`ψ2_eq_ψ1`），整个电路的输出塌缩到 `|0,0⟩`：
一次真实测量**总是**得到 `k = 0`（`measProb_ψ3_literal`），而对 `r ≥ 2` 有
`0 ∉ cfWindow`（`zero_not_mem_cfWindow`），所以窗口成功概率为 `0`
（`windowMass_ψ3_literal_eq_zero`）。

这机检了"任务的峰值质量桥 (i) 在 `|0,0⟩` 初态下不可满足"
（`literal_peak_bridge_false`）：对 `r ≥ 2`，`(2/π²)·(φ(r)/r) > 0` 而
`∑_{k∈cfWindow} measProb = 0`，故 `end_to_end_conditional` 的概率结论在该初态下是
**空假设**。物理上正确的初态应取工作寄存器 `|1⟩`（见附注 B）：因为 `y = 1` 经
`y ↦ y·a^x` 才给出 `a^x`，这正是标准 Shor 模幂电路的作用。
-/

/-- `hMat` 的递归矩阵元：`hMat (n+1) i j` 等于 `hMat n` 与 `H` 的 Kronecker 积在
`finProdFinEquiv` 逆像处的矩阵元。 -/
theorem hMat_succ_entry (n : ℕ) (i j : Fin (2 ^ (n + 1))) :
    ShorCircuit.hMat (n + 1) i j
      = (ShorCircuit.hMat n ⊗ₖ Quantum.H)
          ((finProdFinEquiv : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))).symm i)
          ((finProdFinEquiv : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))).symm j) :=
  rfl

/-- `hMat n` 的第 `0` 列是常值列。 -/
theorem hMat_col_zero_const (n : ℕ) (x : Fin (2 ^ n)) :
    ShorCircuit.hMat n x 0 = ShorCircuit.hMat n 0 0 := by
  induction n with
  | zero =>
      have hx : x = 0 := Fin.ext (by have := x.isLt; omega)
      rw [hx]
  | succ n ih =>
      rw [hMat_succ_entry n x 0, hMat_succ_entry n 0 0]
      have h0e : ((finProdFinEquiv : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))).symm
          (0 : Fin (2 ^ (n + 1)))) = ((0 : Fin (2 ^ n)), (0 : Fin 2)) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [finProdFinEquiv]
      rw [h0e]
      set q : Fin (2 ^ n) × Fin 2 :=
        (finProdFinEquiv : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ (n + 1))).symm x with hq
      obtain ⟨a, b⟩ := q
      simp only [Matrix.kronecker_apply]
      have hH : ∀ b : Fin 2, Quantum.H b 0 = Quantum.H 0 0 := by
        intro b
        fin_cases b <;> rfl
      rw [ih a, hH b]

/-- **附注 A**：`ψ1` 的显式形式：第二寄存器为 `0` 时振幅为 `hMat n x 0`，否则为 `0`。 -/
theorem ψ1_apply (n : ℕ) (N : ℕ) [NeZero N] (x : Fin (2 ^ n)) (y : ZMod N) :
    ψ1 n N (x, y) = if y = 0 then ShorCircuit.hMat n x 0 else 0 := by
  simp only [ψ1, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((0, 0) : Joint n N)]
  · simp [ψ0, Matrix.kronecker_apply, Matrix.one_apply]
  · intro p _ hp
    have hψ0 : ψ0 n N p = 0 := by
      simp only [ψ0]
      rw [if_neg]
      exact fun h => hp (Prod.ext h.1 h.2)
    rw [hψ0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ ((0, 0) : Joint n N)) h

/-- **附注 A**：模幂置换保持第一分量。 -/
theorem jointModexp_fst (a : (ZMod N)ˣ) (n : ℕ) (p : Joint n N) :
    (ShorCircuit.jointModexp a n p).1 = p.1 := by
  obtain ⟨x, y⟩ := p
  rw [ShorCircuit.jointModexp_apply]

/-- **附注 A**：模幂置换的逆保持第一分量。 -/
theorem jointModexp_symm_fst (a : (ZMod N)ˣ) (n : ℕ) (p : Joint n N) :
    ((ShorCircuit.jointModexp a n).symm p).1 = p.1 := by
  have h : ShorCircuit.jointModexp a n ((ShorCircuit.jointModexp a n).symm p) = p :=
    Equiv.apply_symm_apply _ p
  calc ((ShorCircuit.jointModexp a n).symm p).1
      = (ShorCircuit.jointModexp a n ((ShorCircuit.jointModexp a n).symm p)).1 :=
        (jointModexp_fst a n ((ShorCircuit.jointModexp a n).symm p)).symm
    _ = p.1 := by rw [h]

/-- **附注 A**：模幂置换的逆的第二分量为 `0` 当且仅当原第二分量为 `0`
（因为模幂保持 `y = 0` 不动）。 -/
theorem jointModexp_symm_snd_eq_zero (a : (ZMod N)ˣ) (n : ℕ)
    (x : Fin (2 ^ n)) (y : ZMod N) :
    ((ShorCircuit.jointModexp a n).symm (x, y)).2 = 0 ↔ y = 0 := by
  constructor
  · intro h
    have hsm : ShorCircuit.jointModexp a n ((ShorCircuit.jointModexp a n).symm (x, y))
        = (x, y) := Equiv.apply_symm_apply _ _
    have hy : ((ShorCircuit.jointModexp a n).symm (x, y)).2
          * (((a ^ ((ShorCircuit.jointModexp a n).symm (x, y)).1.val) : (ZMod N)ˣ) : ZMod N)
        = y := by
      have := congrArg Prod.snd hsm
      rw [ShorCircuit.jointModexp_apply] at this
      exact this
    rw [h] at hy
    simpa using hy.symm
  · intro h
    subst h
    have hfix : ShorCircuit.jointModexp a n (x, (0 : ZMod N)) = (x, 0) := by
      rw [ShorCircuit.jointModexp_apply]
      simp
    have hcongr := congrArg (ShorCircuit.jointModexp a n).symm hfix
    rw [Equiv.symm_apply_apply] at hcongr
    rw [← hcongr]

/-- **附注 A**：`|0,0⟩` 初态下模幂步骤是恒等：`ψ2 = ψ1`。 -/
theorem ψ2_eq_ψ1 (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ψ2 n N a = ψ1 n N := by
  funext p
  obtain ⟨x, y⟩ := p
  rw [ψ2, Perm.permMatrix_mulVec]
  change ψ1 n N ((ShorCircuit.jointModexp a n).symm (x, y)) = ψ1 n N (x, y)
  rw [ψ1_apply, ψ1_apply]
  have hcond : ((ShorCircuit.jointModexp a n).symm (x, y)).2 = 0 ↔ y = 0 :=
    jointModexp_symm_snd_eq_zero a n x y
  by_cases hy : y = 0
  · rw [if_pos (hcond.mpr hy), if_pos hy, jointModexp_symm_fst]
  · rw [if_neg (fun h => hy (hcond.mp h)), if_neg hy]

/-- Kronecker 积 `A ⊗ 1` 作用于 `m × n` 上的态：对第二分量取对应分量。 -/
theorem mulVec_kronecker_one_apply {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℂ) (v : m × n → ℂ) (i : m) (j : n) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ v) (i, j) = ∑ a, A i a * v (a, j) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
    simp
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **附注 A**：单位根上的几何和 `∑_{x<2^n} ω^{k·x} = if k = 0 then 2^n else 0`。 -/
theorem qft_omega_geom_sum (n : ℕ) (k : Fin (2 ^ n)) :
    ∑ x : Fin (2 ^ n), QFT.omega n ^ (k.val * x.val)
      = if k = 0 then ((2 ^ n : ℕ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    simp
  · rw [if_neg hk]
    have hx1 : QFT.omega n ^ k.val ≠ 1 :=
      (QFT.omega_isPrimitiveRoot n).pow_ne_one_of_pos_of_lt
        (by
          have : k.val ≠ 0 := fun h => hk (Fin.ext h)
          omega) k.isLt
    have hxN : (QFT.omega n ^ k.val) ^ (2 ^ n) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, QFT.omega_pow_card n, one_pow]
    have h := QFT.sum_pow_fin_eq_zero (2 ^ n) hx1 hxN
    simpa only [pow_mul] using h

/-- 常值系数与单位根几何和的乘积：`∑_x (c·ω^{kx})·d = c·d·∑_x ω^{kx}`。 -/
theorem qftCoeff_sum_omega (n : ℕ) (k : Fin (2 ^ n)) (c d : ℂ) :
    ∑ x : Fin (2 ^ n), c * QFT.omega n ^ (k.val * x.val) * d
      = c * d * ∑ x : Fin (2 ^ n), QFT.omega n ^ (k.val * x.val) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **附注 A**：`ψ3` 的显式形式（`|0,0⟩` 初态）。 -/
theorem ψ3_apply (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) (j : ZMod N) :
    ψ3 n N a (k, j)
      = if j = 0 then QFT.qftCoeff n * ShorCircuit.hMat n 0 0 *
          (∑ x : Fin (2 ^ n), QFT.omega n ^ (k.val * x.val)) else 0 := by
  have hψ2 : ∀ x : Fin (2 ^ n),
      ψ2 n N a (x, j) = if j = 0 then ShorCircuit.hMat n x 0 else 0 := by
    intro x
    rw [ψ2_eq_ψ1, ψ1_apply]
  rw [ψ3, mulVec_kronecker_one_apply]
  by_cases hj : j = 0
  · rw [if_pos hj]
    have hsum : (∑ x : Fin (2 ^ n), QFT.qftMatrix n k x * ψ2 n N a (x, j))
        = ∑ x : Fin (2 ^ n), QFT.qftMatrix n k x * ShorCircuit.hMat n x 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hψ2 x, if_pos hj]
    rw [hsum]
    simp only [QFT.qftMatrix]
    have hcol : (∑ x : Fin (2 ^ n),
          QFT.qftCoeff n * QFT.omega n ^ (k.val * x.val) * ShorCircuit.hMat n x 0)
        = ∑ x : Fin (2 ^ n),
          QFT.qftCoeff n * QFT.omega n ^ (k.val * x.val) * ShorCircuit.hMat n 0 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hMat_col_zero_const n x]
    rw [hcol, qftCoeff_sum_omega]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro x _
    rw [hψ2 x, if_neg hj, mul_zero]

/-- **附注 A**：`|0,0⟩` 初态下 `ψ3` 只在 `(k,j) = (0,0)` 处非零。 -/
theorem ψ3_eq_zero_of_ne (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) (j : ZMod N) (h : k ≠ 0 ∨ j ≠ 0) :
    ψ3 n N a (k, j) = 0 := by
  rw [ψ3_apply]
  rcases h with hk | hj
  · rw [qft_omega_geom_sum, if_neg hk]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
  · rw [if_neg hj]

/-- **附注 A**：`|0,0⟩` 初态下 QFT 后测量**总是**得到 `k = 0`
（`measProb = if k = 0 then 1 else 0`）。 -/
theorem measProb_ψ3_literal (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) :
    measProb n N (ψ3 n N a) k = if k = 0 then 1 else 0 := by
  have hzero : ∀ k' : Fin (2 ^ n), k' ≠ 0 → measProb n N (ψ3 n N a) k' = 0 := by
    intro k' hk'
    unfold measProb
    apply Finset.sum_eq_zero
    intro j _
    rw [ψ3_eq_zero_of_ne n N a k' j (Or.inl hk')]
    simp
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    have hsum : ∑ k' : Fin (2 ^ n), measProb n N (ψ3 n N a) k'
        = measProb n N (ψ3 n N a) 0 :=
      Finset.sum_eq_single 0 (fun b _ hb => hzero b hb)
        (fun h => absurd (Finset.mem_univ _) h)
    have h := measProb_sum_one n N a
    rw [hsum] at h
    exact h
  · rw [if_neg hk]
    exact hzero k hk

/-- **附注 A**：`r ≥ 2` 时 `0 ∉ cfWindow Q r`（`0` 只可能与既约分数 `s/r` 在
`r = 1` 时相容）。 -/
theorem zero_not_mem_cfWindow {Q r : ℕ} (hQ : 0 < Q) (hr : 2 ≤ r) :
    0 ∉ ShorBridge.cfWindow Q r := by
  intro h
  rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range] at h
  obtain ⟨-, s, hsr, hcop, herr⟩ := h
  have hr0 : 0 < r := by omega
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  have hval : |((0 : ℕ) : ℝ) / (Q : ℝ) - (s : ℝ) / (r : ℝ)| = (s : ℝ) / (r : ℝ) := by
    rw [Nat.cast_zero, zero_div, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg s) hr'.le)]
  rw [hval] at herr
  have hs0 : s = 0 := by
    by_contra hsne
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hsne
    have hle : (1 : ℝ) / (r : ℝ) ≤ (s : ℝ) / (r : ℝ) :=
      div_le_div_of_nonneg_right hs1 hr'.le
    have hlt : (1 : ℝ) / (r : ℝ) < 1 / (2 * (r : ℝ) ^ 2) := lt_of_le_of_lt hle herr
    have hpos : (0 : ℝ) < 2 * (r : ℝ) ^ 2 := by positivity
    have h2 := mul_lt_mul_of_pos_right hlt hpos
    have e1 : (1 / (r : ℝ)) * (2 * (r : ℝ) ^ 2) = 2 * (r : ℝ) := by
      field_simp
    have e2 : (1 / (2 * (r : ℝ) ^ 2)) * (2 * (r : ℝ) ^ 2) = 1 := by
      field_simp
    rw [e1, e2] at h2
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  subst hs0
  rw [Nat.coprime_zero_left] at hcop
  omega

/-- **附注 A**：`|0,0⟩` 初态下窗口质量恒为 `0`（当 `0 ∉ cfWindow` 时）。 -/
theorem windowMass_ψ3_literal_eq_zero (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    {r : ℕ} (h0 : 0 ∉ ShorBridge.cfWindow (2 ^ n) r) :
    windowMass n N (ψ3 n N a) r = 0 := by
  rw [windowMass]
  apply Finset.sum_eq_zero
  intro k hk
  rw [measProbNat_of_lt n N (ψ3 n N a) (mem_cfWindow_lt hk)]
  rw [measProb_ψ3_literal]
  have hk0 : k ≠ 0 := fun h => h0 (h ▸ hk)
  have hfin : (⟨k, mem_cfWindow_lt hk⟩ : Fin (2 ^ n)) ≠ 0 :=
    fun h => hk0 (congrArg Fin.val h)
  rw [if_neg hfin]

/-- **附注 A（关键如实结论）**：题目指定初态 `|0,0⟩` 下，若 `r ≥ 2`，则峰值质量桥
`hconc : (2/π²)·(φ(r)/r) ≤ ∑_{k∈cfWindow} measProb ψ3 k` **不可能成立**：
窗口质量为 `0`，而 `(2/π²)·(φ(r)/r) > 0`。

因此 `end_to_end_conditional` 的概率结论在 `|0,0⟩` 初态下是空假设；
必须改用工作寄存器初态 `|1⟩`（附注 B）。 -/
theorem literal_peak_bridge_false (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    {r : ℕ} (hr : 2 ≤ r) :
    ¬ (2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ))
        ≤ windowMass n N (ψ3 n N a) r) := by
  have h0 : 0 ∉ ShorBridge.cfWindow (2 ^ n) r :=
    zero_not_mem_cfWindow (by positivity) hr
  rw [windowMass_ψ3_literal_eq_zero n N a h0]
  intro h
  have hpos : 0 < 2 / Real.pi ^ 2 * ((r.totient : ℝ) / (r : ℝ)) := by
    have hπ : 0 < Real.pi := Real.pi_pos
    have hr0 : 0 < r := by omega
    have hφ : 0 < (r.totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr hr0)
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    positivity
  linarith

/-- **附注 A**：`|0,0⟩` 初态下"均匀窗口"接口 `UniformWindow` 对 `r = 1` 不成立
（`0 ∈ cfWindow`，而 `measProb 0 = 1 ≠ 2^{-n}`，`n ≥ 1`）。

这机检了 `window_success_ge` 中显式假设 `UniformWindow` 的**必要性**：
真实电路的测量分布不是均匀的，`Shor.successProb`（均匀模型计数）与 Born 质量
是两个不同的量。 -/
theorem literal_uniformWindow_false (n : ℕ) (hn : 1 ≤ n) (N : ℕ) [NeZero N]
    (a : (ZMod N)ˣ) : ¬ UniformWindow n N (ψ3 n N a) 1 := by
  intro huni
  have hmem : (0 : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) 1 := by
    rw [ShorBridge.cfWindow, Finset.mem_filter, Finset.mem_range]
    refine ⟨by positivity, 0, by norm_num, ?_, ?_⟩
    · exact (Nat.coprime_zero_left 1).mpr rfl
    · norm_num
  have h := huni (0 : Fin (2 ^ n)) hmem
  rw [measProb_ψ3_literal, if_pos rfl] at h
  -- h : 1 = (1/2)^n
  have h2n : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) hn
  have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ 1)⁻¹ := inv_anti₀ (by norm_num) h2n
  have hcast : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← inv_pow]
    norm_num
  rw [hcast] at h
  norm_num at hinv
  linarith

/-! ## 附注 B：正确初态 `|0,1⟩`（工作寄存器为 `1`）下的电路

本仓库模幂置换是乘法 `(x, y) ↦ (x, y · a^x)`，它把 `y = 1` 送到 `a^x`。
故物理上正确的初态是 `ψ0' = |0,1⟩`。下面机检它给出标准 Shor 态：

* `ψ1'_apply`：`H` 后为 `(hMat n x 0) ⊗ |1⟩`；
* `ψ2'_apply`：**模幂后**为 `∑_x hMat n x 0 · |x⟩|a^x⟩`，即
  `ψ2'(x,y) = [y = a^x] · hMat n x 0`；
* `ψ3'_apply`：**QFT 后**为
  `ψ3'(k,j) = qftCoeff·hMat n 0 0·∑_{x : a^x = j} ω^{kx}`。

这正是 QFT 峰值分析（`QC.QFTPeak.qftAmpR`）所处理的振幅形式；
把对 `j` 的边缘化（`measProb`）与 `qftAmpR` 的质量对应起来是**解析部分**
（"振幅桥"），本模块未机检，故第 3 级的 `end_to_end_conditional` 把它的推论
——窗口峰值质量下界 `hconc`——作为显式假设。这一步是**解析**的，不是电路结构部分：
电路本身（态演化、酉性、测量、窗口、恢复、因子）已全部机检。
-/

/-- **附注 B**：正确初态 `|0,1⟩`。 -/
def ψ0' (n : ℕ) (N : ℕ) [NeZero N] : Joint n N → ℂ :=
  fun p => if p.1 = 0 ∧ p.2 = 1 then (1 : ℂ) else 0

/-- **附注 B**：`(H^{⊗n} ⊗ 1) |0,1⟩`。 -/
def ψ1' (n : ℕ) (N : ℕ) [NeZero N] : Joint n N → ℂ :=
  ((ShorCircuit.hMat n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) *ᵥ ψ0' n N)

/-- **附注 B**：`P_{jointModexp} ψ1'`（标准 Shor 的模幂纠缠态）。 -/
def ψ2' (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : Joint n N → ℂ :=
  ((Perm.permMatrix (ShorCircuit.jointModexp a n)) *ᵥ ψ1' n N)

/-- **附注 B**：`(QFT ⊗ 1) ψ2'`。 -/
def ψ3' (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) : Joint n N → ℂ :=
  ((QFT.qftMatrix n ⊗ₖ (1 : Matrix (ZMod N) (ZMod N) ℂ)) *ᵥ ψ2' n N a)

/-- **附注 B**：`ψ0'` 归一化。 -/
theorem normSq_sum_ψ0' (n : ℕ) (N : ℕ) [NeZero N] :
    ∑ p : Joint n N, Complex.normSq (ψ0' n N p) = 1 := by
  classical
  rw [Finset.sum_eq_single ((0, (1 : ZMod N)) : Joint n N)]
  · simp [ψ0']
  · intro b _ hb
    have hne : ¬ (b.1 = 0 ∧ b.2 = 1) := fun h => hb (Prod.ext h.1 h.2)
    simp [ψ0', hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **附注 B**：`ψ1'` 归一化。 -/
theorem normSq_sum_ψ1' (n : ℕ) (N : ℕ) [NeZero N] :
    ∑ p : Joint n N, Complex.normSq (ψ1' n N p) = 1 := by
  unfold ψ1'
  exact normSq_sum_mulVec_of_unitary (ShorCircuit.hJoint_unitary (N := N) n)
    (normSq_sum_ψ0' n N)

/-- **附注 B**：`ψ2'` 归一化。 -/
theorem normSq_sum_ψ2' (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ∑ p : Joint n N, Complex.normSq (ψ2' n N a p) = 1 := by
  unfold ψ2'
  exact normSq_sum_mulVec_of_unitary
    (ShorCircuit.jointModexp_unitary a n) (normSq_sum_ψ1' n N)

/-- **附注 B**：`ψ3'` 归一化。 -/
theorem normSq_sum_ψ3' (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ∑ p : Joint n N, Complex.normSq (ψ3' n N a p) = 1 := by
  unfold ψ3'
  exact normSq_sum_mulVec_of_unitary
    (ShorCircuit.qftJoint_unitary (N := N) n) (normSq_sum_ψ2' n N a)

/-- **附注 B**：`ψ1'` 的显式形式：第二寄存器为 `1` 时振幅为 `hMat n x 0`，否则为 `0`。 -/
theorem ψ1'_apply (n : ℕ) (N : ℕ) [NeZero N] (x : Fin (2 ^ n)) (y : ZMod N) :
    ψ1' n N (x, y) = if y = 1 then ShorCircuit.hMat n x 0 else 0 := by
  simp only [ψ1', Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((0, (1 : ZMod N)) : Joint n N)]
  · simp [ψ0', Matrix.kronecker_apply, Matrix.one_apply]
  · intro p _ hp
    have hψ0 : ψ0' n N p = 0 := by
      simp only [ψ0']
      rw [if_neg]
      exact fun h => hp (Prod.ext h.1 h.2)
    rw [hψ0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ ((0, (1 : ZMod N)) : Joint n N)) h

/-- **附注 B**：模幂置换的逆的显式公式
`(x, y) ↦ (x, y · (a^x)⁻¹)`。 -/
theorem jointModexp_symm_apply (a : (ZMod N)ˣ) (n : ℕ) (x : Fin (2 ^ n)) (y : ZMod N) :
    (ShorCircuit.jointModexp a n).symm (x, y)
      = (x, y * (((a ^ x.val)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
  rw [Equiv.symm_apply_eq]
  rw [ShorCircuit.jointModexp_apply]
  refine Prod.ext rfl ?_
  rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- **附注 B**：`ZMod N` 中的消去律：`y · u⁻¹ = 1 ↔ y = u`（`u` 是单位）。 -/
theorem mul_unitsInv_eq_one_iff (u : (ZMod N)ˣ) (y : ZMod N) :
    y * ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 ↔ y = (u : ZMod N) := by
  constructor
  · intro h
    have h2 := congrArg (fun z => z * (u : ZMod N)) h
    rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
      one_mul] at h2
    exact h2
  · intro h
    rw [h, ← Units.val_mul]
    simp

/-- **附注 B（核心）**：模幂后的标准 Shor 态：
`ψ2'(x,y) = [y = a^x] · hMat n x 0`。 -/
theorem ψ2'_apply (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (x : Fin (2 ^ n)) (y : ZMod N) :
    ψ2' n N a (x, y)
      = if y = ((a ^ x.val : (ZMod N)ˣ) : ZMod N) then ShorCircuit.hMat n x 0 else 0 := by
  rw [ψ2', Perm.permMatrix_mulVec]
  change ψ1' n N ((ShorCircuit.jointModexp a n).symm (x, y))
    = (if y = ((a ^ x.val : (ZMod N)ˣ) : ZMod N) then ShorCircuit.hMat n x 0 else 0)
  rw [jointModexp_symm_apply, ψ1'_apply]
  have hcond : y * (((a ^ x.val)⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 ↔
      y = ((a ^ x.val : (ZMod N)ˣ) : ZMod N) :=
    mul_unitsInv_eq_one_iff (a ^ x.val) y
  by_cases h : y = ((a ^ x.val : (ZMod N)ˣ) : ZMod N)
  · rw [if_pos h, if_pos (hcond.mpr h)]
  · rw [if_neg h, if_neg (fun hc => h (hcond.mp hc))]

/-- **附注 B（核心）**：QFT 后的振幅：
`ψ3'(k,j) = qftCoeff·hMat n 0 0·∑_{x : a^x = j} ω^{k·x}`。 -/
theorem ψ3'_apply (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ)
    (k : Fin (2 ^ n)) (j : ZMod N) :
    ψ3' n N a (k, j)
      = QFT.qftCoeff n * ShorCircuit.hMat n 0 0 *
          (∑ x : Fin (2 ^ n),
            if ((a ^ x.val : (ZMod N)ˣ) : ZMod N) = j
            then QFT.omega n ^ (k.val * x.val) else 0) := by
  have hψ2 : ∀ x : Fin (2 ^ n),
      ψ2' n N a (x, j)
        = if j = ((a ^ x.val : (ZMod N)ˣ) : ZMod N) then ShorCircuit.hMat n x 0 else 0 := by
    intro x
    rw [ψ2'_apply]
  rw [ψ3', mulVec_kronecker_one_apply]
  have hstep : (∑ x : Fin (2 ^ n), QFT.qftMatrix n k x * ψ2' n N a (x, j))
      = ∑ x : Fin (2 ^ n), QFT.qftCoeff n * ShorCircuit.hMat n 0 0 *
          (if ((a ^ x.val : (ZMod N)ˣ) : ZMod N) = j
            then QFT.omega n ^ (k.val * x.val) else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hψ2 x, QFT.qftMatrix, hMat_col_zero_const n x]
    by_cases h : j = ((a ^ x.val : (ZMod N)ˣ) : ZMod N)
    · rw [if_pos h, if_pos h.symm]
      ring
    · rw [if_neg h, if_neg (fun hc => h hc.symm)]
      ring
  rw [hstep, Finset.mul_sum]

/-- **附注 B**：`ψ3'` 的测量分布总和为 `1`。 -/
theorem measProb_sum_one' (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) :
    ∑ k : Fin (2 ^ n), measProb n N (ψ3' n N a) k = 1 := by
  unfold measProb
  rw [← Fintype.sum_prod_type (fun p : Joint n N => Complex.normSq (ψ3' n N a p))]
  exact normSq_sum_ψ3' n N a

/-- **附注 B**：`ψ3'` 的窗口质量不超过 `1`（窗口是一个事件）。 -/
theorem windowMass_ψ3'_le_one (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (r : ℕ) :
    windowMass n N (ψ3' n N a) r ≤ 1 := by
  have hsub : ShorBridge.cfWindow (2 ^ n) r ⊆ Finset.range (2 ^ n) :=
    fun k hk => Finset.mem_range.mpr (mem_cfWindow_lt hk)
  have hle : windowMass n N (ψ3' n N a) r
      ≤ ∑ k ∈ Finset.range (2 ^ n), measProbNat n N (ψ3' n N a) k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => measProbNat_nonneg n N (ψ3' n N a) k
  rw [sum_range_measProbNat, measProb_sum_one' n N a] at hle
  exact hle

/-- **附注 B**：`ψ3'` 的窗口 Born 质量（真实单次测量落在可恢复窗口内的概率）。 -/
theorem windowMass_ψ3'_eq_sum_fin (n : ℕ) (N : ℕ) [NeZero N] (a : (ZMod N)ˣ) (r : ℕ) :
    windowMass n N (ψ3' n N a) r
      = ∑ k : Fin (2 ^ n),
          if (k : ℕ) ∈ ShorBridge.cfWindow (2 ^ n) r then measProb n N (ψ3' n N a) k else 0 :=
  windowMass_eq_sum_fin n N (ψ3' n N a) r

/-- **附注 B（端到端，条件形式）**：在正确初态 `|0,1⟩` 下，
给定 (i) 峰值质量桥 `hconc`（对 `ψ3'`）与 (ii) 好样本，得到非平凡因子、
窗口成功概率下界与逐点可恢复性。 -/
theorem end_to_end_clean {n N : ℕ} [NeZero N] (hN : 1 < N) (a : (ZMod N)ˣ)
    {r : ℕ} (hr : r = orderOf a) (he : Even r)
    (hne1 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ 1)
    (hne2 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ -1)
    {p : ℝ} (hconc : p ≤ windowMass n N (ψ3' n N a) r) :
    (∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N) ∧
      p ≤ windowMass n N (ψ3' n N a) r ∧
      (∀ k : ℕ, k ∈ ShorBridge.cfWindow (2 ^ n) r →
        ∃ s : ℕ, s < r ∧ Nat.Coprime s r ∧ ∃ m : ℕ,
          ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (r : ℚ)).den = r) :=
  end_to_end_conditional hN a (ψ3' n N a) hr he hne1 hne2 hconc

/-- **第 3 级（端到端，题目指定初态 `|0,0⟩` 的 `ψ3` 特化）**：与
`end_to_end_conditional` 相同，只是最终态取题目指定的 `ψ3`。

**注意**：由 `literal_peak_bridge_false`，对 `r ≥ 2` 该假设 `hconc` 不可满足
（`windowMass = 0`），故此特化在 `|0,0⟩` 初态下是**条件空真**的；
有物理意义的版本见 `end_to_end_clean`（初态 `|0,1⟩`）。 -/
theorem end_to_end_conditional_ψ3 {n N : ℕ} [NeZero N] (hN : 1 < N) (a : (ZMod N)ˣ)
    {r : ℕ} (hr : r = orderOf a) (he : Even r)
    (hne1 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ 1)
    (hne2 : ((a ^ (r / 2) : (ZMod N)ˣ) : ZMod N) ≠ -1)
    {p : ℝ} (hconc : p ≤ windowMass n N (ψ3 n N a) r) :
    (∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N) ∧
      p ≤ windowMass n N (ψ3 n N a) r ∧
      (∀ k : ℕ, k ∈ ShorBridge.cfWindow (2 ^ n) r →
        ∃ s : ℕ, s < r ∧ Nat.Coprime s r ∧ ∃ m : ℕ,
          ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (((2 ^ n : ℕ)) : ℝ)).convergent m ∧
            ((s : ℚ) / (r : ℚ)).den = r) :=
  end_to_end_conditional hN a (ψ3 n N a) hr he hne1 hne2 hconc

end

end CircuitEnd
end QC

/-! ## 公理审计（`#print axioms`）：主定理只依赖标准公理 -/

/-! ### 第 1 级：态演化与归一化 -/
#print axioms QC.CircuitEnd.normSq_sum_ψ0
#print axioms QC.CircuitEnd.normSq_sum_ψ1
#print axioms QC.CircuitEnd.normSq_sum_ψ2
#print axioms QC.CircuitEnd.normSq_sum_ψ3
#print axioms QC.CircuitEnd.normSq_sum_mulVec_of_unitary

/-! ### 第 2 级：测量分布 -/
#print axioms QC.CircuitEnd.measProb_nonneg
#print axioms QC.CircuitEnd.measProb_sum_one

/-! ### 第 3 级：窗口 → 恢复 → 因子 -/
#print axioms QC.CircuitEnd.mem_cfWindow_lt
#print axioms QC.CircuitEnd.windowMass_nonneg
#print axioms QC.CircuitEnd.windowMass_eq_sum_fin
#print axioms QC.CircuitEnd.windowMass_ψ3_le_one
#print axioms QC.CircuitEnd.windowChoice
#print axioms QC.CircuitEnd.successProb_windowChoice
#print axioms QC.CircuitEnd.windowMass_eq_card_mul_of_uniform
#print axioms QC.CircuitEnd.window_success_ge
#print axioms QC.CircuitEnd.window_recoverable
#print axioms QC.CircuitEnd.end_to_end_conditional
#print axioms QC.CircuitEnd.end_to_end_conditional_good
#print axioms QC.CircuitEnd.end_to_end_conditional_ψ3
#print axioms QC.CircuitEnd.good_sample_fraction_ge_half

/-! ### 附注 A：题目指定初态 `|0,0⟩` 的精确行为（模幂退化） -/
#print axioms QC.CircuitEnd.hMat_col_zero_const
#print axioms QC.CircuitEnd.ψ1_apply
#print axioms QC.CircuitEnd.ψ2_eq_ψ1
#print axioms QC.CircuitEnd.qft_omega_geom_sum
#print axioms QC.CircuitEnd.ψ3_apply
#print axioms QC.CircuitEnd.measProb_ψ3_literal
#print axioms QC.CircuitEnd.zero_not_mem_cfWindow
#print axioms QC.CircuitEnd.windowMass_ψ3_literal_eq_zero
#print axioms QC.CircuitEnd.literal_peak_bridge_false
#print axioms QC.CircuitEnd.literal_uniformWindow_false

/-! ### 附注 B：正确初态 `|0,1⟩` 下的标准 Shor 态 -/
#print axioms QC.CircuitEnd.ψ0'
#print axioms QC.CircuitEnd.normSq_sum_ψ3'
#print axioms QC.CircuitEnd.ψ1'_apply
#print axioms QC.CircuitEnd.jointModexp_symm_apply
#print axioms QC.CircuitEnd.mul_unitsInv_eq_one_iff
#print axioms QC.CircuitEnd.ψ2'_apply
#print axioms QC.CircuitEnd.ψ3'_apply
#print axioms QC.CircuitEnd.measProb_sum_one'
#print axioms QC.CircuitEnd.windowMass_ψ3'_le_one
#print axioms QC.CircuitEnd.end_to_end_clean



open scoped Matrix Kronecker
open QC
