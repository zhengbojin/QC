/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFTPeakGeneral
import QC.ShorCircuit

/-!
# QC, Part FoldMetric: 折叠度量（纲领 2）—— 用字符秩刻画量子态的"折叠层数"

本文件把"折叠"纲领在 `N = 2^n` 维量子态上机检为**可计算的度量**：

* `qftCoeffAt n f j = (F f) j`：QFT（循环群字符分解）后的第 `j` 个字符系数；
* `charSupport n f = {j | (F f) j ≠ 0}`：**字符支撑**；
* **`charRank n f = #(charSupport n f)`：折叠度量（字符秩）**，
  即"折叠层数"——该态所用到的非零字符分量个数；
* `timeSupport` / `timeRank`：时间域支撑及其大小（"选择层数"）；
* `periodicState n k`：周期为 `2^k` 的指示态（`j` 是 `2^k` 的倍数处取 1）。

机检内容与级别：

* **第 1 级（定义）**：`qftCoeffAt`、`charSupport`、`charRank`、`timeSupport`、
  `timeRank`、`periodicState`。定义完全精确（`noncomputable`，但语义无歧义）。
* **第 2 级（极端例子）**：
  `charRank_uniform : charRank (fun _ => 1) = 1`（均匀叠加只有 1 个非零字符分量）；
  `charRank_delta : charRank (δ 态) = 2^n = N`（δ 态有全部 `N` 个字符分量）。
  二者合起来即"折叠层数"从 `1` 到 `N` 的谱。
* **第 3 级（周期性，精确等式）**：对周期 `r = 2^k`（`k ≤ n`）的指示态，
  机检 `charRank_periodic : charRank (periodicState n k) = 2^k = r`。
  **注意 `N = 2^n` 的每个正因数都是 `2^k` 形状**，故取 `k ≤ n` 即覆盖全部
  `r ∣ N` 的周期态。**如实说明：精确等式是 `charRank = r`（周期本身），不是 `N/r`**；
  `N/r = 2^(n-k)` 是该态的**时间域**非零分量数（`timeRank_periodic`）。
  `charSupport_periodic_eq_peakSet`：周期态的非零字符分量**恰为峰值集**
  `QFTPeak.peakSet (2^k) (2^n)`；由 `QFTPeak.card_peakSet` 独立复核层数。
  `charSupport_periodic_eq_image`：字符支撑（映射到 `ℕ` 后）恰为
  `{m·2^(n-k) | m < 2^k}`——即任务书中的 `{m·N/r | m < r}`（共 `r` 个元素）。
* **第 4 级（尽力）**：
  * `qft_parseval_normSq` / `qft_parseval_norm_sq`：**Parseval 不变量**
    （QFT 保持模平方和，由 `QFT.qft_unitary'` 与
    `ShorCircuit.unitary_preserves_dotProduct` 机检）；
  * `sum_normSq_charSupport`：能量全部集中在字符支撑上（Parseval 的支撑形式）；
  * `charRank_le`、`charRank_pos_iff`、`charRank_eq_zero_iff`：
    `1 ≤ charRank f ≤ N`（非零态），即"折叠层数"落在 `0`（零态）与 `n` 比特之间；
  * `charRank_mul_timeRank_periodic`：周期态上**精确饱和**
    `charRank × timeRank = 2^n`（折叠层数 × 选择层数 = N）；
  * **一般的乘积不等式（Donoho–Stark 型不确定性）未在此机检**：本文件只机检了
    周期态（子群指示态）这一族上的精确饱和，以及 Parseval 与秩的上下界；
    由此"折叠层数 × 选择层数 ≥ N（因此 ≥ log N）"在周期态上取等，而一般态仍是
    未证命题——如实报告，不作未机检断言。

**真实标度（如实报告）**：以周期 `r = 2^k` 指示态为例，
时间域非零分量 `= N/r`，字符支撑大小 `= r`，层数谱为 `charRank = 1, 2, 4, …, N`。
任务书写的 "`charRank = N/r`" 只有把 `r` 解释为时间支撑大小（`= N/周期`）时成立；
以周期 `r` 表示时正确等式是 `charRank = r`（见 `charRank_periodic`）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace QC
namespace FoldMetric

open Finset
open scoped Matrix BigOperators ComplexConjugate

noncomputable section

/-! ## 1. 折叠度量：字符秩的定义（第 1 级） -/

/-- `n` 比特量子态 `f` 的第 `j` 个字符系数（QFT 振幅）：`(F f) j`，
其中 `F = QFT.qftMatrix n` 是 `N = 2^n` 维 QFT 矩阵。 -/
def qftCoeffAt (n : ℕ) (f : Fin (2 ^ n) → ℂ) (j : Fin (2 ^ n)) : ℂ :=
  (QFT.qftMatrix n *ᵥ f) j

/-- 字符支撑：QFT 后非零分量的指标集。 -/
noncomputable def charSupport (n : ℕ) (f : Fin (2 ^ n) → ℂ) : Finset (Fin (2 ^ n)) := by
  classical
  exact Finset.univ.filter (fun j => qftCoeffAt n f j ≠ 0)

/-- **折叠度量（字符秩）**：非零字符分量的个数，即量子态的"折叠层数"。 -/
noncomputable def charRank (n : ℕ) (f : Fin (2 ^ n) → ℂ) : ℕ :=
  (charSupport n f).card

/-- 时间域支撑：态本身非零的指标集。 -/
noncomputable def timeSupport (n : ℕ) (f : Fin (2 ^ n) → ℂ) : Finset (Fin (2 ^ n)) := by
  classical
  exact Finset.univ.filter (fun j => f j ≠ 0)

/-- 选择层数（时间域非零分量个数）。 -/
noncomputable def timeRank (n : ℕ) (f : Fin (2 ^ n) → ℂ) : ℕ :=
  (timeSupport n f).card

/-- 周期为 `2^k` 的指示态：`j` 是 `2^k` 的倍数时为 `1`，否则为 `0`。 -/
def periodicState (n k : ℕ) : Fin (2 ^ n) → ℂ :=
  fun j => if 2 ^ k ∣ j.val then 1 else 0

/-! ## 2. 字符系数：展开公式与归一化系数 -/

/-- 字符系数展开：`(F f) j = (1/√N)·∑_i ω^{j·i} f i`。 -/
theorem qftCoeffAt_eq_sum (n : ℕ) (f : Fin (2 ^ n) → ℂ) (j : Fin (2 ^ n)) :
    qftCoeffAt n f j
      = QFT.qftCoeff n * ∑ i : Fin (2 ^ n), QFT.omega n ^ (j.val * i.val) * f i := by
  simp only [qftCoeffAt, QFT.qftMatrix, Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- 归一化系数 `1/√N` 非零。 -/
theorem qftCoeff_ne_zero (n : ℕ) : QFT.qftCoeff n ≠ 0 := by
  unfold QFT.qftCoeff
  refine inv_ne_zero ?_
  exact Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ))))

/-- 零态的字符系数全为零。 -/
theorem qftCoeffAt_zero (n : ℕ) (j : Fin (2 ^ n)) :
    qftCoeffAt n (fun _ => 0) j = 0 := by
  rw [qftCoeffAt_eq_sum]
  simp

/-! ## 3. 周期态的字符系数（第 3 级的技术核心） -/

/-- 把 `Fin (2^(n-k))` 嵌入 `Fin (2^n)`：`t ↦ 2^k · t`（`k ≤ n`）。 -/
def mulPowEmbedding (n k : ℕ) (hk : k ≤ n) : Fin (2 ^ (n - k)) ↪ Fin (2 ^ n) where
  toFun t := ⟨2 ^ k * t.val, by
    have h : 2 ^ k * t.val < 2 ^ k * 2 ^ (n - k) :=
      (Nat.mul_lt_mul_left (by positivity)).mpr t.isLt
    rwa [pow_mul_pow_sub 2 hk] at h⟩
  inj' := by
    intro a b h
    exact Fin.ext (Nat.mul_left_cancel (by positivity) (congrArg Fin.val h))

/-- 多重集重指标：`∑_{2^k ∣ i} g i = ∑_{t < 2^(n-k)} g (2^k·t)`（`k ≤ n`）。 -/
theorem sum_multiples_reindex (n k : ℕ) (hk : k ≤ n) (g : Fin (2 ^ n) → ℂ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ n) => 2 ^ k ∣ i.val), g i)
      = ∑ t : Fin (2 ^ (n - k)), g (mulPowEmbedding n k hk t) := by
  have hbij : (∑ t : Fin (2 ^ (n - k)), g (mulPowEmbedding n k hk t))
      = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ n) => 2 ^ k ∣ i.val), g i :=
    Finset.sum_bij
      (fun t _ => mulPowEmbedding n k hk t)
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t.val, rfl⟩⟩)
      (fun a _ b _ h => (mulPowEmbedding n k hk).injective h)
      (fun b hb => by
        rw [Finset.mem_filter] at hb
        obtain ⟨-, hdvd⟩ := hb
        refine ⟨⟨b.val / 2 ^ k, ?_⟩, Finset.mem_univ _, ?_⟩
        · have hdecomp : 2 ^ k * (b.val / 2 ^ k) = b.val := Nat.mul_div_cancel' hdvd
          have hlt : 2 ^ k * (b.val / 2 ^ k) < 2 ^ k * 2 ^ (n - k) := by
            rw [hdecomp, pow_mul_pow_sub 2 hk]
            exact b.isLt
          exact (Nat.mul_lt_mul_left (by positivity)).mp hlt
        · exact Fin.ext (by simpa [mulPowEmbedding] using Nat.mul_div_cancel' hdvd))
      (fun t _ => rfl)
  exact hbij.symm

/-- 周期态的字符系数：`(F f) j = (1/√N)·∑_{t<2^(n-k)} (ω^{j·2^k})^t`。 -/
theorem qftCoeffAt_periodic (n k : ℕ) (hk : k ≤ n) (j : Fin (2 ^ n)) :
    qftCoeffAt n (periodicState n k) j
      = QFT.qftCoeff n * ∑ t : Fin (2 ^ (n - k)), (QFT.omega n ^ (j.val * 2 ^ k)) ^ t.val := by
  rw [qftCoeffAt_eq_sum]
  congr 1
  have hstep : (∑ i : Fin (2 ^ n), QFT.omega n ^ (j.val * i.val) * periodicState n k i)
      = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ n) => 2 ^ k ∣ i.val),
          QFT.omega n ^ (j.val * i.val) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold periodicState
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [hstep, sum_multiples_reindex n k hk]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  show QFT.omega n ^ (j.val * (mulPowEmbedding n k hk t).val)
      = (QFT.omega n ^ (j.val * 2 ^ k)) ^ t.val
  rw [← pow_mul]
  congr 1
  simp only [mulPowEmbedding, Function.Embedding.coeFn_mk]
  ring

/-- 几何和：若 `y^A = 1`，则 `∑_{t<A} y^t = A`（`y = 1`）或 `0`（`y ≠ 1`）。 -/
theorem geom_sum_fin_eq (A : ℕ) (hA : 0 < A) (y : ℂ) (hy : y ^ A = 1) :
    ∑ t : Fin A, y ^ t.val = if y = 1 then (A : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  by_cases h : y = 1
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h, geom_sum_eq h A, hy, sub_self, zero_div]

/-- 周期态的相位 `y = ω^{j·2^k}` 是 `2^(n-k)` 次单位根。 -/
theorem omega_pow_periodic_pow_eq_one (n k : ℕ) (hk : k ≤ n) (j : Fin (2 ^ n)) :
    (QFT.omega n ^ (j.val * 2 ^ k)) ^ 2 ^ (n - k) = 1 := by
  rw [← pow_mul]
  have he : j.val * 2 ^ k * 2 ^ (n - k) = j.val * 2 ^ n := by
    rw [mul_assoc, pow_mul_pow_sub 2 hk]
  rw [he, mul_comm j.val (2 ^ n), pow_mul, QFT.omega_pow_card n, one_pow]

/-- 整除重写：`2^n ∣ m·2^k ↔ 2^(n-k) ∣ m`（`k ≤ n`）。 -/
theorem two_pow_dvd_iff (n k : ℕ) (hk : k ≤ n) (m : ℕ) :
    2 ^ n ∣ m * 2 ^ k ↔ 2 ^ (n - k) ∣ m := by
  have h : 2 ^ n = 2 ^ (n - k) * 2 ^ k := (pow_sub_mul_pow 2 hk).symm
  rw [h, Nat.mul_dvd_mul_iff_right (by positivity)]

/-- 周期态的相位为 `1` 当且仅当 `2^(n-k) ∣ j`。 -/
theorem omega_pow_eq_one_iff_dvd (n k : ℕ) (hk : k ≤ n) (j : Fin (2 ^ n)) :
    QFT.omega n ^ (j.val * 2 ^ k) = 1 ↔ 2 ^ (n - k) ∣ j.val :=
  ((QFT.omega_isPrimitiveRoot n).pow_eq_one_iff_dvd (j.val * 2 ^ k)).trans
    (two_pow_dvd_iff n k hk j.val)

/-- **周期态的字符支撑刻画（第 3 级核心）**：
字符系数在 `j` 处非零，当且仅当 `2^(n-k) ∣ j`。 -/
theorem qftCoeffAt_periodic_ne_zero_iff (n k : ℕ) (hk : k ≤ n) (j : Fin (2 ^ n)) :
    qftCoeffAt n (periodicState n k) j ≠ 0 ↔ 2 ^ (n - k) ∣ j.val := by
  classical
  have hq : QFT.qftCoeff n ≠ 0 := qftCoeff_ne_zero n
  have hs : ((2 ^ (n - k) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  rw [qftCoeffAt_periodic n k hk j,
    geom_sum_fin_eq (2 ^ (n - k)) (by positivity) _
      (omega_pow_periodic_pow_eq_one n k hk j)]
  have key : QFT.qftCoeff n *
        (if QFT.omega n ^ (j.val * 2 ^ k) = 1 then ((2 ^ (n - k) : ℕ) : ℂ) else 0) ≠ 0
      ↔ QFT.omega n ^ (j.val * 2 ^ k) = 1 := by
    by_cases hy : QFT.omega n ^ (j.val * 2 ^ k) = 1
    · rw [if_pos hy]
      exact ⟨fun _ => hy, fun _ => mul_ne_zero hq hs⟩
    · rw [if_neg hy, mul_zero]
      constructor
      · intro h; exact absurd rfl h
      · intro h; exact absurd h hy
  exact key.trans (omega_pow_eq_one_iff_dvd n k hk j)

/-! ## 4. 周期态：字符支撑 = 峰值集，折叠层数 = 周期（第 3 级主定理） -/

/-- 周期态的字符支撑（作为 `Fin (2^n)` 上的 Finset）。 -/
theorem charSupport_periodic (n k : ℕ) (hk : k ≤ n) :
    charSupport n (periodicState n k)
      = Finset.univ.filter (fun j : Fin (2 ^ n) => 2 ^ (n - k) ∣ j.val) := by
  classical
  unfold charSupport
  exact Finset.filter_congr (fun j _ => qftCoeffAt_periodic_ne_zero_iff n k hk j)

/-- **周期态的非零字符分量恰是峰值集**（`QFTPeak.peakSet (2^k) (2^n)`）。 -/
theorem charSupport_periodic_eq_peakSet (n k : ℕ) (hk : k ≤ n) :
    (charSupport n (periodicState n k)).map ⟨Fin.val, Fin.val_injective⟩
      = QFTPeak.peakSet (2 ^ k) (2 ^ n) := by
  classical
  rw [charSupport_periodic n k hk]
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    QFTPeak.mem_peakSet, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hdvd, rfl⟩
    refine ⟨j.isLt, ?_⟩
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    rw [hc, ← mul_assoc, pow_mul_pow_sub 2 hk]
  · rintro ⟨hm, hdvd⟩
    refine ⟨⟨m, hm⟩, ?_, rfl⟩
    obtain ⟨c, hc⟩ := hdvd
    have heq : 2 ^ k * m = 2 ^ k * (2 ^ (n - k) * c) := by
      rw [hc, ← pow_sub_mul_pow 2 hk]
      ring
    exact ⟨c, Nat.mul_left_cancel (by positivity) heq⟩

/-- **字符支撑的显式形态**：周期为 `2^k` 的指示态，其字符支撑恰为
`{m·2^(n-k) | m < 2^k}`（即任务书中的 `{m·N/r | m < r}`，共 `r = 2^k` 个元素）。 -/
theorem charSupport_periodic_eq_image (n k : ℕ) (hk : k ≤ n) :
    (charSupport n (periodicState n k)).map ⟨Fin.val, Fin.val_injective⟩
      = (Finset.range (2 ^ k)).image (fun m => m * 2 ^ (n - k)) := by
  rw [charSupport_periodic_eq_peakSet n k hk, QFTPeak.peakSet_eq_image]
  · positivity
  · positivity
  · exact pow_sub_mul_pow 2 hk

/-- **第 3 级主定理：折叠层数 = 周期**。周期为 `r = 2^k` 的指示态恰有 `r` 个
非零字符分量：`charRank (periodicState n k) = 2^k`。（不是 `N/r`；`N/r = 2^(n-k)`
是该态的时间域非零分量数，见 `timeRank_periodic`。） -/
theorem charRank_periodic (n k : ℕ) (hk : k ≤ n) :
    charRank n (periodicState n k) = 2 ^ k := by
  classical
  calc charRank n (periodicState n k)
      = (charSupport n (periodicState n k)).card := by rw [charRank]
    _ = ((charSupport n (periodicState n k)).map ⟨Fin.val, Fin.val_injective⟩).card := by
        rw [Finset.card_map]
    _ = (QFTPeak.peakSet (2 ^ k) (2 ^ n)).card := by
        rw [charSupport_periodic_eq_peakSet n k hk]
    _ = 2 ^ k :=
        QFTPeak.card_peakSet (2 ^ (n - k)) (2 ^ k) (2 ^ n)
          (by positivity) (by positivity) (pow_sub_mul_pow 2 hk)

/-- 折叠层数的 `N / (时间层数)` 形式：`charRank = 2^n / 2^(n-k)`。 -/
theorem charRank_periodic_div (n k : ℕ) (hk : k ≤ n) :
    charRank n (periodicState n k) = 2 ^ n / 2 ^ (n - k) := by
  rw [charRank_periodic n k hk, Nat.pow_div (Nat.sub_le n k) (by norm_num),
    Nat.sub_sub_self hk]

/-- 周期态的时间支撑：`{j | 2^k ∣ j}`。 -/
theorem timeSupport_periodic (n k : ℕ) :
    timeSupport n (periodicState n k)
      = Finset.univ.filter (fun j : Fin (2 ^ n) => 2 ^ k ∣ j.val) := by
  classical
  unfold timeSupport periodicState
  exact Finset.filter_congr (fun j _ => by split_ifs <;> simp_all)

/-- 周期态的时间支撑也是峰值集：`QFTPeak.peakSet (2^(n-k)) (2^n)`。 -/
theorem timeSupport_periodic_eq_peakSet (n k : ℕ) (hk : k ≤ n) :
    (timeSupport n (periodicState n k)).map ⟨Fin.val, Fin.val_injective⟩
      = QFTPeak.peakSet (2 ^ (n - k)) (2 ^ n) := by
  classical
  rw [timeSupport_periodic]
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    QFTPeak.mem_peakSet, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hdvd, rfl⟩
    refine ⟨j.isLt, ?_⟩
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    rw [hc, ← mul_assoc, pow_sub_mul_pow 2 hk]
  · rintro ⟨hm, hdvd⟩
    refine ⟨⟨m, hm⟩, ?_, rfl⟩
    obtain ⟨c, hc⟩ := hdvd
    have heq : 2 ^ (n - k) * m = 2 ^ (n - k) * (2 ^ k * c) := by
      rw [hc, ← pow_mul_pow_sub 2 hk]
      ring
    exact ⟨c, Nat.mul_left_cancel (by positivity) heq⟩

/-- 周期态的选择层数：`timeRank = 2^(n-k) = N/r`。 -/
theorem timeRank_periodic (n k : ℕ) (hk : k ≤ n) :
    timeRank n (periodicState n k) = 2 ^ (n - k) := by
  classical
  rw [timeRank]
  calc (timeSupport n (periodicState n k)).card
      = ((timeSupport n (periodicState n k)).map ⟨Fin.val, Fin.val_injective⟩).card := by
        rw [Finset.card_map]
    _ = (QFTPeak.peakSet (2 ^ (n - k)) (2 ^ n)).card := by
        rw [timeSupport_periodic_eq_peakSet n k hk]
    _ = 2 ^ (n - k) :=
        QFTPeak.card_peakSet (2 ^ k) (2 ^ (n - k)) (2 ^ n)
          (by positivity) (by positivity) (pow_mul_pow_sub 2 hk)

/-- **折叠层数 × 选择层数 = N（周期态上精确饱和）**：
周期态的非零字符分量数 `×` 时间域非零分量数 `= 2^n`。 -/
theorem charRank_mul_timeRank_periodic (n k : ℕ) (hk : k ≤ n) :
    charRank n (periodicState n k) * timeRank n (periodicState n k) = 2 ^ n := by
  rw [charRank_periodic n k hk, timeRank_periodic n k hk, pow_mul_pow_sub 2 hk]

/-! ## 5. 第 2 级：两个极端例子（均匀叠加与 δ 态） -/

/-- `k = 0` 的周期态就是均匀叠加。 -/
theorem periodicState_zero (n : ℕ) : periodicState n 0 = fun _ => (1 : ℂ) := by
  funext j
  simp [periodicState]

/-- **均匀叠加只有一个非零字符分量**：`charRank (fun _ => 1) = 1`。 -/
theorem charRank_uniform (n : ℕ) : charRank n (fun _ : Fin (2 ^ n) => (1 : ℂ)) = 1 := by
  rw [← periodicState_zero n, charRank_periodic n 0 (Nat.zero_le n)]
  simp

/-- `k = n` 的周期态就是 δ 态。 -/
theorem periodicState_self (n : ℕ) :
    periodicState n n = fun j : Fin (2 ^ n) => if j = 0 then 1 else (0 : ℂ) := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [periodicState]
  · have hv : j.val ≠ 0 := fun h => hj (Fin.ext (by simpa using h))
    have hnd : ¬ (2 ^ n ∣ j.val) := by
      intro hd
      have hle : 2 ^ n ≤ j.val := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hd
      exact absurd hle (not_le.mpr j.isLt)
    simp [periodicState, hnd, hj]

/-- **δ 态有全部 `N` 个字符分量**：
`charRank (fun j => if j = 0 then 1 else 0) = 2^n`。 -/
theorem charRank_delta (n : ℕ) :
    charRank n (fun j : Fin (2 ^ n) => if j = 0 then 1 else (0 : ℂ)) = 2 ^ n := by
  rw [← periodicState_self n, charRank_periodic n n le_rfl]

/-- 折叠层数谱：`k ≤ n` 时存在恰有 `2^k` 层的态（覆盖 `1, 2, …, 2^n`）。 -/
theorem exists_charRank_eq_two_pow (n k : ℕ) (hk : k ≤ n) :
    ∃ f : Fin (2 ^ n) → ℂ, charRank n f = 2 ^ k :=
  ⟨periodicState n k, charRank_periodic n k hk⟩

/-! ## 6. 第 4 级：Parseval 不变量与秩的上下界 -/

/-- **Parseval（模平方形式）**：QFT 保持模平方和
（由 `QFT.qft_unitary'` 与 `ShorCircuit.unitary_preserves_dotProduct` 得到）。 -/
theorem qft_parseval_normSq (n : ℕ) (f : Fin (2 ^ n) → ℂ) :
    ∑ j, Complex.normSq (qftCoeffAt n f j) = ∑ j, Complex.normSq (f j) := by
  have h := ShorCircuit.unitary_preserves_dotProduct (QFT.qft_unitary' n) f
  simp only [ShorCircuit.dotProduct_star_self_eq_sum_normSq] at h
  simpa [qftCoeffAt] using Complex.ofReal_injective h

/-- **Parseval（`‖·‖²` 形式）**：`∑_j ‖(F f) j‖² = ∑_j ‖f j‖²`。 -/
theorem qft_parseval_norm_sq (n : ℕ) (f : Fin (2 ^ n) → ℂ) :
    ∑ j, ‖qftCoeffAt n f j‖ ^ 2 = ∑ j, ‖f j‖ ^ 2 := by
  calc ∑ j, ‖qftCoeffAt n f j‖ ^ 2
      = ∑ j, Complex.normSq (qftCoeffAt n f j) :=
        Finset.sum_congr rfl (fun j _ => (Complex.normSq_eq_norm_sq _).symm)
    _ = ∑ j, Complex.normSq (f j) := qft_parseval_normSq n f
    _ = ∑ j, ‖f j‖ ^ 2 :=
        Finset.sum_congr rfl (fun j _ => Complex.normSq_eq_norm_sq _)

/-- **Parseval 的支撑形式**：全部能量集中在字符支撑上。 -/
theorem sum_normSq_charSupport (n : ℕ) (f : Fin (2 ^ n) → ℂ) :
    ∑ j ∈ charSupport n f, Complex.normSq (qftCoeffAt n f j) = ∑ j, Complex.normSq (f j) := by
  classical
  rw [← qft_parseval_normSq n f]
  refine Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)
  have hzero : qftCoeffAt n f j = 0 := by
    by_contra h
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  simp [hzero]

/-- 折叠层数不超过维数：`charRank ≤ 2^n`。 -/
theorem charRank_le (n : ℕ) (f : Fin (2 ^ n) → ℂ) : charRank n f ≤ 2 ^ n := by
  rw [charRank]
  calc (charSupport n f).card ≤ Fintype.card (Fin (2 ^ n)) := Finset.card_le_univ _
    _ = 2 ^ n := Fintype.card_fin _

/-- 零态的折叠层数为零。 -/
theorem charRank_zero (n : ℕ) : charRank n (fun _ : Fin (2 ^ n) => (0 : ℂ)) = 0 := by
  classical
  rw [charRank]
  unfold charSupport
  rw [Finset.card_filter]
  simp [qftCoeffAt_zero]

/-- **非零态当且仅当有折叠层数**：`0 < charRank f ↔ f ≠ 0`。
（`⇐` 用 QFT 的单射性：`star F * F = 1`，故 `F f = 0 → f = 0`。） -/
theorem charRank_pos_iff (n : ℕ) (f : Fin (2 ^ n) → ℂ) :
    0 < charRank n f ↔ f ≠ 0 := by
  classical
  constructor
  · intro hpos hf
    have h0 : charRank n f = 0 := by
      rw [hf]
      exact charRank_zero n
    rw [h0] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hf
    have hne : ∃ j, qftCoeffAt n f j ≠ 0 := by
      by_contra h
      simp only [not_exists, ne_eq, not_not] at h
      have hmv : QFT.qftMatrix n *ᵥ f = 0 := by
        funext j
        exact h j
      have h1 : star (QFT.qftMatrix n) *ᵥ (QFT.qftMatrix n *ᵥ f) = f := by
        rw [Matrix.mulVec_mulVec, QFT.qft_unitary', Matrix.one_mulVec]
      rw [hmv, Matrix.mulVec_zero] at h1
      exact hf h1.symm
    obtain ⟨j, hj⟩ := hne
    have hmem : j ∈ charSupport n f :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [charRank]
    exact Finset.card_pos.mpr ⟨j, hmem⟩

/-- 非零态的折叠层数至少为 `1`：`1 ≤ charRank f`。 -/
theorem one_le_charRank_of_ne_zero (n : ℕ) (f : Fin (2 ^ n) → ℂ) (hf : f ≠ 0) :
    1 ≤ charRank n f := by
  have hpos := (charRank_pos_iff n f).mpr hf
  omega

/-- **折叠层数为零当且仅当态为零**：`charRank f = 0 ↔ f = 0`。 -/
theorem charRank_eq_zero_iff (n : ℕ) (f : Fin (2 ^ n) → ℂ) :
    charRank n f = 0 ↔ f = 0 := by
  constructor
  · intro h
    by_contra hf
    exact ((charRank_pos_iff n f).mpr hf).ne' h
  · intro hf
    rw [hf]
    exact charRank_zero n

/-- 非零态的折叠层数在 `[1, 2^n]` 之间（"折叠层数"至多 `n` 比特）。 -/
theorem charRank_bounds_of_ne_zero (n : ℕ) (f : Fin (2 ^ n) → ℂ) (hf : f ≠ 0) :
    1 ≤ charRank n f ∧ charRank n f ≤ 2 ^ n :=
  ⟨one_le_charRank_of_ne_zero n f hf, charRank_le n f⟩

/-- **一般态乘积不等式的条件形式（如实记录：一般情形未证明）**：
`FoldingUncertainty n` 断言任意非零 `n` 比特态都满足
"折叠层数 × 选择层数 ≥ N"（Donoho–Stark 型离散不确定性原理）。
本文件**没有**证明一般情形；只机检了它在周期态类上**取等号**
（`foldingUncertainty_periodic`），以及其周边的 Parseval 与秩上下界。 -/
def FoldingUncertainty (n : ℕ) : Prop :=
  ∀ f : Fin (2 ^ n) → ℂ, f ≠ 0 → 2 ^ n ≤ charRank n f * timeRank n f

/-- **周期态实现 `FoldingUncertainty` 的等号**：折叠层数 × 选择层数恰为 `2^n`。 -/
theorem foldingUncertainty_periodic (n k : ℕ) (hk : k ≤ n) :
    2 ^ n ≤ charRank n (periodicState n k) * timeRank n (periodicState n k) :=
  le_of_eq (charRank_mul_timeRank_periodic n k hk).symm

end

end FoldMetric
end QC

/-! ## 公理审计：所有定理均只依赖标准公理，无 `sorryAx` -/

#print axioms QC.FoldMetric.qftCoeffAt_eq_sum
#print axioms QC.FoldMetric.qftCoeff_ne_zero
#print axioms QC.FoldMetric.qftCoeffAt_zero
#print axioms QC.FoldMetric.sum_multiples_reindex
#print axioms QC.FoldMetric.qftCoeffAt_periodic
#print axioms QC.FoldMetric.geom_sum_fin_eq
#print axioms QC.FoldMetric.omega_pow_periodic_pow_eq_one
#print axioms QC.FoldMetric.two_pow_dvd_iff
#print axioms QC.FoldMetric.omega_pow_eq_one_iff_dvd
#print axioms QC.FoldMetric.qftCoeffAt_periodic_ne_zero_iff
#print axioms QC.FoldMetric.charSupport_periodic
#print axioms QC.FoldMetric.charSupport_periodic_eq_peakSet
#print axioms QC.FoldMetric.charSupport_periodic_eq_image
#print axioms QC.FoldMetric.charRank_periodic
#print axioms QC.FoldMetric.charRank_periodic_div
#print axioms QC.FoldMetric.timeSupport_periodic
#print axioms QC.FoldMetric.timeSupport_periodic_eq_peakSet
#print axioms QC.FoldMetric.timeRank_periodic
#print axioms QC.FoldMetric.charRank_mul_timeRank_periodic
#print axioms QC.FoldMetric.periodicState_zero
#print axioms QC.FoldMetric.charRank_uniform
#print axioms QC.FoldMetric.periodicState_self
#print axioms QC.FoldMetric.charRank_delta
#print axioms QC.FoldMetric.exists_charRank_eq_two_pow
#print axioms QC.FoldMetric.qft_parseval_normSq
#print axioms QC.FoldMetric.qft_parseval_norm_sq
#print axioms QC.FoldMetric.sum_normSq_charSupport
#print axioms QC.FoldMetric.charRank_le
#print axioms QC.FoldMetric.charRank_zero
#print axioms QC.FoldMetric.charRank_pos_iff
#print axioms QC.FoldMetric.one_le_charRank_of_ne_zero
#print axioms QC.FoldMetric.charRank_eq_zero_iff
#print axioms QC.FoldMetric.charRank_bounds_of_ne_zero
#print axioms QC.FoldMetric.foldingUncertainty_periodic
