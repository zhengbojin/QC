/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFT
import QC.Modexp
import QC.PermMatrix
import QC.Amplify
import QC.Miller
import QC.ShorOrder
import QC.ShorProb3

/-!
# Shor 端到端组装（机检定理骨架）

本模块把已有的 Shor 组件组装成**端到端**的机检定理：

* 第 1 级（`factor_from_good_measurement`）：测量值 `k` 落在连分数恢复区
  （误差 `< 1/2^{n+1}`、规模 `2r^2 < 2^{n+1}`）$\Rightarrow$ 恢复出阶 `r`
  （`ShorRecover.recover_order`）；再结合非平凡平方根（`Miller.miller_split`）
  $\Rightarrow$ `gcd(x-1,N)` 是 `N` 的非平凡真因子；
* 第 2 级（`shor_success_with_repetition`）：单次成功概率 $\ge\varphi(r)/(4r)$
  （`ShorProb.shor_success_prob_ge`），且 `t` 次重复的全失败概率
  $\le(1-\varphi(r)/(4r))^t$，并实例化 `Amplify.repeat_improves`；
* 第 3 级（`shor_end_to_end_conditional`）：把"分解 $\in\mathbf{BQP}$"
  写成条件定理：显式假设 (i) 求阶归约、(ii) QFT 峰值测量成功概率 `p`、
  (iii) 连分数成功条件，结论为存在一次选择模型 `S` 使 `p ≤ successProb S`
  且 `t` 次重复失败概率 $\le(1-p)^t$，同时 `N` 有非平凡真因子。

`QC.QFT.qft_unitary`、`QC.Modexp.modexp_unitary`、`QC.PermMatrix.permMatrix_unitary`
是"其余步骤都是酉操作、不产生选择"的机检依据；本模块的组装把它们与
一次选择模型 `Shor.ShorOneChoice` 接在一条链上。

全部定理机检通过，无占位证明、无自造公理；文末附 `#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorAssembly

open Quantum
open scoped BigOperators

/-! ## 第 1 级：测量好 ⇒ 恢复阶 ⇒ 得因子 -/

/-- **第 1 级（加强版）**：连分数恢复条件给出阶 `r`（`recover_order`），
非平凡平方根给出非平凡真因子（`miller_split`）。两部分独立：gcd 部分与 `k` 无关。 -/
theorem factor_from_good_measurement_full
    {n k s r N x : ℕ} (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hr2 : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (h : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1))
    (hN : 1 < N) (hsq : N ∣ x ^ 2 - 1) (hm1 : ¬ N ∣ x - 1) (hp1 : ¬ N ∣ x + 1) :
    (1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N) ∧
      (∃ m : ℕ, ((s : ℚ) / (r : ℚ)) = ((k : ℝ) / (2 : ℝ) ^ n).convergent m ∧
        ((s : ℚ) / (r : ℚ)).den = r) := by
  have hrec := ShorRecover.recover_order hr hcop hr2 h
  have hmil := Miller.miller_split hN hsq hm1 hp1
  exact ⟨⟨hmil.1, hmil.2.1⟩, hrec⟩

/-- **第 1 级：从"好的测量"到因子**。

组合 `ShorRecover.recover_order`（收敛项分母 = 阶 `r`）与
`Miller.miller_split`（非平凡平方根 $\Rightarrow$ 非平凡真因子）。 -/
theorem factor_from_good_measurement
    {n k s r N x : ℕ} (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hr2 : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (h : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1))
    (hN : 1 < N) (hsq : N ∣ x ^ 2 - 1) (hm1 : ¬ N ∣ x - 1) (hp1 : ¬ N ∣ x + 1) :
    1 < Nat.gcd (x - 1) N ∧ Nat.gcd (x - 1) N < N :=
  (factor_from_good_measurement_full hr hcop hr2 h hN hsq hm1 hp1).1

/-! ## 第 2 级：成功概率与重复 -/

/-- 一次选择模型：验证集合取 `Count.goodSet n r`（余数与 `r` 互素的测量结果），
即 Shor 求阶一次选择中"经典后处理通过"的集合。 -/
def shorChoice (n r : ℕ) : Shor.ShorOneChoice n :=
  ⟨fun k => decide (k ∈ Count.goodSet n r)⟩

/-- 一次选择的成功概率非负。 -/
theorem successProb_nonneg {n : ℕ} (S : Shor.ShorOneChoice n) :
    0 ≤ Shor.successProb S := by
  unfold Shor.successProb
  positivity

/-- 命中数不超过总数 `2^n`。 -/
theorem successCount_le_pow {n : ℕ} (g : Fin (2 ^ n) → Bool) :
    Quantum.successCount n g ≤ 2 ^ n := by
  unfold Quantum.successCount
  have h := Finset.card_filter_le (s := Finset.univ)
    (p := fun k : Fin (2 ^ n) => g k = true)
  simpa using h

/-- 一次选择的成功概率不超过 `1`。 -/
theorem successProb_le_one {n : ℕ} (S : Shor.ShorOneChoice n) :
    Shor.successProb S ≤ 1 := by
  unfold Shor.successProb
  rw [div_le_one (pow_pos (by norm_num) n)]
  have h := successCount_le_pow S.good
  have h' : ((Quantum.successCount n S.good : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast h
  simpa using h'

/-- **单次成功概率下界**：一次选择（验证 = `goodSet n r`）的成功概率
$\ge\varphi(r)/(4r)$（`ShorProb.shor_success_prob_ge` 的重新包装）。 -/
theorem shor_single_run_bound {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    (r.totient : ℝ) / (4 * r) ≤ Shor.successProb (shorChoice n r) :=
  ShorProb.shor_success_prob_ge (n := n) (r := r) hr hn

/-- 由 `φ(r) ≥ 1` 得到的弱形式下界：`1/(4r)`。 -/
theorem shor_single_run_bound' {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    (1 : ℝ) / (4 * r) ≤ Shor.successProb (shorChoice n r) := by
  have hphi : (1 : ℝ) ≤ (r.totient : ℝ) := by
    have h1 : 1 ≤ r.totient := by
      have h0 := Nat.totient_pos.mpr hr
      omega
    exact_mod_cast h1
  have h4r : (0 : ℝ) < 4 * (r : ℝ) := by positivity
  have h : (1 : ℝ) / (4 * r) ≤ (r.totient : ℝ) / (4 * r) :=
    div_le_div_of_nonneg_right hphi (le_of_lt h4r)
  exact le_trans h (shor_single_run_bound hr hn)

/-- **第 2 级：成功概率与重复**。

单次成功概率 $\ge\varphi(r)/(4r)$；重复 `t` 次的全失败概率
$\le(1-\varphi(r)/(4r))^t$；并且多跑一次失败概率不增
（`Amplify.repeat_improves` 的实例）。 -/
theorem shor_success_with_repetition {n r : ℕ} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n)
    (t : ℕ) :
    (r.totient : ℝ) / (4 * r) ≤ Shor.successProb (shorChoice n r) ∧
      Amplify.failProb (Shor.successProb (shorChoice n r)) t
        ≤ (1 - (r.totient : ℝ) / (4 * r)) ^ t ∧
      Amplify.failProb (Shor.successProb (shorChoice n r)) (t + 1)
        ≤ Amplify.failProb (Shor.successProb (shorChoice n r)) t := by
  have hsingle := shor_single_run_bound (n := n) (r := r) hr hn
  have hp0 : 0 ≤ Shor.successProb (shorChoice n r) := successProb_nonneg _
  have hp1 : Shor.successProb (shorChoice n r) ≤ 1 := successProb_le_one _
  refine ⟨hsingle, ?_, Amplify.repeat_improves _ hp0 hp1 t⟩
  have hbase : 0 ≤ 1 - Shor.successProb (shorChoice n r) := by linarith
  have hle : 1 - Shor.successProb (shorChoice n r) ≤ 1 - (r.totient : ℝ) / (4 * r) := by
    linarith
  simpa [Amplify.failProb] using pow_le_pow_left₀ hbase hle t

/-! ## 量子部分的组装：除一次测量外全是酉操作 -/

/-- **量子部分组装**：QFT 矩阵（`QFT.qft_unitary'`）与模幂置换矩阵
（`Modexp.modexp_unitary`）都是酉矩阵——"求阶电路中除最后一次测量外全是酉操作"。 -/
theorem shor_quantum_steps_unitary {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) (x n : ℕ) :
    star (QFT.qftMatrix n) * QFT.qftMatrix n = 1 ∧
      star (Perm.permMatrix (Modexp.modexpEquiv a x)) *
        Perm.permMatrix (Modexp.modexpEquiv a x) = 1 :=
  ⟨QFT.qft_unitary' n, Modexp.modexp_unitary a x⟩

/-- 测量层：一次选择模型 `S` 的成功概率恰为"命中集合的 Born 概率之和"
（`Shor.shor_is_one_choice'`）。 -/
theorem shor_measurement_success_prob {n : ℕ} (S : Shor.ShorOneChoice n) :
    (∑ k, (if S.good k = true then
        Quantum.probAt (Quantum.uniform n (ArbN.hAmp n)) k else 0)) =
      Shor.successProb S :=
  Shor.shor_is_one_choice' S

/-! ## 第 3 级：端到端骨架（条件形式） -/

/-- **条件版"分解 ∈ BQP"**：存在一次选择模型 `S`（量子求阶 + 经典后处理的一次测量），
其单次成功概率 `≥ p`，且 `t` 次重复的**全失败**概率 `≤ (1-p)^t`；
同时经典后处理输出 `N` 的非平凡真因子。 -/
def FactorInBQP (n N : ℕ) (p : ℝ) : Prop :=
  (∃ S : Shor.ShorOneChoice n, p ≤ Shor.successProb S ∧
      ∀ t : ℕ, Amplify.failProb (Shor.successProb S) t ≤ (1 - p) ^ t) ∧
    ∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N

/-- 第 3 级的三个显式输入假设。

* (i) 求阶归约（`x` 给出非平凡平方根——完整 Shor 中 `x = a^{r/2} mod N`，由阶 `r` 得到）；
* (iii) 连分数成功条件（测量值 `k`、`s/r` 的误差与规模条件）；
* (ii) QFT 峰值测量的成功概率下界 `p`。 -/
structure EndToEndInput (n N : ℕ) where
  /-- (i) 求阶归约给出的非平凡平方根 `x`。 -/
  x : ℕ
  hsq : N ∣ x ^ 2 - 1
  hxm1 : ¬ N ∣ x - 1
  hxp1 : ¬ N ∣ x + 1
  /-- (iii) 连分数成功条件。 -/
  k : ℕ
  s : ℕ
  r : ℕ
  hr : 0 < r
  hcop : Nat.Coprime s r
  hscale : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1)
  herr : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1)
  /-- (ii) QFT 峰值测量成功概率假设 `p`。 -/
  p : ℝ
  hp_nonneg : 0 ≤ p
  hp_peak : p ≤ Shor.successProb (shorChoice n r)

/-- **概率部分的接口**：由 `p ≤ successProb S₀` 得到
`∃ S, p ≤ successProb S ∧ ∀ t, failProb (successProb S) t ≤ (1-p)^t`。 -/
theorem exists_choice_with_repeat_bound {n : ℕ} {S₀ : Shor.ShorOneChoice n} {p : ℝ}
    (_hp0 : 0 ≤ p) (hpeak : p ≤ Shor.successProb S₀) :
    ∃ S : Shor.ShorOneChoice n, p ≤ Shor.successProb S ∧
      ∀ t : ℕ, Amplify.failProb (Shor.successProb S) t ≤ (1 - p) ^ t := by
  refine ⟨S₀, hpeak, fun t => ?_⟩
  have hp1 : Shor.successProb S₀ ≤ 1 := successProb_le_one S₀
  have hb : 0 ≤ 1 - Shor.successProb S₀ := by linarith
  have hle : 1 - Shor.successProb S₀ ≤ 1 - p := by linarith
  simpa [Amplify.failProb] using pow_le_pow_left₀ hb hle t

/-- **第 3 级（完整结论）**：给定 (i)(ii)(iii)，

* 连分数后处理恢复出阶 `r`（`ShorRecover.recover_order`）；
* `N` 有非平凡真因子（`Miller.miller_split`）；
* 存在一次选择模型 `S` 使 `p ≤ successProb S`，且 `t` 次重复全失败概率 `≤ (1-p)^t`。 -/
theorem shor_end_to_end_conditional_full (n N : ℕ) (hN : 1 < N)
    (I : EndToEndInput n N) :
    (∃ m : ℕ, ((I.s : ℚ) / (I.r : ℚ)) = ((I.k : ℝ) / (2 : ℝ) ^ n).convergent m ∧
        ((I.s : ℚ) / (I.r : ℚ)).den = I.r) ∧
      (1 < Nat.gcd (I.x - 1) N ∧ Nat.gcd (I.x - 1) N < N ∧
        Nat.gcd (I.x - 1) N ∣ N) ∧
      (∃ S : Shor.ShorOneChoice n, I.p ≤ Shor.successProb S ∧
        ∀ t : ℕ, Amplify.failProb (Shor.successProb S) t ≤ (1 - I.p) ^ t) := by
  obtain ⟨⟨hg1, hg2⟩, hrec⟩ :=
    factor_from_good_measurement_full I.hr I.hcop I.hscale I.herr hN
      I.hsq I.hxm1 I.hxp1
  have hdvd := (Miller.miller_split hN I.hsq I.hxm1 I.hxp1).2.2
  exact ⟨hrec, ⟨hg1, hg2, hdvd⟩,
    exists_choice_with_repeat_bound I.hp_nonneg I.hp_peak⟩

/-- **第 3 级：端到端骨架（条件形式）**。

把"分解 ∈ BQP"写成条件定理：输入 (i) 求阶归约、(ii) 峰值测量成功概率 `p`、
(iii) 连分数成功条件，输出 `FactorInBQP n N p`。 -/
theorem shor_end_to_end_conditional (n N : ℕ) (hN : 1 < N)
    (I : EndToEndInput n N) : FactorInBQP n N I.p := by
  obtain ⟨_hrec, ⟨hg1, hg2, hdvd⟩, hprob⟩ :=
    shor_end_to_end_conditional_full n N hN I
  exact ⟨hprob, Nat.gcd (I.x - 1) N, hg1, hg2, hdvd⟩

/-- **第 3 级（概率部分无条件版）**：把 (ii) 换成已机检的
`φ(r)/(4r)` 下界（`ShorProb.shor_success_prob_ge`，需 `2r ≤ 2^n`）；
其余条件 (i)(iii) 仍作为显式假设。 -/
theorem shor_end_to_end_phi {n N : ℕ} (hN : 1 < N) {x k s r : ℕ}
    (hsq : N ∣ x ^ 2 - 1) (hxm1 : ¬ N ∣ x - 1) (hxp1 : ¬ N ∣ x + 1)
    (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hscale : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (herr : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1))
    (hnr : 2 * r ≤ 2 ^ n) :
    FactorInBQP n N ((r.totient : ℝ) / (4 * r)) :=
  shor_end_to_end_conditional n N hN
    { x := x, hsq := hsq, hxm1 := hxm1, hxp1 := hxp1
      k := k, s := s, r := r, hr := hr, hcop := hcop
      hscale := hscale, herr := herr
      p := (r.totient : ℝ) / (4 * r)
      hp_nonneg := by positivity
      hp_peak := shor_single_run_bound hr hnr }

/-- **第 3 级（平铺假设版）**：与 `shor_end_to_end_conditional` 相同，但把
`EndToEndInput` 的三个接口平铺为显式假设；结论直接给出题目要求的两条输出：
存在一次选择模型 `S` 使成功概率 `≥ p`（重复 `t` 次失败概率 `≤ (1-p)^t`），
并且 `N` 有非平凡真因子。 -/
theorem shor_end_to_end_output {n N x k s r : ℕ} (hN : 1 < N)
    (hsq : N ∣ x ^ 2 - 1) (hxm1 : ¬ N ∣ x - 1) (hxp1 : ¬ N ∣ x + 1)
    (hr : 0 < r) (hcop : Nat.Coprime s r)
    (hscale : 2 * (r : ℝ) ^ 2 < (2 : ℝ) ^ (n + 1))
    (herr : |(k : ℝ) / (2 : ℝ) ^ n - (s : ℝ) / (r : ℝ)| < 1 / (2 : ℝ) ^ (n + 1))
    {p : ℝ} (hp_nonneg : 0 ≤ p)
    (hpeak : p ≤ Shor.successProb (shorChoice n r)) :
    (∃ S : Shor.ShorOneChoice n, p ≤ Shor.successProb S ∧
        ∀ t : ℕ, Amplify.failProb (Shor.successProb S) t ≤ (1 - p) ^ t) ∧
      ∃ d : ℕ, 1 < d ∧ d < N ∧ d ∣ N := by
  have h := shor_end_to_end_conditional n N hN
    { x := x, hsq := hsq, hxm1 := hxm1, hxp1 := hxp1
      k := k, s := s, r := r, hr := hr, hcop := hcop
      hscale := hscale, herr := herr
      p := p, hp_nonneg := hp_nonneg, hp_peak := hpeak }
  exact ⟨h.1, h.2⟩

/-- **条件版"分解 ∈ BQP"（全局形式）**：若对每个 `N > 1` 都给出 (i)(ii)(iii)
的输入假设族，则对每个 `N > 1` 存在 `n` 与概率下界 `p`，使
`FactorInBQP n N p` 成立。 -/
theorem shor_factorization_in_BQP_conditional
    (hinput : ∀ N : ℕ, 1 < N → ∃ n : ℕ, Nonempty (EndToEndInput n N)) :
    ∀ N : ℕ, 1 < N → ∃ n : ℕ, ∃ p : ℝ, FactorInBQP n N p := by
  intro N hN
  obtain ⟨n, ⟨I⟩⟩ := hinput N hN
  exact ⟨n, I.p, shor_end_to_end_conditional n N hN I⟩

end ShorAssembly
end QC

/-! ## 公理审计：所有主定理均只依赖标准公理 -/

#print axioms QC.ShorAssembly.factor_from_good_measurement
#print axioms QC.ShorAssembly.shor_success_with_repetition
#print axioms QC.ShorAssembly.shor_quantum_steps_unitary
#print axioms QC.ShorAssembly.shor_end_to_end_conditional_full
#print axioms QC.ShorAssembly.shor_end_to_end_conditional
#print axioms QC.ShorAssembly.shor_end_to_end_phi
#print axioms QC.ShorAssembly.shor_end_to_end_output
#print axioms QC.ShorAssembly.shor_factorization_in_BQP_conditional
