/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorMinimal
import QC.Amplify
import QC.PTime

/-!
# 框架内的 $\mathbf{BQP}_F$ 类与误差放大（`QC.BQPClass`）

计划 S2a：在框架内定义 **$\mathbf{BQP}_F$ 类**（一次选择 + 验证 + 有界错误），并机检
**误差放大**：重复 $t$ 次把错误从 $\le 1/3$ 降到 $\le (1/3)^t$。

## 主要内容

* **第 1 级（错误界与重复）**
  - `errProb p t = (1-p)^t`：$t$ 次独立运行的**全部失败**概率；
  - `errProb_nonneg`、`errProb_zero`、`errProb_succ`、`errProb_antitone`、
    `errProb_antitoneOn`；
  - `errProb_mul_one_add_le_one`：Bernoulli 型界 $(1-p)^t(1+tp)\le 1$（$0\le p\le 1$）；
  - **`amplification`**：对**任意** $p>0$，存在**显式**的 $t$ 使 `errProb p t ≤ 1/3`：
    $p\ge 1$ 取 $t=1$；$0<p<1$ 取 $t=\lceil 2/p\rceil_\mathbb{N}$（由 Bernoulli 型界）。

* **第 2 级（一次选择 + 多项式时间 + 有界错误）**
  - `BQPMachine n`：一次选择装置 `S : Shor.ShorOneChoice n`（唯一一次测量，均匀 $2^n$ 选一）、
    多项式时间界 `poly`（`CBTMPoly.IsPolynomial`，作为**形式化假设**携带）、
    声明的成功概率 `goodProb` 及 `successProb S = goodProb`、错误界 `1 - goodProb ≤ 1/3`；
  - 派生：`goodProb_nonneg`、`goodProb_le_one`、`goodProb_ge_two_thirds`、
    `err_le_one_third`、`failProb_le_pow_third`；
  - `repeatEquiv` / `repeatGood` / `repeatChoice`：**具体的 $t$ 次重复装置**——结果空间
    $(\mathrm{Fin}(2^n))^t \simeq \mathrm{Fin}(2^{n\cdot t})$，"至少一次命中"即成功；
  - **`successProb_repeat`**（精确值）：$t$ 次重复的成功概率 $=1-(1-p)^t$（$p$ 为单次成功率），
    计数证明：全失败结果数 $=(2^n-|\mathrm{good}|)^t$；
  - `BQPMachine.repeated`：$t\ge 1$ 次重复仍是 `BQPMachine`（层数 $n\cdot t$，时间界 $t\cdot\mathrm{poly}$）；
  - **`BQPMachine.repeat_error_le`**：重复后的错误 $\le (1/3)^t$。

* **第 3 级（语言类与放大后的类封闭）**
  - `acceptProb`：一次选择验证器的接受概率；
  - `DecidesWithError L n V ε`：词索引的一次选择验证器以**单侧误差** `ε` 判定 `L`
    （正例上失败概率 $\le\varepsilon$；负例上从不接受，即完美可靠性）；
  - `InBQPWithError L ε`、`InBQP L := InBQPWithError L (1/3)`（抽象定义）；
  - `InBQPWithError_mono`、`InBQPWithError.exists_bqpMachine`、
    `BQPMachine.inBQP_univ`、`InBQP_univ`、`InBQP_empty`、
    **`InBQP_error_zero`**（成功概率 $=1$ 的装置如 `ShorAll` 错误为 $0\le 1/3$）；
  - **`InBQP_amplified`**：`L ∈ InBQP` 时，对任意 `t`，$t$ 次重复的版本满足
    `InBQPWithError L ((1/3)^t)`——即误差从 $\le 1/3$ 降到 $\le(1/3)^t$；
  - `InBQP_amplified_witness`：显式给出 $t$ 次重复的验证器与误差界；
  - `InBQP_amplified_closed`：放大后的版本仍属于 `InBQP`（$t\ge 1$ 时 $(1/3)^t\le 1/3$）；
  - `PTime_InBQP_contrast`：与 `PTime.InPUniform` 的对照（定义级）。

* **第 4 级（诚实标注，见下）**

## 诚实标注（重要）

1. **缺均匀电路族（S2b，未做）**。本模块的 `InBQP` 是**抽象类**：层数 `n`、词索引的一次选择
   装置与验证器 `V` 都是**形式参数**，没有"由统一电路族生成"的约束；多项式时间界 `time` 也只是
   随类携带的数据（`CBTMPoly.IsPolynomial`），并未与验证器的计算复杂度连接。因此该定义是对经典
   $\mathbf{BQP}$ 的**过近似**，不能把它当作经典 BQP 的刻画；补齐这一点需要 S2b
   （均匀电路族 + 通用机器 / 编译器）。
2. **一般 $r$ 的成功概率转 $2/3$（S3 的接口）**。`QC.ShorCombine` 机检了
   `goodProb_mul_winMass_ge_phi_div`：$\varphi(r)/(\pi^2 r)\le \mathrm{goodProb}(N)\cdot\mathrm{winMass}$
   （由 `goodProb_ge_half` 的 $1/2$ 与窗口质量下界的 $2/\pi^2$ 相乘得到；S3 端到端记法中的
   $\varphi(r)/(6\pi^2 r)$ 量级即此）。一般 $r$ 下该下界可以很小，把它转成
   $2/3$ 需要 $O(\log\log r)$ 次重复（用本模块 `amplification` / `errProb` 的算术）；
   这一步的**端到端组装**不在本文件范围内。
3. **单侧误差 vs 双侧误差**。`BQPMachine.herr : 1 - goodProb ≤ 1/3` 是**单侧**（算法成功事件）
   的错误界；重复得到的 $(1/3)^t$ 界正是"$t$ 次全失败"的概率。双侧有界错误的放大需要多数表决
   与 Chernoff / 二项分布估计（得到的是 $2^{-\Theta(t)}$ 型界而非 $(1/3)^t$），本文件未做。
4. **与 `PTime.InPUniform` 的对照**。P 是"**确定性** + 统一多项式时间"（`InPUniform`：存在统一
   多项式 `p`，机器在每个输入上 `p w.length` 步内确定性停机并判定 `L`）；本文件的
   $\mathbf{BQP}_F$ 是"**一次选择** + 多项式时间 + **有界错误**"——概率性只来自唯一一次测量，
   其余步骤确定。两者机器模型接口不同（CBTM 与一次选择装置），本文件不建立二者间的包含关系。
5. **不使用** `sorry` / `admit` / 自造 axiom / `native_decide`；文末附 `#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace BQPClass

open Quantum Shor ShorMinimal

/-! ## 第 1 级：错误界与重复 -/

/-- `t` 次独立运行的**全部失败**概率：`errProb p t = (1-p)^t`（`p` 为单次成功概率）。 -/
noncomputable def errProb (p : ℝ) (t : ℕ) : ℝ := (1 - p) ^ t

/-- `errProb` 与 `QC.Amplify.failProb` 是同一个函数（定义展开）。 -/
theorem errProb_eq_failProb (p : ℝ) (t : ℕ) :
    errProb p t = Amplify.failProb p t := rfl

/-- `t = 0` 次运行时"全部失败"是空事件，概率为 `1`。 -/
theorem errProb_zero (p : ℝ) : errProb p 0 = 1 := by
  simp [errProb]

/-- 递推：`errProb p (t+1) = errProb p t * (1-p)`。 -/
theorem errProb_succ (p : ℝ) (t : ℕ) :
    errProb p (t + 1) = errProb p t * (1 - p) := by
  unfold errProb
  rw [pow_succ]

/-- 概率在 `[0,1]` 中时，`errProb` 非负。 -/
theorem errProb_nonneg {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    0 ≤ errProb p t := by
  unfold errProb
  exact pow_nonneg (by linarith) t

/-- **错误界对单次成功概率单调（反单调）**：`p ≤ q ≤ 1` 时 `errProb q t ≤ errProb p t`。 -/
theorem errProb_antitone {p q : ℝ} (hpq : p ≤ q) (hq : q ≤ 1) (t : ℕ) :
    errProb q t ≤ errProb p t := by
  unfold errProb
  exact pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - q) (by linarith : 1 - q ≤ 1 - p) t

/-- `errProb · t` 在 `(-∞, 1]` 上反单调（`AntitoneOn` 形式）。 -/
theorem errProb_antitoneOn (t : ℕ) :
    AntitoneOn (fun p : ℝ => errProb p t) (Set.Iic 1) := by
  intro a _ b hb hab
  exact errProb_antitone hab hb t

/-- **Bernoulli 型界**：当 `0 ≤ p ≤ 1` 时，`(1-p)^t · (1 + t·p) ≤ 1`。

证明用归纳：`(1-p)(1+(t+1)p) ≤ 1+tp`（展开后为 `-(t+1)p² ≤ 0`）。 -/
theorem errProb_mul_one_add_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    errProb p t * (1 + (t : ℝ) * p) ≤ 1 := by
  induction t with
  | zero => simp [errProb]
  | succ t ih =>
    have hsq : (0 : ℝ) ≤ ((t : ℝ) + 1) * p ^ 2 := by positivity
    have hbase : (1 - p) * (1 + ((t : ℝ) + 1) * p) ≤ 1 + (t : ℝ) * p := by
      nlinarith [hsq]
    have hnn : 0 ≤ errProb p t := errProb_nonneg hp0 hp1 t
    have hstep : errProb p (t + 1) * (1 + ((t + 1 : ℕ) : ℝ) * p)
        = errProb p t * ((1 - p) * (1 + ((t : ℝ) + 1) * p)) := by
      rw [errProb_succ]
      push_cast
      ring
    rw [hstep]
    calc errProb p t * ((1 - p) * (1 + ((t : ℝ) + 1) * p))
        ≤ errProb p t * (1 + (t : ℝ) * p) := mul_le_mul_of_nonneg_left hbase hnn
      _ ≤ 1 := ih

/-- **成功概率至少 `2/3` 时，`t` 次全失败概率不超过 `(1/3)^t`**。 -/
theorem errProb_le_pow_third {p : ℝ} (hp : 2 / 3 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    errProb p t ≤ (1 / 3 : ℝ) ^ t := by
  unfold errProb
  exact pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith : 1 - p ≤ 1 / 3) t

/-- **误差放大（第 1 级核心）**：任意正的成功概率 `p > 0`，重复次数不超过显式构造的 `t`
即可把全失败概率压到 `1/3` 以下。

构造：`p ≥ 1` 时 `t = 1`（`1-p ≤ 0`）；`0 < p < 1` 时 `t = ⌈2/p⌉₊`
（由 `2 ≤ t·p` 得 `3 ≤ 1+t·p`，配合 `errProb_mul_one_add_le_one`）。 -/
theorem amplification {p : ℝ} (hp : 0 < p) : ∃ t : ℕ, errProb p t ≤ 1 / 3 := by
  by_cases hp1 : 1 ≤ p
  · refine ⟨1, ?_⟩
    have h : errProb p 1 = 1 - p := by simp [errProb]
    rw [h]
    linarith
  · have hp1' : p < 1 := not_le.mp hp1
    have hp_le : p ≤ 1 := le_of_lt hp1'
    refine ⟨Nat.ceil (2 / p), ?_⟩
    have hceil : 2 / p ≤ ((Nat.ceil (2 / p) : ℕ) : ℝ) :=
      Nat.gc_ceil_coe.le_u_l (2 / p)
    have htp : 2 ≤ ((Nat.ceil (2 / p) : ℕ) : ℝ) * p := by
      have h2 : (2 / p) * p = 2 := by
        field_simp
      calc (2 : ℝ) = (2 / p) * p := h2.symm
        _ ≤ ((Nat.ceil (2 / p) : ℕ) : ℝ) * p :=
            mul_le_mul_of_nonneg_right hceil (le_of_lt hp)
    have hmul := errProb_mul_one_add_le_one (le_of_lt hp) hp_le (Nat.ceil (2 / p))
    have h3 : (3 : ℝ) ≤ 1 + ((Nat.ceil (2 / p) : ℕ) : ℝ) * p := by linarith
    have hnn : 0 ≤ errProb p (Nat.ceil (2 / p)) := errProb_nonneg (le_of_lt hp) hp_le _
    have h4 : 3 * errProb p (Nat.ceil (2 / p))
        ≤ errProb p (Nat.ceil (2 / p)) * (1 + ((Nat.ceil (2 / p) : ℕ) : ℝ) * p) := by
      have := mul_le_mul_of_nonneg_left h3 hnn
      linarith
    linarith

/-- `Amplify.failProb` 版本的误差放大。 -/
theorem amplification_failProb {p : ℝ} (hp : 0 < p) :
    ∃ t : ℕ, Amplify.failProb p t ≤ 1 / 3 := by
  obtain ⟨t, ht⟩ := amplification hp
  exact ⟨t, by rwa [← errProb_eq_failProb]⟩

/-! ## 第 2 级：一次选择 + 多项式时间 + 有界错误 -/

/-- 框架内的**单次运行 BQP 机器**：一次选择装置 `S`（唯一一次测量，均匀 $2^n$ 选一）、
多项式时间界 `poly`（形式化假设）、声明的成功概率 `goodProb` 与错误界 `1 - goodProb ≤ 1/3`。 -/
structure BQPMachine (n : ℕ) where
  /-- 一次选择装置：唯一一次测量的结果集合（均匀 $2^n$ 选一）。 -/
  S : Shor.ShorOneChoice n
  /-- 多项式时间界（以输入长度为自变量的界函数）。 -/
  poly : ℕ → ℕ
  /-- 时间界是多形式的（`CBTMPoly.IsPolynomial`）。 -/
  isPoly : CBTMPoly.IsPolynomial poly
  /-- 声明的单次成功概率。 -/
  goodProb : ℝ
  /-- 声明的成功概率等于一次选择装置的确切成功概率。 -/
  hprob : Shor.successProb S = goodProb
  /-- **有界错误**：失败概率不超过 `1/3`。 -/
  herr : 1 - goodProb ≤ 1 / 3

namespace BQPMachine

/-- 机器的成功概率就是 `goodProb`。 -/
theorem successProb_eq {n : ℕ} (M : BQPMachine n) : Shor.successProb M.S = M.goodProb :=
  M.hprob

/-- 成功概率非负。 -/
theorem goodProb_nonneg {n : ℕ} (M : BQPMachine n) : 0 ≤ M.goodProb := by
  rw [← M.hprob]
  exact successProb_nonneg M.S

/-- 成功概率不超过 `1`。 -/
theorem goodProb_le_one {n : ℕ} (M : BQPMachine n) : M.goodProb ≤ 1 := by
  rw [← M.hprob]
  exact successProb_le_one M.S

/-- **有界错误**：成功概率至少 `2/3`。 -/
theorem goodProb_ge_two_thirds {n : ℕ} (M : BQPMachine n) : 2 / 3 ≤ M.goodProb := by
  have := M.herr
  linarith

/-- 失败概率（错误）不超过 `1/3`。 -/
theorem err_le_one_third {n : ℕ} (M : BQPMachine n) :
    1 - Shor.successProb M.S ≤ 1 / 3 := by
  rw [M.hprob]
  exact M.herr

/-- 机器的错误即 `errProb M.goodProb 1`。 -/
theorem err_eq {n : ℕ} (M : BQPMachine n) : 1 - M.goodProb = errProb M.goodProb 1 := by
  simp [errProb]

/-- **重复 `t` 次后仍失败的概率**：`t` 次独立运行全部失败的概率为
`Amplify.failProb M.goodProb t = errProb M.goodProb t`。 -/
theorem failProb_eq_errProb {n : ℕ} (M : BQPMachine n) (t : ℕ) :
    Amplify.failProb M.goodProb t = errProb M.goodProb t := rfl

/-- **单次机器的重复失败界**：`t` 次重复的全失败概率不超过 `(1/3)^t`。 -/
theorem failProb_le_pow_third {n : ℕ} (M : BQPMachine n) (t : ℕ) :
    Amplify.failProb M.goodProb t ≤ (1 / 3 : ℝ) ^ t := by
  rw [M.failProb_eq_errProb]
  exact errProb_le_pow_third M.goodProb_ge_two_thirds M.goodProb_le_one t

end BQPMachine

/-! ## 第 2 级：具体的 $t$ 次重复装置 -/

/-- 把 `t` 次独立结果 `(Fin t → Fin (2^n))` 编码进 `Fin (2^(n*t))`。 -/
noncomputable def repeatEquiv (n t : ℕ) : (Fin t → Fin (2 ^ n)) ≃ Fin (2 ^ (n * t)) :=
  (Fintype.equivFin (Fin t → Fin (2 ^ n))).trans
    (finCongr (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      exact (pow_mul 2 n t).symm))

/-- `t` 次独立重复的验证集：**至少有一次**命中即成功。 -/
noncomputable def repeatGood {n : ℕ} (g : Fin (2 ^ n) → Bool) (t : ℕ) :
    Fin (2 ^ (n * t)) → Bool :=
  fun k => by
    classical
    exact decide (∃ i : Fin t, g ((repeatEquiv n t).symm k i) = true)

/-- `t` 次重复的一次选择装置。 -/
noncomputable def repeatChoice {n : ℕ} (S : Shor.ShorOneChoice n) (t : ℕ) :
    Shor.ShorOneChoice (n * t) :=
  ⟨repeatGood S.good t⟩

/-- 重复装置的失败集合刻画：全失败 $\iff$ 每次结果都不在验证集中。 -/
theorem repeatGood_eq_false_iff {n : ℕ} (g : Fin (2 ^ n) → Bool) (t : ℕ)
    (k : Fin (2 ^ (n * t))) :
    repeatGood g t k = false ↔ ∀ i : Fin t, g ((repeatEquiv n t).symm k i) = false := by
  classical
  unfold repeatGood
  rw [decide_eq_false_iff_not, not_exists]
  exact forall_congr' (fun i => by cases g ((repeatEquiv n t).symm k i) <;> simp)

/-- **全失败计数**：`t` 次重复的全失败结果数等于 `(2^n - |good|)^t`。 -/
theorem card_bad_repeat {n : ℕ} (g : Fin (2 ^ n) → Bool) (t : ℕ) :
    (Finset.univ.filter (fun k : Fin (2 ^ (n * t)) => repeatGood g t k = false)).card
      = (2 ^ n - Quantum.successCount n g) ^ t := by
  classical
  let bad : Finset (Fin (2 ^ n)) := Finset.univ.filter (fun k => g k = false)
  have hbadcard : bad.card = 2 ^ n - Quantum.successCount n g := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ n)))) (p := fun k => g k = true)
    have hnot : (Finset.univ.filter (fun k : Fin (2 ^ n) => ¬ g k = true))
        = (Finset.univ.filter (fun k => g k = false)) := by
      apply Finset.filter_congr
      intro x _
      rw [Bool.not_eq_true]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at hpart
    have hsc : Quantum.successCount n g
        = (Finset.univ.filter (fun k : Fin (2 ^ n) => g k = true)).card := rfl
    dsimp only [bad]
    omega
  have e1 : {k : Fin (2 ^ (n * t)) // repeatGood g t k = false}
      ≃ {f : Fin t → Fin (2 ^ n) // ∀ i, g (f i) = false} :=
    Equiv.subtypeEquiv (repeatEquiv n t).symm
      (fun k => repeatGood_eq_false_iff g t k)
  have e2 : {f : Fin t → Fin (2 ^ n) // ∀ i, g (f i) = false}
      ≃ ((i : Fin t) → {x : Fin (2 ^ n) // g x = false}) :=
    Equiv.subtypePiEquivPi (p := fun (_ : Fin t) (x : Fin (2 ^ n)) => g x = false)
  have hsub : Fintype.card {x : Fin (2 ^ n) // g x = false} = bad.card := by
    rw [Fintype.card_subtype]
  calc (Finset.univ.filter (fun k : Fin (2 ^ (n * t)) => repeatGood g t k = false)).card
      = Fintype.card {k : Fin (2 ^ (n * t)) // repeatGood g t k = false} := by
        rw [Fintype.card_subtype]
    _ = Fintype.card ((i : Fin t) → {x : Fin (2 ^ n) // g x = false}) :=
        Fintype.card_congr (e1.trans e2)
    _ = ∏ i : Fin t, Fintype.card {x : Fin (2 ^ n) // g x = false} := Fintype.card_pi
    _ = (Fintype.card {x : Fin (2 ^ n) // g x = false}) ^ t := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = bad.card ^ t := by rw [hsub]
    _ = (2 ^ n - Quantum.successCount n g) ^ t := by rw [hbadcard]

/-- **成功计数**：`t` 次重复的命中数 `= 2^(n·t) - (2^n - |good|)^t`。 -/
theorem successCount_repeat {n : ℕ} (g : Fin (2 ^ n) → Bool) (t : ℕ) :
    Quantum.successCount (n * t) (repeatGood g t)
      = 2 ^ (n * t) - (2 ^ n - Quantum.successCount n g) ^ t := by
  classical
  have hbad := card_bad_repeat g t
  have hpart : Quantum.successCount (n * t) (repeatGood g t)
      + (Finset.univ.filter
          (fun k : Fin (2 ^ (n * t)) => repeatGood g t k = false)).card
      = 2 ^ (n * t) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ (n * t)))))
      (p := fun k => repeatGood g t k = true)
    have hnot :
        (Finset.univ.filter (fun k : Fin (2 ^ (n * t)) => ¬ repeatGood g t k = true))
        = (Finset.univ.filter (fun k => repeatGood g t k = false)) := by
      apply Finset.filter_congr
      intro x _
      rw [Bool.not_eq_true]
    rw [hnot, Finset.card_univ, Fintype.card_fin] at h
    have hsc : Quantum.successCount (n * t) (repeatGood g t)
        = (Finset.univ.filter
            (fun k : Fin (2 ^ (n * t)) => repeatGood g t k = true)).card := rfl
    omega
  rw [hbad] at hpart
  omega

/-- **重复装置成功概率的精确值**：$t$ 次独立重复（至少一次命中）的成功概率为
$1-(1-p)^t$，其中 $p$ 为单次成功概率。 -/
theorem successProb_repeat {n : ℕ} (S : Shor.ShorOneChoice n) (t : ℕ) :
    Shor.successProb (repeatChoice S t) = 1 - errProb (Shor.successProb S) t := by
  obtain ⟨g⟩ := S
  have hsc_le : Quantum.successCount n g ≤ 2 ^ n := ShorMinimal.successCount_le_pow g
  have hb : (2 ^ n - Quantum.successCount n g) ^ t ≤ 2 ^ (n * t) := by
    have h1 : 2 ^ n - Quantum.successCount n g ≤ 2 ^ n := Nat.sub_le _ _
    calc (2 ^ n - Quantum.successCount n g) ^ t ≤ (2 ^ n) ^ t :=
          Nat.pow_le_pow_left h1 t
      _ = 2 ^ (n * t) := (pow_mul 2 n t).symm
  have hmain : Shor.successProb (repeatChoice (⟨g⟩ : Shor.ShorOneChoice n) t)
      = 1 - errProb ((Quantum.successCount n g : ℝ) / (2 : ℝ) ^ n) t := by
    show Shor.successProb (⟨repeatGood g t⟩ : Shor.ShorOneChoice (n * t)) = _
    rw [ShorMinimal.successProb_eq_count, successCount_repeat,
      Nat.cast_sub hb, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hsc_le, Nat.cast_pow]
    norm_num
    rw [pow_mul]
    unfold errProb
    have hAne : ((2 : ℝ) ^ n) ^ t ≠ 0 := by positivity
    have hratio :
        (((2 : ℝ) ^ n) - (Quantum.successCount n g : ℝ)) ^ t / ((2 : ℝ) ^ n) ^ t
          = (1 - (Quantum.successCount n g : ℝ) / (2 : ℝ) ^ n) ^ t := by
      rw [← div_pow]
      congr 1
      rw [sub_div, div_self (by positivity : ((2 : ℝ) ^ n) ≠ 0)]
    rw [sub_div, div_self hAne, hratio]
  exact hmain

/-- **重复装置的接受概率**：`t` 次重复的接受概率为 `1 - errProb (单次接受概率) t`。 -/
theorem acceptProb_repeat {n : ℕ} (g : Fin (2 ^ n) → Bool) (t : ℕ) :
    Shor.successProb (repeatChoice (⟨g⟩ : Shor.ShorOneChoice n) t)
      = 1 - errProb (Shor.successProb (⟨g⟩ : Shor.ShorOneChoice n)) t :=
  successProb_repeat (⟨g⟩ : Shor.ShorOneChoice n) t

namespace BQPMachine

/-- **`t` 次重复的机器**（`t ≥ 1`）：层数 `n·t`，时间界 `t·poly`，成功概率 `1-(1-p)^t`。 -/
noncomputable def repeated {n : ℕ} (M : BQPMachine n) (t : ℕ) (ht : 1 ≤ t) :
    BQPMachine (n * t) where
  S := repeatChoice M.S t
  poly := fun m => t * M.poly m
  isPoly := CBTMPoly.isPolynomial_mul (CBTMPoly.isPolynomial_const t) M.isPoly
  goodProb := 1 - errProb M.goodProb t
  hprob := by
    show Shor.successProb (repeatChoice M.S t) = 1 - errProb M.goodProb t
    rw [successProb_repeat, M.hprob]
  herr := by
    have hle := errProb_le_pow_third M.goodProb_ge_two_thirds M.goodProb_le_one t
    have hpow : (1 / 3 : ℝ) ^ t ≤ 1 / 3 := by
      simpa using pow_le_pow_of_le_one
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1) ht
    show 1 - (1 - errProb M.goodProb t) ≤ 1 / 3
    linarith

/-- 重复机器的成功概率精确值：`1 - errProb M.goodProb t`。 -/
theorem repeat_goodProb {n : ℕ} (M : BQPMachine n) (t : ℕ) (ht : 1 ≤ t) :
    (M.repeated t ht).goodProb = 1 - errProb M.goodProb t := rfl

/-- **重复机器的误差**：`1 - goodProb = errProb M.goodProb t`。 -/
theorem repeat_err {n : ℕ} (M : BQPMachine n) (t : ℕ) (ht : 1 ≤ t) :
    1 - (M.repeated t ht).goodProb = errProb M.goodProb t := by
  rw [repeat_goodProb]
  ring

/-- 重复机器的"全失败概率"恰为单次机器的 `t` 次全失败概率。 -/
theorem repeat_failProb_eq {n : ℕ} (M : BQPMachine n) (t : ℕ) (ht : 1 ≤ t) :
    Amplify.failProb M.goodProb t = 1 - (M.repeated t ht).goodProb := by
  rw [M.failProb_eq_errProb, M.repeat_err]

/-- **核心：重复 `t` 次把错误从 `≤ 1/3` 降到 `≤ (1/3)^t`**（机器级版本）。 -/
theorem repeat_error_le {n : ℕ} (M : BQPMachine n) (t : ℕ) (ht : 1 ≤ t) :
    1 - (M.repeated t ht).goodProb ≤ (1 / 3 : ℝ) ^ t := by
  rw [repeat_err]
  exact errProb_le_pow_third M.goodProb_ge_two_thirds M.goodProb_le_one t

end BQPMachine

/-! ## 第 3 级：语言类（抽象定义）与放大后的类封闭 -/

/-- 一次选择验证器的**接受概率**：均匀测量结果落在验证集 `V` 中的概率。 -/
noncomputable def acceptProb {n : ℕ} (V : Fin (2 ^ n) → Bool) : ℝ :=
  Shor.successProb ⟨V⟩

/-- 接受概率非负。 -/
theorem acceptProb_nonneg {n : ℕ} (V : Fin (2 ^ n) → Bool) : 0 ≤ acceptProb V :=
  successProb_nonneg ⟨V⟩

/-- 接受概率不超过 `1`。 -/
theorem acceptProb_le_one {n : ℕ} (V : Fin (2 ^ n) → Bool) : acceptProb V ≤ 1 :=
  successProb_le_one ⟨V⟩

/-- 接受概率 = 命中数 / `2^n`。 -/
theorem acceptProb_eq_count {n : ℕ} (V : Fin (2 ^ n) → Bool) :
    acceptProb V = (Quantum.successCount n V : ℝ) / (2 : ℝ) ^ n := rfl

/-- `DecidesWithError L n V ε`：词索引的一次选择验证器 `V` 以**单侧误差** `ε` 判定 `L`：
正例上失败概率 $\le \varepsilon$；负例上从不接受（完美可靠性）。 -/
def DecidesWithError (L : Decision.Word → Prop) (n : ℕ)
    (V : Decision.Word → Fin (2 ^ n) → Bool) (ε : ℝ) : Prop :=
  (∀ w : Decision.Word, L w → 1 - acceptProb (V w) ≤ ε) ∧
    (∀ w : Decision.Word, ¬ L w → acceptProb (V w) = 0)

/-- **`InBQPWithError L ε`**（抽象类）：存在层数 `n`、多项式时间界 `time` 与词索引的
一次选择验证器 `V`，使 `V` 以单侧误差 `≤ ε` 判定 `L`。

诚实标注：验证器 `V` 与时间界 `time` 都是**形式参数**——`V` 没有计算复杂度约束
（缺均匀电路族，S2b 未做），`time` 只作为多项式数据携带。故这是对经典 BQP 的抽象近似。 -/
def InBQPWithError (L : Decision.Word → Prop) (ε : ℝ) : Prop :=
  ∃ (n : ℕ) (time : ℕ → ℕ), CBTMPoly.IsPolynomial time ∧
    ∃ V : Decision.Word → Fin (2 ^ n) → Bool, DecidesWithError L n V ε

/-- **框架内的 $\mathbf{BQP}_F$ 类**：一次选择 + 多项式时间 + 有界错误（错误 `≤ 1/3`）。 -/
def InBQP (L : Decision.Word → Prop) : Prop := InBQPWithError L (1 / 3)

/-- `InBQP` 的定义展开。 -/
theorem inBQP_iff (L : Decision.Word → Prop) :
    InBQP L ↔ InBQPWithError L (1 / 3) := Iff.rfl

/-- `InBQPWithError` 的定义展开。 -/
theorem inBQPWithError_iff (L : Decision.Word → Prop) (ε : ℝ) :
    InBQPWithError L ε ↔
      ∃ (n : ℕ) (time : ℕ → ℕ), CBTMPoly.IsPolynomial time ∧
        ∃ V : Decision.Word → Fin (2 ^ n) → Bool, DecidesWithError L n V ε :=
  Iff.rfl

/-- **误差界单调**：误差界放宽后仍是类成员。 -/
theorem inBQPWithError_mono {L : Decision.Word → Prop} {ε ε' : ℝ} (hε : ε ≤ ε')
    (h : InBQPWithError L ε) : InBQPWithError L ε' := by
  obtain ⟨n, time, hpoly, V, hcomp, hsound⟩ := h
  exact ⟨n, time, hpoly, V, fun w hw => le_trans (hcomp w hw) hε, hsound⟩

/-- `InBQPWithError` 的每个正例输入诱导一个单次运行的 `BQPMachine`（误差 `≤ ε ≤ 1/3`）。 -/
theorem InBQPWithError.exists_bqpMachine {L : Decision.Word → Prop} {ε : ℝ}
    (hε : ε ≤ 1 / 3) (h : InBQPWithError L ε) {w : Decision.Word} (hw : L w) :
    ∃ (n : ℕ), ∃ M : BQPMachine n, 1 - M.goodProb ≤ ε := by
  obtain ⟨n, time, hpoly, V, hcomp, _hsound⟩ := h
  refine ⟨n, ⟨⟨V w⟩, time, hpoly, acceptProb (V w), rfl, ?_⟩, ?_⟩
  · exact le_trans (hcomp w hw) hε
  · exact hcomp w hw

/-- `InBQP` 的每个正例输入诱导一个单次运行的 `BQPMachine`。 -/
theorem InBQP.exists_bqpMachine {L : Decision.Word → Prop} (h : InBQP L)
    {w : Decision.Word} (hw : L w) :
    ∃ (n : ℕ), ∃ M : BQPMachine n, 1 - M.goodProb ≤ 1 / 3 :=
  InBQPWithError.exists_bqpMachine le_rfl h hw

/-- 任意 `BQPMachine` 都给出 `InBQP` 对全集的成员资格（单侧误差只需正例上有界错误）。 -/
theorem BQPMachine.inBQP_univ {n : ℕ} (M : BQPMachine n) :
    InBQP (fun _ : Decision.Word => True) := by
  refine ⟨n, M.poly, M.isPoly, ?_⟩
  refine ⟨fun _ => M.S.good, ?_, ?_⟩
  · intro w _
    show 1 - Shor.successProb (⟨M.S.good⟩ : Shor.ShorOneChoice n) ≤ 1 / 3
    exact M.err_le_one_third
  · intro w hw
    exact absurd trivial hw

/-- **全集属于 `InBQP`**：验证器恒接受，正例上失败概率 `0`。 -/
theorem InBQP_univ : InBQP (fun _ : Decision.Word => True) := by
  refine ⟨0, fun _ => 0, CBTMPoly.isPolynomial_const 0, ?_⟩
  refine ⟨fun _ => (ShorMinimal.ShorAll 0).good, ?_, ?_⟩
  · intro w _
    show 1 - Shor.successProb (⟨(ShorMinimal.ShorAll 0).good⟩ : Shor.ShorOneChoice 0)
      ≤ 1 / 3
    rw [show Shor.successProb
        (⟨(ShorMinimal.ShorAll 0).good⟩ : Shor.ShorOneChoice 0) = 1 from
      ShorMinimal.successProb_shorAll]
    norm_num
  · intro w hw
    exact absurd trivial hw

/-- **空集属于 `InBQP`**：验证器恒拒绝，负例上从不接受。 -/
theorem InBQP_empty : InBQP (fun _ : Decision.Word => False) := by
  refine ⟨0, fun _ => 0, CBTMPoly.isPolynomial_const 0, ?_⟩
  refine ⟨fun _ _ => false, ?_, ?_⟩
  · intro w hw
    exact absurd hw id
  · intro w _
    show Shor.successProb (⟨(fun _ : Fin (2 ^ 0) => false)⟩ : Shor.ShorOneChoice 0) = 0
    exact (ShorMinimal.successProb_eq_zero_iff_forall_false _).mpr (fun _ => rfl)

/-- **成功概率 `= 1` 的装置（如 `ShorAll`）错误为 `0 ≤ 1/3`**：以 `0` 误差判定全集。 -/
theorem InBQP_error_zero_of_successProb_eq_one {n : ℕ} (S : Shor.ShorOneChoice n)
    (hS : Shor.successProb S = 1) :
    InBQPWithError (fun _ : Decision.Word => True) 0 := by
  refine ⟨n, fun _ => 0, CBTMPoly.isPolynomial_const 0, ?_⟩
  refine ⟨fun _ => S.good, ?_, ?_⟩
  · intro w _
    show 1 - Shor.successProb (⟨S.good⟩ : Shor.ShorOneChoice n) ≤ 0
    rw [show Shor.successProb (⟨S.good⟩ : Shor.ShorOneChoice n) = 1 from hS]
    norm_num
  · intro w hw
    exact absurd trivial hw

/-- **`InBQP_error_zero`**：`ShorAll`（恒真验证集，成功概率 `1`）给出错误 `0` 的类成员。 -/
theorem InBQP_error_zero :
    InBQPWithError (fun _ : Decision.Word => True) 0 :=
  InBQP_error_zero_of_successProb_eq_one (ShorMinimal.ShorAll 0)
    (ShorMinimal.successProb_shorAll)

/-- `InBQP_error_zero` 蕴含全集属于 `InBQP`（`0 ≤ 1/3`）。 -/
theorem InBQP_error_zero_mem : InBQP (fun _ : Decision.Word => True) :=
  inBQPWithError_mono (by norm_num : (0 : ℝ) ≤ 1 / 3) InBQP_error_zero

/-- **误差放大（类级）**：若 `L ∈ InBQPWithError ε`，则对任意 `t`，
$t$ 次重复的版本以误差 `ε^t` 判定 `L`。 -/
theorem InBQPWithError.amplified {L : Decision.Word → Prop} {ε : ℝ}
    (h : InBQPWithError L ε) (t : ℕ) :
    InBQPWithError L (ε ^ t) := by
  obtain ⟨n, time, hpoly, V, hcomp, hsound⟩ := h
  refine ⟨n * t, fun m => t * time m,
    CBTMPoly.isPolynomial_mul (CBTMPoly.isPolynomial_const t) hpoly, ?_⟩
  refine ⟨fun w => repeatGood (V w) t, ?_, ?_⟩
  · -- 正例：`1 - 接受概率 = errProb (单次接受概率) t ≤ ε^t`
    intro w hw
    have hval : acceptProb (n := n * t) (repeatGood (V w) t)
        = 1 - errProb (acceptProb (n := n) (V w)) t := by
      show Shor.successProb (repeatChoice (n := n) (⟨V w⟩ : Shor.ShorOneChoice n) t) = _
      rw [successProb_repeat]
      rfl
    rw [hval]
    have ha1 : acceptProb (n := n) (V w) ≤ 1 := acceptProb_le_one _
    have hle : 1 - acceptProb (n := n) (V w) ≤ ε := hcomp w hw
    have hnn : 0 ≤ 1 - acceptProb (n := n) (V w) := by linarith
    have hmain : errProb (acceptProb (n := n) (V w)) t ≤ ε ^ t := by
      have hpow := pow_le_pow_left₀ hnn hle t
      simpa [errProb] using hpow
    linarith
  · -- 负例：单次接受概率为 `0`，重复后仍为 `0`
    intro w hw
    have hval : acceptProb (n := n * t) (repeatGood (V w) t)
        = 1 - errProb (acceptProb (n := n) (V w)) t := by
      show Shor.successProb (repeatChoice (n := n) (⟨V w⟩ : Shor.ShorOneChoice n) t) = _
      rw [successProb_repeat]
      rfl
    rw [hval, hsound w hw]
    have h0 : errProb (0 : ℝ) t = 1 := by
      simp [errProb]
    rw [h0]
    norm_num

/-- **`InBQP_amplified`**：若 `L ∈ InBQP`（错误 `≤ 1/3`），则对任意 `t`，$t$ 次重复的
版本把错误从 `≤ 1/3` 降到 `≤ (1/3)^t`。 -/
theorem InBQP_amplified {L : Decision.Word → Prop} (h : InBQP L) (t : ℕ) :
    InBQPWithError L ((1 / 3 : ℝ) ^ t) :=
  InBQPWithError.amplified h t

/-- `InBQP_amplified` 的显式见证：存在层数 `n`、多项式时间界与词索引验证器 `V`，
正例上失败概率 `≤ (1/3)^t`，负例上从不接受。 -/
theorem InBQP_amplified_witness {L : Decision.Word → Prop} (h : InBQP L) (t : ℕ) :
    ∃ (n : ℕ) (time : ℕ → ℕ), CBTMPoly.IsPolynomial time ∧
      ∃ V : Decision.Word → Fin (2 ^ n) → Bool,
        (∀ w : Decision.Word, L w → 1 - acceptProb (V w) ≤ (1 / 3 : ℝ) ^ t) ∧
          (∀ w : Decision.Word, ¬ L w → acceptProb (V w) = 0) :=
  InBQP_amplified h t

/-- **放大后的版本仍属于 `InBQP`**（`t ≥ 1` 时 `(1/3)^t ≤ 1/3`）。 -/
theorem InBQP_amplified_closed {L : Decision.Word → Prop} (h : InBQP L) (t : ℕ)
    (ht : 1 ≤ t) : InBQP L := by
  have h' : InBQPWithError L ((1 / 3 : ℝ) ^ t) := InBQP_amplified h t
  refine inBQPWithError_mono ?_ h'
  simpa using pow_le_pow_of_le_one
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1) ht

/-! ## 第 3 级附加：与 P 类的对照（定义级） -/

/-- **P 与 BQP 的定义对照**：P 是"确定性 + 统一多项式时间"（`PTime.InPUniform`），
BQP 是"一次选择 + 多项式时间 + 有界错误"（`InBQP`）。两者都含全集与空集；本定理只记录
两个定义的形式，不建立二者之间的包含关系（机器模型接口不同，见文件头诚实标注 4）。 -/
theorem PTime_InBQP_contrast :
    PTime.InPUniform (fun _ : Decision.Word => True) ∧
      InBQP (fun _ : Decision.Word => True) ∧
        PTime.InPUniform (fun _ : Decision.Word => False) ∧
          InBQP (fun _ : Decision.Word => False) :=
  ⟨PTime.InPUniform_univ, InBQP_univ, PTime.InPUniform_empty, InBQP_empty⟩

end BQPClass
end QC

/-! ## 公理审计：全部公开定理均只依赖标准公理 -/

#print axioms QC.BQPClass.errProb_eq_failProb
#print axioms QC.BQPClass.errProb_zero
#print axioms QC.BQPClass.errProb_succ
#print axioms QC.BQPClass.errProb_nonneg
#print axioms QC.BQPClass.errProb_antitone
#print axioms QC.BQPClass.errProb_antitoneOn
#print axioms QC.BQPClass.errProb_mul_one_add_le_one
#print axioms QC.BQPClass.errProb_le_pow_third
#print axioms QC.BQPClass.amplification
#print axioms QC.BQPClass.amplification_failProb
#print axioms QC.BQPClass.BQPMachine.successProb_eq
#print axioms QC.BQPClass.BQPMachine.goodProb_nonneg
#print axioms QC.BQPClass.BQPMachine.goodProb_le_one
#print axioms QC.BQPClass.BQPMachine.goodProb_ge_two_thirds
#print axioms QC.BQPClass.BQPMachine.err_le_one_third
#print axioms QC.BQPClass.BQPMachine.err_eq
#print axioms QC.BQPClass.BQPMachine.failProb_eq_errProb
#print axioms QC.BQPClass.BQPMachine.failProb_le_pow_third
#print axioms QC.BQPClass.repeatEquiv
#print axioms QC.BQPClass.repeatGood
#print axioms QC.BQPClass.repeatChoice
#print axioms QC.BQPClass.repeatGood_eq_false_iff
#print axioms QC.BQPClass.card_bad_repeat
#print axioms QC.BQPClass.successCount_repeat
#print axioms QC.BQPClass.successProb_repeat
#print axioms QC.BQPClass.acceptProb_repeat
#print axioms QC.BQPClass.BQPMachine.repeated
#print axioms QC.BQPClass.BQPMachine.repeat_goodProb
#print axioms QC.BQPClass.BQPMachine.repeat_err
#print axioms QC.BQPClass.BQPMachine.repeat_failProb_eq
#print axioms QC.BQPClass.BQPMachine.repeat_error_le
#print axioms QC.BQPClass.acceptProb
#print axioms QC.BQPClass.acceptProb_nonneg
#print axioms QC.BQPClass.acceptProb_le_one
#print axioms QC.BQPClass.acceptProb_eq_count
#print axioms QC.BQPClass.DecidesWithError
#print axioms QC.BQPClass.InBQPWithError
#print axioms QC.BQPClass.InBQP
#print axioms QC.BQPClass.inBQP_iff
#print axioms QC.BQPClass.inBQPWithError_iff
#print axioms QC.BQPClass.inBQPWithError_mono
#print axioms QC.BQPClass.InBQPWithError.exists_bqpMachine
#print axioms QC.BQPClass.InBQP.exists_bqpMachine
#print axioms QC.BQPClass.BQPMachine.inBQP_univ
#print axioms QC.BQPClass.InBQP_univ
#print axioms QC.BQPClass.InBQP_empty
#print axioms QC.BQPClass.InBQP_error_zero_of_successProb_eq_one
#print axioms QC.BQPClass.InBQP_error_zero
#print axioms QC.BQPClass.InBQP_error_zero_mem
#print axioms QC.BQPClass.InBQPWithError.amplified
#print axioms QC.BQPClass.InBQP_amplified
#print axioms QC.BQPClass.InBQP_amplified_witness
#print axioms QC.BQPClass.InBQP_amplified_closed
#print axioms QC.BQPClass.PTime_InBQP_contrast
