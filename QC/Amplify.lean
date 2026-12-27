/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorBound

/-!
# 重复运行与失败概率：一次选择的可靠性放大

一次选择的成功概率 $p$ 可以很小（$p\ge 1/C$）。重复 $t$ 次独立运行，
**全部失败**的概率是 $(1-p)^t$。本模块机检其基本性质：

* `failProb p t = (1-p)^t`；
* `failProb_succ`：递推；
* **`repeat_improves`**：`0 ≤ p ≤ 1` 时，多跑一次不会更差：
  `failProb p (t+1) ≤ failProb p t`；
* `one_run_exact`：跑一次的成功概率恰为 `p`（`1 - failProb p 1 = p`）。

这为"重复 + 多数表决"提供了基础；失败概率的定量衰减（如 `(1-p)^t → 0`）
需要指数/对数估计，未在本模块覆盖。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Amplify

/-- `t` 次独立运行**全部失败**的概率：`(1-p)^t`。 -/
noncomputable def failProb (p : ℝ) (t : Nat) : ℝ := (1 - p) ^ t

/-- 递推：`failProb p (t+1) = failProb p t * (1-p)`。 -/
theorem failProb_succ (p : ℝ) (t : Nat) :
    failProb p (t + 1) = failProb p t * (1 - p) := by
  simp only [failProb, pow_succ]

/-- 跑一次的成功概率恰为 `p`。 -/
theorem one_run_exact (p : ℝ) : 1 - failProb p 1 = p := by
  simp [failProb]

/-- **重复不降低可靠性**：`0 ≤ p ≤ 1` 时，多跑一次失败概率不增。 -/
theorem repeat_improves (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : Nat) :
    failProb p (t + 1) ≤ failProb p t := by
  rw [failProb_succ]
  have hx0 : 0 ≤ 1 - p := by linarith
  have hx1 : 1 - p ≤ 1 := by linarith
  have hpow : 0 ≤ failProb p t := by
    rw [failProb]; exact pow_nonneg hx0 t
  calc failProb p t * (1 - p) ≤ failProb p t * 1 :=
        mul_le_mul_of_nonneg_left hx1 hpow
    _ = failProb p t := mul_one _

end Amplify
end QC
