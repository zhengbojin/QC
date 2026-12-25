/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QuantumChoice

/-!
# 任意 $n$：$H^{\otimes n}$ 均匀叠加的状态层机检

`QuantumChoice` 的均匀叠加对任意 $n$ 成立但振幅 $a$ 是抽象的；本模块取定
$H^{\otimes n}|0\cdots0\rangle$ 的实际振幅 $a = h^n$（$h=1/\sqrt2$），机检：

* `hAmp n = h^n`：每个计算基态的振幅；
* `hAmp_normSq`：$|h^n|^2 = (1/2)^n$；
* `hAmp_mul_card`：$|h^n|^2\cdot 2^n = 1$；
* **`uniform_n_normalized`**：任意 $n$，该均匀叠加**归一化**；
* **`prob_uniform_n`**：任意 $n$，每个结果的概率 $=2^{-n}$；
* **`successProb_n`**：任意 $n$，命中概率 $=|S|/2^n$。

范围说明：以上是**状态层**的任意 $n$ 定理；门级等式 $H^{\otimes n}|0^n\rangle=$ 该态
由定义给出（`hAmp`），其逐位张量积的门级证明不在本模块内。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ArbN

open Quantum

/-- $H^{\otimes n}|0\cdots0\rangle$ 的每个振幅：`h^n`。 -/
noncomputable abbrev hAmp (n : Nat) : ℂ := h ^ n

/-- 任意 $n$：$|h^n|^2 = (1/2)^n$。 -/
theorem hAmp_normSq (n : Nat) : Complex.normSq (h ^ n) = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Complex.normSq_mul, ih, normSq_h]
      ring

/-- 任意 $n$：$|h^n|^2\cdot 2^n = 1$。 -/
theorem hAmp_mul_card (n : Nat) : Complex.normSq (hAmp n) * (2 : ℝ) ^ n = 1 := by
  rw [hAmp_normSq, ← mul_pow]
  norm_num

/-- **任意 $n$：$H^{\otimes n}$ 的均匀叠加归一化**。 -/
theorem uniform_n_normalized (n : Nat) : NormalizedQ (uniform n (hAmp n)) :=
  uniform_normalized (hAmp_mul_card n)

/-- **任意 $n$：每个结果的概率 $=2^{-n}$**。 -/
theorem prob_uniform_n (n : Nat) (k : Fin (2 ^ n)) :
    probAt (uniform n (hAmp n)) k = (1 / 2 : ℝ) ^ n := by
  show Complex.normSq (h ^ n) = (1 / 2 : ℝ) ^ n
  exact hAmp_normSq n

/-- **任意 $n$：命中概率 $=|S|/2^n$**。 -/
theorem successProb_n (n : Nat) (check : Fin (2 ^ n) → Bool) :
    (∑ k, (if check k = true then probAt (uniform n (hAmp n)) k else 0)) =
      (successCount n check : ℝ) * (1 / 2 : ℝ) ^ n := by
  rw [successProb_uniform (a := hAmp n) check]
  show (successCount n check : ℝ) * Complex.normSq (h ^ n) = _
  rw [hAmp_normSq]

end ArbN
end QC
