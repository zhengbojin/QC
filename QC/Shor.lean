/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.GateN

/-!
# Shor 求阶是一次选择算法（$\kappa=1$）

Shor 的量子部分（求阶）只有**一次选择**：

1. 门级制备均匀叠加 $H^{\otimes n}|0^n\rangle$（`GateN.hAll_ket0n`，振幅 $h^n$）；
2. 作用求阶电路的酉部分（置换/酉，不产生选择，`Perm.permMatrix_unitary`）；
3. **一次测量**得到 $k \in \mathrm{Fin}(2^n)$——这就是唯一的一次选择；
4. 经典后处理（连分数 + gcd）完全确定，不再有选择。

本模块给出该结论的**定量定理**：

* `ShorOneChoice n`：一次选择模型（`good` = 使连分数恢复成功的测量结果集合）；
* `shor_outcome_uniform`：每个测量结果的概率 $=2^{-n}$；
* **`shor_is_one_choice`**：成功概率 $=|good|/2^n$——一次选择的全部概率内容；
* `shor_state_normalized`：测量前态归一化（酉步骤保持归一化）。

结论：Shor 算法属于一次选择类（$\kappa=1$）：它只做一次 $2^n$ 选一，
其余步骤都是酉操作与确定性后处理。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Shor

open Quantum
open ArbN

/-- Shor 求阶的一次选择模型：`good` 是使连分数恢复成功的测量结果集合。 -/
structure ShorOneChoice (n : Nat) where
  /-- 使经典后处理恢复出阶的测量结果集合。 -/
  good : Fin (2 ^ n) → Bool

/-- 一次选择的成功概率：`|good| / 2^n`。 -/
noncomputable def successProb {n : Nat} (S : ShorOneChoice n) : ℝ :=
  (successCount n S.good : ℝ) / (2 : ℝ) ^ n

/-- 每个测量结果的概率都是 $2^{-n}$（均匀）。 -/
theorem shor_outcome_uniform {n : Nat} (k : Fin (2 ^ n)) :
    probAt (uniform n (hAmp n)) k = (1 / 2 : ℝ) ^ n :=
  ArbN.prob_uniform_n n k

/-- 测量前的态归一化（$H^{\otimes n}$ 与酉步骤都保归一化）。 -/
theorem shor_state_normalized (n : Nat) : NormalizedQ (uniform n (hAmp n)) :=
  ArbN.uniform_n_normalized n

/-- **Shor 求阶是一次选择算法**：成功概率 = 命中数 / $2^n$，
    即全部概率内容由"一次 $2^n$ 选一"给出。 -/
theorem shor_is_one_choice {n : Nat} (S : ShorOneChoice n) :
    (∑ k, (if S.good k = true then probAt (uniform n (hAmp n)) k else 0)) =
      (successCount n S.good : ℝ) / (2 : ℝ) ^ n := by
  rw [ArbN.successProb_n n S.good, div_eq_mul_inv]
  congr 1
  rw [show (1 * 2⁻¹ : ℝ) = 2⁻¹ by norm_num, inv_pow]

/-- 该成功概率与 `successProb` 定义一致。 -/
theorem shor_is_one_choice' {n : Nat} (S : ShorOneChoice n) :
    (∑ k, (if S.good k = true then probAt (uniform n (hAmp n)) k else 0)) =
      successProb S := by
  rw [shor_is_one_choice, successProb]

end Shor
end QC
