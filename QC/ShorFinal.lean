/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Count6
import QC.ShorBound

/-!
# Shor 成功概率（最终组装）

把 C3 的计数下界接到概率转换（`ShorBound.shor_success_ge`）：

* `successCount_filter`：以 `Finset` 为验证集合时，命中计数等于该集合的大小；
* **`shor_prob_of_count`**：若 $2^n/C\le\lvert\mathrm{good}\rvert$，则一次选择（验证 = 落在一个
  互素类中）的成功概率 $\ge 1/C$。

至此 Shor 的**概率-数论后处理**链闭合：
计数（C2/C3）→ 命中数 = $\lvert\mathrm{good}\rvert$ → 成功概率 $\ge 1/C$。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorFinal

open Quantum ArbN Shor Count

/-- 验证集合为 `S` 时，命中计数等于 `S.card`。 -/
theorem successCount_filter {n : Nat} (S : Finset (Fin (2 ^ n))) :
    successCount n (fun k => decide (k ∈ S)) = S.card := by
  simp only [successCount]
  congr 1
  ext k
  simp [Finset.mem_filter]

/-- **Shor 成功概率（由计数下界得到）**：若 $2^n/C\le\lvert\mathrm{good}\rvert$（$C>0$），
    则一次选择的成功概率 $\ge 1/C$。 -/
theorem shor_prob_of_count {n r C : Nat} (hC : 0 < C)
    (h : (2 : ℝ) ^ n / (C : ℝ) ≤ ((goodSet n r).card : ℝ)) :
    (1 : ℝ) / (C : ℝ) ≤
      Shor.successProb (⟨fun k => decide (k ∈ goodSet n r)⟩ : ShorOneChoice n) := by
  apply ShorBound.shor_success_ge (C := (C : ℝ))
  · exact_mod_cast hC
  · rwa [successCount_filter]

end ShorFinal
end QC
