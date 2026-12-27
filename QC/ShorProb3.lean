/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ShorProb2
import QC.ShorFinal

/-!
# Shor 成功概率的最终形式：$\varphi(r)/(4r)\le P$

把 `prob_ge_phi_over_4r`（$\lvert\mathrm{good}\rvert/2^n$ 的下界）接到一次选择模型的
`Shor.successProb`：验证集合取 `goodSet n r`，则

$$\frac{\varphi(r)}{4r}\ \le\ \Shor{successProb}(\text{goodSet}).$$
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace ShorProb

open Count ArbN Shor

/-- **最终概率形式**：一次选择（验证 = 落在互素类中）的成功概率 $\ge\varphi(r)/(4r)$。 -/
theorem shor_success_prob_ge {n r : Nat} (hr : 0 < r) (hn : 2 * r ≤ 2 ^ n) :
    (r.totient : ℝ) / (4 * r) ≤
      Shor.successProb (⟨fun k => decide (k ∈ goodSet n r)⟩ : ShorOneChoice n) := by
  have h := prob_ge_phi_over_4r (n := n) (r := r) hr hn
  simp only [Shor.successProb, ShorFinal.successCount_filter]
  exact h

end ShorProb
end QC
