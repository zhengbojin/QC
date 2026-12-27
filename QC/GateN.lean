/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.ArbitraryN

/-!
# 任意 $n$ 的门级 $H^{\otimes n}$：逐位 Hadamard 作用在 $|0^n\rangle$ 上

本模块补上最后一块：把"逐位 Hadamard"定义为对 $n$ 比特态（基矢为 `Fin n → Bool`）的
一般作用，并机检其对 $|0^n\rangle$ 的结果。

* `NState n`：$n$ 比特态（基矢 = 比特串）；
* `ket0n`：$|0^n\rangle$；
* `hEntry`：单比特 Hadamard 的矩阵元 `[[h,h],[h,-h]]`；
* `hAll`：**逐位 Hadamard**：`(H^{⊗n}ψ)(x) = Σ_y (∏_i hEntry (x_i) (y_i)) · ψ(y)`；
* **`hAll_ket0n`**：$H^{\otimes n}|0^n\rangle$ 的每个振幅都是 $h^n$——均匀叠加的门级来源。

与 `ArbitraryN`（状态层任意 $n$：归一化、概率 $2^{-n}$、命中概率 $|S|/2^n`）合起来，
"一次选择"的均匀叠加在任意 $n$ 上都有了门级来源。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace GateN

open Quantum

/-- $n$ 比特态：基矢为比特串。 -/
abbrev NState (n : Nat) : Type := (Fin n → Bool) → ℂ

/-- $|0^n\rangle$ 的比特串。 -/
def zeroState (n : Nat) : Fin n → Bool := fun _ => false

/-- $|0^n\rangle$。 -/
noncomputable def ket0n (n : Nat) : NState n := fun x => if x = zeroState n then 1 else 0

/-- 单比特 Hadamard 的矩阵元：`[[h,h],[h,-h]]`。 -/
noncomputable def hEntry (i j : Bool) : ℂ := if i = j then (if i then -h else h) else h

/-- **逐位 Hadamard 的一般作用**：`(H^{⊗n}ψ)(x) = Σ_y (∏_i hEntry (x_i) (y_i)) · ψ(y)`。 -/
noncomputable def hAll (n : Nat) (ψ : NState n) : NState n :=
  fun x => ∑ y, (∏ i, hEntry (x i) (y i)) * ψ y

/-- `hEntry i false = h`：无论第一比特如何，作用在 `0` 上的矩阵元都是 `h`。 -/
theorem hEntry_zero (i : Bool) : hEntry i false = h := by
  cases i <;> simp [hEntry]

/-- **门级结果**：$H^{\otimes n}|0^n\rangle$ 的每个振幅都是 $h^n$。 -/
theorem hAll_ket0n (n : Nat) : hAll n (ket0n n) = fun _ => h ^ n := by
  funext x
  simp only [hAll, ket0n]
  rw [Finset.sum_eq_single (zeroState n)]
  · simp only [zeroState, if_pos rfl, mul_one]
    simp only [hEntry_zero]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp
  · intro y _ hy
    have hz : (if y = zeroState n then (1 : ℂ) else 0) = 0 := by simp [hy]
    rw [hz, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ (zeroState n)) h

end GateN
end QC
