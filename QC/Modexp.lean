/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.PermMatrix
import Mathlib

/-!
# 电路层块 1：模幂是置换（酉）

模幂电路的第二步是 `y ↦ y · a^x mod N`（`a` 与 `N` 互素，即 `a : (ZMod N)ˣ`）。
本模块机检：

* `modexp_bijective`：该映射是**双射**（`IsUnit.mul_left_injective` + 有限性）；
* `modexpEquiv`：由此得到置换；
* **`modexp_unitary`**：其置换矩阵是**酉矩阵**（`Perm.permMatrix_unitary`）。

即模幂电路可逆（酉），不产生分支——与"一次选择"中验证步必须是酉操作的结构一致。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false

namespace QC
namespace Modexp

/-- 模幂映射 `y ↦ y · a^x` 是双射（`a` 为单位）。 -/
theorem modexp_bijective {N : Nat} [NeZero N] (a : (ZMod N)ˣ) (x : Nat) :
    Function.Bijective (fun y : ZMod N => y * ((a ^ x : (ZMod N)ˣ) : ZMod N)) := by
  have hu : IsUnit (((a ^ x : (ZMod N)ˣ)) : ZMod N) := Units.isUnit _
  exact ⟨hu.mul_left_injective, (Finite.injective_iff_surjective).mp hu.mul_left_injective⟩

/-- 模幂置换。 -/
noncomputable def modexpEquiv {N : Nat} [NeZero N] (a : (ZMod N)ˣ) (x : Nat) :
    ZMod N ≃ ZMod N :=
  Equiv.ofBijective _ (modexp_bijective a x)

/-- **模幂是酉矩阵**。 -/
theorem modexp_unitary {N : Nat} [NeZero N] (a : (ZMod N)ˣ) (x : Nat) :
    star (Perm.permMatrix (modexpEquiv a x)) * Perm.permMatrix (modexpEquiv a x) = 1 :=
  Perm.permMatrix_unitary _

end Modexp
end QC
