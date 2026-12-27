/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.QFTCompile

/-!
# 路线图 E1 收尾之二：比特反序的 SWAP 分解与 QFT 门数收紧

`QC/QFTCompile.lean` 把 QFT 编译成门序列 `compileQFT n = bitRev :: compileU n`，其中
`bitRev` 被当作一个**原始门**（`QOp.bitRev`），门数界里的 `+ 1` 就是它。
本文件把 `bitRev` 拆成**两比特 SWAP 门**的乘积：

* `bitRevAux n`（`n` 位比特反序）分解为 `(revPairs n).foldl (swapBits ...) x`；
* 矩阵层 `revMat n` 分解为 `(revPairs n).foldl (fun M p => M * swapMat n p.1 p.2) 1`；
* 于是 `compileQFT` 中末尾的 `bitRev` 被 `(revPairs n).length` 个 SWAP 取代，
  由于 `(revPairs n).length = n / 2`，总门数从 `n(n+1)/2 + 1` 收紧到
  `n(n+1)/2 + n/2`（`H`：`n`，受控相位：`n(n-1)/2`，SWAP：`n/2`）。

## 第 1 级：交换函数与交换矩阵

* `bitVal`/`bitVec`：一个自然数的二进制位与低 `n` 位比特向量；
* `swapVec`：交换比特向量两个分量的对合；`swapVec_self`、`swapVec_involutive`、
  `swapVec_comm`（四个位置互异时两个交换可交换）；
* `swapBits n i j x`：把 `x` 的第 `i`、`j` 位互换（保留高位），机检
  `swapBits_lt`（`x < 2^n` ⇒ `swapBits < 2^n`）、`swapBits_involutive`、`swapBits_self`、
  `swapBits_comm`；
* `swapFin`：`Fin (2^n)` 上的对合置换；`swapMat`：其置换矩阵（`Perm.permMatrix`）；
  机检 `swapMat_apply_self`、`swapMat_involutive`（`swapMat * swapMat = 1`）、
  `swapMat_mul_apply`（左乘）与 `mul_swapMat_apply`（右乘）。

## 第 2 级：`bitRev` 的 SWAP 分解

* `revPos n r`：位置反序 `r ↦ n - 1 - r`；`revPairs n`：只取 `k < n/2` 的
  `(k, n-1-k)` 对（即 `i < rev(i)` 的对，避免重复）；
* 机检 **`bitRevAux_eq_swap_prod`**：
  `bitRevAux n x = (revPairs n).foldl (fun y p => swapBits n p.1 p.2 y) x`（`x < 2^n`）；
* 机检 **`revMat_eq_prod_swapMat`**：
  `revMat n = (revPairs n).foldl (fun M p => M * swapMat n p.1 p.2) 1`。

## 第 3 级：门数收紧

* **`revPairs_length`**：`(revPairs n).length = n / 2`（故 `revPairs_length_le`）；
* `QOpSwap`：在 `QFTCompile.QOp` 的基础上加入两比特 `swap i j`（不改动原文件）；
* **`compileQFTSwap`**：`revPairs n` 的 SWAP 序列 `++ compileU n` 的提升；
* **`eval_compileQFTSwap`**：求值恰为 `qftMatrix n`；
* **`qftMatrix_eq_swap_prod_mul_compileU`**：矩阵层形式
  `qftMatrix n = (∏ swapMat) * evalList n (compileU n)`；
* **`compileQFTSwap_gate_count`**：总门数
  `= n`（H）`+ n(n-1)/2`（受控相位）`+ (revPairs n).length`（SWAP）；
  **`compileQFTSwap_length_eq`**：总门数精确为 `n(n+1)/2 + n/2`；
  **`compileQFTSwap_gate_count_le`**：`≤ n(n+1)/2 + n/2`（取等）。

## 第 5 级（可选）：SWAP = 3 个 CNOT

在联合基 `Fin 2 × Fin 2` 上定义两个方向的 CNOT，机检标准恒等式
`SWAP = CNOT₁₂ · CNOT₂₁ · CNOT₁₂`（`swap_eq_three_cnot`）。

## 诚实边界

* 本文件把 `revMat`/`bitRev` 从"原始门"降为**两比特 SWAP 门**的乘积，但这里的 SWAP 是
  `swapBits n i j`：**任意两个位置**的交换（非仅相邻）。**相邻 SWAP 网络**
  （linear-nearest-neighbor 连接、SWAP 路由/深度）**未做**；`(revPairs n).length = n/2`
  是"任意位置 SWAP"模型下的门数，不是线性最近邻模型下的门数。
* `compileU` 中的受控相位门（`QOp.ctrlPhase`）与 `lift` 仍以矩阵/语法层原语出现；
  把它们进一步分解为 CNOT、RZ 等基本门**未做**。
* 门数的**运行时间模型**（编译/解码作为统一图灵机的多项式时间）仍未形式化；
  `QFTCompile` 中关于编码数值多项式界的张力（`UniformWitness.bounded`）也不由本文件解决。
* `QFTCompile` 的 `encodeOp`/`encodeList`/`decodeList` 只覆盖原 `QOp`；本文件没有为扩展门集
  `QOpSwap` 再做一套编码-解码/`UniformWitness` 接口（属于可选扩展，未做）。
  `eval_compileQFTSwap` 是对 `compileQFTSwap` 门序列的直接求值，不依赖编码。
* 第 5 级的 `CNOT` 是联合基 `Fin 2 × Fin 2` 上的抽象两比特门矩阵（不是与物理连接/脉冲序列
  的连接）；它只用于验证 `SWAP = 3 CNOT` 这一代数恒等式，不改变上面的门数界模型。
* 本文件只新增 `QC/SwapDecomp.lean`，不改 `lakefile.toml`、`QC.lean`、`Main.lean`
  或其他模块；不 commit。

全部定理机检通过，无 `sorry`/`admit`/自造公理/`native_decide`；exit 0；文末附
`#print axioms` 审计。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace QC
namespace SwapDecomp

open scoped Matrix BigOperators
open QC.QFT
open QC.QFTGates
open QC.QFTRec
open QC.QFTCompile

noncomputable section

/-! ## 第 1 级：二进制位、交换函数与交换矩阵 -/

/-- `x` 的第 `r` 位（从最低位起 0 编号）。 -/
def bitVal (r x : ℕ) : ℕ := (x / 2 ^ r) % 2

theorem bitVal_lt_two (r x : ℕ) : bitVal r x < 2 := Nat.mod_lt _ (by norm_num)

/-- 第 `r` 位用 `Nat.testBit` 表示（取值为 `0` 或 `1`）。 -/
theorem bitVal_eq_ite_testBit (r x : ℕ) :
    bitVal r x = if x.testBit r then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bitVal
  have hlt : (x / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h : (x / 2 ^ r) % 2 = 1
  · simp [h]
  · have h0 : (x / 2 ^ r) % 2 = 0 := by omega
    simp [h0]

/-- `x` 的低 `n` 位组成的比特向量：第 `r` 个分量是 `x` 的第 `r` 位。 -/
def bitVec (n x : ℕ) : Fin n → Fin 2 :=
  fun r => ⟨bitVal r.val x, bitVal_lt_two r.val x⟩

theorem bitVec_apply_val (n x : ℕ) (r : Fin n) :
    (bitVec n x r).val = bitVal r.val x := rfl

theorem bitVec_mod_two_pow (n x : ℕ) : bitVec n (x % 2 ^ n) = bitVec n x := by
  funext r
  apply Fin.ext
  show bitVal r.val (x % 2 ^ n) = bitVal r.val x
  rw [bitVal_eq_ite_testBit, bitVal_eq_ite_testBit, Nat.testBit_mod_two_pow]
  simp [r.isLt]

/-- 比特向量与 `finFunctionFinEquiv` 互逆（`x < 2^n` 时）。 -/
theorem finFunctionFinEquiv_bitVec {n x : ℕ} (hx : x < 2 ^ n) :
    finFunctionFinEquiv (bitVec n x) = ⟨x, hx⟩ := by
  apply Fin.ext
  rw [finFunctionFinEquiv_apply]
  simpa [bitVec_apply_val, bitVal, Fin.val_mk] using
    (sum_bits_mul_pow_two n ⟨x, hx⟩)

/-- 比特向量重新组装后等于 `x % 2^n`。 -/
theorem finFunctionFinEquiv_bitVec_val (n x : ℕ) :
    ((finFunctionFinEquiv (bitVec n x) : Fin (2 ^ n)) : ℕ) = x % 2 ^ n := by
  have hmod : bitVec n (x % 2 ^ n) = bitVec n x := bitVec_mod_two_pow n x
  have h := finFunctionFinEquiv_bitVec (n := n) (x := x % 2 ^ n)
    (Nat.mod_lt _ (Nat.two_pow_pos n))
  rw [hmod] at h
  rw [h]

/-- `finFunctionFinEquiv` 的逆：从数值取低 `n` 位比特向量。 -/
theorem bitVec_finFunctionFinEquiv (n : ℕ) (v : Fin n → Fin 2) :
    bitVec n ((finFunctionFinEquiv v : Fin (2 ^ n)) : ℕ) = v := by
  funext r
  apply Fin.ext
  have h := congrFun (Equiv.symm_apply_apply (finFunctionFinEquiv (m := 2) (n := n)) v) r
  exact congrArg Fin.val h

/-- 两个 `n` 位自然数若比特向量相同则相等。 -/
theorem eq_of_bitVec_eq {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : bitVec n x = bitVec n y) : x = y := by
  have h' : (⟨x, hx⟩ : Fin (2 ^ n)) = ⟨y, hy⟩ := by
    rw [← finFunctionFinEquiv_bitVec hx, ← finFunctionFinEquiv_bitVec hy, h]
  exact congrArg Fin.val h'

/-- 比特向量相同且高位部分相同，则两数相等（对任意自然数）。 -/
theorem eq_of_bitVec_eq_and_div_eq {n x y : ℕ}
    (hdiv : x / 2 ^ n = y / 2 ^ n) (hbit : bitVec n x = bitVec n y) : x = y := by
  have hmod : x % 2 ^ n = y % 2 ^ n := by
    have h1 : ((finFunctionFinEquiv (bitVec n x) : Fin (2 ^ n)) : ℕ)
        = ((finFunctionFinEquiv (bitVec n y) : Fin (2 ^ n)) : ℕ) := by
      rw [hbit]
    rwa [finFunctionFinEquiv_bitVec_val, finFunctionFinEquiv_bitVec_val] at h1
  calc x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := (Nat.div_add_mod x (2 ^ n)).symm
    _ = 2 ^ n * (y / 2 ^ n) + y % 2 ^ n := by rw [hdiv, hmod]
    _ = y := Nat.div_add_mod y (2 ^ n)

/-! ### 比特向量的坐标对换 -/

/-- 交换比特向量 `v` 的第 `i`、`j` 个分量。 -/
def swapVec (n : ℕ) (i j : Fin n) (v : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun r => if r = i then v j else if r = j then v i else v r

theorem swapVec_self (n : ℕ) (i : Fin n) (v : Fin n → Fin 2) :
    swapVec n i i v = v := by
  funext r
  by_cases h : r = i
  · subst h; simp [swapVec]
  · simp [swapVec, h]

theorem swapVec_involutive (n : ℕ) (i j : Fin n) (v : Fin n → Fin 2) :
    swapVec n i j (swapVec n i j v) = v := by
  by_cases hij : i = j
  · subst hij
    rw [swapVec_self, swapVec_self]
  · funext r
    unfold swapVec
    by_cases hi : r = i
    · subst hi
      simp [hij, Ne.symm hij]
    · by_cases hj : r = j
      · subst hj
        simp [hij, Ne.symm hij, hi]
      · simp [hi, hj]

/-- 四个位置互异时，两个坐标对换可交换。 -/
theorem swapVec_comm {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (v : Fin n → Fin 2) :
    swapVec n i j (swapVec n k l v) = swapVec n k l (swapVec n i j v) := by
  funext r
  unfold swapVec
  by_cases hi : r = i
  · subst hi
    simp [hij, hkl, hik, hil, hjk, hjl,
      Ne.symm hij, Ne.symm hkl, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]
  · by_cases hj : r = j
    · subst hj
      simp [hij, hkl, hik, hil, hjk, hjl,
        Ne.symm hij, Ne.symm hkl, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]
    · by_cases hk : r = k
      · subst hk
        simp [hij, hkl, hik, hil, hjk, hjl,
          Ne.symm hij, Ne.symm hkl, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]
      · by_cases hl : r = l
        · subst hl
          simp [hij, hkl, hik, hil, hjk, hjl,
            Ne.symm hij, Ne.symm hkl, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl]
        · simp [hi, hj, hk, hl]

/-! ### 交换两个比特位 -/

/-- 把 `x` 的第 `i`、`j` 位互换（低 `n` 位以外的高位保持不变）。 -/
def swapBits (n : ℕ) (i j : Fin n) (x : ℕ) : ℕ :=
  (x / 2 ^ n) * 2 ^ n
    + ((finFunctionFinEquiv (swapVec n i j (bitVec n x)) : Fin (2 ^ n)) : ℕ)

/-- `swapBits` 保持高位部分 `x / 2^n`。 -/
theorem swapBits_div (n : ℕ) (i j : Fin n) (x : ℕ) :
    swapBits n i j x / 2 ^ n = x / 2 ^ n := by
  unfold swapBits
  set e : Fin (2 ^ n) := finFunctionFinEquiv (swapVec n i j (bitVec n x))
  have hlt : e.val < 2 ^ n := e.isLt
  rw [Nat.mul_comm (x / 2 ^ n) (2 ^ n)]
  rw [Nat.mul_add_div (Nat.two_pow_pos n)]
  rw [Nat.div_eq_of_lt hlt]
  simp

/-- `swapBits` 的低 `n` 位是交换后的比特向量所对应的数。 -/
theorem swapBits_mod (n : ℕ) (i j : Fin n) (x : ℕ) :
    swapBits n i j x % 2 ^ n
      = ((finFunctionFinEquiv (swapVec n i j (bitVec n x)) : Fin (2 ^ n)) : ℕ) := by
  unfold swapBits
  rw [Nat.mul_comm (x / 2 ^ n) (2 ^ n)]
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (finFunctionFinEquiv _).isLt

/-- 交换比特位把 `n` 位范围内的数仍映到 `n` 位范围内。 -/
theorem swapBits_lt (n : ℕ) (i j : Fin n) {x : ℕ} (hx : x < 2 ^ n) :
    swapBits n i j x < 2 ^ n := by
  unfold swapBits
  rw [Nat.div_eq_of_lt hx]
  simp only [Nat.zero_mul, Nat.zero_add]
  exact (finFunctionFinEquiv (swapVec n i j (bitVec n x))).isLt

/-- `swapBits` 对低 `n` 位比特向量的作用就是 `swapVec`。 -/
theorem bitVec_swapBits (n : ℕ) (i j : Fin n) (x : ℕ) :
    bitVec n (swapBits n i j x) = swapVec n i j (bitVec n x) := by
  have hmod : swapBits n i j x % 2 ^ n
      = ((finFunctionFinEquiv (swapVec n i j (bitVec n x)) : Fin (2 ^ n)) : ℕ) :=
    swapBits_mod n i j x
  rw [← bitVec_mod_two_pow n (swapBits n i j x), hmod]
  exact bitVec_finFunctionFinEquiv n (swapVec n i j (bitVec n x))

/-- 交换同一个位置两次就是恒等。 -/
theorem swapBits_self (n : ℕ) (i : Fin n) (x : ℕ) :
    swapBits n i i x = x := by
  unfold swapBits
  rw [swapVec_self, finFunctionFinEquiv_bitVec_val]
  rw [Nat.mul_comm (x / 2 ^ n) (2 ^ n)]
  have h := Nat.mod_add_div x (2 ^ n)
  omega

/-- 交换比特位是对合。 -/
theorem swapBits_involutive (n : ℕ) (i j : Fin n) (x : ℕ) :
    swapBits n i j (swapBits n i j x) = x := by
  set h := x / 2 ^ n
  have hdiv : swapBits n i j x / 2 ^ n = h := swapBits_div n i j x
  change (swapBits n i j x / 2 ^ n) * 2 ^ n
      + ((finFunctionFinEquiv (swapVec n i j (bitVec n (swapBits n i j x))) : Fin (2 ^ n)) : ℕ)
      = x
  rw [hdiv]
  have hbit : bitVec n (swapBits n i j x) = swapVec n i j (bitVec n x) :=
    bitVec_swapBits n i j x
  have hvec : swapVec n i j (bitVec n (swapBits n i j x)) = bitVec n x := by
    rw [hbit, swapVec_involutive]
  have he' : ((finFunctionFinEquiv
        (swapVec n i j (bitVec n (swapBits n i j x))) : Fin (2 ^ n)) : ℕ)
      = x % 2 ^ n := by
    rw [hvec, finFunctionFinEquiv_bitVec_val]
  rw [he']
  rw [Nat.mul_comm h (2 ^ n)]
  have hx := Nat.div_add_mod x (2 ^ n)
  omega

/-- 四个位置互异时，两个比特位交换可交换。 -/
theorem swapBits_comm {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (x : ℕ) :
    swapBits n i j (swapBits n k l x) = swapBits n k l (swapBits n i j x) := by
  apply eq_of_bitVec_eq_and_div_eq (n := n)
  · simp only [swapBits_div]
  · simp only [bitVec_swapBits]
    exact swapVec_comm hij hkl hik hil hjk hjl (bitVec n x)

/-! ### 交换置换与交换矩阵 -/

/-- 由交换比特位诱导的 `Fin (2^n)` 上的对合置换。 -/
def swapFin (n : ℕ) (i j : Fin n) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun a := ⟨swapBits n i j a.val, swapBits_lt n i j a.isLt⟩
  invFun a := ⟨swapBits n i j a.val, swapBits_lt n i j a.isLt⟩
  left_inv a := by ext; exact swapBits_involutive n i j a.val
  right_inv a := by ext; exact swapBits_involutive n i j a.val

theorem swapFin_apply (n : ℕ) (i j : Fin n) (a : Fin (2 ^ n)) :
    swapFin n i j a = ⟨swapBits n i j a.val, swapBits_lt n i j a.isLt⟩ := rfl

theorem swapFin_symm_apply (n : ℕ) (i j : Fin n) (a : Fin (2 ^ n)) :
    (swapFin n i j).symm a = ⟨swapBits n i j a.val, swapBits_lt n i j a.isLt⟩ := rfl

theorem swapFin_involutive (n : ℕ) (i j : Fin n) (a : Fin (2 ^ n)) :
    swapFin n i j (swapFin n i j a) = a := by
  apply Fin.ext
  exact swapBits_involutive n i j a.val

/-- 两比特交换矩阵：`(swapMat n i j)_{ab} = 1` 当且仅当 `a` 是 `b` 交换第 `i`、`j` 位后的值。 -/
def swapMat (n : ℕ) (i j : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun a b => if a.val = swapBits n i j b.val then 1 else 0

theorem swapMat_eq_permMatrix (n : ℕ) (i j : Fin n) :
    swapMat n i j = QC.Perm.permMatrix (swapFin n i j) := by
  ext a b
  simp [swapMat, QC.Perm.permMatrix, swapFin, Fin.ext_iff]

theorem swapMat_apply_iff (n : ℕ) (i j : Fin n) (a b : Fin (2 ^ n)) :
    swapMat n i j a b = 1 ↔ a = swapFin n i j b := by
  simp [swapMat, swapFin, Fin.ext_iff]

/-- 交换矩阵在交换后的基向量上取值为 `1`。 -/
theorem swapMat_apply_self (n : ℕ) (i j : Fin n) (a : Fin (2 ^ n)) :
    swapMat n i j (swapFin n i j a) a = 1 := by
  rw [swapMat_apply_iff]

/-- 交换矩阵在交换前的基向量上取值为 `1`（另一方向）。 -/
theorem swapMat_apply_self' (n : ℕ) (i j : Fin n) (a : Fin (2 ^ n)) :
    swapMat n i j a (swapFin n i j a) = 1 := by
  rw [swapMat_apply_iff]
  exact (swapFin_involutive n i j a).symm

/-- 交换置换是自逆的，故对应置换矩阵的星号等于自身。 -/
theorem star_swapMat (n : ℕ) (i j : Fin n) :
    star (swapMat n i j) = swapMat n i j := by
  ext a b
  simp only [Matrix.star_apply, swapMat]
  by_cases h : b.val = swapBits n i j a.val
  · have h' : a.val = swapBits n i j b.val := by
      calc a.val = swapBits n i j (swapBits n i j a.val) :=
            (swapBits_involutive n i j a.val).symm
        _ = swapBits n i j b.val := by rw [h]
    rw [if_pos h, if_pos h']
    simp
  · have h' : a.val ≠ swapBits n i j b.val := by
      intro hh
      apply h
      rw [hh, swapBits_involutive]
    rw [if_neg h, if_neg h']
    simp

/-- **交换矩阵对合**：`swapMat * swapMat = 1`。 -/
theorem swapMat_involutive (n : ℕ) (i j : Fin n) :
    swapMat n i j * swapMat n i j = 1 := by
  have h1 : star (swapMat n i j) * swapMat n i j = 1 := by
    rw [swapMat_eq_permMatrix]
    exact QC.Perm.permMatrix_unitary (swapFin n i j)
  rwa [star_swapMat] at h1

/-- 左乘交换矩阵：`(swapMat * B)_{ab} = B_{swap(a), b}`。 -/
theorem swapMat_mul_apply (n : ℕ) (i j : Fin n)
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b : Fin (2 ^ n)) :
    (swapMat n i j * B) a b
      = B ⟨swapBits n i j a.val, swapBits_lt n i j a.isLt⟩ b := by
  rw [swapMat_eq_permMatrix, QFTRec.permMatrix_mul_apply, swapFin_symm_apply]

/-- 右乘交换矩阵：`(M * swapMat)_{ab} = M_{a, swap(b)}`。 -/
theorem mul_swapMat_apply (n : ℕ) (i j : Fin n)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b : Fin (2 ^ n)) :
    (M * swapMat n i j) a b
      = M a ⟨swapBits n i j b.val, swapBits_lt n i j b.isLt⟩ := by
  rw [swapMat_eq_permMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (swapFin n i j b)]
  · simp [QC.Perm.permMatrix, swapFin]
  · intro c _ hc
    simp [QC.Perm.permMatrix, hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ## 第 2 级：`bitRev` 的 SWAP 分解 -/

/-- 位置反序：位置 `r` 与位置 `n - 1 - r` 配对。 -/
def revPos (n : ℕ) (r : Fin n) : Fin n :=
  ⟨n - 1 - r.val, by have := r.isLt; omega⟩

theorem revPos_val (n : ℕ) (r : Fin n) : (revPos n r).val = n - 1 - r.val := rfl

/-- 第 `k` 个反序对 `(k, n - 1 - k)`（`k < n/2`）。 -/
def revPairAt (n : ℕ) (k : Fin (n / 2)) : Fin n × Fin n :=
  (⟨k.val, by have := k.isLt; omega⟩,
    ⟨n - 1 - k.val, by have := k.isLt; omega⟩)

/-- 前 `k` 个反序对（`k ≤ n/2`）：`(0, n-1), (1, n-2), …, (k-1, n-k)`。 -/
def revPref (n k : ℕ) (hk : k ≤ n / 2) : List (Fin n × Fin n) :=
  (List.finRange k).map fun t : Fin k => revPairAt n (t.castLE hk)

/-- 反序对列表：只取 `i < n - 1 - i` 的对 `(i, n-1-i)`，即 `i < n/2`。 -/
def revPairs (n : ℕ) : List (Fin n × Fin n) :=
  revPref n (n / 2) (le_refl _)

theorem revPairs_length (n : ℕ) : (revPairs n).length = n / 2 := by
  simp [revPairs, revPref]

theorem revPairs_length_le (n : ℕ) : (revPairs n).length ≤ n / 2 := by
  rw [revPairs_length]

theorem revPref_succ (n k : ℕ) (hk : k + 1 ≤ n / 2) :
    revPref n (k + 1) hk
      = revPref n k (by omega) ++
        [(⟨k, by have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hk; omega⟩,
          ⟨n - 1 - k, by have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hk; omega⟩)] := by
  unfold revPref
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
  rfl

theorem two_mul_le_of_le_div {a n : ℕ} (h : a ≤ n / 2) : 2 * a ≤ n := by
  have h2 := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp h
  omega

/-- 反序对 `(k, n-1-k)` 满足 `k < n-1-k`，即题目中的 `i < bitRev(i)` 条件。 -/
theorem revPairAt_lt (n : ℕ) (k : Fin (n / 2)) :
    (revPairAt n k).1.val < (revPairAt n k).2.val := by
  have hk : k.val < n / 2 := k.isLt
  have hle : k.val + 1 ≤ n / 2 := by omega
  have hk2 : 2 * (k.val + 1) ≤ n := two_mul_le_of_le_div hle
  simp only [revPairAt]
  omega

/-- 前 `k` 个反序对交换比特向量：位置 `< k` 或 `≥ n-k` 的比特换成反序位置上的比特，
中间位置不变。 -/
theorem foldl_revPref (n : ℕ) (v : Fin n → Fin 2) :
    ∀ (k : ℕ) (hk : k ≤ n / 2),
      (revPref n k hk).foldl (fun w p => swapVec n p.1 p.2 w) v
        = fun r : Fin n =>
            if r.val < k then v (revPos n r)
            else if n - k ≤ r.val then v (revPos n r)
            else v r
  | 0, _ => by
      funext r
      have h1 : ¬ r.val < 0 := by omega
      have h2 : ¬ n ≤ r.val := by have := r.isLt; omega
      simp [revPref, h1, h2]
  | k + 1, hk => by
      have hk' : k ≤ n / 2 := by omega
      have hk2 : 2 * (k + 1) ≤ n := two_mul_le_of_le_div hk
      rw [revPref_succ n k hk, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [foldl_revPref n v k hk']
      set a : Fin n := ⟨k, by omega⟩ with ha
      set b : Fin n := ⟨n - 1 - k, by omega⟩ with hb
      set w : Fin n → Fin 2 := fun r : Fin n =>
        if r.val < k then v (revPos n r)
        else if n - k ≤ r.val then v (revPos n r)
        else v r with hw
      change swapVec n a b w = fun r : Fin n =>
        if r.val < k + 1 then v (revPos n r)
        else if n - (k + 1) ≤ r.val then v (revPos n r)
        else v r
      have hab : a ≠ b := by
        intro h
        have hval : k = n - 1 - k := congrArg Fin.val h
        omega
      have hw_a : w a = v a := by
        have h1 : ¬ a.val < k := by simp only [a]; omega
        have h2 : ¬ n - k ≤ a.val := by simp only [a]; omega
        simp only [hw, if_neg h1, if_neg h2]
      have hw_b : w b = v b := by
        have h1 : ¬ b.val < k := by simp only [b]; omega
        have h2 : ¬ n - k ≤ b.val := by simp only [b]; omega
        simp only [hw, if_neg h1, if_neg h2]
      have hrev_a : revPos n a = b := by apply Fin.ext; rfl
      have hrev_b : revPos n b = a := by
        apply Fin.ext
        show n - 1 - (n - 1 - k) = k
        omega
      funext r
      by_cases hra : r = a
      · subst hra
        have hL : swapVec n a b w a = w b := by simp [swapVec]
        rw [hL, hw_b]
        have hcond : a.val < k + 1 := by simp only [a]; omega
        rw [if_pos hcond, hrev_a]
      · by_cases hrb : r = b
        · subst hrb
          have hL : swapVec n a b w b = w a := by
            simp [swapVec, Ne.symm hab]
          rw [hL, hw_a]
          have hR1 : ¬ b.val < k + 1 := by simp only [b]; omega
          have hR2 : n - (k + 1) ≤ b.val := by simp only [b]; omega
          rw [if_neg hR1, if_pos hR2, hrev_b]
        · have hva : r.val ≠ k := by
            intro h; apply hra; apply Fin.ext; exact h
          have hvb : r.val ≠ n - 1 - k := by
            intro h; apply hrb; apply Fin.ext; exact h
          have hL : swapVec n a b w r = w r := by simp [swapVec, hra, hrb]
          rw [hL]
          by_cases h1 : r.val < k
          · have hR1 : r.val < k + 1 := by omega
            simp only [hw, if_pos h1, if_pos hR1]
          · by_cases h2 : r.val < n - 1 - k
            · have hR1 : ¬ r.val < k + 1 := by omega
              have hR2 : ¬ n - (k + 1) ≤ r.val := by omega
              have hw2 : ¬ n - k ≤ r.val := by omega
              simp only [hw, if_neg h1, if_neg hw2, if_neg hR1, if_neg hR2]
            · have hR1 : ¬ r.val < k + 1 := by omega
              have hR2 : n - (k + 1) ≤ r.val := by omega
              have hw2 : n - k ≤ r.val := by omega
              simp only [hw, if_neg h1, if_pos hw2, if_neg hR1, if_pos hR2]

/-- 反序对逆序交换比特向量：结果与正序相同。 -/
theorem foldl_revPref_reverse (n : ℕ) (v : Fin n → Fin 2) :
    ∀ (k : ℕ) (hk : k ≤ n / 2),
      (revPref n k hk).reverse.foldl (fun w p => swapVec n p.1 p.2 w) v
        = fun r : Fin n =>
            if r.val < k then v (revPos n r)
            else if n - k ≤ r.val then v (revPos n r)
            else v r
  | 0, _ => by
      funext r
      have h1 : ¬ r.val < 0 := by omega
      have h2 : ¬ n ≤ r.val := by have := r.isLt; omega
      simp [revPref, h1, h2]
  | k + 1, hk => by
      have hk' : k ≤ n / 2 := by omega
      have hk2 : 2 * (k + 1) ≤ n := two_mul_le_of_le_div hk
      rw [revPref_succ n k hk, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.foldl_cons]
      set a : Fin n := ⟨k, by omega⟩ with ha
      set b : Fin n := ⟨n - 1 - k, by omega⟩ with hb
      change (revPref n k hk').reverse.foldl (fun w p => swapVec n p.1 p.2 w)
          (swapVec n a b v)
        = fun r : Fin n =>
            if r.val < k + 1 then v (revPos n r)
            else if n - (k + 1) ≤ r.val then v (revPos n r)
            else v r
      rw [foldl_revPref_reverse n (swapVec n a b v) k hk']
      have hab : a ≠ b := by
        intro h
        have hval : k = n - 1 - k := congrArg Fin.val h
        omega
      have hwa : swapVec n a b v a = v b := by simp [swapVec]
      have hwb : swapVec n a b v b = v a := by simp [swapVec, Ne.symm hab]
      have hrev_a : revPos n a = b := by apply Fin.ext; rfl
      have hrev_b : revPos n b = a := by
        apply Fin.ext
        show n - 1 - (n - 1 - k) = k
        omega
      funext r
      by_cases hra : r = a
      · subst hra
        have hcond : a.val < k + 1 := by simp only [a]; omega
        have h1 : ¬ a.val < k := by simp only [a]; omega
        have h2 : ¬ n - k ≤ a.val := by simp only [a]; omega
        simp only [if_neg h1, if_neg h2, if_pos hcond, hrev_a, hwa]
      · by_cases hrb : r = b
        · subst hrb
          have hR1 : ¬ b.val < k + 1 := by simp only [b]; omega
          have hR2 : n - (k + 1) ≤ b.val := by simp only [b]; omega
          have h1 : ¬ b.val < k := by simp only [b]; omega
          have h2 : ¬ n - k ≤ b.val := by simp only [b]; omega
          simp only [if_neg h1, if_neg h2, if_neg hR1, if_pos hR2, hrev_b, hwb]
        · have hva : r.val ≠ k := by
            intro h; apply hra; apply Fin.ext; exact h
          have hvb : r.val ≠ n - 1 - k := by
            intro h; apply hrb; apply Fin.ext; exact h
          have hL : swapVec n a b v r = v r := by simp [swapVec, hra, hrb]
          rw [hL]
          by_cases h1 : r.val < k
          · have hR1 : r.val < k + 1 := by omega
            have hne_a : revPos n r ≠ a := by
              intro h
              have hv : n - 1 - r.val = k := congrArg Fin.val h
              omega
            have hne_b : revPos n r ≠ b := by
              intro h
              have hv : n - 1 - r.val = n - 1 - k := congrArg Fin.val h
              omega
            simp only [if_pos h1, if_pos hR1,
              show swapVec n a b v (revPos n r) = v (revPos n r) from by
                simp [swapVec, hne_a, hne_b]]
          · by_cases h2 : r.val < n - 1 - k
            · have hR1 : ¬ r.val < k + 1 := by omega
              have hR2 : ¬ n - (k + 1) ≤ r.val := by omega
              have hw2 : ¬ n - k ≤ r.val := by omega
              simp only [if_neg h1, if_neg hw2, if_neg hR1, if_neg hR2]
            · have hR1 : ¬ r.val < k + 1 := by omega
              have hR2 : n - (k + 1) ≤ r.val := by omega
              have hw2 : n - k ≤ r.val := by omega
              have hne_a : revPos n r ≠ a := by
                intro h
                have hv : n - 1 - r.val = k := congrArg Fin.val h
                omega
              have hne_b : revPos n r ≠ b := by
                intro h
                have hv : n - 1 - r.val = n - 1 - k := congrArg Fin.val h
                omega
              simp only [if_neg h1, if_pos hw2, if_neg hR1, if_pos hR2,
                show swapVec n a b v (revPos n r) = v (revPos n r) from by
                  simp [swapVec, hne_a, hne_b]]

/-- 中间位置（`n/2 ≤ r < n - n/2`）是反序不动点。 -/
theorem revPos_eq_self_of_mid {n : ℕ} {r : Fin n}
    (hlo : ¬ r.val < n / 2) (hhi : ¬ n - n / 2 ≤ r.val) : revPos n r = r := by
  apply Fin.ext
  show n - 1 - r.val = r.val
  have hn := Nat.div_add_mod n 2
  have hr := r.isLt
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h] at hn
    omega
  · rw [h] at hn
    omega

/-- 反序对列表正序作用：恰为位置反序。 -/
theorem foldl_revPairs (n : ℕ) (v : Fin n → Fin 2) :
    (revPairs n).foldl (fun w p => swapVec n p.1 p.2 w) v = fun r => v (revPos n r) := by
  change (revPref n (n / 2) (le_refl _)).foldl (fun w p => swapVec n p.1 p.2 w) v = _
  rw [foldl_revPref n v (n / 2) (le_refl _)]
  funext r
  by_cases hlo : r.val < n / 2
  · simp [hlo]
  · by_cases hhi : n - n / 2 ≤ r.val
    · simp [hlo, hhi]
    · have hmid := revPos_eq_self_of_mid hlo hhi
      simp [hlo, hhi, hmid]

/-- 反序对列表逆序作用：仍为位置反序（各交换两两不交，故可交换）。 -/
theorem foldl_revPairs_reverse (n : ℕ) (v : Fin n → Fin 2) :
    (revPairs n).reverse.foldl (fun w p => swapVec n p.1 p.2 w) v = fun r => v (revPos n r) := by
  change (revPref n (n / 2) (le_refl _)).reverse.foldl (fun w p => swapVec n p.1 p.2 w) v = _
  rw [foldl_revPref_reverse n v (n / 2) (le_refl _)]
  funext r
  by_cases hlo : r.val < n / 2
  · simp [hlo]
  · by_cases hhi : n - n / 2 ≤ r.val
    · simp [hlo, hhi]
    · have hmid := revPos_eq_self_of_mid hlo hhi
      simp [hlo, hhi, hmid]

/-! ### `bitRevAux` 的逐位刻画 -/

theorem testBit_bitRevAux : ∀ (n x r : ℕ), x < 2 ^ n → r < n →
    (bitRevAux n x).testBit r = x.testBit (n - 1 - r)
  | 0, _, _, _, hr => absurd hr (by omega)
  | n + 1, x, r, hx, hr => by
      have hpow : (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      have hx' : x < 2 ^ n * 2 := by rwa [← hpow]
      have hq : x / 2 < 2 ^ n := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2)]
        exact hx'
      have hb : bitRevAux n (x / 2) < 2 ^ n := bitRevAux_lt n (x / 2) hq
      have hsplit : bitRevAux (n + 1) x = 2 ^ n * (x % 2) + bitRevAux n (x / 2) := by
        rw [bitRevAux, Nat.mul_comm]
      rw [hsplit, Nat.testBit_two_pow_mul_add (x % 2) hb r]
      by_cases hrn : r < n
      · rw [if_pos hrn]
        rw [testBit_bitRevAux n (x / 2) r hq hrn]
        have heq : n + 1 - 1 - r = (n - 1 - r) + 1 := by omega
        rw [heq, Nat.testBit_succ]
      · have hreq : r = n := by omega
        rw [hreq]
        rw [if_neg (by omega : ¬ n < n)]
        have h1 : n - n = 0 := by omega
        have h2 : n + 1 - 1 - n = 0 := by omega
        rw [h1, h2, Nat.testBit_zero]
        have hx2 : (x % 2) % 2 = x % 2 := Nat.mod_eq_of_lt (Nat.mod_lt x (by norm_num : 0 < 2))
        simp [Nat.testBit_zero, hx2]

theorem bitVec_bitRevAux (n x : ℕ) (hx : x < 2 ^ n) :
    bitVec n (bitRevAux n x) = fun r : Fin n => bitVec n x (revPos n r) := by
  funext r
  apply Fin.ext
  rw [bitVec_apply_val, bitVec_apply_val, bitVal_eq_ite_testBit, bitVal_eq_ite_testBit,
    revPos_val, testBit_bitRevAux n x r.val hx r.isLt]

/-- 逐次交换比特位与逐次交换比特向量相容。 -/
theorem bitVec_foldl_swapBits (n : ℕ) (l : List (Fin n × Fin n)) (x : ℕ) :
    bitVec n (l.foldl (fun y p => swapBits n p.1 p.2 y) x)
      = l.foldl (fun w p => swapVec n p.1 p.2 w) (bitVec n x) := by
  induction l generalizing x with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.foldl_cons]
      rw [ih (swapBits n p.1 p.2 x), bitVec_swapBits]

theorem foldl_swapBits_lt (n : ℕ) (l : List (Fin n × Fin n)) (x : ℕ) (hx : x < 2 ^ n) :
    l.foldl (fun y p => swapBits n p.1 p.2 y) x < 2 ^ n := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons p rest ih =>
      simp only [List.foldl_cons]
      exact ih (swapBits n p.1 p.2 x) (swapBits_lt n p.1 p.2 hx)

/-- **第 2 级主定理（函数形式）**：`n` 位比特反序 = 反序对列表上逐次 `swapBits`。 -/
theorem bitRevAux_eq_swap_prod (n : ℕ) (x : ℕ) (hx : x < 2 ^ n) :
    bitRevAux n x = (revPairs n).foldl (fun y p => swapBits n p.1 p.2 y) x := by
  apply eq_of_bitVec_eq (bitRevAux_lt n x hx) (foldl_swapBits_lt n (revPairs n) x hx)
  rw [bitVec_bitRevAux n x hx, bitVec_foldl_swapBits, foldl_revPairs]

/-- 逆序折叠 `swapBits`（供矩阵乘法的次序对齐使用）。 -/
theorem revPairs_reverse_foldl_swapBits (n : ℕ) (x : ℕ) (hx : x < 2 ^ n) :
    (revPairs n).reverse.foldl (fun y p => swapBits n p.1 p.2 y) x = bitRevAux n x := by
  apply eq_of_bitVec_eq
    (foldl_swapBits_lt n (revPairs n).reverse x hx) (bitRevAux_lt n x hx)
  rw [bitVec_foldl_swapBits, foldl_revPairs_reverse, bitVec_bitRevAux n x hx]

/-- 矩阵层：对任意反序对列表 `l`，逐次右乘交换矩阵的乘积在 `(a,b)` 处的值由
**逆序**的 `swapBits` 折叠决定。 -/
theorem foldl_mul_swapMat_apply (n : ℕ) (l : List (Fin n × Fin n))
    (a b : Fin (2 ^ n)) :
    ((l.foldl (fun (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (p : Fin n × Fin n) =>
        M * swapMat n p.1 p.2) 1) a b)
      = if a.val = (l.reverse).foldl (fun y p => swapBits n p.1 p.2 y) b.val
        then 1 else 0 := by
  induction l using List.reverseRecOn generalizing a b with
  | nil =>
      simp only [List.reverse_nil, List.foldl_nil, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
        simp [hab, hval]
  | append_singleton l p ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, mul_swapMat_apply]
      change (l.foldl (fun (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (q : Fin n × Fin n) =>
          M * swapMat n q.1 q.2) 1) a (swapFin n p.1 p.2 b) = _
      rw [ih a (swapFin n p.1 p.2 b)]
      have hrev : (l ++ [p]).reverse = p :: l.reverse := by
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [hrev, List.foldl_cons]
      rfl

/-- **第 2 级主定理（矩阵形式）**：
`revMat n = (revPairs n).foldl (fun M p => M * swapMat n p.1 p.2) 1`。 -/
theorem revMat_eq_prod_swapMat (n : ℕ) :
    revMat n = (revPairs n).foldl
      (fun (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (p : Fin n × Fin n) =>
        M * swapMat n p.1 p.2) 1 := by
  ext a b
  rw [foldl_mul_swapMat_apply, revPairs_reverse_foldl_swapBits n b.val b.isLt]
  rfl

/-! ## 第 3 级：把 `bitRev` 换成 SWAP 门序列，并收紧 QFT 门数 -/

/-- 按矩阵乘积顺序折叠交换矩阵（带初始矩阵 `M`）。 -/
def swapFold (n : ℕ) (l : List (Fin n × Fin n))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  l.foldl (fun (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (p : Fin n × Fin n) =>
    M * swapMat n p.1 p.2) M

/-- 反序对列表对应的交换矩阵乘积 `∏_{(i,j) ∈ l} swapMat i j`（矩阵乘积顺序）。 -/
def swapProd (n : ℕ) (l : List (Fin n × Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  swapFold n l 1

/-- 折叠乘积可拆成“初始矩阵 × 从单位矩阵出发的乘积”。 -/
theorem swapFold_mul (n : ℕ) (l : List (Fin n × Fin n))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    swapFold n l M = M * swapProd n l := by
  induction l generalizing M with
  | nil => simp [swapFold, swapProd]
  | cons p rest ih =>
      change swapFold n rest (M * swapMat n p.1 p.2)
        = M * swapFold n rest (1 * swapMat n p.1 p.2)
      rw [ih (M * swapMat n p.1 p.2), ih (1 * swapMat n p.1 p.2)]
      simp only [Matrix.one_mul, Matrix.mul_assoc]

theorem revMat_eq_swapProd (n : ℕ) : revMat n = swapProd n (revPairs n) := by
  rw [revMat_eq_prod_swapMat]
  rfl

/-- `qftMatrix n = revMat n * evalList n (compileU n)`（即 `F = R · U`）。 -/
theorem qftMatrix_eq_revMat_mul_compileU (n : ℕ) :
    qftMatrix n = revMat n * evalList n (compileU n) := by
  cases n with
  | zero =>
      simp [qftMatrix_zero, revMat_zero, compileU, evalList]
  | succ m =>
      rw [← eval_compileQFT (m + 1)]
      rw [compileQFT]
      change eval (m + 1) (QOp.bitRev m) * evalList (m + 1) (compileU (m + 1)) = _
      rfl

/-- **矩阵层 SWAP 形式**：`qftMatrix n = (∏ swapMat) * evalList n (compileU n)`。 -/
theorem qftMatrix_eq_swap_prod_mul_compileU (n : ℕ) :
    qftMatrix n = swapProd n (revPairs n) * evalList n (compileU n) := by
  rw [← revMat_eq_swapProd, qftMatrix_eq_revMat_mul_compileU]

/-- 扩展门集：`QFTCompile.QOp` 加上两比特 SWAP 门 `swap i j`（不改动原文件）。 -/
inductive QOpSwap : ℕ → Type
  | qop (n : ℕ) (op : QOp n) : QOpSwap n
  | swap (n : ℕ) (i j : Fin n) : QOpSwap n

/-- `QOpSwap` 的矩阵语义：原 `QOp` 照常求值，`swap i j` 求值为 `swapMat n i j`。 -/
def evalQOpSwap : (n : ℕ) → QOpSwap n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | n, .qop _ op => eval n op
  | n, .swap _ i j => swapMat n i j

/-- 扩展门序列的求值（矩阵乘积顺序）。 -/
def evalListSwap (n : ℕ) : List (QOpSwap n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | op :: rest => evalQOpSwap n op * evalListSwap n rest

/-- `compileU n` 提升到扩展门集。 -/
def compileUSwap (n : ℕ) : List (QOpSwap n) :=
  (compileU n).map (fun op => QOpSwap.qop n op)

/-- **SWAP 版 QFT 编译器**：把 `compileQFT` 末尾的 `bitRev` 原始门换成
`(revPairs n).length` 个 SWAP 门，后接 `compileU n`。 -/
def compileQFTSwap (n : ℕ) : List (QOpSwap n) :=
  (revPairs n).map (fun p : Fin n × Fin n => QOpSwap.swap n p.1 p.2) ++ compileUSwap n

theorem evalListSwap_append (n : ℕ) (l₁ l₂ : List (QOpSwap n)) :
    evalListSwap n (l₁ ++ l₂) = evalListSwap n l₁ * evalListSwap n l₂ := by
  induction l₁ with
  | nil => simp [evalListSwap]
  | cons op rest ih => simp [evalListSwap, ih, Matrix.mul_assoc]

theorem evalListSwap_map_qop (n : ℕ) (l : List (QOp n)) :
    evalListSwap n (l.map (QOpSwap.qop n)) = evalList n l := by
  induction l with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.map_cons, evalListSwap, evalList, evalQOpSwap]
      rw [ih]

/-- SWAP 序列的求值恰为交换矩阵乘积 `swapProd`。 -/
theorem evalListSwap_swaps (n : ℕ) (l : List (Fin n × Fin n)) :
    evalListSwap n (l.map (fun p : Fin n × Fin n => QOpSwap.swap n p.1 p.2))
      = swapProd n l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
      change evalQOpSwap n (QOpSwap.swap n p.1 p.2) * evalListSwap n
          (List.map (fun p : Fin n × Fin n => QOpSwap.swap n p.1 p.2) rest)
        = swapFold n rest (1 * swapMat n p.1 p.2)
      rw [ih, Matrix.one_mul]
      exact (swapFold_mul n rest (swapMat n p.1 p.2)).symm

/-- **`eval_compileQFTSwap`**：SWAP 版门序列的求值恰为 `qftMatrix n`，
对**所有** `n` 成立。 -/
theorem eval_compileQFTSwap (n : ℕ) :
    evalListSwap n (compileQFTSwap n) = qftMatrix n := by
  unfold compileQFTSwap compileUSwap
  rw [evalListSwap_append, evalListSwap_swaps, evalListSwap_map_qop]
  exact (qftMatrix_eq_swap_prod_mul_compileU n).symm

/-! ### 门数统计 -/

theorem compileQFTSwap_length (n : ℕ) :
    (compileQFTSwap n).length = (revPairs n).length + (compileU n).length := by
  simp [compileQFTSwap, compileUSwap]

/-- `compileU n` 的精确门数：`n(n+1)/2`（`n` 个 Hadamard 与 `n(n-1)/2` 个受控相位）。 -/
theorem compileU_length_eq (n : ℕ) : (compileU n).length = n * (n + 1) / 2 := by
  have h := two_mul_length_compileU n
  rw [← h]
  exact (Nat.mul_div_cancel_left (compileU n).length (by norm_num : 0 < 2)).symm

/-- `compileU n` 的门数按门类分解：`n`（Hadamard）+ `n(n-1)/2`（受控相位）。 -/
theorem compileU_length_decomp (n : ℕ) :
    (compileU n).length = n + n * (n - 1) / 2 := by
  rw [compileU_length_eq]
  have h : n * (n + 1) = n * (n - 1) + 2 * n := by
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  rw [h, Nat.add_div_of_dvd_left (show 2 ∣ 2 * n from dvd_mul_right 2 n)]
  rw [Nat.mul_div_cancel_left n (by norm_num : 0 < 2)]
  omega

/-- **`compileQFTSwap_gate_count`**：总门数
`= n`（H）`+ n(n-1)/2`（受控相位）`+ (revPairs n).length`（SWAP）。 -/
theorem compileQFTSwap_gate_count (n : ℕ) :
    (compileQFTSwap n).length
      = n + n * (n - 1) / 2 + (revPairs n).length := by
  rw [compileQFTSwap_length, compileU_length_decomp]
  omega

/-- 总门数的精确值：`n(n+1)/2 + n/2`（因 `(revPairs n).length = n/2`）。 -/
theorem compileQFTSwap_length_eq (n : ℕ) :
    (compileQFTSwap n).length = n * (n + 1) / 2 + n / 2 := by
  rw [compileQFTSwap_length, compileU_length_eq, revPairs_length]
  omega

/-- **门数上界**：`(compileQFTSwap n).length ≤ n(n+1)/2 + n/2`（取等）。 -/
theorem compileQFTSwap_gate_count_le (n : ℕ) :
    (compileQFTSwap n).length ≤ n * (n + 1) / 2 + n / 2 := by
  rw [compileQFTSwap_length_eq]

/-! ## 第 5 级（可选）：SWAP 可由 3 个 CNOT 实现 -/

/-- 双比特 CNOT（控制位为第一位、目标位为第二位，联合基 `Fin 2 × Fin 2`）。 -/
def cnot12Mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i.1 = j.1 ∧ i.2.val = (j.2.val + j.1.val) % 2 then 1 else 0

/-- 双比特 CNOT（控制位为第二位、目标位为第一位）。 -/
def cnot21Mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i.2 = j.2 ∧ i.1.val = (j.1.val + j.2.val) % 2 then 1 else 0

/-- **第 5 级**：`SWAP = CNOT₁₂ · CNOT₂₁ · CNOT₁₂`（逐项 16 个矩阵元机检）。 -/
theorem swap_eq_three_cnot :
    (SWAP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      = cnot12Mat * cnot21Mat * cnot12Mat := by
  ext i j
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [SWAP, QC.Perm.permMatrix, Equiv.prodComm_apply, cnot12Mat, cnot21Mat,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

end

end SwapDecomp
end QC

/-! ## 公理审计 -/

#print axioms QC.SwapDecomp.swapBits_lt
#print axioms QC.SwapDecomp.swapBits_involutive
#print axioms QC.SwapDecomp.swapBits_self
#print axioms QC.SwapDecomp.swapBits_comm
#print axioms QC.SwapDecomp.swapMat_apply_self
#print axioms QC.SwapDecomp.swapMat_involutive
#print axioms QC.SwapDecomp.swapMat_mul_apply
#print axioms QC.SwapDecomp.revPairAt_lt
#print axioms QC.SwapDecomp.revPairs_length
#print axioms QC.SwapDecomp.bitRevAux_eq_swap_prod
#print axioms QC.SwapDecomp.revMat_eq_prod_swapMat
#print axioms QC.SwapDecomp.revPairs_length_le
#print axioms QC.SwapDecomp.qftMatrix_eq_swap_prod_mul_compileU
#print axioms QC.SwapDecomp.eval_compileQFTSwap
#print axioms QC.SwapDecomp.compileQFTSwap_length_eq
#print axioms QC.SwapDecomp.compileQFTSwap_gate_count
#print axioms QC.SwapDecomp.compileQFTSwap_gate_count_le
#print axioms QC.SwapDecomp.swap_eq_three_cnot
