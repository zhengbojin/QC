/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Fourier

/-!
# QC, Part 7: 轴 A 之二 —— 有限循环群的字符表与对偶群

在 `QC.Fourier` 的几何和（正交性核心）之上，本文件把轴 A 从"几何和"升到
**有限循环群 `ℤ/n` 上的完整傅里叶变换**：

1. **字符表**：`χ_k(j) = x^{k·j mod n}`，其中 `x` 是 `n` 次单位根
   （`primitive`：`x^n = 1` 且 `x^a ≠ 1` 对 `0 < a < n`）。
2. **对偶群**：字符按指标 `k : Fin n` 编号，机检其群结构
   `χ_{k+l mod n} = χ_k · χ_l`（逐点）——即 `ℤ/n` 自对偶；
   平凡字符 `χ_0 = 1`。
3. **字符表正交（完整版）**：
   - `k ≠ l` 时 `Σ_j χ_k(j)·χ_{n−l}(j) = 0`（`n−l` 是共轭字符的指标）；
   - `k = l` 时 `Σ_j χ_k(j)·χ_{n−k}(j) = n·1`。

这与 QFT 的对应：QFT 的矩阵元是 `χ_k(j)/√n`；正交性即 QFT 是酉矩阵——
"可折叠性"的完整代数内容。**对偶群计数**：`ℤ/n` 恰有 `n` 个字符（指标集 `Fin n`），
且它们在逐点乘法下构成群（`chi_mul`），即 `Ĝ ≅ G`。

**边界（如实说明）**
* `x` 保持抽象（任何满足 `primitive` 的 `FieldLike` 元素）；ℚ 上只有 `n = 2` 有
  本原单位根（`x = −1`），ℚ(ζ_n)、ℂ 的实例需分圆域/复数，无 Mathlib 不做。
* 求和用递归 `finSum`（核心库无 `Finset`/`BigOperators`），与 `geomSum` 结构一致。
-/

set_option autoImplicit false

namespace QC

namespace FieldLike

variable (R : FieldLike)

/-- 有限和 `Σ_{j < n} f(j)`（递归定义，与 `geomSum` 对齐）。 -/
def finSum : (n : Nat) → (Fin n → R.carrier) → R.carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum n (fun i => f (Fin.castSucc i))) (f (Fin.last n))

/-- `n` 次本原单位根：`x^n = 1` 且低次幂不为 1。 -/
def primitive (x : R.carrier) (n : Nat) : Prop :=
  pow R x n = R.one ∧ ∀ a, 0 < a → a < n → pow R x a ≠ R.one

/-- 模缩减引理：`x^n = 1` 时 `x^(a mod n) = x^a`（"相位缠绕"）。 -/
theorem pow_mod_eq_pow (x : R.carrier) (n : Nat) (hroot : pow R x n = R.one) (a : Nat) :
    pow R x (a % n) = pow R x a := by
  have hdecomp : a = (a % n) + n * (a / n) := (Nat.mod_add_div a n).symm
  exact (calc
    pow R x a = pow R x ((a % n) + n * (a / n)) := by
      exact congrArg (pow R x) hdecomp
    _ = R.mul (pow R x (a % n)) (pow R x (n * (a / n))) :=
      pow_add R x (a % n) (n * (a / n))
    _ = R.mul (pow R x (a % n)) (pow R (pow R x n) (a / n)) := by
      rw [(pow_mul R x n (a / n)).symm]
    _ = R.mul (pow R x (a % n)) (pow R R.one (a / n)) := by rw [hroot]
    _ = R.mul (pow R x (a % n)) R.one := by rw [one_pow R (a / n)]
    _ = pow R x (a % n) := mul_one R (pow R x (a % n))).symm

/-- `finSum` 与 `geomSum` 一致：`Σ_{j<n} y^{j} = geomSum y n`。 -/
theorem finSum_pow_eq_geomSum (y : R.carrier) (n : Nat) :
    finSum R n (fun j => pow R y j.val) = geomSum R y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finSum, geomSum]
      have h1 : finSum R n (fun i => pow R y ↑(Fin.castSucc i)) = geomSum R y n := by
        exact ih
      rw [h1, Fin.val_last]

/-- 常函数 `1` 的有限和等于 `natSum`（群阶的像）。 -/
theorem finSum_one_eq_natSum (n : Nat) : finSum R n (fun _ : Fin n => R.one) = natSum R n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finSum, ih, natSum]

end FieldLike

/-! ## 有限循环群 ℤ/n 的字符表 -/

open FieldLike

/-- 字符 `χ_k(j) = x^{k·j mod n}`（`x` 为 `n` 次单位根）。 -/
def chi (R : FieldLike) (x : R.carrier) (n : Nat) (k j : Fin n) : R.carrier :=
  FieldLike.pow R x ((k.val * j.val) % n)

/-- 共轭字符的指标：`n − k mod n`（`χ_{n−k}`，其逐点值为 `χ_k` 的复共轭）。 -/
def conjChi (n : Nat) (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(n - k.val) % n, Nat.mod_lt (n - k.val) hn⟩

/-- 字符对的"内积和"：`Σ_{j<n} χ_k(j) · χ_{n−l}(j)`。 -/
def charSum (R : FieldLike) (x : R.carrier) (n : Nat) (hn : 0 < n) (k l : Fin n) : R.carrier :=
  FieldLike.finSum R n (fun j => R.mul (chi R x n k j) (chi R x n (conjChi n hn l) j))

/-- 平凡字符：`χ_0 = 1`。 -/
theorem chi_zero (R : FieldLike) (x : R.carrier) (n : Nat) (hn : 0 < n) (j : Fin n) :
    chi R x n ⟨0, hn⟩ j = R.one := by
  unfold chi
  change FieldLike.pow R x ((0 * j.val) % n) = R.one
  rw [Nat.zero_mul, Nat.mod_eq_of_lt hn, FieldLike.pow_zero]

/-- **对偶群的群结构**：`χ_{k+l mod n} = χ_k · χ_l`（逐点）。

即有限循环群 `ℤ/n` 自对偶：字符在逐点乘法下构成群，指标加法模 `n`。
这给出对偶群的计数与结构：`Ĝ ≅ ℤ/n`，恰有 `n` 个字符。 -/
theorem chi_mul (R : FieldLike) (x : R.carrier) (n : Nat) (hn : 0 < n)
    (hroot : FieldLike.pow R x n = R.one) (k l j : Fin n) :
    R.mul (chi R x n k j) (chi R x n l j) =
      chi R x n ⟨(k.val + l.val) % n, Nat.mod_lt (k.val + l.val) hn⟩ j := by
  unfold chi
  calc
    R.mul (FieldLike.pow R x ((k.val * j.val) % n))
        (FieldLike.pow R x ((l.val * j.val) % n))
        = R.mul (FieldLike.pow R x (k.val * j.val)) (FieldLike.pow R x (l.val * j.val)) := by
          rw [pow_mod_eq_pow R x n hroot (k.val * j.val),
            pow_mod_eq_pow R x n hroot (l.val * j.val)]
    _ = FieldLike.pow R x (k.val * j.val + l.val * j.val) :=
          (FieldLike.pow_add R x (k.val * j.val) (l.val * j.val)).symm
    _ = FieldLike.pow R x ((k.val + l.val) * j.val) := by rw [Nat.add_mul]
    _ = FieldLike.pow R x (((k.val + l.val) * j.val) % n) :=
          (pow_mod_eq_pow R x n hroot ((k.val + l.val) * j.val)).symm
    _ = FieldLike.pow R x (((k.val + l.val) % n * j.val) % n) := by
          rw [Nat.mul_mod (k.val + l.val) j.val n, Nat.mod_eq_of_lt j.isLt]

/-- 逐项引理（δ 情形）：`χ_k(j) · χ_{n−k}(j) = 1`。 -/
theorem chi_mul_conj_eq_one (R : FieldLike) (x : R.carrier) (n : Nat) (hn : 0 < n)
    (hroot : FieldLike.pow R x n = R.one) (k j : Fin n) :
    R.mul (chi R x n k j) (chi R x n (conjChi n hn k) j) = R.one := by
  unfold chi
  have hsub : k.val + (n - k.val) = n := by omega
  calc
    R.mul (FieldLike.pow R x ((k.val * j.val) % n))
        (FieldLike.pow R x (((n - k.val) % n * j.val) % n))
        = R.mul (FieldLike.pow R x (k.val * j.val))
            (FieldLike.pow R x ((n - k.val) * j.val)) := by
          rw [pow_mod_eq_pow R x n hroot (k.val * j.val),
            pow_mod_eq_pow R x n hroot ((n - k.val) % n * j.val)]
          congr 1
          calc
            FieldLike.pow R x ((n - k.val) % n * j.val)
                = FieldLike.pow R (FieldLike.pow R x ((n - k.val) % n)) j.val :=
                  (FieldLike.pow_mul R x ((n - k.val) % n) j.val).symm
            _ = FieldLike.pow R (FieldLike.pow R x (n - k.val)) j.val := by
              rw [pow_mod_eq_pow R x n hroot (n - k.val)]
            _ = FieldLike.pow R x ((n - k.val) * j.val) :=
              FieldLike.pow_mul R x (n - k.val) j.val
    _ = FieldLike.pow R x (k.val * j.val + (n - k.val) * j.val) :=
          (FieldLike.pow_add R x (k.val * j.val) ((n - k.val) * j.val)).symm
    _ = FieldLike.pow R x ((k.val + (n - k.val)) * j.val) := by rw [Nat.add_mul]
    _ = FieldLike.pow R x (n * j.val) := by rw [hsub]
    _ = FieldLike.pow R (FieldLike.pow R x n) j.val := by
          exact (FieldLike.pow_mul R x n j.val).symm
    _ = FieldLike.pow R R.one j.val := by rw [hroot]
    _ = R.one := one_pow R j.val

/-- **字符表正交（k ≠ l）**：`Σ_j χ_k(j)·χ_{n−l}(j) = 0`。 -/
theorem charSum_eq_zero_of_ne (R : FieldLike) (x : R.carrier) (n : Nat) (hn : 0 < n)
    (hprim : primitive R x n) {k l : Fin n} (hkl : k ≠ l) :
    charSum R x n hn k l = R.zero := by
  let m := k.val + n - l.val
  have hper : ∀ j : Fin n,
      R.mul (chi R x n k j) (chi R x n (conjChi n hn l) j) =
        FieldLike.pow R (FieldLike.pow R x m) j.val := by
    intro j
    unfold chi
    calc
      R.mul (FieldLike.pow R x ((k.val * j.val) % n))
          (FieldLike.pow R x (((n - l.val) % n * j.val) % n))
          = R.mul (FieldLike.pow R x (k.val * j.val))
              (FieldLike.pow R x ((n - l.val) * j.val)) := by
            rw [pow_mod_eq_pow R x n hprim.1 (k.val * j.val),
              pow_mod_eq_pow R x n hprim.1 ((n - l.val) % n * j.val)]
            congr 1
            calc
              FieldLike.pow R x ((n - l.val) % n * j.val)
                  = FieldLike.pow R (FieldLike.pow R x ((n - l.val) % n)) j.val :=
                    (FieldLike.pow_mul R x ((n - l.val) % n) j.val).symm
              _ = FieldLike.pow R (FieldLike.pow R x (n - l.val)) j.val := by
                rw [pow_mod_eq_pow R x n hprim.1 (n - l.val)]
              _ = FieldLike.pow R x ((n - l.val) * j.val) :=
                FieldLike.pow_mul R x (n - l.val) j.val
      _ = FieldLike.pow R x (k.val * j.val + (n - l.val) * j.val) :=
            (FieldLike.pow_add R x (k.val * j.val) ((n - l.val) * j.val)).symm
      _ = FieldLike.pow R x ((k.val + (n - l.val)) * j.val) := by rw [Nat.add_mul]
      _ = FieldLike.pow R x (m * j.val) := by
            dsimp [m]
            congr 2
            omega
      _ = FieldLike.pow R (FieldLike.pow R x m) j.val :=
            (FieldLike.pow_mul R x m j.val).symm
  have hf : (fun j : Fin n => R.mul (chi R x n k j) (chi R x n (conjChi n hn l) j)) =
      (fun j : Fin n => FieldLike.pow R (FieldLike.pow R x m) j.val) := by
    funext j
    exact hper j
  change FieldLike.finSum R n
      (fun j => R.mul (chi R x n k j) (chi R x n (conjChi n hn l) j)) = R.zero
  rw [hf, finSum_pow_eq_geomSum R]
  have hmain := geomSum_zero_of_pow_ne_one R (FieldLike.pow R x m) n 1
  rw [FieldLike.pow_one] at hmain
  apply hmain
  · calc
      FieldLike.pow R (FieldLike.pow R x m) n = FieldLike.pow R x (m * n) :=
        FieldLike.pow_mul R x m n
      _ = FieldLike.pow R x (n * m) := by rw [Nat.mul_comm]
      _ = FieldLike.pow R (FieldLike.pow R x n) m := (FieldLike.pow_mul R x n m).symm
      _ = FieldLike.pow R R.one m := by rw [hprim.1]
      _ = R.one := one_pow R m
  · have hkv : k.val ≠ l.val := by
      intro h
      exact hkl (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hkv with hlt | hgt
    · -- k < l：m = n − (l−k) ∈ (0, n)，由本原性
      have hm_lt : m < n := by dsimp [m]; omega
      have hm_pos : 0 < m := by dsimp [m]; omega
      exact hprim.2 m hm_pos hm_lt
    · -- l < k：m = n + (k−l)，x^m = x^(k−l) ≠ 1
      have hm : m = n + (k.val - l.val) := by dsimp [m]; omega
      rw [hm, FieldLike.pow_add, hprim.1, R.one_mul]
      have hk_pos : 0 < k.val - l.val := by omega
      have hk_lt : k.val - l.val < n := by omega
      exact hprim.2 (k.val - l.val) hk_pos hk_lt

/-- **字符表正交（k = l）**：`Σ_j χ_k(j)·χ_{n−k}(j) = n·1`。 -/
theorem charSum_eq_natSum (R : FieldLike) (x : R.carrier) (n : Nat) (hn : 0 < n)
    (hroot : FieldLike.pow R x n = R.one) (k : Fin n) :
    charSum R x n hn k k = natSum R n := by
  change FieldLike.finSum R n
      (fun j => R.mul (chi R x n k j) (chi R x n (conjChi n hn k) j)) = natSum R n
  have hf : (fun j : Fin n => R.mul (chi R x n k j) (chi R x n (conjChi n hn k) j)) =
      (fun _ : Fin n => R.one) := by
    funext j
    exact chi_mul_conj_eq_one R x n hn hroot k j
  rw [hf, finSum_one_eq_natSum R]

end QC
