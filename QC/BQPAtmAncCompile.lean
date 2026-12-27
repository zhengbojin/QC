/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BQPAtmAnc

/-!
# QC.BQPAtmAncCompile：OR 族的具体经典图灵机编译器

本文件只新建 `QC/BQPAtmAncCompile.lean`（不改 `lakefile.toml`、`QC.lean`、`Main.lean`，不 commit），
全文无占位证明、无自造公理、无外部求值策略，namespace `QC.BQPAtmAncCompile`。

## 0. 本文件补的是什么

`QC/BQPAtmAnc.lean`（v1.48）把 `BQP_atm_wide` 的条件定理归约到存在一个 `ClassicalLocTM` 编译码
`orCodeWith T e timeDeg timeCoeff` 使 `PCompilesA ... orFamily` 成立。本文件构造出这台具体的
`orTM : ClassicalLocTM` 与 `orInit : CInit orTM`，并机检：

* `orTM` 在输入 `false^m` 上恰于 `m+66` 步停机，停机磁带头下恰为码串 `orCode m`；
* `decodeBitsA m (m + anc m) (bitsToNat (tapeBits ...)) = orFamily m`；
* 时间界 `67*(m+1)^1`（`orCodeWith orTM orInit 1 67` 的 `TimeBounded`）；
* `PCompilesA (orCodeWith orTM orInit 1 67) orFamily`；
* 无条件 `containsImTrueAligned_in_BQP_atm_wide : BQP_atm_wide ContainsImTrueAligned`
  与 `P_atm_neq_BQP_atm_wide : Mp.IsP_atm ≠ BQP_atm_wide`。

## 1. 编码格式

`orFamily m` 的码串 `orCode m`（长度 `m+66`）为
`(10)^(m/2) ++ [true]^(m%2) ++ 11 ++ (64 位指令块)`，其中：

* 前缀 `(10)^k`（`k = m/2`）给出循环次数；`m` 为奇数时多写 1 个 `true` 奇偶位；
* 标记 `11` 后是 4 个 16 位指令块，每块字段低位在前：
  `kind`（2 位）、`gate`（3 位：0=H,1=X,2=Z,3=T,4=CNOT,5=SWAP,6/7=TOFFOLI）、
  `m0,m1,m2`（各 3 位），末尾 2 位填 `false`；
* 三条循环体块（`kind=0`）：`CNOT(prev,cur)`（模式 `(4,2,2)`）、`CNOT(tok,cur)`（`(0,2,2)`）、
  `TOFFOLI(prev,tok,cur)`（`(4,0,2)`），按 `j=0..k-1` 展开；
* 一条收尾块（`kind=1`）：`CNOT(cur,top)`（模式 `(2,6,6)`），在 `j=k-1` 执行一次；
* `decodeBitsA` 先去掉 `2k + m%2` 位，再跳 2 位标记，按 16 位块解析，最后把指令表逆序，
  恰得物理门表 `orFamily m = (orPhysSteps m).reverse`。

因此编译器 `T` 在输入 `false^m` 上需要输出上述 `m+66` 位码串并停机，且停机时读写头位于
`m+66`（`tapeBits` 读取 `< head` 的全部格）。

## 2. `orTM` 的构造

字母表 3 个符号：`0 = false`（空白）、`1 = true`、`2 = endSym`。68 个状态：
`0 = even`、`1 = odd`（输入扫描奇偶）、`2 = mark`（写第二个标记位）、
`3+r = block r`（`0 ≤ r < 64`，写第 `r` 个指令块位）、`67 = halt`。读写头从位置 0 出发，
每步都向右移动：在输入位 `i < m` 上按奇偶写 `true/false`（即 `(10)^k` 与奇偶位）；
在 `i=m` 读到 `endSym` 后写 `true` 并转 `mark`；在 `m+1` 写 `true`；随后用 64 个状态
依次写出 `orBlockBits` 的各位；在位置 `m+66` 停机。运行步数恰为 `m+66`。

## 3. 诚实边界（第 4 级）

本文件补的是**均匀编译器的具体构造**；其余边界仍同 `QC/BQPAtmAnc.lean` v1.48：

* 仅多项式辅助位由码决定（本文件 `anc m = m+1`）；`TOFFOLI` 视为原语；
* Shor 未接入；`P/BPP ⊆ BQP` 未证；误差放大未做；
* 经典 `{0,1}*` 与 `EncodingFaithful` 未证；
* `orFamily` 的 gap 只在 `IsSymbolAligned` 上断言；
* 本文件只证明构造出的 `orTM` 的时间界（`m+66` 步，上界 `67(m+1)`）与解码正确性，
  未构造通用模拟器，也未证 `ClassicalLocTM` 的完备性等（同 v1.48）。
-/

set_option autoImplicit false
set_option linter.style.header false
set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

open QC QC.BQPAtm QC.BQPAtmAnc QC.LocP
open scoped Matrix Kronecker BigOperators Classical

namespace QC.BQPAtmAncCompile

noncomputable section

/-! ## 第 1 级：编码格式、`bitsOfNatA` 往返与指令块 -/

/-- 一个 16 位结构化指令块的比特编码（各字段低位在前）。 -/
def encBlock (kind gate m0 m1 m2 : ℕ) : List Bool :=
  [ decide (kind % 2 = 1), decide ((kind / 2) % 2 = 1),
    decide (gate % 2 = 1), decide ((gate / 2) % 2 = 1), decide ((gate / 4) % 2 = 1),
    decide (m0 % 2 = 1), decide ((m0 / 2) % 2 = 1), decide ((m0 / 4) % 2 = 1),
    decide (m1 % 2 = 1), decide ((m1 / 2) % 2 = 1), decide ((m1 / 4) % 2 = 1),
    decide (m2 % 2 = 1), decide ((m2 / 2) % 2 = 1), decide ((m2 / 4) % 2 = 1),
    false, false ]

/-- 三条循环体块：`CNOT(prev,cur)`、`CNOT(tok,cur)`、`TOFFOLI(prev,tok,cur)`（`kind=0`）。 -/
def orLoopBlock0 : OrBlock := { kind := 0, gate := .CNOT, m0 := 4, m1 := 2, m2 := 2 }
def orLoopBlock1 : OrBlock := { kind := 0, gate := .CNOT, m0 := 0, m1 := 2, m2 := 2 }
def orLoopBlock2 : OrBlock := { kind := 0, gate := .TOFFOLI, m0 := 4, m1 := 0, m2 := 2 }
/-- 收尾块：`CNOT(cur, top)`（`kind=1`）。 -/
def orPostBlock : OrBlock := { kind := 1, gate := .CNOT, m0 := 2, m1 := 6, m2 := 6 }

/-- 全部四个指令块的 64 位编码。 -/
def orBlockBits : List Bool :=
  encBlock 0 4 4 2 2 ++ encBlock 0 4 0 2 2 ++ encBlock 0 7 4 0 2 ++ encBlock 1 4 2 6 6

lemma encBlock_length (kind gate m0 m1 m2 : ℕ) :
    (encBlock kind gate m0 m1 m2).length = 16 := rfl

lemma orBlockBits_length : orBlockBits.length = 64 := by
  simp [orBlockBits, encBlock_length]

lemma parseOrBlock_loop0 : parseOrBlock (encBlock 0 4 4 2 2) = orLoopBlock0 := by decide
lemma parseOrBlock_loop1 : parseOrBlock (encBlock 0 4 0 2 2) = orLoopBlock1 := by decide
lemma parseOrBlock_loop2 : parseOrBlock (encBlock 0 7 4 0 2) = orLoopBlock2 := by decide
lemma parseOrBlock_post : parseOrBlock (encBlock 1 4 2 6 6) = orPostBlock := by decide

lemma parseBlocks_orBlockBits :
    parseBlocks orBlockBits = [orLoopBlock0, orLoopBlock1, orLoopBlock2, orPostBlock] := by
  decide

/-- 同一数值在不同长度下（长度相等）的 `bitsOf` 表示相同。 -/
lemma bitsOf_eq_of_val_eq {n m : ℕ} {v : Fin (2 ^ n)} {w : Fin (2 ^ m)}
    (hn : n = m) (hv : v.val = w.val) :
    Mp.QChoice.bitsOf n v = Mp.QChoice.bitsOf m w := by
  subst hn
  have hvw : v = w := Fin.ext hv
  subst hvw
  rfl

/-- 一般往返：`l` 的 `|l|` 位二进制表示（允许前导零）就是 `bitsOf |l| (bitsToNat l)`。 -/
lemma bitsOf_bitsToNat (l : List Bool) :
    Mp.QChoice.bitsOf l.length ⟨bitsToNat l, bitsToNat_lt l⟩ = l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
      set k := rest.length
      set y := bitsToNat rest
      have hy : y < 2 ^ k := bitsToNat_lt rest
      have hlen : (b :: rest).length = k + 1 := rfl
      have hx : bitsToNat (b :: rest) = (if b then 2 ^ k else 0) + y := rfl
      have hpow : (0 : ℕ) < 2 ^ k := by positivity
      -- 展开 `bitsOf (k+1)`。
      have hbits : Mp.QChoice.bitsOf (b :: rest).length
          ⟨bitsToNat (b :: rest), bitsToNat_lt (b :: rest)⟩ =
          decide ((bitsToNat (b :: rest) / 2 ^ k) % 2 = 1) ::
            Mp.QChoice.bitsOf k
              ⟨bitsToNat (b :: rest) % 2 ^ k,
                Nat.mod_lt _ hpow⟩ := by
        rfl
      rw [hbits]
      have hdiv : bitsToNat (b :: rest) / 2 ^ k = if b then 1 else 0 := by
        rw [hx]
        cases b
        · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
          exact Nat.div_eq_of_lt hy
        · simp only [if_true]
          apply Nat.div_eq_of_lt_le
          · simpa using Nat.le_add_right (2 ^ k) y
          · rw [Nat.add_mul, Nat.one_mul]
            omega
      have hmod : bitsToNat (b :: rest) % 2 ^ k = y := by
        rw [hx]
        cases b
        · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
          exact Nat.mod_eq_of_lt hy
        · simp only [if_true]
          have := Nat.add_mul_mod_self_left y (2 ^ k) 1
          simpa [Nat.mod_eq_of_lt hy] using this
      have hhead : decide ((bitsToNat (b :: rest) / 2 ^ k) % 2 = 1) = b := by
        rw [hdiv]
        cases b <;> rfl
      rw [hhead]
      have htail : Mp.QChoice.bitsOf k
          ⟨bitsToNat (b :: rest) % 2 ^ k, Nat.mod_lt _ hpow⟩ = rest := by
        have hfin : (⟨bitsToNat (b :: rest) % 2 ^ k, Nat.mod_lt _ hpow⟩ : Fin (2 ^ k)) =
            ⟨y, hy⟩ := by
          apply Fin.ext
          exact hmod
        rw [hfin]
        exact ih
      rw [htail]

/-- `(10)^k` 比特串。 -/
def orLoopBits : ℕ → List Bool
  | 0 => []
  | k + 1 => true :: false :: orLoopBits k

/-- `orFamily m` 的结构化码串：`(10)^(m/2) ++ [true]^(m%2) ++ 11 ++ 64 位指令块`。 -/
def orCode (m : ℕ) : List Bool :=
  orLoopBits (m / 2) ++ List.replicate (m % 2) true ++ [true, true] ++ orBlockBits

lemma orLoopBits_length (k : ℕ) : (orLoopBits k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [orLoopBits, ih]; omega

lemma orLoopBits_succ_append (k : ℕ) :
    orLoopBits (k + 1) = orLoopBits k ++ [true, false] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      calc orLoopBits (k + 1 + 1) = true :: false :: orLoopBits (k + 1) := rfl
        _ = true :: false :: (orLoopBits k ++ [true, false]) := by rw [ih]
        _ = (true :: false :: orLoopBits k) ++ [true, false] := by simp
        _ = orLoopBits (k + 1) ++ [true, false] := rfl

lemma orLoopBits_eq_rangeMap (k : ℕ) :
    orLoopBits k = (List.range (2 * k)).map (fun i => decide (i % 2 = 0)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h1 : 2 * k % 2 = 0 := by omega
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      have hrange : List.range (2 * (k + 1)) = List.range (2 * k) ++ [2 * k, 2 * k + 1] := by
        have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h, List.range_succ, List.range_succ]
        simp [List.append_assoc]
      rw [orLoopBits, ih, hrange, List.map_append]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      simp [h1, h2]
      rw [← ih]
      exact orLoopBits_succ_append k

/-- `orCode m` 的前 `m` 位恰好是位置奇偶串：偶数位 `true`，奇数位 `false`。 -/
lemma orCode_prefix (m : ℕ) :
    orLoopBits (m / 2) ++ List.replicate (m % 2) true =
      (List.range m).map (fun i => decide (i % 2 = 0)) := by
  have hm : 2 * (m / 2) + m % 2 = m := by
    have := Nat.div_add_mod m 2
    omega
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases hmod with h0 | h1
  · have hm' : m = 2 * (m / 2) := by omega
    have hk : (2 * (m / 2)) / 2 = m / 2 := by omega
    have hr : (2 * (m / 2)) % 2 = 0 := by omega
    rw [hm', hk, hr, List.replicate_zero, List.append_nil]
    exact orLoopBits_eq_rangeMap (m / 2)
  · have hm' : m = 2 * (m / 2) + 1 := by omega
    have hk : (2 * (m / 2) + 1) / 2 = m / 2 := by omega
    have hr : (2 * (m / 2) + 1) % 2 = 1 := by omega
    have h2 : 2 * (m / 2) % 2 = 0 := by omega
    rw [hm', hk, hr, List.replicate_one, List.range_succ, List.map_append, List.map_singleton]
    simpa [h2] using (orLoopBits_eq_rangeMap (m / 2))

lemma orCode_length (m : ℕ) : (orCode m).length = m + 66 := by
  have h := Nat.div_add_mod m 2
  simp only [orCode, List.length_append, orLoopBits_length, List.length_replicate,
    List.length_cons, List.length_nil, orBlockBits_length]
  omega

lemma orCode_drop_m (m : ℕ) : (orCode m).drop m = [true, true] ++ orBlockBits := by
  have hp := orCode_prefix m
  have hlen : (orLoopBits (m / 2) ++ List.replicate (m % 2) true).length = m := by
    rw [hp, List.length_map, List.length_range]
  have hcode : orCode m =
      (orLoopBits (m / 2) ++ List.replicate (m % 2) true) ++ ([true, true] ++ orBlockBits) := by
    rw [orCode]; simp only [List.append_assoc]
  rw [hcode, List.drop_append_of_le_length (by omega : m ≤ _), List.drop_eq_nil_of_le (by omega : _ ≤ m)]
  rfl

lemma orCode_getD_lt (m h : ℕ) (hh : h < m) :
    (orCode m).getD h false = decide (h % 2 = 0) := by
  have hp := orCode_prefix m
  have hlen : (orLoopBits (m / 2) ++ List.replicate (m % 2) true).length = m := by
    rw [hp, List.length_map, List.length_range]
  have hcode : orCode m =
      (orLoopBits (m / 2) ++ List.replicate (m % 2) true) ++ ([true, true] ++ orBlockBits) := by
    rw [orCode]; simp only [List.append_assoc]
  rw [hcode, List.getD_append _ _ _ h (by omega : h < _), hp]
  rw [List.getD_eq_getElem _ _ (by simp [hh])]
  simp [List.getElem_map, List.getElem_range]

lemma orCode_getD_at_m (m : ℕ) : (orCode m).getD m false = true := by
  have hp := orCode_prefix m
  have hlen : (orLoopBits (m / 2) ++ List.replicate (m % 2) true).length = m := by
    rw [hp, List.length_map, List.length_range]
  have hcode : orCode m =
      (orLoopBits (m / 2) ++ List.replicate (m % 2) true) ++ ([true, true] ++ orBlockBits) := by
    rw [orCode]; simp only [List.append_assoc]
  rw [hcode, List.getD_append_right _ _ _ _ (le_of_eq hlen), hlen]
  simp [List.getD_cons_zero]

lemma orCode_getD_at_m_succ (m : ℕ) : (orCode m).getD (m + 1) false = true := by
  have hp := orCode_prefix m
  have hlen : (orLoopBits (m / 2) ++ List.replicate (m % 2) true).length = m := by
    rw [hp, List.length_map, List.length_range]
  have hcode : orCode m =
      (orLoopBits (m / 2) ++ List.replicate (m % 2) true) ++ ([true, true] ++ orBlockBits) := by
    rw [orCode]; simp only [List.append_assoc]
  rw [hcode, List.getD_append_right _ _ _ _ (by omega), hlen]
  have : m + 1 - m = 1 := by omega
  rw [this]
  rfl

lemma orCode_getD_block (m r : ℕ) (hr : r < 64) :
    (orCode m).getD (m + 2 + r) false = orBlockBits.getD r false := by
  have hp := orCode_prefix m
  have hlen : (orLoopBits (m / 2) ++ List.replicate (m % 2) true).length = m := by
    rw [hp, List.length_map, List.length_range]
  have hcode : orCode m =
      (orLoopBits (m / 2) ++ List.replicate (m % 2) true) ++ ([true, true] ++ orBlockBits) := by
    rw [orCode]; simp only [List.append_assoc]
  rw [hcode, List.getD_append_right _ _ _ _ (by omega), hlen]
  have hsub : m + 2 + r - m = r + 2 := by omega
  rw [hsub]
  change (true :: true :: orBlockBits).getD (r + 2) false = orBlockBits.getD r false
  rw [show r + 2 = (r + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]

/-- 前缀 `(10)^k` 的循环计数（`countLoopsAux`）精确为 `k`。 -/
lemma countLoopsAux_orLoopBits_append (k : ℕ) (rest : List Bool) (acc : ℕ) :
    countLoopsAux (orLoopBits k ++ rest) acc = countLoopsAux rest (acc + k) := by
  induction k generalizing acc with
  | zero => simp [orLoopBits]
  | succ k ih =>
      simp only [orLoopBits, List.cons_append, countLoopsAux]
      rw [ih (acc + 1)]
      congr 1
      omega

lemma countLoopsAux_orCode (m : ℕ) : countLoopsAux (orCode m) 0 = m / 2 := by
  have hcode : orCode m =
      orLoopBits (m / 2) ++
        (List.replicate (m % 2) true ++ ([true, true] ++ orBlockBits)) := by
    rw [orCode]; simp only [List.append_assoc]
  rw [hcode, countLoopsAux_orLoopBits_append]
  have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  rcases hmod with h0 | h1
  · rw [h0, List.replicate_zero]; simp [countLoopsAux]
  · rw [h1, List.replicate_one]; simp [countLoopsAux]

lemma orCode_canonical (m : ℕ) : ∃ t, orCode m = true :: t := by
  rcases Nat.eq_zero_or_pos (m / 2) with hk | hk
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl
    · exact ⟨true :: orBlockBits, by simp [orCode, orLoopBits]⟩
    · exact ⟨true :: true :: orBlockBits, by simp [orCode, orLoopBits]⟩
  · obtain ⟨k, hk'⟩ : ∃ k, m / 2 = k + 1 := ⟨m / 2 - 1, by omega⟩
    refine ⟨false :: orLoopBits k ++ List.replicate (m % 2) true ++ [true, true] ++ orBlockBits, ?_⟩
    rw [orCode, hk']
    simp [orLoopBits]

/-- 规范二进制串（首位为 `true`，或空串）的往返：`bitsOfNatA (bitsToNat l) = l`。 -/
lemma bitsOfNatA_bitsToNat (l : List Bool) (hl : l = [] ∨ ∃ t, l = true :: t) :
    bitsOfNatA (bitsToNat l) = l := by
  rcases hl with rfl | ⟨t, rfl⟩
  · rfl
  · set k := t.length
    set y := bitsToNat t
    have hy : y < 2 ^ k := bitsToNat_lt t
    have hx : bitsToNat (true :: t) = 2 ^ k + y := rfl
    have hsize : Nat.size (bitsToNat (true :: t)) = k + 1 := by
      have h1 : 2 ^ k ≤ bitsToNat (true :: t) := by
        rw [hx]; exact Nat.le_add_right _ _
      have h2 : bitsToNat (true :: t) < 2 ^ (k + 1) := by
        rw [hx, Nat.pow_succ]
        omega
      have hge : k < Nat.size (bitsToNat (true :: t)) := by
        rw [Nat.lt_size]
        exact h1
      have hle : Nat.size (bitsToNat (true :: t)) ≤ k + 1 := by
        by_contra h
        have hlt : k + 1 < Nat.size (bitsToNat (true :: t)) := by omega
        have hpow := (Nat.lt_size).mp hlt
        omega
      omega
    have hlen : (true :: t).length = k + 1 := rfl
    -- 把 `bitsOfNatA` 的长度指标改成 `|true :: t|`，再用一般往返。
    have hbitsEq : bitsOfNatA (bitsToNat (true :: t)) =
        Mp.QChoice.bitsOf (true :: t).length
          ⟨bitsToNat (true :: t), bitsToNat_lt (true :: t)⟩ := by
      unfold bitsOfNatA
      exact bitsOf_eq_of_val_eq (by rw [hsize, hlen]) rfl
    rw [hbitsEq, bitsOf_bitsToNat]

/-! ### `evalOrBlock` 在 OR 族上的求值 -/

lemma posMod_eq_of_lt {nq x : ℕ} (hx : x < nq + 1) : posMod nq x = ⟨x, hx⟩ := by
  apply Fin.ext
  unfold posMod
  exact Nat.mod_eq_of_lt hx

lemma evalMode_prev (m j : ℕ) (hj : j < m / 2) :
    evalMode m (orNq m) j 4 = orPrevPos m j hj := by
  have hdiv := Nat.div_le_self m 2
  have hx : (if j = 0 then m else m + j) < orNq m + 1 := by
    rw [orNq_eq]
    split_ifs with h0
    · omega
    · omega
  rw [show evalMode m (orNq m) j 4 =
      posMod (orNq m) (if j = 0 then m else m + j) from rfl, posMod_eq_of_lt hx]
  apply Fin.ext
  rfl

lemma evalMode_cur (m j : ℕ) (hj : j < m / 2) :
    evalMode m (orNq m) j 2 = orCurPos m j hj := by
  have hdiv := Nat.div_le_self m 2
  have hx : m + 1 + j < orNq m + 1 := by
    rw [orNq_eq]; omega
  rw [show evalMode m (orNq m) j 2 = posMod (orNq m) (m + 1 + j) from rfl,
    posMod_eq_of_lt hx]
  apply Fin.ext
  rfl

lemma evalMode_tok (m j : ℕ) (hj : j < m / 2) :
    evalMode m (orNq m) j 0 = orTokPos m j hj := by
  have hdiv := Nat.div_le_self m 2
  have hx : 2 * j < orNq m + 1 := by
    rw [orNq_eq]; omega
  rw [show evalMode m (orNq m) j 0 = posMod (orNq m) (2 * j) from rfl,
    posMod_eq_of_lt hx]
  apply Fin.ext
  rfl

lemma evalOrBlock_loop0 (m j : ℕ) (hj : j < m / 2) :
    evalOrBlock m (orNq m) j orLoopBlock0 =
      InstrA.gate .CNOT (orPrevPos m j hj) (orCurPos m j hj) (orCurPos m j hj) := by
  rw [show evalOrBlock m (orNq m) j orLoopBlock0 =
      InstrA.gate .CNOT (evalMode m (orNq m) j 4) (evalMode m (orNq m) j 2)
        (evalMode m (orNq m) j 2) from rfl]
  rw [evalMode_prev m j hj, evalMode_cur m j hj]

lemma evalOrBlock_loop1 (m j : ℕ) (hj : j < m / 2) :
    evalOrBlock m (orNq m) j orLoopBlock1 =
      InstrA.gate .CNOT (orTokPos m j hj) (orCurPos m j hj) (orCurPos m j hj) := by
  rw [show evalOrBlock m (orNq m) j orLoopBlock1 =
      InstrA.gate .CNOT (evalMode m (orNq m) j 0) (evalMode m (orNq m) j 2)
        (evalMode m (orNq m) j 2) from rfl]
  rw [evalMode_tok m j hj, evalMode_cur m j hj]

lemma evalOrBlock_loop2 (m j : ℕ) (hj : j < m / 2) :
    evalOrBlock m (orNq m) j orLoopBlock2 =
      InstrA.gate .TOFFOLI (orPrevPos m j hj) (orTokPos m j hj) (orCurPos m j hj) := by
  rw [show evalOrBlock m (orNq m) j orLoopBlock2 =
      InstrA.gate .TOFFOLI (evalMode m (orNq m) j 4) (evalMode m (orNq m) j 0)
        (evalMode m (orNq m) j 2) from rfl]
  rw [evalMode_prev m j hj, evalMode_tok m j hj, evalMode_cur m j hj]

lemma evalOrBlock_post (m j : ℕ) (hj : j < m / 2) :
    evalOrBlock m (orNq m) j orPostBlock =
      InstrA.gate .CNOT (orCurPos m j hj) (topPos (orNq m)) (topPos (orNq m)) := by
  rw [show evalOrBlock m (orNq m) j orPostBlock =
      InstrA.gate .CNOT (evalMode m (orNq m) j 2) (evalMode m (orNq m) j 6)
        (evalMode m (orNq m) j 6) from rfl]
  rw [evalMode_cur m j hj]
  rfl

lemma map_loopBlocks (m j : ℕ) (hj : j < m / 2) :
    [orLoopBlock0, orLoopBlock1, orLoopBlock2].map (evalOrBlock m (orNq m) j) =
      orLoopStep m j hj := by
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  rw [evalOrBlock_loop0 m j hj, evalOrBlock_loop1 m j hj, evalOrBlock_loop2 m j hj]
  rfl

/-- 带默认值的循环步：`j ≥ m/2` 时为空，便于 `flatMap`。 -/
def orLoopStepI (m j : ℕ) : List (InstrA (orNq m + 1)) :=
  if h : j < m / 2 then orLoopStep m j h else []

lemma orLoops_eq_flatMap (m : ℕ) :
    ∀ (t : ℕ) (ht : t ≤ m / 2),
      orLoops m t ht = (List.range t).flatMap (orLoopStepI m) := by
  intro t
  induction t with
  | zero => intro ht; simp [orLoops]
  | succ t ih =>
      intro ht
      have ht' : t ≤ m / 2 := by omega
      have hlt : t < m / 2 := by omega
      rw [orLoops, ih ht', List.range_succ, List.flatMap_append]
      simp [orLoopStepI, hlt]

lemma flatMap_congr_of_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.flatMap_cons, List.flatMap_cons, h a (by simp)]
      rw [ih (fun x hx => h x (by simp [hx]))]

/-! ## 第 2 级：具体经典图灵机 `orTM` -/

/-- 字母表符号：`0 = false`（空白），`1 = true`，`2 = endSym`。 -/
def orSymFalse : Fin 3 := ⟨0, by decide⟩
def orSymTrue : Fin 3 := ⟨1, by decide⟩
def orSymEnd : Fin 3 := ⟨2, by decide⟩

/-- 状态：`0 = even`（输入偶数位）、`1 = odd`（输入奇数位）、`2 = mark`（写第二个标记位）、
`3+r = block r`（`0 ≤ r < 64`，写第 `r` 个指令块位）、`67 = halt`。 -/
def orQEven : Fin 68 := ⟨0, by decide⟩
def orQOdd : Fin 68 := ⟨1, by decide⟩
def orQMark : Fin 68 := ⟨2, by decide⟩
def orQHalt : Fin 68 := ⟨67, by decide⟩
def orQBlock (r : ℕ) (hr : r < 64) : Fin 68 := ⟨3 + r, by omega⟩

/-- 第 `r` 个指令块位对应的写入符号。 -/
def orBlockSym (r : ℕ) : Fin 3 :=
  if orBlockBits.getD r false then orSymTrue else orSymFalse

/-- 第 `r` 个指令块状态的后继状态：`r = 63` 后进入停机状态。 -/
def orBlkNext (r : ℕ) (hr : r < 64) : Fin 68 :=
  if h63 : r = 63 then orQHalt else orQBlock (r + 1) (by omega)

/-- OR 族的编译图灵机：从左到右扫描 `false^m`，写 `(10)^k`，读到 `endSym` 后写 `11` 与
64 位指令块，然后停机。转移表只在写入阶段使用有限状态。 -/
def orTM : ClassicalLocTM where
  k := 3
  m := 68
  hk := by decide
  hm := by decide
  delta := fun q a =>
    if h0 : q.val = 0 then
      if ha : a.val = 2 then some (orSymTrue, Move.right, orQMark)
      else some (orSymTrue, Move.right, orQOdd)
    else if h1 : q.val = 1 then
      if ha : a.val = 2 then some (orSymTrue, Move.right, orQMark)
      else some (orSymFalse, Move.right, orQEven)
    else if h2 : q.val = 2 then
      some (orSymTrue, Move.right, orQBlock 0 (by decide))
    else if h3 : q.val < 67 then
      if h66 : q.val = 66 then
        some (orBlockSym (q.val - 3), Move.right, orQHalt)
      else
        some (orBlockSym (q.val - 3), Move.right,
          orQBlock (q.val - 3 + 1) (by omega))
    else none
  q0 := orQEven

/-- 机器的输入编码数据。 -/
def orInit : CInit orTM where
  bitFalse := orSymFalse
  bitTrue := orSymTrue
  endSym := orSymEnd
  hFT := by decide
  hFE := by decide
  hTE := by decide

lemma orTM_delta_even_false :
    orTM.delta orQEven orSymFalse = some (orSymTrue, Move.right, orQOdd) := by
  decide

lemma orTM_delta_even_end :
    orTM.delta orQEven orSymEnd = some (orSymTrue, Move.right, orQMark) := by
  decide

lemma orTM_delta_odd_false :
    orTM.delta orQOdd orSymFalse = some (orSymFalse, Move.right, orQEven) := by
  decide

lemma orTM_delta_odd_end :
    orTM.delta orQOdd orSymEnd = some (orSymTrue, Move.right, orQMark) := by
  decide

lemma orTM_delta_mark :
    orTM.delta orQMark orSymFalse = some (orSymTrue, Move.right, orQBlock 0 (by decide)) := by
  decide

lemma orTM_delta_halt :
    orTM.delta orQHalt orSymFalse = none := by
  decide

lemma orTM_delta_block_lt (r : ℕ) (hr : r < 63) :
    orTM.delta (orQBlock r (by omega)) orSymFalse =
      some (orBlockSym r, Move.right, orQBlock (r + 1) (by omega)) := by
  unfold orTM orQBlock orBlockSym orSymFalse
  simp only [Fin.val_mk, Fin.val_zero, Fin.val_one]
  have h0 : ¬ (3 + r = 0) := by omega
  have h1 : ¬ (3 + r = 1) := by omega
  have h2 : ¬ (3 + r = 2) := by omega
  have h3 : 3 + r < 67 := by omega
  have h66 : ¬ (3 + r = 66) := by omega
  rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h66]
  rw [Option.some.injEq]
  simp only [Prod.mk.injEq]
  refine ⟨?_, trivial, ?_⟩
  · have hsub : 3 + r - 3 = r := by omega
    simp only [orBlockSym, hsub]
  · apply Fin.ext
    simp only [orQBlock, Fin.val_mk]
    omega

lemma orTM_delta_block_last :
    orTM.delta (orQBlock 63 (by decide)) orSymFalse =
      some (orBlockSym 63, Move.right, orQHalt) := by
  decide

lemma orTM_delta_block (r : ℕ) (hr : r < 64) :
    orTM.delta (orQBlock r hr) orSymFalse =
      some (orBlockSym r, Move.right, orBlkNext r hr) := by
  by_cases h63 : r = 63
  · subst h63
    have hq : orQBlock 63 hr = orQBlock 63 (by decide) := by
      apply Fin.ext
      rfl
    rw [hq]
    have hnext : orBlkNext 63 hr = orQHalt := by
      unfold orBlkNext
      simp
    rw [hnext]
    exact orTM_delta_block_last
  · have hlt : r < 63 := by omega
    have hnext : orBlkNext r hr = orQBlock (r + 1) (by omega) := by
      unfold orBlkNext
      simp [h63]
    rw [hnext]
    exact orTM_delta_block_lt r hlt

/-! ### 停机轨迹 -/

/-- 磁带头在 `h` 时的带：位置 `< h` 已写入码串位，`n = m` 处尚未被覆盖时为 `endSym`。 -/
def orTape (m h : ℕ) : ℕ → Fin 3 :=
  fun n =>
    if n < h then (if (orCode m).getD n false then orSymTrue else orSymFalse)
    else if n = m then orSymEnd else orSymFalse

/-- 磁带头在 `h` 时的状态。 -/
def orState (m h : ℕ) : Fin 68 :=
  if h ≤ m then (if h % 2 = 0 then orQEven else orQOdd)
  else if h = m + 1 then orQMark
  else if h ≤ m + 66 then
    (if hlt : h - (m + 2) < 64 then orQBlock (h - (m + 2)) hlt else orQHalt)
  else orQHalt

/-- 轨迹上的格局。 -/
def orCfg (m h : ℕ) : Cfg orTM := (orTape m h, h, orState m h)

/-- 应写入位置 `h` 的符号。 -/
def orWritten (m h : ℕ) : Fin 3 :=
  if (orCode m).getD h false then orSymTrue else orSymFalse

lemma orState_zero (m : ℕ) : orState m 0 = orQEven := by
  simp [orState]

lemma orState_lt (m h : ℕ) (hh : h < m) :
    orState m h = (if h % 2 = 0 then orQEven else orQOdd) := by
  simp [orState, Nat.le_of_lt hh]

lemma orState_at_m (m : ℕ) :
    orState m m = (if m % 2 = 0 then orQEven else orQOdd) := by
  simp [orState]

lemma orState_m_succ (m : ℕ) : orState m (m + 1) = orQMark := by
  have h1 : ¬ (m + 1 ≤ m) := by omega
  simp [orState, h1]

lemma orState_block (m r : ℕ) (hr : r < 64) :
    orState m (m + 2 + r) = orQBlock r hr := by
  have h1 : ¬ (m + 2 + r ≤ m) := by omega
  have h2 : m + 2 + r ≠ m + 1 := by omega
  have h3 : m + 2 + r ≤ m + 66 := by omega
  have h4 : m + 2 + r - (m + 2) = r := by omega
  simp [orState, h1, h2, h3, h4, hr]

lemma orState_end (m : ℕ) : orState m (m + 66) = orQHalt := by
  have h1 : ¬ (m + 66 ≤ m) := by omega
  have h2 : m + 66 ≠ m + 1 := by omega
  have h3 : m + 66 ≤ m + 66 := le_refl _
  have h4 : ¬ (m + 66 - (m + 2) < 64) := by omega
  simp [orState, h1, h2, h3, h4]

lemma orTape_at_self (m h : ℕ) :
    orTape m h h = (if h = m then orSymEnd else orSymFalse) := by
  simp [orTape]

lemma orTape_update (m h : ℕ) :
    orTape m (h + 1) = Function.update (orTape m h) h (orWritten m h) := by
  funext n
  by_cases hn : n = h
  · subst hn
    simp [orTape, orWritten, Function.update]
  · by_cases hlt : n < h
    · have hlt1 : n < h + 1 := by omega
      simp [orTape, hlt, hlt1, Function.update, hn]
    · have hlt1 : ¬ n < h + 1 := by omega
      simp [orTape, hlt, hlt1, Function.update, hn]

lemma orTape_zero (m : ℕ) :
    orTape m 0 = cEncode orTM orInit (compilerInput m) := by
  funext n
  have hlen : (compilerInput m).length = m := by simp [compilerInput]
  by_cases hlt : n < m
  · have hnlen : n < (compilerInput m).length := by omega
    have hne : n ≠ m := by omega
    simp [orTape, hlt, hne, cEncode, compilerInput, hnlen, orInit]
  · by_cases heq : n = m
    · subst heq
      have hnlen : ¬ (n < (compilerInput n).length) := by simp [compilerInput]
      simp [orTape, cEncode, compilerInput, orInit]
    · have hgt : m < n := by omega
      have hnlen : ¬ (n < (compilerInput m).length) := by omega
      simp [orTape, hlt, heq, cEncode, compilerInput, hnlen, hgt, orInit]

lemma orCfg_zero (m : ℕ) :
    orCfg m 0 = cStart orTM orInit (compilerInput m) := by
  apply Prod.ext
  · exact orTape_zero m
  · apply Prod.ext
    · rfl
    · simp [orCfg, orState_zero, cStart, orTM]

lemma cStepFn_eq_of_delta {T : ClassicalLocTM} {c : Cfg T} {sym : Fin T.k} {next : Fin T.m}
    (h : T.delta c.2.2 (c.1 c.2.1) = some (sym, Move.right, next)) :
    cStepFn T c = (Function.update c.1 c.2.1 sym, c.2.1 + 1, next) := by
  unfold cStepFn
  rw [h]
  rfl

/-- 由一步转移数据推出轨迹推进。 -/
lemma step_from_delta (m h : ℕ) (sym : Fin 3) (next : Fin 68)
    (hdelta : orTM.delta (orState m h) (orTape m h h) = some (sym, Move.right, next))
    (hsym : sym = orWritten m h)
    (hnext : next = orState m (h + 1)) :
    cStepFn orTM (orCfg m h) = orCfg m (h + 1) := by
  rw [cStepFn_eq_of_delta hdelta]
  apply Prod.ext
  · show Function.update (orTape m h) h sym = orTape m (h + 1)
    rw [orTape_update, hsym]
  · apply Prod.ext
    · rfl
    · show next = orState m (h + 1)
      exact hnext

/-- 轨迹上的一步：`orCfg m h` 在 `h < m+66` 时走到 `orCfg m (h+1)`。 -/
lemma orCfg_step (m h : ℕ) (hh : h < m + 66) :
    cStepFn orTM (orCfg m h) = orCfg m (h + 1) := by
  by_cases hlt : h < m
  · by_cases hpar : h % 2 = 0
    · have hstate : orState m h = orQEven := by
        rw [orState_lt m h hlt]
        simp [hpar]
      have hread : orTape m h h = orSymFalse := by
        rw [orTape_at_self]
        simp [show h ≠ m by omega]
      have hdelta : orTM.delta (orState m h) (orTape m h h) =
          some (orSymTrue, Move.right, orQOdd) := by
        rw [hstate, hread]
        exact orTM_delta_even_false
      have hsym : orSymTrue = orWritten m h := by
        unfold orWritten
        rw [orCode_getD_lt m h hlt]
        simp [hpar]
      have hnext : orQOdd = orState m (h + 1) := by
        have hle : h + 1 ≤ m := by omega
        have hpar' : (h + 1) % 2 = 1 := by omega
        simp [orState, hle, hpar']
      exact step_from_delta m h orSymTrue orQOdd hdelta hsym hnext
    · have hstate : orState m h = orQOdd := by
        rw [orState_lt m h hlt]
        simp [hpar]
      have hread : orTape m h h = orSymFalse := by
        rw [orTape_at_self]
        simp [show h ≠ m by omega]
      have hdelta : orTM.delta (orState m h) (orTape m h h) =
          some (orSymFalse, Move.right, orQEven) := by
        rw [hstate, hread]
        exact orTM_delta_odd_false
      have hsym : orSymFalse = orWritten m h := by
        unfold orWritten
        rw [orCode_getD_lt m h hlt]
        simp [hpar]
      have hnext : orQEven = orState m (h + 1) := by
        have hle : h + 1 ≤ m := by omega
        have hpar' : (h + 1) % 2 = 0 := by omega
        simp [orState, hle, hpar']
      exact step_from_delta m h orSymFalse orQEven hdelta hsym hnext
  · by_cases hmeq : h = m
    · subst h
      have hstate : orState m m = (if m % 2 = 0 then orQEven else orQOdd) := orState_at_m m
      have hread : orTape m m m = orSymEnd := by
        rw [orTape_at_self]
        simp
      have hdelta : orTM.delta (orState m m) (orTape m m m) =
          some (orSymTrue, Move.right, orQMark) := by
        rw [hstate, hread]
        by_cases hpar : m % 2 = 0
        · rw [if_pos hpar]
          exact orTM_delta_even_end
        · rw [if_neg hpar]
          exact orTM_delta_odd_end
      have hsym : orSymTrue = orWritten m m := by
        unfold orWritten
        rw [orCode_getD_at_m m]
        rfl
      have hnext : orQMark = orState m (m + 1) := (orState_m_succ m).symm
      exact step_from_delta m m orSymTrue orQMark hdelta hsym hnext
    · by_cases hms : h = m + 1
      · subst h
        have hstate : orState m (m + 1) = orQMark := orState_m_succ m
        have hread : orTape m (m + 1) (m + 1) = orSymFalse := by
          rw [orTape_at_self]
          simp
        have hdelta : orTM.delta (orState m (m + 1)) (orTape m (m + 1) (m + 1)) =
            some (orSymTrue, Move.right, orQBlock 0 (by decide)) := by
          rw [hstate, hread]
          exact orTM_delta_mark
        have hsym : orSymTrue = orWritten m (m + 1) := by
          unfold orWritten
          rw [orCode_getD_at_m_succ m]
          rfl
        have hnext : orQBlock 0 (by decide) = orState m (m + 1 + 1) := by
          have h := orState_block m 0 (by decide)
          exact h.symm
        exact step_from_delta m (m + 1) orSymTrue (orQBlock 0 (by decide)) hdelta hsym hnext
      · have hge : m + 2 ≤ h := by omega
        set r := h - (m + 2) with hrdef
        have hr : r < 64 := by omega
        have hh_eq : h = m + 2 + r := by omega
        have hstate : orState m h = orQBlock r hr := by
          rw [hh_eq]
          exact orState_block m r hr
        have hread : orTape m h h = orSymFalse := by
          rw [orTape_at_self]
          simp [show h ≠ m by omega]
        have hdelta : orTM.delta (orState m h) (orTape m h h) =
            some (orBlockSym r, Move.right, orBlkNext r hr) := by
          rw [hstate, hread]
          exact orTM_delta_block r hr
        have hsym : orBlockSym r = orWritten m h := by
          have h1 : orWritten m (m + 2 + r) = orBlockSym r := by
            unfold orWritten orBlockSym
            rw [orCode_getD_block m r hr]
          rw [hh_eq]
          exact h1.symm
        have hnext : orBlkNext r hr = orState m (h + 1) := by
          by_cases h63 : r = 63
          · have hh1 : h + 1 = m + 66 := by omega
            have hnext1 : orBlkNext r hr = orQHalt := by
              unfold orBlkNext
              simp [h63]
            rw [hnext1, hh1, orState_end]
          · have hrlt : r < 63 := by omega
            have hh1 : h + 1 = m + 2 + (r + 1) := by omega
            have hnext1 : orBlkNext r hr = orQBlock (r + 1) (by omega) := by
              unfold orBlkNext
              simp [h63]
            rw [hnext1, hh1]
            exact (orState_block m (r + 1) (by omega)).symm
        exact step_from_delta m h (orBlockSym r) (orBlkNext r hr) hdelta hsym hnext

lemma orCfg_halt (m : ℕ) : CHalting orTM (orCfg m (m + 66)) := by
  unfold CHalting
  show orTM.delta (orState m (m + 66)) (orTape m (m + 66) (m + 66)) = none
  rw [orState_end, orTape_at_self]
  simp [show m + 66 ≠ m by omega]
  exact orTM_delta_halt

lemma cStep_eq_cStepFn {T : ClassicalLocTM} {a b : Cfg T} (h : CStep T a b) :
    b = cStepFn T a := by
  obtain ⟨r, hr, rfl⟩ := h
  unfold cStepFn
  rw [hr]

/-- 精确步数轨迹：`runStepsFn` 从 `orCfg m 0` 出发在第 `h` 步到达 `orCfg m h`。 -/
lemma runStepsFn_orCfg (m : ℕ) :
    ∀ h ≤ m + 66, runStepsFn orTM (orCfg m 0) h = orCfg m h := by
  intro h
  induction h with
  | zero => intro _; rfl
  | succ h ih =>
      intro hle
      rw [runStepsFn_succ, ih (by omega)]
      exact orCfg_step m h (by omega)

/-- 任意从轨迹起点出发的 run 都在 `m+66` 步内，且终点就是轨迹相应位置。 -/
lemma orCfg_run_steps (m : ℕ) :
    ∀ (h k : ℕ) (c : Cfg orTM), h ≤ m + 66 →
      CRunSteps orTM (orCfg m h) k c →
        h + k ≤ m + 66 ∧ c = orCfg m (h + k) := by
  intro h k
  induction k generalizing h with
  | zero =>
      intro c hh hrun
      have hc : c = orCfg m h := cRunSteps_zero_cases hrun
      exact ⟨by omega, hc⟩
  | succ k ih =>
      intro c hh hrun
      obtain ⟨c', hstep, hrest⟩ := cRunSteps_succ_cases hrun
      by_cases hhlt : h < m + 66
      · have hc' : c' = orCfg m (h + 1) := by
          rw [cStep_eq_cStepFn hstep]
          exact orCfg_step m h hhlt
        have hh1 : h + 1 ≤ m + 66 := by omega
        have hrec := ih (h + 1) c hh1 (by simpa [hc'] using hrest)
        obtain ⟨hle, hc⟩ := hrec
        refine ⟨by omega, ?_⟩
        rw [hc]
        have hidx : h + 1 + k = h + (k + 1) := by omega
        rw [hidx]
      · have heq : h = m + 66 := by omega
        have hhalt : CHalting orTM (orCfg m h) := by
          rw [heq]
          exact orCfg_halt m
        exact absurd hstep ((cHalting_iff_no_step orTM (orCfg m h)).mp hhalt c')

/-- `orTM` 在输入 `false^m` 上的精确时间界：`m+66` 步。 -/
lemma orTM_timeBoundedFrom (m : ℕ) :
    CTimeBoundedFrom orTM (cStart orTM orInit (compilerInput m)) (m + 66) := by
  intro c k hrun
  rw [← orCfg_zero m] at hrun
  have h := orCfg_run_steps m 0 k c (by omega) hrun
  omega

lemma orTM_runStepsFn_stable (m : ℕ) (B : ℕ) (hB : m + 66 ≤ B) :
    runStepsFn orTM (cStart orTM orInit (compilerInput m)) B = orCfg m (m + 66) := by
  have hN : runStepsFn orTM (cStart orTM orInit (compilerInput m)) (m + 66) =
      orCfg m (m + 66) := by
    rw [← orCfg_zero m]
    exact runStepsFn_orCfg m (m + 66) (le_refl _)
  have hhalt : CHalting orTM
      (runStepsFn orTM (cStart orTM orInit (compilerInput m)) (m + 66)) := by
    rw [hN]
    exact orCfg_halt m
  rw [runStepsFn_stable_of_halt orTM _ hB hhalt, hN]

/-- 停机磁带头下的位串就是 `orCode m`。 -/
lemma tapeBits_orCfg (m : ℕ) :
    tapeBits orTM orInit (orCfg m (m + 66)) = orCode m := by
  have hlen : (orCode m).length = m + 66 := orCode_length m
  have hmap' : tapeBits orTM orInit (orCfg m (m + 66)) =
      (List.range (m + 66)).map (fun i => (orCode m).getD i false) := by
    unfold tapeBits
    rw [show (orCfg m (m + 66)).2.1 = m + 66 from rfl]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hget : orTape m (m + 66) i =
        (if (orCode m).getD i false then orSymTrue else orSymFalse) := by
      unfold orTape
      simp [hi]
    change decide (orTape m (m + 66) i = orInit.bitTrue) = (orCode m).getD i false
    rw [hget]
    unfold orInit
    simp [orSymTrue, orSymFalse]
  rw [hmap']
  -- 现在证明 `range` 上的 `getD` 重建原串。
  have hrec : (List.range (orCode m).length).map
      (fun i => (orCode m).getD i false) = orCode m := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem (orCode m) false hi2
  rw [← hlen]
  exact hrec

/-- 停机引理（按 `runStepsFn` 表述）：`cStart` 在 `m+66` 步后处于停机状态。 -/
lemma orTM_halts (m : ℕ) :
    CHalting orTM
      (runStepsFn orTM (cStart orTM orInit (compilerInput m)) (m + 66)) := by
  rw [← orCfg_zero m, runStepsFn_orCfg m (m + 66) (le_refl _)]
  exact orCfg_halt m

/-- 停机格局磁带头下的位串恰为 `orCode m`。 -/
lemma orTM_halting_tape (m : ℕ) :
    tapeBits orTM orInit
      (runStepsFn orTM (cStart orTM orInit (compilerInput m)) (m + 66)) = orCode m := by
  rw [← orCfg_zero m, runStepsFn_orCfg m (m + 66) (le_refl _)]
  exact tapeBits_orCfg m

/-- `orTM` 的显式时间界：`67*(m+1)^1`。 -/
lemma orTM_timeBounded :
    ∀ m : ℕ, CTimeBoundedFrom orTM
      (cStart orTM orInit (compilerInput m)) (67 * (m + 1) ^ 1) := by
  intro m
  have h := orTM_timeBoundedFrom m
  have hle : m + 66 ≤ 67 * (m + 1) ^ 1 := by
    rw [pow_one]
    omega
  intro c k hrun
  exact (h c k hrun).trans hle

/-- 核心解码引理：码串 `orCode m` 被结构化解码器解出 `orFamily m`。 -/
lemma decodeBitsA_orCode (m : ℕ) :
    decodeBitsA m (orNq m) (bitsToNat (orCode m)) = orFamily m := by
  have hcanon := orCode_canonical m
  have hbs : bitsOfNatA (bitsToNat (orCode m)) = orCode m :=
    bitsOfNatA_bitsToNat (orCode m) (Or.inr hcanon)
  have hk : countLoopsAux (orCode m) 0 = m / 2 := countLoopsAux_orCode m
  have hdrop : 2 * (m / 2) + m % 2 = m := by
    have h := Nat.div_add_mod m 2
    omega
  have hdrop2 : (orCode m).drop m = [true, true] ++ orBlockBits := orCode_drop_m m
  have hf0 : (([orLoopBlock0, orLoopBlock1, orLoopBlock2, orPostBlock] : List OrBlock).filter
      (fun b => b.kind = 0)) = [orLoopBlock0, orLoopBlock1, orLoopBlock2] := by decide
  have hf1 : (([orLoopBlock0, orLoopBlock1, orLoopBlock2, orPostBlock] : List OrBlock).filter
      (fun b => b.kind ≠ 0)) = [orPostBlock] := by decide
  have hblocks : parseBlocks (List.drop 2 ([true, true] ++ orBlockBits)) =
      [orLoopBlock0, orLoopBlock1, orLoopBlock2, orPostBlock] := by
    rw [show List.drop 2 ([true, true] ++ orBlockBits) = orBlockBits from rfl]
    exact parseBlocks_orBlockBits
  unfold decodeBitsA
  simp only [hbs, hk, hdrop, hblocks, List.drop_drop, hdrop2]
  rw [hf0, hf1]
  by_cases hk0 : m / 2 = 0
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> simp [hk0, orFamily, orPhysSteps, orLoops]
  · have hkpos : 0 < m / 2 := by omega
    rw [if_neg hk0]
    have hflat : (List.range (m / 2)).flatMap
        (fun j => [orLoopBlock0, orLoopBlock1, orLoopBlock2].map
          (evalOrBlock m (orNq m) j)) =
        (List.range (m / 2)).flatMap (orLoopStepI m) := by
      apply flatMap_congr_of_mem
      intro j hj
      rw [List.mem_range] at hj
      have hjm : j < m / 2 := hj
      have hstep : orLoopStepI m j = orLoopStep m j hjm := by
        simp [orLoopStepI, hjm]
      rw [hstep]
      exact map_loopBlocks m j hjm
    have hpost : [orPostBlock].map (evalOrBlock m (orNq m) (m / 2 - 1)) =
        orEpilogue m hkpos := by
      simp only [List.map_cons, List.map_nil]
      have hj : m / 2 - 1 < m / 2 := by omega
      rw [evalOrBlock_post m (m / 2 - 1) hj]
      simp [orEpilogue]
    have hinner : ((List.range (m / 2)).flatMap
        (fun j => [orLoopBlock0, orLoopBlock1, orLoopBlock2].map
          (evalOrBlock m (orNq m) j)) ++
        [orPostBlock].map (evalOrBlock m (orNq m) (m / 2 - 1))) = orPhysSteps m := by
      rw [hflat, hpost, ← orLoops_eq_flatMap m (m / 2) (le_refl (m / 2))]
      simp [orPhysSteps, hkpos]
    rw [hinner]
    rfl

/-! ## 第 3 级：无条件编译定理 -/

lemma orCodeWith_anc_eq (timeDeg timeCoeff m : ℕ) :
    m + (orCodeWith orTM orInit timeDeg timeCoeff).anc m = orNq m := rfl

/-- 解码引理的必要 `nq` 形式（与 `orCodeWith` 的辅助位多项式对齐）。 -/
lemma decodeBitsA_orCode_anc (timeDeg timeCoeff m : ℕ) :
    decodeBitsA m (m + (orCodeWith orTM orInit timeDeg timeCoeff).anc m)
      (bitsToNat (orCode m)) = orFamily m :=
  decodeBitsA_orCode m

/-- 一般时间界：若 `m+66 ≤ timeCoeff*(m+1)^timeDeg`，则 `orCodeWith` 时间有界。 -/
lemma orCodeWith_timeBounded_of_le (timeDeg timeCoeff : ℕ)
    (hB : ∀ m : ℕ, m + 66 ≤ timeCoeff * (m + 1) ^ timeDeg) :
    (orCodeWith orTM orInit timeDeg timeCoeff).TimeBounded := by
  intro m
  have h := orTM_timeBoundedFrom m
  have hle : m + 66 ≤ (orCodeWith orTM orInit timeDeg timeCoeff).timePoly m := hB m
  intro c k hrun
  exact (h c k hrun).trans hle

/-- 具体选择 `timeDeg = 1, timeCoeff = 67` 时的时间界。 -/
lemma orCodeWith_timeBounded :
    (orCodeWith orTM orInit 1 67).TimeBounded :=
  orCodeWith_timeBounded_of_le 1 67 (by intro m; rw [pow_one]; omega)

lemma compiledFamilyA_orCodeWith_raw (timeDeg timeCoeff m : ℕ) :
    compiledFamilyA (orCodeWith orTM orInit timeDeg timeCoeff) m =
      ([] : List (InstrA (m + (orCodeWith orTM orInit timeDeg timeCoeff).anc m + 1))) ++
        decodeBitsA m (m + (orCodeWith orTM orInit timeDeg timeCoeff).anc m)
          (bitsToNat (tapeBits orTM orInit
            (runStepsFn orTM (cStart orTM orInit (compilerInput m))
              ((orCodeWith orTM orInit timeDeg timeCoeff).timePoly m)))) := by
  rfl

/-- 一般解码正确性：只要机器在时间界内已经停机（`m+66 ≤ timePoly`），
`compiledFamilyA` 就是 `orFamily`。 -/
lemma compiledFamilyA_orCodeWith_of_le (timeDeg timeCoeff : ℕ)
    (hB : ∀ m : ℕ, m + 66 ≤ timeCoeff * (m + 1) ^ timeDeg) (m : ℕ) :
    compiledFamilyA (orCodeWith orTM orInit timeDeg timeCoeff) m = orFamily m := by
  have hBm : m + 66 ≤ timeCoeff * (m + 1) ^ timeDeg := hB m
  have hpoly : (orCodeWith orTM orInit timeDeg timeCoeff).timePoly m =
      timeCoeff * (m + 1) ^ timeDeg := rfl
  have hstable := orTM_runStepsFn_stable m
    ((orCodeWith orTM orInit timeDeg timeCoeff).timePoly m) (by rw [hpoly]; exact hBm)
  rw [hpoly] at hstable
  have hrun : runStepsFn orTM (cStart orTM orInit (compilerInput m))
      (timeCoeff * (m + 1) ^ timeDeg) = orCfg m (m + 66) := hstable
  rw [compiledFamilyA_orCodeWith_raw timeDeg timeCoeff m, hpoly, hrun, tapeBits_orCfg]
  simpa using decodeBitsA_orCode_anc timeDeg timeCoeff m

/-- `compiledFamilyA` 在 `orCodeWith orTM orInit 1 67` 上就是 `orFamily`。 -/
lemma compiledFamilyA_orCodeWith (m : ℕ) :
    compiledFamilyA (orCodeWith orTM orInit 1 67) m = orFamily m :=
  compiledFamilyA_orCodeWith_of_le 1 67 (by intro m; rw [pow_one]; omega) m

/-- **一般编译定理**：对任意满足停机时间界 `m+66 ≤ timeCoeff*(m+1)^timeDeg` 的参数，
`orCodeWith orTM orInit timeDeg timeCoeff` 编译出 `orFamily`。 -/
theorem orFamily_compiles_of_le (timeDeg timeCoeff : ℕ)
    (hB : ∀ m : ℕ, m + 66 ≤ timeCoeff * (m + 1) ^ timeDeg) :
    PCompilesA (orCodeWith orTM orInit timeDeg timeCoeff) orFamily := by
  refine ⟨orCodeWith_timeBounded_of_le timeDeg timeCoeff hB, ?_⟩
  funext m
  exact (compiledFamilyA_orCodeWith_of_le timeDeg timeCoeff hB m).symm

/-- **OR 族被具体编译器编译**：`PCompilesA (orCodeWith orTM orInit 1 67) orFamily`。 -/
theorem orFamily_compiles :
    PCompilesA (orCodeWith orTM orInit 1 67) orFamily :=
  orFamily_compiles_of_le 1 67 (by intro m; rw [pow_one]; omega)

/-- **无条件包含**：α-见证 `ContainsImTrueAligned` 属于带多项式辅助位的忠实 BQP 类。 -/
theorem containsImTrueAligned_in_BQP_atm_wide :
    BQP_atm_wide Mp.QChoice.ContainsImTrueAligned :=
  QC.BQPAtmAnc.containsImTrueAligned_in_BQP_atm_wide_of_compiles orTM orInit 1 67
    orFamily_compiles

/-- **无条件分离**：`P_atm ≠ BQP_atm_wide`。 -/
theorem P_atm_neq_BQP_atm_wide : Mp.IsP_atm ≠ BQP_atm_wide :=
  QC.BQPAtmAnc.P_atm_neq_BQP_atm_wide_of_compiles orTM orInit 1 67 orFamily_compiles

/-! ## 公理审计（`#print axioms`） -/

#print axioms orTM_halts
#print axioms orTM_halting_tape
#print axioms orTM_timeBounded
#print axioms decodeBitsA_orCode
#print axioms compiledFamilyA_orCodeWith
#print axioms compiledFamilyA_orCodeWith_of_le
#print axioms orCodeWith_timeBounded
#print axioms orFamily_compiles
#print axioms orFamily_compiles_of_le
#print axioms containsImTrueAligned_in_BQP_atm_wide
#print axioms P_atm_neq_BQP_atm_wide

end

end QC.BQPAtmAncCompile
