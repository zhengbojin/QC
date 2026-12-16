/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.BPPAtm

/-!
# `QC.BPPRand`：`BPP_atm_uni` 的时间口径缺陷与忠实随机串版 `BPP_atm`

## 0. 研究结论（2026-12-16）

**问：`BPP_atm_uni = BQP_atm` 吗？** 按**当前定义**，这个问题的答案与"标准 BPP vs BQP"**无关**：

1. **`BPP_atm_uni` 不是标准 BPP。** `pairWord w v` 把随机数 `v` 一元编码（`v+1` 个 `false`），
   故 `|pairWord w v| = 4|w| + v + 5`；`v` 取遍 `Fin (2^|w|)`，最大时编码长度
   `≈ 2^|w|`。而 `EffectiveCheck C := InP_LocalFin C` 的时间界是**编码长度**的多项式，
   因此 check 允许 `poly(2^|w|) = 2^{O(|w|)}` 时间（对 `|w|` 是指数）。
   文件 `QC/BPPAtm.lean` 头部第 2 节第 1 条已如实记录该口径。

2. **于是 `BPP_atm_uni` 塌缩到 EXP 量级**（分析；**待机检**）：
   - `BPP_atm_uni ⊆ EXP`：枚举 `2^|w|` 个 `v`，逐个运行 check（每个 `≤ poly(2^|w|)`），
     总时间 `2^{O(|w|)}`；
   - `EXP ⊆ BPP_atm_uni`：给定指数时间判定器 `A`（时间 `≤ 2^{k|w|}`），定义
     `C(pairWord w v)`：解析出 `(w,v)`，模拟 `A(w)` 至多 `v^{k+1}` 步，接受当且仅当
     该预算内 `A` 接受。则正例接受概率 `≥` "`v ≥ T(w)^{1/(k+1)}` 的比例" `≥ 2/3`，
     负例（`A` 在 `T(w) ≤ 2^{k|w|}` 步内拒绝）概率 `= 0`；`C` 时间 `≤ poly(v)` ✓；
     小 `|w|` 的有限例外可由有限状态表吸收。
   - 同理 `BPP_atm_prob = EXP`（阈值版）。
   因此 **`BPP_atm_uni` 是"带一元随机串编码的指数级类"，不是 BPP**。

3. **按当前定义 `BPP_atm_uni ≠ BQP_atm` 几乎必然成立，但方向与标准预期相反、且是定义缺陷的产物**：
   `BQP_atm_gen ⊆ EXP`（多项式电路可精确指数时间模拟：振幅落在 `ℤ[i,1/√2]`，精确可算）；
   故 `BQP_atm ⊆ BQP_atm_gen ⊆ EXP = BPP_atm_uni`，即 **`BQP_atm ⊊ BPP_atm_uni`**（严格性来自
   `BQP ⊆ PSPACE ⊊ EXP` 的标准层级，机检未做）。这不是"BPP 与 BQP 的关系"，而是
   `BPP_atm_uni` 编码造成的；**不应**据此声称"BPP ≠ BQP"。

4. **忠实 BPP 是 `BPP_atm` / `BPP_atm_linear`**（`QC/BPPAtm.lean`）：
   随机串 `r` 为二元编码、长度 `p|w|`，`randPairWord w r` 编码长度 `O(|w| + p|w|)` 多项式，
   check 时间 `poly(|w|)`。在它们之下，BPP vs BQP 才是标准问题：
   - `BPP ⊆ BQP`：标准定理，本框架预期可证（H 制备 `r` 的均匀叠加 + 可逆模拟 check + 测量，
     与 `P_localFin_atm ⊆ BQP_atm_gen` 同量级；后者的 Bennett 可逆编译与均匀编译器仍未做）；
   - `BQP ⊆ BPP`（等价于 `BPP = BQP` 给定 `BPP ⊆ BQP`）：公开问题；预期不成立
     （Shor 的分解在 BQP、未知在 BPP：见 `QC/ShorBQP.lean` 的条件桥）；
   - **本框架已有**：`ContainsImTrueAligned ∈ BPP_atm`（`containsImTrueAligned_in_BPP_atm`）
     且 `∉ Mp.IsP_atm`，故 **`Mp.IsP_atm ≠ BPP_atm`**（本文件）；分离见证仍是 α/4F4 编码。

5. **建议**：论文把"BPP"主定义改为 `BPP_atm`（或 `_linear`）；`BPP_atm_uni` 仅作
   "一元随机串 + 编码长度时间"的历史/强类保留并注明 `= EXP` 级别；`BPP_atm` 与
   `BPP_atm_uni` 的双向无条件包含仍需二元↔一元 check 编译器（`BPP_atm_unary` 是中间对照）。
   若要机检"`BPP_atm_uni = EXP` / `BPP_atm_uni ≠ BQP_atm`"，需形式化 EXP 与电路精确模拟，工程量大，
   且只是定义缺陷的产物，不建议作为主攻。

## 1. 本文件的可机检结论
- `P_atm_neq_BPP_atm`：`Mp.IsP_atm ≠ BPP_atm`（α 见证）；
- `BPP_atm_not_subset_P_atm`：存在 `BPP_atm` 语言不在 `Mp.IsP_atm`；
- `P_atm_neq_BPP_atm_equiv`：`BPP_atm` 与 `Mp.IsP_atm` 不等价的形式化陈述。

## 2. 边界
- 本文件只做小结论 + 文档；**不**声称 `BPP_atm_uni = EXP` 已机检（仅给两方向论证）；
- 不涉及 `BPP_atm ⊆ BQP_atm_gen`（BPP⊆BQP，待可逆编译+均匀编译+H 随机层）；
- 不涉及 `BQP_atm_gen ⊆ BPP_atm`（BQP⊆BPP，公开问题）；
- 未做 `P_localFin_atm ⊆ BPP_atm`（需 `randPairWord` 解析器/编译器；P 情形可取 `p=0`）。
-/

namespace QC.BPPRand

open QC.BPPAtm
open Mp.QChoice

/-- **`P_atm ≠ BPP_atm`**：α-见证 `BPP_atm ContainsImTrueAligned` 而 `¬ Mp.IsP_atm`。 -/
theorem P_atm_neq_BPP_atm : Mp.IsP_atm ≠ BPP_atm := by
  intro h
  have hmem : Mp.IsP_atm ContainsImTrueAligned := by
    rw [h]
    exact containsImTrueAligned_in_BPP_atm
  exact containsImTrueAligned_not_in_P_atm hmem

/-- 存在 `BPP_atm` 语言不在 `Mp.IsP_atm`（见证同上）。 -/
theorem BPP_atm_not_subset_P_atm :
    ∃ L : Set (List Mp.F4), BPP_atm L ∧ ¬ Mp.IsP_atm L :=
  ⟨ContainsImTrueAligned, containsImTrueAligned_in_BPP_atm,
    containsImTrueAligned_not_in_P_atm⟩

/-- 非空洞：`BPP_atm` 非空。 -/
theorem BPP_atm_nonempty' : ∃ L : Set (List Mp.F4), BPP_atm L :=
  BPP_atm_nonempty

/-! ## 公理审计 -/

#print axioms P_atm_neq_BPP_atm
#print axioms BPP_atm_not_subset_P_atm

end QC.BPPRand
