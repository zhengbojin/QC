# QC-Lean

**量子加速机制分析 + 参数语义下的 ATM 类分离的 Lean 4 机检工程（v0.63.0）**

本文档说明 QC-Lean 机检的**主要定理**：第一部分是 **Shor 算法链**（字符正交 → QFT 峰值/窗口质量 → 随机底数好样本 → 连分数恢复与因子归约 → 端到端）；第二部分是 **ATM 格式下的类分离**（`P_atm`、`NP_atm`、BPP 族、忠实 BQP 类层次；核心是 7 个无条件分离）。

- **机检状态**：`QC/*.lean` 活动模块 **127** 个（含审计入口 `Main.lean`）+ 入口 `QC.lean`；`archive/` 9 个历史模块仅本地保留（不参与构建；GitHub 快照不发布）；`Main.lean` 审计 **899** 条声明、**88** 条零公理、**0** 条 `sorryAx`；公理仅 `propext`、`Classical.choice`、`Quot.sound`；无 `sorry`/`admit`/自造 `axiom`/`native_decide`。
- **论文**：`Axis.C.0.7`（量子加速机制分析，20 页，v0.7 补“叠加+纠缠不充分”严格表述；2026-12-27）与 `ClassSep.C.0.2`（参数语义下的类分离，17 页，v0.2 重构）及各自 SI（`Axis.SI.C.0.7` 13 页、`ClassSep.SI.C.0.2` 13 页）；完整技术报告 `QC.C.1.57`（84 页，归档）。论文文件随合作者资料包提供，不在本 Lean 仓库内。
- **边界（先读）**：类分离是 **ATM 编码下的能力/见证分离**，**不是**经典时间下界，**而是模型能力导致的时间下界**；`EncodingFaithful` 未证。**立论依据**：bit 意义下的 $P$、$NP$、$BQP$ 语法良定义、语义非良定义（混淆参数与 bit）；本文不讨论，也不讨论与 bit 意义相关的类分离，从而不主张 bit 意义下的经典 $P\ne NP$ 和 $P\ne BQP$。Shor 链以显式假设/接口形式给出端到端定理，**不声称**无条件“分解 $\in BQP$”。定理名均可在 `QC/` 中检索；`Mp.*` 在配套仓库 `mp/`。
- **仓库**：<https://github.com/zhengbojin/QC>（远端为 v0.63.0 单提交快照）；配套依赖 <https://github.com/zhengbojin/mp>（`QC/Choice.lean` 需要 `Mp.*`；将 `mp/` 放在与 `QC/` 同级）。

---

## 一、Shor 算法相关的主定理

Shor 链的机检结构：**字符正交（折叠的代数核心）→ QFT 峰值/窗口质量 → 随机底数好样本 → 连分数恢复 → 因子归约 → 端到端**；另有选择层数 $\vec\kappa$ 与折叠度量的定位。下面按链条顺序列出代表定理。

### 1.1 折叠的代数核心：字符正交

在自足域接口 `FieldLike` 上机检（`QC/Fourier.lean`、`QC/Characters.lean`、`QC/QFT4.lean`）：

- `FieldLike.geomSum_telescope`：$(x-1)\sum_{j<n}x^j=x^n-1$（望远镜公式）；
- `FieldLike.geomSum_zero_of_pow_ne_one`：$x^n=1$ 且 $x^m\ne1$ 时 $\sum_{j<n}x^{mj}=0$；
- `chi_mul`：$\chi_{k+l}=\chi_k\chi_l$；
- `charSum_eq_zero_of_ne`、`charSum_eq_natSum`：完整字符表的正交关系
  $\sum_j\chi_k(j)\overline{\chi_l(j)}=n\,\delta_{k,l}$。

具体实例：`QFT4.chi1_sum_zero`、`chi2_sum_zero`、`chi3_sum_zero`、`chi0_sum_four`（$\Q(i)$ 上 $n=4$）。**含义**：Shor 的量子部分是一次性的相位折叠（字符求和）——这正是机制分析中“折叠（A）”的代数核心。

### 1.2 QFT 峰值与窗口质量：常数下界与桥接

在 `QC/QFTPeakGeneral.lean`、`QC/ShorWindow.lean`、`QC/ShorWindowGeneral.lean` 中，设 $A$ 为指数寄存器长度、$Q=2^n$、$r$ 为阶，$\|c_k\|^2$ 为 QFT 振幅质量：

- `peakWindow_prob_ge`：$k\in\mathrm{peakWindow}$ 时 $\|c_k\|^2\ge A/(4Q)$；
- `peakWindow_mass_ge`：$\delta$ 窗口质量 $\ge 1/(8\pi)$；
- `angleWindow_mass_ge`：角度窗口（$A|\theta|\le\pi$）质量 $\ge 2/\pi^2$（**常数**）；
- `peakWindow_card_ge`：窗口大小 $\ge Q/(2\pi A)$；
- `goodPeakSet_mass_eq_phi_div`：理想标度 $A\cdot r=Q$ 时，峰值质量精确 $=\varphi(r)/r$；
- `mass_cfWindow_ge_phi_div_of_scale`：在 $2r^2\le Q$、$2A(r-1)\le Q$、$Q\le 2Ar$ 下，可恢复窗口 `cfWindow` 的质量
  $\ge\frac{2}{\pi^2}\frac{\varphi(r)}{r}$；
- `mass_cfWindow_ge_phi_div_general`：一般标度下的同类下界；
- `actual_scale_no_extra_condition`：**实际标度** $A\cdot r=Q$ 时，只需 $0<A$、$0<r$ 即得窗口质量界。

**桥接**：对每个互素类 $j/r$ 取 $k_j=\lceil jQ/r\rceil$（共 $\varphi(r)$ 个）——它们同时落在角度窗口与 `cfWindow`（`ShorBridge`、`card_cfWindow_ge`）；由此得到 `mass_cfWindow_ge_phi_div_of_scale` 的窗口质量下界。

### 1.3 随机底数：好样本比例 $\ge1/2$（无条件）

在 `QC/ShorHalf.lean` 中，设 $N=pq$（$p,q$ 为不同奇素数）、$a$ 随机取于 $(\Z/N)^\times$：

- `goodSample_iff`（CRT 刻画）：$\mathrm{GoodSample}(u)\iff v_2(\mathrm{orderOf}\,u_p)\ne v_2(\mathrm{orderOf}\,u_q)$；
- `card_layer_le`：循环群中 $\#\{x:v_2(\mathrm{orderOf}\,x)=k\}\le |G|/2$；
- `half_good_unconditional`：$\dfrac{\#\{a:\mathrm{GoodSample}(a)\}}{|(\Z/N)^\times|}\ge\dfrac12$。

**含义**：随机底数给出“$r$ 为偶且 $a^{r/2}\ne\pm1$”的好样本比例至少 $1/2$；期望 $O(1)$ 次重试即可进入因子归约。

### 1.4 连分数恢复与因子归约

- `nearestK_error`：$k=\lfloor(sQ+r/2)/r\rfloor$ 时 $\left|\frac{k}{Q}-\frac{s}{r}\right|\le\frac{1}{2Q}$；
- `nearestK_recover_order`：在 $2r^2<2^{n+1}$、$(s,r)=1$ 下，最近整数 $k$ 使 $s/r$ 是 $k/2^n$ 的连分数收敛项且分母恰为 $r$；
- `card_cfWindow_ge`、`exists_recovery_window`：$2r^2\le Q$ 时 $\varphi(r)\le|\mathrm{cfWindow}|$，且存在可恢复窗口；
- `recover_of_mem_cfWindow`：$k\in\mathrm{cfWindow}$ 时可恢复出 $(s,r)$ 与逼近关系；
- `ShorOrder2.factor_from_even_order`：若 $r=\mathrm{orderOf}\,a$ 为偶且 $a^{r/2}\ne\pm1$，则 $\gcd(a^{r/2}-1,N)$ 是 $N$ 的非平凡因子；
- `Miller.miller_split`：若 $N\mid x^2-1$ 且 $N\nmid x\mp1$，则 $1<\gcd(x-1,N)<N$ 且整除 $N$（$N=pq$ 时即非平凡因子）。

### 1.5 端到端定理：把链条拼起来

| 定理 | 内容（机检陈述） |
|---|---|
| `ShorAssembly.shor_single_run_bound` | $2r\le2^n$ 时，一次选择的余数类模型单次成功概率 $\ge\varphi(r)/(4r)$ |
| `ShorEnd.mass_ge_phi_over_r` | $2r^2\le2^n$ 时，Born/窗口质量 $\mathrm{mass}\ge\varphi(r)/(3\pi^2r)$ |
| `ShorBQP.shor_chain_lower_bounds` | 同时打包：$\varphi(r)/(4r)\le\mathrm{successProb}$、$\varphi(r)/(3\pi^2r)\le\mathrm{mass}$、$t$ 次重复的失败概率 $\le(1-\varphi(r)/(4r))^t$ |
| `ShorCombine.end_to_end_success_ideal` | 理想标度 $A\cdot r=Q$ 下，成功质量概率 $\ge\varphi(r)/(\pi^2r)$；且每个成功事件都给出非平凡因子（`SuccessEvent` → `HasNontrivialFactor`） |
| `ShorEnd.end_to_end` | 对相异奇素数 $p,q$、好样本 $a$、$2r^2\le2^n$：$\varphi(r)/(3\pi^2r)\le\mathrm{mass}$，存在 $k\in\mathrm{cfWindow}$ 使 $s/r$ 可恢复且分母为 $r$，并得 `HasNontrivialFactor (p*q)` |
| `ShorEnd.end_to_end_unconditional` | 同上，并把好样本概率 $1/2$ 乘入：$\frac12\cdot\frac{\varphi(r)}{3\pi^2r}\le\mathrm{goodProb}\cdot\mathrm{mass}$，并得因子 |
| `ShorEnd.end_to_end_assumptions_satisfiable` / `end_to_end_nonvacuous` | 对任意相异奇素数 $p,q$，上述假设（好样本与 $2r^2\le2^n$）**可满足**，且质量下界非平凡（排除空定理） |
| `ShorAssembly.shor_end_to_end_phi` | 给定 $N\mid x^2-1$、$N\nmid x\pm1$、$r>0$、$(s,r)=1$、标度 $2r^2<2^{n+1}$、误差 $<\frac1{2^{n+1}}$、$2r\le2^n$，得 $\mathrm{FactorInBQP}\,n\,N\,(\varphi(r)/(4r))$ |
| `ShorAssembly.shor_factorization_in_BQP_conditional` | 若每个 $N>1$ 都有 `EndToEndInput n N`，则 $\forall N>1,\exists n,p,\ \mathrm{FactorInBQP}\,n\,N\,p$ |

**概率量的关系**：`shor_single_run_bound` 的 $\varphi(r)/(4r)$ 是余数类模型（$k\equiv s\pmod r$）的单次成功概率下界；`ShorEnd.mass_ge_phi_over_r` 的 $\varphi(r)/(3\pi^2r)$ 是 Born/窗口质量下界；`ShorCombine` 的乘积定理把“峰值质量 $2/\pi^2$ × 好样本 $1/2$ × 互素类 $\varphi(r)/r$”合成为 $\varphi(r)/(\pi^2r)$。

**边界**：
- 无无条件“分解 $\in BQP$”；`shor_factorization_in_BQP_conditional` 与 `shor_end_to_end_phi` 均以显式输入/数值假设形式给出；
- 模幂 → QFT → 测量 → 连分数的**完整电路组装**为条件/接口形式（`EndToEndInput`）；按阶分层混合仍是接口；
- $\varphi(r)/r$ 的多项式下界未证（`amplification_phi_poly_conditional` 为条件形式）；
- 接入忠实 BQP 的条件桥：`ShorBQP.factorLang_mem_BQP_atm_gen`——在 `ShorGateRealization`、`UniformCompiler`、`AmpWrapper` 三个假设下，`factorLang ∈ BQP_atm_gen`（因子编码：`factorLang_encN`：$\mathrm{encN}\,N\in\mathrm{factorLang}\leftrightarrow\mathrm{HasNontrivialFactor}\,N$）；`bornAcceptA_eq_mass_of_aligned` 给出对齐 Born 接受 $=$ `ShorEnd.mass`；
- **Clifford+T 相位障碍**：$k\ge3$ 的 $e^{i\pi/2^k}$ 不在 Clifford$+T$ 群中（$T$ 只生成 8 次根），故精确门级 QFT 在现门集下不可实现，需近似合成；`hadamardTop_realized`、`bitRev_realized` 已机检。

### 1.6 选择层数 $\vec\kappa$ 与折叠度量

- `ShorKappa.shor_kappa_eq_one`：Shor 的 $\vec\kappa=1$（一次 $2^n$ 选一 + 确定性后处理）；
- `ShorKappa.one_kappa_eq_one`：一次选择机 $M$ 满足 $\vec\kappa(M)\le1$ 且 $\neg(\vec\kappa(M)\le0)$（`Kappa.KappaLe oneMachine 1 ∧ ¬ Kappa.KappaLe oneMachine 0`）；
- `ShorMinimal.shor_minimal_in_one_choice`：在一次选择类内部，若验证集 $S\subseteq\mathrm{ShorGood}$，则 $\mathrm{successProb}\,S\le\mathrm{successProb}\,\mathrm{ShorGood}$；`shor_good_prob_exact` 给出 Shor 成功率 $=|\mathrm{goodSet}|/2^n$；
- `FoldMetric.charRank_periodic`、`charRank_mul_timeRank_periodic`：周期 $r=2^k$ 指示态的字符秩 $=r$、时间秩 $=N/r$，乘积 $=N$（精确饱和）；
- 电路层：`ShorCircuit.shorCircuit_unitary`（模幂、$H^{\otimes n}$、QFT 组成的 $U_{\mathrm{shor}}$ 酉）、`born_norm_sq_sum_one`、`born_prob_sum_ket`；`QFT.qft_unitary'`（QFT 矩阵酉）；
- 代数盲性（折叠（A）边界）：`RootGenerators.conj_pow`、`conj_isRoot`、`minpoly_eq`、`blindness_set`（$\alpha^r=p$ 时，$X^r-p$ 为最小多项式，且同一批有理系数多项式在全体共轭根 $\zeta^j\alpha$ 上消失）。

---

## 二、ATM 格式下的类分离定理

### 2.1 模型与类（速览）

输入为 bool×bool 串（$\mathrm{F4}=\{0,1,\alpha,\beta\}$）；$\mathrm{sep}$ 的纸带像为 $\alpha$，读到 $\mathrm{sep}$ 后转 $\alpha$ 即分支。**编码是问题特定的**：4F4/$\alpha$-$\beta$ 标记编码属子集和（`ContainsImTrueAligned` 见证）。

| 类 | 定义要点 |
|---|---|
| `P_atm` / `NP_atm` | 受限 CBTM（$\kappa=0$，读 $\{0,1\}$）/ NTM2（允许分支）；`Mp.IsP_atm` / `Mp.IsNP_atm` |
| `BPP_atm` | 忠实随机串版：二元 $r$（长度 $p|w|$）+ P 时间 check + gap（是 $\ge2/3$、否 $\le1/3$） |
| `BPP_atm_uni` / `BPP_atm_prob` | 一元 `pairWord` 随机串版 / 阈值版；check 时间按编码长度（可 $\mathrm{poly}(2^{|w|})$，**非标准 BPP**） |
| `BQP_atm` | **忠实 1 辅助位**：有限门集（H/X/Z/T/CNOT/SWAP）+ 电路酉性 + Born（固定输出位）+ 均匀 `ClassicalLocTM` legacy 码；gap 对**所有** $w$ |
| `BQP_atm_wide` | 多项式辅助位 + Toffoli + OR 电路（structured 模板码） |
| `BQP_atm_gen` | 通用显式码（头 `100` + 块；含 legacy/structured 回退） |
| `UniformBQP` | 显式写入器子类；`uniform_iff_explicit_gen : UniformBQP L ↔ BQP_atm_gen_explicit L` |

**见证类型**：$\alpha$/4F4 标记见证 `ContainsImTrueAligned`（“含 im=1 符号”，用于 `NP_atm`、BPP 三版、`BQP_atm_wide/gen`）；1 辅助位见证 `last4ImTrue`（“最后符号 im=1”，$|w|\in\{1,4\}$，用于 `BQP_atm`）。

### 2.2 七个无条件类分离（核心主定理）

| # | 结论 | 机检定理 | 见证 / 机制 |
|---|---|---|---|
| 1 | `P_atm ≠ NP_atm` | `Mp.P_atm_neq_NP_atm`（`mp/ClassicalProjection.lean`） | 子集和：`subsetSum_in_NP_F`、`subsetSum_not_in_P_sym0`；$n$ 个 $\mathrm{sep}$ 标记 ⇒ 正确路径 $\kappa\ge n$，受限 $\kappa=0$ |
| 2 | `P_atm ≠ BPP_atm` | `BPPRand.P_atm_neq_BPP_atm` | `ContainsImTrueAligned`：`containsImTrueAligned_in_BPP_atm`、`containsImTrueAligned_not_in_P_atm` |
| 3 | `P_atm ≠ BPP_atm_uni` | `BPPAtm.P_atm_neq_BPP_atm_uni` | 同上：`containsImTrueAligned_in_BPP_atm_uni` |
| 4 | `P_atm ≠ BPP_atm_prob` | `BQPAtmFixed.P_atm_neq_BPP_atm_prob` | 同上（阈值版） |
| 5 | **`P_atm ≠ BQP_atm`**（1 辅助位） | `BQPAtmSepConst.P_atm_neq_BQP_atm` | `last4ImTrue` + **常数码** `constFamily`：`constNum = 16822303`（25 位）；`bornAccept_constFamily`（接受精确 $1/0$）；`constFamily_compiles`、`last4ImTrue_in_BQP_atm`、`last4ImTrue_not_in_P_atm` |
| 6 | `P_atm ≠ BQP_atm_wide` | `BQPAtmAncCompile.P_atm_neq_BQP_atm_wide` | OR 电路（anc $=m+1$，`bornAcceptA_orFamily_aligned`）+ 具体编译器 `orTM`（68 状态、3 字母、时间 $67(m+1)$）：`orFamily_compiles`、`containsImTrueAligned_in_BQP_atm_wide` |
| 7 | `P_atm ≠ BQP_atm_gen` | `BQPAtmGen.P_atm_neq_BQP_atm_gen` | 通用显式码 `orCodeG`：`orFamily_compilesG`、`containsImTrueAligned_in_BQP_atm_gen` |

**分离 5 的常数码路线（要点）**：$BQP_{\text{atm}}$ 的 gap 对所有 $w$（$m=2|w|$ 恒偶）断言，而 $P_{\text{atm}}$ 只在**对齐域**约束；分离只需在 $|w|=4$ 的 $q_4^\alpha$ 与 $q_4^0$ 处不同。故取常数 legacy 码 `constNum = encodeCodeList [{CNOT, 0, 8}] = 16822303`，解码得 `constFamily m = [CNOT(0, 8 mod (m+1))]`：偶 $m$ 时 $8\bmod(m+1)=m$ 仅 $m\in\{2,8\}$（其余不触输出位），Born 接受恰为最后符号 im 位；`constTM`（26 状态、25 步、与输入无关）写出该常数码，于是 `constFamily_compiles` 与 `P_atm_neq_BQP_atm` **无条件**成立。

**分离 2–4、6–7 的统一机制（$\alpha$ 翻转论证）**：`ContainsImTrueAligned` 属于目标类（含标记词）但不属于 `P_atm`（`containsImTrueAligned_not_in_P_atm`）。若受限机接受 $w=[0,0,0,\alpha]$ 的路径存在，该路径不能读位置 3 的 $\alpha$（读字母表 $\{0,1\}$），故同一路径也接受 $[0,0,0,0]$，与“不含标记”矛盾。

### 2.3 类层次、均匀性与包含定理

- **忠实 BQP 层次**：`BQP_atm_subset_BQP_atm_wide`、`BQP_atm_wide_subset_BQP_atm_gen`；`BQP_atm_gen_explicit ⊆ BQP_atm_gen_fmt_explicit ⊆ BQP_atm_gen`；
- **写入器刻画**：`uniform_iff_explicit_gen`（`UniformBQP L ↔ BQP_atm_gen_explicit L`）；`orCodeG_not_explicitWriter`：`orCodeG` 标 `.explicit`、磁带为 `orCode`（不以 `100` 开头、走 `decodeBitsA` 回退），故自然 `fmt` 限制严格包含写入器子类；
- **P 侧包含**：`P_localFin_atm_subset_BPP_atm_uni`（解析/模拟编译器 `pairMachine`、`pairCheckCompiler`）、`P_localFin_atm_subset_BPP_atm_prob`；`BPP_atm_uni_subset_BPP_atm_prob`；
- **可逆经典**：`RevClassical_subset_BQP_atm_gen`（Born 恒 $0/1$ = 经典输出，`revAccept_bornAccept`）；条件版 `P_localFin_atm_subset_BQP_atm_gen_of_rev_compiler`（Bennett 可逆化 + 均匀编译）；
- **非退化/补封闭**：`BQP_atm_ne_top`、`BQP_atm_complement`、`BQP_atm_wide_ne_top`、`BQP_atm_gen_ne_top`、`BPP_atm_uni_ne_top`；
- **条件/未证/公开**：`BPP_atm ⊆ BQP_atm_gen` 未证（可期）；`P_localFin_atm ⊆ BPP_atm`（忠实版）未证；`BPP = BQP` 公开；`factorLang ∈ BQP_atm_gen`（Shor 桥）**条件**（见 §1.5）；`P_atm ⊆ BPP/BQP` 不声称（$P_{\text{atm}}$ 机器非有效）；`P_localFin_atm ⊆ BQP_atm_gen` 无条件版未证。

### 2.4 边界

- **不是经典时间下界，而是模型能力导致的时间下界**：以上是 ATM 编码下的语言层类分离（按定义，非成员性直接是类分离），其证明机制是读带/标记能力与 Born 振幅；它们**不是**经典时间下界，**而是模型能力导致的时间下界**；bit 意义下的 $P$、$NP$、$BQP$ 语义混淆参数与 bit，本文不讨论，从而不主张 bit 意义下的经典 $P\ne NP$ 和 $P\ne BQP$（`EncodingFaithful` 未证）。
- **`BPP_atm_uni` / `BPP_atm_prob` 非标准 BPP**：一元随机串使 check 可 $\mathrm{poly}(2^{|w|})$；标准 BPP 对照用忠实版 `BPP_atm`。
- **`P_atm` 机器非有效**：转移可位置相关，故不声称 $P_{\text{atm}}\subseteq BPP/BQP$。

---

## 三、形式化规模、构建与引用

| 项 | 值 |
|---|---|
| 活动模块 | **127** 个 `QC/*.lean`（含 `Main.lean`）+ 入口 `QC.lean`；本地 `archive/` **9** 个历史模块（不参与构建；GitHub 快照不发布） |
| 审计 | `Main.lean` **899** 条 `#print axioms`：**88** 条零公理、**0** `sorryAx`；仅 `propext`、`Classical.choice`、`Quot.sound` |
| 构建 | 离线 `LEAN_PATH` 复用 Mathlib：`Main = 0`、`QC.lean = 0`；`QC/*.lean` 单独 `lean -o` 均 exit 0 |
| 依赖 | Lean `leanprover/lean4:v4.32.2`；Mathlib `v4.32.2`；配套 `mp`（`Choice.lean` 需要 `Mp.*`） |
| 规范/状态 | `spec.md` v27；`STATUS-v0.63.0.md`；`axiom_audit.txt`；本地 `archive/README.md` |

**克隆与构建**（联网；`mp` 放在与 `QC` 同级）：

```bash
git clone git@github.com:zhengbojin/QC.git
git clone git@github.com:zhengbojin/mp.git
cd QC && lake exe cache get && lake build      # 或按 STATUS-v0.63.0.md 用离线 LEAN_PATH
lean -o '.lake\build\lib\lean\QC\Main.olean' 'QC\Main.lean'   # 审计：899 / 88 / 0
```

**论文与引用**：`Axis.C.0.7`（量子加速机制分析）、`ClassSep.C.0.2`（参数语义下的类分离）及 SI、完整技术报告 `QC.C.1.57`（随合作者资料包提供）。
作者：**Bojin Zheng, Jingwen Zheng**；许可：**Apache-2.0**（`LICENSE`）；版权头统一为 mp 风格。

**仓库说明**：远端为 **v0.63.0 单提交快照**（`main`，139 个文件）；完整 git 历史保留在作者本地工程。旧版 STATUS（v0.58–v0.62）与 9 个历史模块（`CoeffProjection`、`Measure`、`QuantumCheck`、`Refutation`、`Multi`、`Complexity`、`Marker`、`LanguageUniverse`、`SqrtTwoExact`）**仅保存在本地 `archive/`**，**GitHub 快照不发布 `archive/`**；本地 `archive/` 不参与构建，原因见本地 `archive/README.md`。`Circuit.lean` 被论文引用（`cliffordCircuit_pauli`、`bqp_mech_char`、`run_preserves_normalized`），保留在 `QC/`。
