# spec.md — 论文写作规范：参数语义、bit 语义与 ATM 意义

> 状态：**v27（2026-12-27，Axis v0.7 纠缠不充分补写版）**（v1 起，2026-12-15 用户确认；按 QC-Lean v0.63.0 / 论文 `Axis.C.0.7` + `ClassSep.C.0.2`（完整技术报告 `QC.C.1.57`）对齐；v22：纳入立论依据（参数语义 vs bit 语义）；v23：Axis 按“本质原因：反对什么、回答什么”叙事重组为 v0.3；v24：题名与术语改为《量子加速机制分析：阿贝尔折叠、非 Clifford 资源与振幅放大》（v0.4，18 页；去“双轴/两轴/轴 A/轴 B”，改“机制分析/折叠（A）/资源（B）”）；ClassSep 引用 Axis.C.0.4；v25：§2.1 先 ATM 后 CBTM；v26：Axis v0.6 叙事重写（19 页；三类对象/一次选择范围/采样型优势边界；ClassSep 引用 Axis.C.0.6）；v27：补“叠加+纠缠不充分”的严格表述（摘要、§1.1、§4.1；SI 2 处；非 Clifford 是必要资源而非来源）；主文 20 页、SI 13 页；ClassSep 引用 Axis.C.0.7；本文件只保留当前有效约束与结论）。
> 适用：`Axis.*`/`ClassSep.*` 论文版本及 `QC` 工程的对外表述。
> **论文命名（2026-12-16）**：`<Name>.<C|E>.<版本>.tex`——`.C`=中文版，`.E`=英文版；`.SI.`=在线材料；从 `0.1` 起。Paper A = `Axis`（量子加速机制分析），Paper B = `ClassSep`（参数语义下的类分离与忠实 BQP）；`QC.C.1.57` 为完整技术报告（归档）。证明细节/机检清单/Lean 工程细节入 SI 或在线材料。
> 本文档是**写作与表述约束**，不是机检定理清单；机检结论见 `STATUS-*.md`、`axiom_audit.txt`。
> 本文件只保留当前有效约束与结论；当前机检快照见 §2.1。

## 1. 总原则

1. **主叙事在 ATM 格式（符号格式：F4 输入、`#`/`▽` 结构）下展开**。本框架的
   `CBTM` 把 **DTM 与 NTM 参数化**：分支参数 `im` 取 0 即 DTM（κ=0），允许分支即 NTM/一次选择。
   分离命题在 ATM 格式的类上陈述、证明。
2. **立论依据（作者立场）**：通常的算法复杂性以参数为原子概念；去掉参数语义后，只有“每 bit 是独立
   参数”的读法合法；“bit 串是独立参数”经编译丢失参数边界。因此 bit 意义下的 P/NP/BQP **语法良定义、
   语义非良定义**（混淆参数与 bit）。**本文不讨论 bit 意义下的 P/NP/BQP**，也不讨论与 bit 意义相关的
   类分离。
3. **不主张**的是 bit 意义下的经典 P≠NP 和 P≠BQP——它由“不讨论”直接推出；论文不得写成
   “已证经典 P≠NP”“已证标准 P≠BQP”，也不得再写“标准复杂度理论是良定义的、本文只做校准”。
4. 上述立论依据以**作者立场/立论依据**出现（动机与范围界定），不得写成机检定理；ATM 意义下的
   类分离（`P_atm ≠ …` 七条）是机检结论，两者须分清。

## 2. ATM 格式下的类定义（论文正文使用的定义）

| 类 | 定义（来源） | 承载 |
|---|---|---|
| `P_atm` | `Mp.IsP_sym0` / `IsP_atm` | 受限 CBTM（DTM 参数，κ=0；读字母表 `{zero,one}`；blank = sep 的纸带像 α ∉ 读字母表） |
| `NP_atm` | `Mp.IsNP_sym0` / `IsNP_atm` | NTM2（分支参数；对齐域） |
| **`BPP_atm`** | **忠实随机串版**：二元随机串 `r`（长度 `p|w|`；`randPairWord`）+ P 函数 check（时间 `poly(|w|)`）+ gap（是 ≥2/3、否 ≤1/3） | `QC.BPPAtm` |
| `BPP_atm_linear` / `BPP_atm_unary` | `p n = n` 片段 / 一元 check 编码中间对照 | `QC.BPPAtm` |
| `BPP_atm_uni` / `BPP_atm_prob` | 一元随机串版（`pairWord w v`，`v` 一元；check 时间按编码长度 ⇒ 对 `|w|` 可指数；**非标准 BPP**，不作 BPP-vs-BQP 对照）/ 阈值版（同样一元 `pairWord`） | `QC.BPPAtm` / `QC.BQPAtmFixed` |
| **`BQP_atm`** | **忠实（1 辅助位）**：有限门集（H/X/Z/T/CNOT/SWAP）+ 电路酉性 + **Born**（固定输出位、1 辅助位）+ 均匀 `ClassicalLocTM` 编译器（`legacy` 码；$O(\log m)$ 指令，见 §3 第 8 条） | `QC.BQPAtm` |
| `BQP_atm_wide` | 多项式辅助位（由编译码决定）+ Toffoli + OR 电路（`structured` 模板码） | `QC.BQPAtmAnc` |
| `BQP_atm_gen` | 通用显式电路码（头 `100` + 块；含 legacy/structured 回退）；`BQP_atm_wide ⊆ BQP_atm_gen` | `QC.BQPAtmGen` |
| `BQP_atm_gen_explicit` / `UniformBQP` | **显式写入器子类**（`ExplicitWriter` 写 `encodeExplicit`）；`UniformBQP L ↔ BQP_atm_gen_explicit L` | `QC.BQPAtmUniform` |
| `BQP_atm_gen_fmt_explicit` | 自然 `fmt=.explicit` 限制（含 `orCodeG` 回退分支） | `QC.BQPAtmUniform` |

已有机检分离/包含（**在 ATM 格式下**；v27 现状，完整总表见 §2.1）：

* `Mp.P_atm_neq_NP_atm`（=`P_sym0 ≠ NP_sym0`），见证 = 子集和；
* **`BPPRand.P_atm_neq_BPP_atm`**：$P_{\text{atm}}\ne BPP_{\text{atm}}$（**忠实随机串版**；α-见证；另有 `BPP_atm_not_subset_P_atm`）；
* **`BPPAtm.P_atm_neq_BPP_atm_uni`**：$P_{\text{atm}}\ne BPP_{\text{atm,uni}}$（一元随机串版；α-见证；另有 `BPP_atm_uni_ne_top`）；
* **`BQPAtmFixed.P_atm_neq_BPP_atm_prob`**：$P_{\text{atm}}\ne BPP_{\text{atm,prob}}$（阈值版；α-见证）；
* **`BQPAtmAncCompile.P_atm_neq_BQP_atm_wide`**：$P_{\text{atm}}\ne BQP_{\text{atm,wide}}$，**无条件**（具体 `orTM` 编译器；见证 = α-语言 `ContainsImTrueAligned`）；
* **`BQPAtmGen.P_atm_neq_BQP_atm_gen`**：$P_{\text{atm}}\ne BQP_{\text{atm,gen}}$，**无条件**（通用显式码格式 `BQP_atm_gen`；见证 = α-语言 `ContainsImTrueAligned`）；
* **`BQPAtmSepConst.P_atm_neq_BQP_atm`**：$P_{\text{atm}}\ne BQP_{\text{atm}}$（**1 辅助位类**），**无条件**（v1.56；见证 = `last4ImTrue`（“最后符号 im=1”，**不是** `ContainsImTrueAligned`）；常数码 legacy 编译器 `constTM`：`constNum = 16822303`、26 状态、25 步）；

* `BQPAtm.BQP_atm_ne_top` / `BQP_atm_complement`、`BQP_atm_wide_ne_top`、`BQP_atm_gen_ne_top`：非退化/补封闭；
  **`BQP_atm ⊆ BQP_atm_wide ⊆ BQP_atm_gen`** 机检；`UniformBQP ↔ BQP_atm_gen_explicit ⊆ BQP_atm_gen_fmt_explicit ⊆ BQP_atm_gen` 机检；
* 包含：`P_localFin_atm ⊆ BPP_atm_uni ⊆ BPP_atm_prob`（无条件）、`RevClassical ⊆ BQP_atm_gen`（无条件）、`P_localFin_atm ⊆ BQP_atm_gen`（条件：Bennett + 均匀编译）；
  `P_localFin_atm ⊆ BPP_atm` 未证；`BPP_atm ⊆ BQP_atm_gen` 未证（可期）；`BQP_atm_gen ⊆ BPP_atm`（即 `BPP = BQP`）公开问题；
  `factorLang ∈ BQP_atm_gen`（Shor 桥）条件（门级实现 + 均匀编译 + `AmpWrapper`；QFT $k\ge3$ 相位门不在 Clifford+T 群）。

**`P_atm ≠ NP_atm` 的准确内容（v6 澄清）**：它就是 **DTM 与 NTM 的多项式时间可判定问题集合
不等**——存在语言 $L$（子集和）使 $L\in NP_{\text{atm}}$（NTM2 多项式时间判定）而
$L\notin P_{\text{atm}}$（无任何受限 CBTM / DTM 参数能多项式时间判定它）。

- 证明机制：DTM 参数 $\kappa=0$、**无分支能力**（读 token 即分支，故 DTM 读不到 token）；
  NTM 参数在 $n$ 个标记处分支选择；故两者能力不同。
- **“能力差距”是证明机制，不是对结果的降格**：$P_{\text{atm}}$、$NP_{\text{atm}}$ 按定义就是
  “多项式时间可判定的语言集”，所以该非成员性**直接就是**类分离；它**不是经典时间下界，而是模型能力
  导致的时间下界**。
- 论文/报告**不得**写“这只是能力缺口、不是时间下界”；应写：“DTM 与 NTM 的多项式时间类不等
  （$P_{\text{atm}}\ne NP_{\text{atm}}$），见证 = 子集和；不是经典时间下界，而是模型能力导致的时间下界”。

### 2.1 当前机检状态总表（v27，QC-Lean v0.63.0：127 活动模块 + 9 归档模块、审计 899 条 / 88 零公理 / 0 `sorryAx`；论文 `Axis.C.0.7` + `ClassSep.C.0.2`）

**分离（全部无条件机检）**

| 结论 | 见证 / 机制 | 模块 |
|---|---|---|
| `P_atm ≠ NP_atm` | 子集和（4F4/α 标记） | `Mp` |
| `P_atm ≠ BPP_atm`（忠实随机串版） | α-语言 `ContainsImTrueAligned` | `BPPRand` |
| `P_atm ≠ BPP_atm_uni`（一元版） | α（同上） | `BPPAtm` |
| `P_atm ≠ BPP_atm_prob`（阈值版） | α（同上） | `BQPAtmFixed` |
| `P_atm ≠ BQP_atm`（1 辅助位） | `last4ImTrue`（最后符号 im=1）+ 常数码 `constTM`（`constNum=16822303`，26 状态，25 步） | `BQPAtmSepConst` |
| `P_atm ≠ BQP_atm_wide` | α（OR 电路 Born 精确 + 具体 `orTM`） | `BQPAtmAncCompile` |
| `P_atm ≠ BQP_atm_gen` | α（通用显式码 `orCodeG`） | `BQPAtmGen` |

**包含（机检）**

| 结论 | 状态 |
|---|---|
| `BQP_atm ⊆ BQP_atm_wide ⊆ BQP_atm_gen` | 无条件 |
| `BQP_atm_gen_explicit`（=`UniformBQP`）`⊆ BQP_atm_gen_fmt_explicit ⊆ BQP_atm_gen` | 无条件（写入器子类 / 自然 fmt 限制） |
| `P_localFin_atm ⊆ BPP_atm_uni ⊆ BPP_atm_prob` | 无条件（`BPPBQP`：`pairCheckCompiler`） |
| `RevClassical ⊆ BQP_atm_gen`（Born 恒 0/1 = 经典输出） | 无条件（`BPPBQP`） |
| `P_localFin_atm ⊆ BQP_atm_gen` | **条件**（Bennett 可逆均匀编译） |
| `BPP_atm ⊆ BQP_atm_gen`（标准 BPP⊆BQP 的框架版） | **未证**（可期；需 H 随机层） |
| `P_localFin_atm ⊆ BPP_atm`（忠实版） | **未证**（已有 `⊆ BPP_atm_uni`；反向条件于二元↔一元 check 编译器） |
| `factorLang ∈ BQP_atm_gen`（Shor 分解） | **条件**（`ShorGateRealization` + `UniformCompiler` + `AmpWrapper`；QFT $k\ge3$ 相位门 Clifford+T 障碍） |
| `BQP_atm_gen ⊆ BPP_atm` / `BPP=BQP` | **公开问题**（等价） |
| 通用 TM 模拟器 / or 的显式写入器 / structured→explicit 转码 / 回退消除 | **未做** |

**技术保留（当前边界）**：

* `ToffoliDecomp`：电路伴随（`evalCircuitA_invCircuit`、`singleMat_T_pow_seven`）与 Toffoli 的 H/T/CNOT 严格矩阵分解（`evalCircuitA_toffoliDecomp`，33 指令；3-qubit 标准位置；任意位置未做）。
* `ShorBQP`：Shor 下界/放大算术/Born 质量对齐/条件桥；`factorLang` F4 编码；QFT 的 H 与 bitRev 门级已机检。
* 全局：分离是 ATM 意义下的**能力/见证分离**，不是经典时间下界，而是模型能力导致的时间下界；`EncodingFaithful` 未证；本文**不讨论** bit 意义下的 P/NP/BQP，从而**不主张** bit 意义下的经典 P≠NP 和 P≠BQP。
* **未机检分析不得作断言**：`BPP_atm_uni` 的精确复杂度定位等未机检分析，不得作为结论或写作断言。

## 3. 必须同时出现的诚实边界

以下各条**必须**与结论同时出现（可放在“诚实边界”小节或脚注）：

1. `ProjectionP`：机器级投影 `CBTM|0 ↔ ClassicDTM` 在**二进制域**上成立
   （`accepts_iff`、`path_forward`/`path_backward`）；但类级 `IsP_sym0 → IsP_sym`
   **不成立**（域 + 停机），故 `P_atm = P` 是“定义级刻画”，不是定理。
2. **语言层不必是 `{0,1}*`**：复杂度类可定义在任意有限字母表（本文用 ATM 字母表 F4）上；
   字母表选择是约定，不是限制。本文的分离（`P_atm ≠ NP_atm` 等）是**ATM 字母表上的
   语言层类分离**，**不需要** `EncodingFaithful`。
   `EncodingFaithful` 仅在与 **`{0,1}*` 表述**比较时才需要（未证）；bit 意义下的 $P$、$NP$、$BQP$ 语义混淆参数与 bit，本文不讨论（从而不主张 bit 意义下的经典 $P\ne NP$），而不是“语言层分离”。
3. **BQP 类的忠实化**：
   - `BPP_atm` = 忠实随机串版（主名），`BPP_atm_uni` = 一元随机串版，`BPP_atm_prob` = 阈值版；
     `BPP_atm_uni` 非退化（`BPP_atm_uni_ne_top`）、含 α-见证、`P_atm ≠ BPP_atm_uni` 已证；
     `P_atm ≠ BPP_atm`、`P_atm ≠ BPP_atm_prob` 已证；
   - **忠实 `BQP_atm`**（`QC/BQPAtm`）：有限门集 + 电路酉性 + Born（固定输出位、1 辅助位）+ 均匀编译器；
     非退化（`BQP_atm_ne_top`）、补封闭；
   - **`BQP_atm_wide`**（`QC/BQPAtmAnc`）：多项式辅助位 + Toffoli + OR 电路；**`BQP_atm_gen`**（`QC/BQPAtmGen`）：
     通用显式码；`BQP_atm_wide ⊆ BQP_atm_gen`；`BQP_atm_gen_explicit`（=`UniformBQP`，写入器子类）
     `⊆ BQP_atm_gen_fmt_explicit ⊆ BQP_atm_gen`；
   - **`P_atm ≠ BQP_atm`（1 辅助位）**（`BQPAtmSepConst`）、`P_atm ≠ BQP_atm_wide`（`BQPAtmAncCompile`）、
     `P_atm ≠ BQP_atm_gen`（`BQPAtmGen`）均**无条件**；
   - `P_atm` 机器非有效，故不声称 `P_atm ⊆ BQP_atm`；`P_localFin_atm ⊆ BPP_atm_uni`、`RevClassical ⊆ BQP_atm_gen`
     无条件；`P_localFin_atm ⊆ BQP_atm_gen` 条件（Bennett + 均匀编译）；`P_localFin_atm ⊆ BPP_atm` 未证；
   （工作文件：`QC/BQPDegeneracy.lean`、`QC/BQPRepair.lean`、`QC/BQPAtmFixed.lean`、
   `QC/BPPAtm.lean`、`QC/BQPAtm.lean`、`QC/BQPAtmAnc.lean`、`QC/BQPAtmAncCompile.lean`、
   `QC/BQPAtmGen.lean`、`QC/BQPAtmUniform.lean`、`QC/BPPBQP.lean`、`QC/BPPRand.lean`、
   `QC/BQPAtmSep.lean`、`QC/BQPAtmSepConst.lean`、`QC/ToffoliDecomp.lean`、`QC/ShorBQP.lean`、`QC/ShorEnd.lean`。）
4. **当前开放问题与状态（ATM 口径）**：
   - `P_atm ≠ NP_atm` **已证**（DTM/NTM 多项式时间类不等；见证 = 子集和），不得列为开放问题；
     完整分离/包含总表见 §2.1；
   - 剩余开放/未做：`BPP_atm ⊆ BQP_atm_gen`（BPP⊆BQP 的框架版，预期可证）；`P_localFin_atm ⊆ BPP_atm`（忠实版）；
     `P_localFin_atm ⊆ BQP_atm_gen` 无条件（Bennett 可逆模拟 + 均匀编译）；Shor 门级（模式幂算术电路、
     $k\ge3$ 相位近似、`AmpWrapper`、多项式 $t$ 数论下界）；误差放大电路；Toffoli 任意位置；
     通用 TM 模拟器 / 显式写入器；经典 `{0,1}*` 桥；
   - 经典 `{0,1}*` 表述下的开放问题（如搜索版分解 ∉ FP / 经典 P≠NP）是**另一表述**
     （见 §6.4；`EncodingFaithful` 未证），不作为 ATM 层结论，也不得写成“本文未证 P≠NP”；
   - 若论文提及障碍：`Mp/Barriers.lean` 只是 κ-不变性（oracle 不改语言）与**以公理形式声明的**
     自然证明免疫，**不是**标准障碍定理的机检；引用时须如实说明。
5. 本文的 `κ` 是**算法层参数**（分支步数）；`κ` 计步不计宽、元数只改 log 因子
   （`RTrigger.kappa_arity_invariance`），且编码相对（`KappaEncoding.encoding_relativity`）。
6. **立论依据（作者立场）**：bit 意义下的 `{0,1}*` 上的 P/NP/BQP **语法精确、语义非良定义**——它没有
   参数语义：去掉参数语义后只有“每 bit 是独立参数”合法，“bit 串是独立参数”经编译丢失参数边界，故混淆
   参数与 bit。本文**不讨论** bit 意义下的 P/NP/BQP；在 ATM 意义下研究经典 P/NP/BQP 并得七分离。
   机检支持的是**本框架 bit 串版类的退化**（`start` 有损、`InPUniform = StartInvariant`、单射编码后
   P = 全域）。

7. **模型口径与编码特定性**：
   - 输入 = ATM **bool×bool** 串（`0/1/sep/#` 四值）；`sep` 的纸带像 = `α`（`Im=1`）；
   - **P/NP 引擎**：读到 `sep` 后在机器内转换成 `alpha`；读 `alpha` 即分支（`h_branch_rule`：`card=2`）；
   - `P_atm` = 受限 CBTM（κ=0，读字母表 `{zero,one}`）：不能做 sep→α 转换（会分支）⇒ 读不到 sep/标记；
   - **`blankSym` 不要求 ∈ 字母表**：ATM 层 blank = `sep` = `α` ∉ `{zero,one}`；mp 的 `CBTM` / `IsRestricted` 已去掉
     `h_blank_in_alphabet`；`ProjectionP` 的机器级同构附加前提 `hblank : blankSym ∈ alphabet`
     （blank=zero 的经典投影），blank=sep 的一般情形不在该同构内；
   - `P_atm ≠ NP_atm`：子集和实例有 n 个 sep 标记，正确路径须读遍 → 每次读 = sep→α 转换 = 分支 ⇒ κ≥n；
     受限 κ=0 不能 ⇒ 分离；
   - **编码是问题特定的**：`flat4F4`/`encodeInstanceF4`（对齐、α/β 标记）是**子集和 CBTM 的专用编码**；
     分离在 ATM 编码下断言；`IsRestricted`（读 `{zero,one}`）就是“无分支标记编码可读、有标记编码不可读”的 P 层；
   - `P_atm ≠ NP_atm` 与 `P_atm ≠ BPP_atm`/`BPP_atm_uni`/`BPP_atm_prob`、`P_atm ≠ BQP_atm_wide/gen` 的见证是
     **α/4F4 标记语言**（`ContainsImTrueAligned`）；`P_atm ≠ BQP_atm`（1 辅助位）的见证是 `last4ImTrue`
     （“最后符号 im=1”；同属 im 标记类，但不是 `ContainsImTrueAligned`——OR 需 $m+1$ 个辅助位，1 辅助位类用
     “最后一位” + 常数码）。
     自己的（无标记）编码，P 数 re 位即可。

8. **电路码格式与忠实性限制**：
   - v1.47 `BQP_atm` 的 `.legacy` 码用 `Nat.pair` 解码（`decodeCodeListAux`：每步
     `c ↦ (Nat.unpair (c-1)).2`，即约 `√c`）⇒ 多项式长代码只解出 **$O(\log n)$ 条指令**；
   - v1.48 `BQP_atm_wide` 的 `.structured` 码（`decodeBitsA`）是 **OR 模板**（模式 0..6），
     不是任意电路列表；
   - **通用显式码格式已完成**（`QC/BQPAtmGen.lean`，v1.50）：显式格式（头 `100` + 门/位置字段）、
     `decodeExplicit`/`encodeExplicit`/`decodeGen`、`BQP_atm_gen`（含 legacy/structured 回退）、
     `BQP_atm_wide ⊆ BQP_atm_gen`、`P_atm ≠ BQP_atm_gen` 无条件；
   - **v1.55 写入器接口**（`QC/BQPAtmUniform.lean`）：`ExplicitWriter`/`UniformBQP`，
     `uniform_iff_explicit_gen : UniformBQP L ↔ BQP_atm_gen_explicit L`（**写入器子类**）；
     `PCompilesG_iff_decodedWriter`（`.explicit` 码的精确 `↔`）；`orCodeG_not_explicitWriter`：
     `orCodeG` 是 `.explicit` 且 `PCompilesG orCodeG orFamily`，但其停机磁带是 `orCode`（不以 `100` 开头，
     走 `decodeBitsA` 回退）而非 `encodeExplicit` ⇒“字面强 ↔”不成立；自然 `fmt` 限制
     `BQP_atm_gen_fmt_explicit` 仍含回退分支，含 α-见证（`containsImTrueAligned_in_BQP_atm_gen_fmt_explicit`）；
   - 因此：**不得**把 `BQP_atm`/`BQP_atm_wide` 直接等同于“任意多项式均匀电路族的 BQP”（它们仍是
     模板码/短码范围：`legacy` $O(\log m)$ 指令 / `structured` OR 模板）；`BQP_atm_gen` 的显式分支
     已具备通用格式，但其“所有多项式均匀族”等式仍需：**or 的显式写入器 TM、structured→explicit
     通用转码、回退消除、通用 TM 模拟器**（均未做）；目前 `UniformBQP` = 写入器子类，可能严格小于
     自然 `fmt` 限制；`emptyWriterTM` 是唯一具体显式写入器（空族，`UniformBQP_empty/univ`）。


## 3.5 BPP 的时间口径与 `BPP_atm_uni`

* **`BPP_atm_uni` 不是标准 BPP**：`pairWord w v` 把随机数 `v` **一元编码**（`v+1` 个 `false`），
  `|pairWord w v| = 4|w| + v + 5`；`v` 取遍 `Fin (2^|w|)` ⇒ 编码长度可达 `≈ 2^|w|`；
  而 `EffectiveCheck C = InP_LocalFin C` 的时间界是**编码长度**的多项式 ⇒ check 允许
  `poly(2^|w|) = 2^{O(|w|)}` 时间。`BPP_atm_prob`（阈值版）同样使用一元 `pairWord`。
  因此 `BPP_atm_uni`/`BPP_atm_prob` **不得**当作标准 BPP，也**不得**用于 BPP-vs-BQP 结论。
* **忠实 BPP = `BPP_atm`（主名）**：二元随机串 `r`、长度 `p|w|`，`randPairWord` 编码长度
  `O(|w|+p|w|)` 多项式，check 时间 `poly(|w|)`；`BPP_atm_linear` 为 `p n = n` 片段，`BPP_atm_unary`
  为一元 check 编码中间对照。在它们之下：`BPP ⊆ BQP` 是标准定理（预期可证；需 H 随机层 + 可逆模拟 +
  均匀编译）；`BQP ⊆ BPP`（等价 `BPP = BQP`）是公开问题（Shor 桥 `QC/ShorBQP.lean` 为条件形式）。
* **已机检**：`P_atm ≠ BPP_atm`（`QC/BPPRand.lean`：α 见证 ∈ `BPP_atm` 而 ∉ `P_atm`）；
  `P_localFin_atm ⊆ BPP_atm_uni ⊆ BPP_atm_prob` 无条件（`BPPBQP`：`pairCheckCompiler`）；
  `P_localFin_atm ⊆ BPP_atm`（忠实版）**未证**（需 `randPairWord` 解析器）；`BPP_atm_uni ⊆ BPP_atm`
  条件于二元↔一元 check 编译器；`BPP_atm ⊆ BQP_atm_gen` **未证**（可期）；`BQP_atm_gen ⊆ BPP_atm`
  与 `BPP = BQP` 是**公开问题**。
* **命名**：`BPP_atm` = 忠实随机串版（主名）；`BPP_atm_uni` = 一元随机串版；`BPP_atm_linear`（`p n = n` 片段）、
  `BPP_atm_unary`（一元 check 编码中间对照）；`BPP_atm_prob`（阈值版，一元 `pairWord`）。

## 3.9 1-辅助位 `BQP_atm` 的分离（常数码路线）

* **主线（常数码路线，v1.56，`QC/BQPAtmSepConst.lean`）**：`P_atm_neq_BQP_atm` **无条件**。
  因 `BQP_atm` 的 gap 对**所有** `w`（$m=2|w|$ 恒偶），`P_atm` 只在**对齐域**约束，分离只需在
  `qFourAlpha`/`qFourZero`（$|w|=4$）处不同；故可取常数码 `encodeCodeList [CNOT(0,8)] = 16822303`：
  $F_m = [\mathrm{CNOT}(0,\ 8\bmod(m+1))]$；偶 $m$ 时 $8\bmod(m+1)=m$ 仅在 $m\in\{2,8\}$，其余不碰输出位。
  见证 `last4ImTrue w := (|w|=1 \vee |w|=4)\wedge lastImTrue w`；`bornAccept` 精确 $1/0$；
  `constTM` 26 状态、25 步、与输入无关；`constFamily_compiles`、`last4ImTrue_in_BQP_atm`。
* **写作要求**：1-辅助位分离以 `BQPAtmSepConst` 为准；注明见证 `last4ImTrue` 并非 `ContainsImTrueAligned`
  （OR 需 $m+1$ 辅助位，1 辅助位类用“最后一位” + 常数码）。

## 4. 建议的论文措辞（§与复杂度理论的关系）

> 复杂度类可定义在任意有限字母表上；本文在 **ATM 字母表**（F4：`0,1,▽,#`）上定义语言类
> `P_atm`、`NP_atm`、**`BPP_atm`**（忠实随机串版；一元随机串版记作 `BPP_atm_uni`）、`BQP_atm`（忠实：有限门电路 + Born + 均匀编译器），
> 并证语言层分离（**全部无条件**）：`P_atm ≠ NP_atm`（子集和见证）、`P_atm ≠ BPP_atm`（忠实随机串版；α-见证）、
> `P_atm ≠ BPP_atm_uni`、`P_atm ≠ BPP_atm_prob`（α-见证）、`P_atm ≠ BQP_atm`（1 辅助位；`last4ImTrue` + 常数码，
> 非 `ContainsImTrueAligned` 见证）、`P_atm ≠ BQP_atm_wide` 与 `P_atm ≠ BQP_atm_gen`（α-见证；具体 OR 编译器 + 通用显式码）。
> 包含：`BQP_atm ⊆ BQP_atm_wide ⊆ BQP_atm_gen`；`P_localFin_atm ⊆ BPP_atm_uni` 无条件、`RevClassical ⊆ BQP_atm_gen`
> 无条件、`P_localFin_atm ⊆ BQP_atm_gen` 条件（Bennett + 均匀编译）；`BPP_atm ⊆ BQP_atm_gen` 与 `P_localFin_atm ⊆ BPP_atm`
> 未证；`BQP_atm_gen ⊆ BPP_atm` / `BPP = BQP` 公开；Shor 桥 `factorLang ∈ BQP_atm_gen` 条件。
> 口径：输入 bool×bool；sep 的纸带像是 α，读到 sep 后转成 alpha（分支）；受限机 κ=0 读不到标记；
> blank = sep ∉ 受限读字母表。
>
> 立论依据：bit 意义下的 P/NP/BQP 语法良定义、语义非良定义（混淆参数与 bit）；本文不讨论 bit 意义下
> 的 P/NP/BQP，也不讨论与 bit 意义相关的类分离。本文主张的是 **ATM 意义下的语言层分离**；
> **不主张** bit 意义下的经典 $P\ne NP$——后者不在本文讨论范围。

## 5. 写法检查清单（提交论文前逐条核对）

- [ ] 主叙事在 ATM 格式；类定义用 §2 的 `P_atm`/`NP_atm`/`BPP_atm`（忠实）/`BQP_atm`（1 辅助位）/
      `BQP_atm_wide`/`BQP_atm_gen`；命名：`BPP_atm`（忠实随机串版，主名）、`BPP_atm_uni`（一元随机串版）、`BPP_atm_prob`（阈值版）。
- [ ] bit 语义只出现在“立论依据/边界”一节；不出现“证明了 bit 意义下经典 P≠NP”字样；分离均标 ATM 意义。
- [ ] 每个分离定理旁标注“框架内 / ATM 格式”，并给出见证（α/4F4：`ContainsImTrueAligned`；1 辅助位：`last4ImTrue`）。
- [ ] `ProjectionP` 的机器级成立与类级不成立都写明。
- [ ] 写明：`BPP_atm_uni`（一元）与 `BPP_atm`（忠实）的关系；忠实 `BQP_atm`（1 辅助位 + legacy 码 $O(\log m)$ 指令）、
      `BQP_atm_wide`（多辅助位 + OR 模板）、`BQP_atm_gen`（通用显式码）、`UniformBQP`（写入器子类）的边界。
- [ ] 写明分离现状：`P_atm ≠ NP_atm`、`P_atm ≠ BPP_atm`（忠实）、`≠ BPP_atm_uni`、`≠ BPP_atm_prob`、
      `P_atm ≠ BQP_atm`（1 辅助位）、`≠ BQP_atm_wide`、`≠ BQP_atm_gen` **全部无条件机检**；
      包含：`BQP_atm ⊆ BQP_atm_wide ⊆ BQP_atm_gen`、`P_localFin_atm ⊆ BPP_atm_uni` 无条件、
      `RevClassical ⊆ BQP_atm_gen` 无条件、`P_localFin_atm ⊆ BQP_atm_gen` 条件、`BPP_atm ⊆ BQP_atm_gen` 未证；
      经典 `{0,1}*` 表述另述。
- [ ] 若提障碍：注明 `Mp/Barriers.lean` 是 κ-不变性 + 公理式自然证明，非标准障碍定理机检。
- [ ] `axiom_audit.txt` 无 `sorryAx`；`QC.lean`/`QC/Main.lean` 编译通过。

## 6. 参数语义与复杂度度量（v2 增补）

### 6.1 立论依据：参数语义与 bit 语义（v22 按用户口径改写）

* 通常的算法复杂性以**参数**为原子概念，而不是 bit：一个问题由若干参数给出，输入规模是各参数表示长度之和。
* **在参数语义下**，“每 bit 是独立参数”“bit 串（定长/变长/单参数）是独立参数”都可妥善处理：
  每参数 1 bit、每参数固定长度 c、参数个数为 1、一般变长参数，各有确定的规模关系。
* **去掉参数语义、只留 `{0,1}*` 串后**：只有“每 bit 是独立参数”合法；“bit 串是独立参数”经编译丢失参数
  边界（同一个串可以是单参数，也可以是多参数拼接），意义不再确定。
* 结论：`{0,1}*` 上的 P/NP/BQP **语法上良定义，语义上混淆参数与 bit，并非良定义**。

### 6.2 本文的立场（作者判断，标注为立场）

* 本文**不讨论** bit 意义下的 P/NP/BQP，也不讨论与 bit 意义相关的类分离；从而不主张 bit 意义下的
  经典 P≠NP 和 P≠BQP。
* 本文在 **ATM 意义**（参数边界显式：对齐块/`sep` 标记）下研究经典 P、NP、BQP：`P_atm`、`NP_atm`、
  BPP 族、忠实 BQP 阶梯与七个无条件分离。
* 这一立论依据是作者立场/动机，不写成机检定理；ATM 意义下的类分离才是机检结论。
* 不再使用旧口径“标准理论是良定义的、本文只做校准”；`EncodingFaithful` 仍未证（若要与 `{0,1}*`
  表述翻译，需要保类性），本文不需要也不使用这一翻译。

### 6.3 何时 `n` 与 bit 长度等价（三种情形）

设问题有 `n` 个参数，参数 $i$ 的编码长度为 $\ell_i$，输入总 bit 长度为
$L=\sum_i \ell_i+\text{分隔符}$。则 `n` 与 `L` 同阶（至多差常数/多项式因子）恰在以下情形：

| 情形 | 条件 | 关系 |
|---|---|---|
| **1** | 每个参数**恰好 1 bit** | $L=n$（+分隔符）→ 同阶 |
| **2** | 每个参数被要求**固定长度** $c$ | $L=c\,n$（+分隔符）→ 同阶 |
| **3** | **参数个数为 1** | $n=1$；$L=$ 该参数的 bit 数（$n$ 不随规模增长，度量落在参数长度上） |
| 一般 | 变长参数 | $L=\sum_i\ell_i+$分隔符；与 $n$ **无确定关系**，除非各参数均 $\mathrm{poly}(n)$ 有界（则 $L=\mathrm{poly}(n)$，二者多项式等价） |

**本文的对应**：

* **分解**（单参数 $N$）：属情形 3；以 $N$ 的 bit 长度度量（$n=1$ 本身不度量规模）。
* **阈值语言 `FactorLe`**（参数 $N,m$）：变长参数；以输入 bit 长度计（ATM 格式的符号数）。
* **"每 bit 是一个参数"**：属情形 1；此时 $n=$ bit 长度。该情形已被机检**塌缩**：
  `BitParam.bitparam_no_separation`（逐位计数 $\le N$ 且两侧相等）、
  `BitKappa.kappaB_eq_zero`（Boolean 层 $\kappa$ 恒 0）——故由"参数个数"出发得不到分离。
* **"每参数固定长度"** 属情形 2；长度可被选为 $1$（情形 1）或 $c$（固定），均与情形 3 的
  单参数编码不同——所以问题陈述必须**明确**选用哪一种参数化（即 ATM 输入格式）。

**推论**：标准理论之所以能用 `n` 陈述复杂度，默认了情形 1 或 2（或各参数 $\mathrm{poly}(n)$ 有界）；
一旦允许变长参数（如大整数因子分解、子集和的值），`n` 与 bit 长度就分叉，必须显式规定度量。
本文以 ATM 格式显式规定（F4 符号数；参数以 `#` 分隔）。

### 6.4 「P vs NP」的两种读法与良定义性（v4 增补）

| 读法 | 对象 | 语法/语义 | 参数语义 |
|---|---|---|---|
| **bit 意义（语言层）** | 语言 $L\subseteq\{0,1\}^*$；DTM 时间 $O(|x|^k)$ | 语法精确；**语义非良定义**（混淆参数与 bit） | **无** |
| **ATM 意义（本文）** | 对齐 F4 串；参数边界显式 | 语法与语义均明确 | 显式（对齐块/`sep`） |

**现象（标准理论自身承认）**：子集和在**一元**编码下是多项式时间（伪多项式），在**二进制**编码下是
NP-完全的；这正是“强/弱 NP-完全”区分。故“问题层的 $P$ 性”不是编码无关的。

**结论**（作者立场，写入论文时须标注为立场）：

* **bit 意义下的 $P$、$NP$、$BQP$ 语法良定义、语义非良定义**（混淆参数与 bit，§6.1）；本文不讨论，
  也不讨论与 bit 意义相关的类分离。
* 本文以 **ATM 格式固定编码**（F4 + `#`/`▽`）与**固定度量**（符号数/参数个数），因此本理论中的
  $P$ vs $NP$（即 `P_atm` vs `NP_atm`）在 **ATM 意义**下良定义。
* 七条分离均在 ATM 意义下；与 `{0,1}*` 的桥 `EncodingFaithful` 未证；本文不主张 bit 意义下的
  经典 $P\ne NP$ 和 $P\ne BQP$。

**写作要求**：凡提 bit 语义，必须按 §6.1 说明“参数语义 vs bit 语义”（语法良定义、语义混淆参数与 bit），
并标注为作者立场；不得写成机检定理，不得再写“标准理论是良定义的 / 只做校准”的旧口径。

### 6.5 写作要求

* 论文正文的复杂度度量**明确写出**：“以参数个数 $n$ 与符号数计”；
* 凡引用标准理论结论（如 AKS ∈ P、相对化障碍）时，注明所用量纲（bit 长度 vs 参数个数），
  并说明在多项式编码约定下二者等价；
* 论文写 bit 语义批评时，须按 §6.1 的版本（参数是原子；bit 意义混淆参数与 bit；语法良定义、语义非良定义）；
  不得写成“标准复杂度理论非良定义”式的笼统断言而不给论证。

### 6.6 语言层与字母表（v5 增补）

* **语言层不限于 `{0,1}*`**：复杂度类可定义在任意有限字母表 $\Sigma$ 上；常见选取
  $\{0,1\}$ 只是约定。本文取 ATM 字母表（F4：`0,1,▽,#`），语言 = F4 串的集合（或对齐串集合）。
* **字母表选择不影响类分离的陈述方式**：`P_atm`/`NP_atm`/`BPP_atm`/`BPP_atm_uni`/`BPP_atm_prob`/
  `BQP_atm`/`BQP_atm_wide`/`BQP_atm_gen` 就是 ATM 字母表上的语言类；`P_atm ≠ NP_atm`、`P_atm ≠ BPP_atm`、
  `P_atm ≠ BPP_atm_uni`、`P_atm ≠ BPP_atm_prob`、`P_atm ≠ BQP_atm`、`P_atm ≠ BQP_atm_wide`、
  `P_atm ≠ BQP_atm_gen` 均（无条件）是**语言层**定理，不需要 `EncodingFaithful`。
* `EncodingFaithful` 只在把 ATM 语言翻译成 `{0,1}*` 语言、与标准文献的 P/NP/BQP 对照时
  才需要（未证）。
* 因此论文中**不得**写“因桥未证，不主张语言层 $P\ne NP$”；应写：
  “本文主张 **ATM 意义下的语言层分离**；bit 意义下的 $P$、$NP$、$BQP$ 语义混淆参数与 bit（§6.1），
  本文不讨论（从而不主张 bit 意义下的经典 $P\ne NP$）；与 `{0,1}*` 的翻译 `EncodingFaithful` 未证。”

## 7. 变更记录

* v1–v18（2026-12-15 至 2026-12-16）：早期版本（历史见 git 提交记录）。
* v19（2026-12-16）：同步 Lean 整理——9 个历史模块移入本地 `archive/`（不随 GitHub 快照发布），版权头统一（`Authors: Bojin Zheng, Jingwen Zheng`），活动模块 127、审计 899/88/0；论文与类表不变。
* v20（2026-12-17）：内容清理——只保留当前约束与边界。
* v21（2026-12-25）：同步 Axis v0.2 论证重构（论题化、A 链总览、两把尺、Grover 非完备性；细节移入 `Axis.SI.C.0.2`；主文 16 页、SI 12 页；标题改为《量子加速的双轴分析：阿贝尔折叠与非 Clifford 资源》）。
* v22（2026-12-26）：纳入立论依据（参数语义 vs bit 语义；bit 意义下 P/NP/BQP 语法良定义、语义非良定义；不讨论→不主张）；同步 ClassSep v0.2 重构（主文 17 页、SI 13 页；《参数语义下的类分离：ATM 格式中的 P、NP、BQP 与七个无条件分离》）与 Axis v0.2 的立论依据/边界口径；时间下界措辞统一为“不是经典时间下界，而是模型能力导致的时间下界”；2026-12-27 审读修订：Grover 口径为“A 非完备 + B 非机制轴”（多控 Z 非 Clifford）、Clifford/稳定子机检写明单比特（2×2）范围、接入引文并补 Grover/AG 文献（Axis 主文 17 页）。

* v23（2026-12-27）：同步 Axis v0.3——按用户“本质原因：反对什么、回答什么”说法重组（§1 反对的解释→机制分析回答→第三类机制→共同原语→证据地图→边界；§5 更名第三类机制；§7 立场表与最终回答；主文 18 页）。

* v24（2026-12-27）：Axis 升 v0.4——题名改为《量子加速机制分析：阿贝尔折叠、非 Clifford 资源与振幅放大》，全文去“双轴/两轴/轴 A/轴 B”说法，改用“机制分析 / 折叠（A）/ 资源（B）/ 两个维度”；主文 18 页、SI 12 页；ClassSep 引用 Axis.C.0.4；新解释文件改为 `新解释-量子加速机制分析.md`。

* v25（2026-12-27）：同步 Axis v0.5——§2.1 改为“先 ATM 格式，再 CBTM”（CBTM 的字母表、分支参数 im、读 α 即分支规则按 ATM 格式先天设计；机器级投影移到 CBTM 之后）；题名/术语/结论不变；主文 18 页、SI 12 页；ClassSep 引用 Axis.C.0.5。

* v26（2026-12-27）：同步 Axis v0.6——全文重写：问题→三类对象（折叠 A/资源会计 B/振幅放大第三类）→一次选择（判决层级）→证据→边界→结论；新增 §6.3 采样型优势边界（4 条引文）；主文 19 页、SI 12 页；ClassSep 引用 Axis.C.0.6。

* v27（2026-12-27）：Axis 升 v0.7——补“叠加与纠缠不是量子加速充分来源”的严格表述（摘要、§1.1、§4.1；SI 2 处）：纯 Clifford 线路（GHZ、cluster 等稳定子态，零 magic）可由稳定子形式多项式经典模拟；在 Clifford$+T$ 模型中非 Clifford 是经典难模拟的必要条件，但 B 仍是代价会计、非来源解释；主文 20 页、SI 13 页；ClassSep 引用 Axis.C.0.7。
