# STATUS-v0.63.0 — QC-Lean v0.63.0（2026-12-16）

> 本版为 **Lean 文件整理**（数学内容与机检定理名不变）：归档 9 个历史模块、统一版权头、重建入口与审计。
> 论文：中文会议短文 `Axis.C.0.7`（20 页，v0.7 补“叠加+纠缠不充分”严格表述；2026-12-27）+ `ClassSep.C.0.2`（17 页，v0.2 参数语义重构）；在线材料 `Axis.SI.C.0.7`（13 页）+ `ClassSep.SI.C.0.2`（13 页）；完整技术报告 `QC.C.1.57`（84 页，归档）。
> 2026-12-25：Axis 主文按论证方案重构为 v0.2（16 页），细节移入 `Axis.SI.C.0.2`（12 页）。
> 2026-12-26：ClassSep 主文重构为 v0.2（17 页，参数语义立论依据；细节移入 `ClassSep.SI.C.0.2` 13 页）；Axis 同步立论依据口径。
> 2026-12-27：Axis 审读修订——Grover 口径改为“A 非完备 + B 非机制轴”（多控 Z 非 Clifford）；Clifford/稳定子机检写明单比特（2×2）范围；接入引文（0→10 个 `\cite`，补 Grover 文献，Gottesman–Knill 出处改为 Aaronson–Gottesman）；主文 17 页。
> 2026-12-27（晚）：Axis 按用户“本质原因”说法重组为 **v0.3**（主文 18 页；§1 重组、§5 更名第三类机制、§7 立场表+最终回答）；ClassSep 引用与资料包同步。
> 2026-12-27（晚，续）：Axis 升 **v0.4**——题名改为《量子加速机制分析：阿贝尔折叠、非 Clifford 资源与振幅放大》；全文机制分析/折叠（A）/资源（B）命名，不再用旧的轴类说法；主文 18 页；ClassSep 引用 `Axis.C.0.4`。
> 2026-12-27（晚，再续）：Axis 升 **v0.5**——§2.1 改为“先 ATM 格式，再 CBTM”（CBTM 为 ATM 格式而设计）；主文 18 页；ClassSep 引用 `Axis.C.0.5`。
> 2026-12-27（晚，终）：Axis 升 **v0.6**——按“问题 → 三类对象（折叠 A / 资源会计 B / 振幅放大第三类）→ 共同原语（仅判决层级）→ 证据 → 边界 → 结论”重写全文；新增 §6.3 采样型优势边界与 4 条引文；主文 **19 页**；ClassSep 引用 `Axis.C.0.6`。
> 2026-12-27（晚，续）：Axis 升 **v0.7**——补“叠加与纠缠不充分”的严格表述（摘要、§1.1、§4.1；SI 2 处；非 Clifford 是必要条件而非来源）；主文 **20 页**、SI **13 页**；ClassSep 引用 `Axis.C.0.7`。

**规模与审计**

| 项 | 值 |
|---|---|
| `QC/*.lean` 活动模块 | **127**（含审计入口 `Main.lean`）+ 入口 `QC.lean`；另有本地 `archive/` **9** 个历史模块（不参与构建；GitHub 快照不发布 `archive/`） |
| 代码规模 | 约 8.0 万行（80,234 行，不含 `Main.lean`）；`Main.lean` 1,227 行；本地 `archive/` 795 行 |
| 审计 | `Main.lean` **899** 条声明、**88** 条零公理、**0** `sorryAx`（`axiom_audit.txt`，头 v0.63.0） |
| 编译 | `Main = 0`、`QC.lean = 0`（离线 `LEAN_PATH` 复用 Mathlib）；`Circuit = 0`（重编译） |
| 公理 | 仅 `propext`、`Classical.choice`、`Quot.sound`；无 `sorry`/`admit`/自造 axiom/`native_decide` |
| 论文 | `Axis.C.0.7`（20 页，v0.7 补“叠加+纠缠不充分”严格表述；2026-12-27）+ `ClassSep.C.0.2`（17 页，v0.2 参数语义重构）；SI：`Axis.SI.C.0.7`（13 页）+ `ClassSep.SI.C.0.2`（13 页）；技术报告 `QC.C.1.57`（84 页，归档） |
| 规范 | `spec.md` **v27**；`VERSION` v0.63.0 |

## 本版变更（v0.62.0 → v0.63.0）

### 1. 归档 9 个历史模块 → 本地 `archive/`（不参与构建；GitHub 快照不发布）

| 文件 | 原用途 | 归档原因 |
|---|---|---|
| `CoeffProjection.lean` | 系数投影无损、分离来自读层限制 | 无模块引用；结论已并入新论文 §2 与 `AlphaBridge`/`InputMarked` |
| `Measure.lean` | 参数个数与 bit 长度差异 | 无模块引用；并入参数语义与 `BitParam`/`KappaEncoding` |
| `QuantumCheck.lean` | 一次选择的验证步为对合 | 无模块引用；由 `QuantumChoice`/`Kappa`/`BQPAtm` 承接 |
| `Refutation.lean` | 旧论文历史模块 | 已归档；新论文不引用 |
| `Multi.lean` | 相位域 ℚ(√2,√3)、两个独立二次生成元 | 旧论文第 6 章探索；新论文不引用 |
| `Complexity.lean` | 旧版校准模块 | 由 `PEquality`/`LocPEquality`/`KappaMeta` 与新论文 §10 承接 |
| `Marker.lean` | 旧标记机模块 | 由 `InputMarked`/`AlphaBridge`/`Kappa` 承接 |
| `LanguageUniverse.lean` | 旧字母表分层模块 | 由 `AlphaBridge`/`PaddingBridge`/`InputMarked` 承接 |
| `SqrtTwoExact.lean` | 旧注记模块 | `SqrtTwo` 保留（`no_rational_sqrt_two` 仍被论文引用） |

> 核验：`Circuit.lean` 虽看似旧版线路层，但被论文引用（`Quantum.cliffordCircuit_pauli`、`bqp_mech_char`、`run_preserves_normalized`），**保留在 `QC/`**，未归档。

### 2. 版权头统一（mp 风格，Apache-2.0）

137 个 Lean 文件（127 活动模块 + `QC.lean` + 9 归档模块）统一为：

```lean
/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
```

原 92 个 `Authors: Bojin Zheng` 头更新为双作者；44 个缺失头的活动模块与 3 个缺失头的归档模块补齐；`BQPAtm.lean` 原 `-/import` 紧邻导致的双头已修复。`README.md` 增加“作者与许可”节。

### 3. 入口与审计同步

| 项 | v0.62.0 | v0.63.0 |
|---|---|---|
| `QC/*.lean` 模块 | 136 | **127**（+ 9 归档） |
| `QC.lean` imports | 135 | **126** |
| `Main.lean` imports | 106 | **100** |
| `#print axioms` | 915 | **899**（移除旧模块 16 条：`Paper.*` 6、`Elem2.*` 4、`Complexity.*` 3、`Marker.*` 3） |
| 零公理 | 92 | **88** |
| `sorryAx` | 0 | **0** |

删除的 16 条审计都属于已归档旧模块（旧论文反驳/旧场扩张/旧校准/旧标记机）；活动定理的审计条目与 v0.62.0 完全一致（仅去掉归档模块相关项）。

### 4. 论文数字与版本同步

`Axis.C.0.1`、`ClassSep.C.0.1` 及两个 SI 中的“136 模块 / 915 条 / 92 零公理 / QC-Lean v0.62.0”更新为“127 活动模块（+ 9 归档）/ 899 条 / 88 零公理 / QC-Lean v0.63.0”；四文件重编译仍为 20/20/7/8 页。

## 复现

```powershell
# 在 Repo/QC 下：LEAN_PATH = QC/.lake/build/lib/lean + mp/.lake/build/lib/lean
#   + mp/.lake/packages/{aesop,batteries,importGraph,LeanSearchClient,mathlib,plausible,proofwidgets,Qq}/.lake/build/lib/lean
lean -o '.lake\build\lib\lean\QC\Main.olean' 'QC\Main.lean'   # 审计：899 条 / 88 零公理 / 0 sorryAx
lean -o '.lake\build\lib\lean\QC.olean' 'QC.lean'             # 入口：126 条 import
```

## 与 v0.62.0 的衔接

- 数学内容与活动定理名不变；`QC/Main.lean` 活动审计输出一致（少 16 条旧模块项）。
- 旧的 `STATUS-v0.58.0`–`v0.62.0` 已移入本地 `archive/`（历史记录；GitHub 远端快照不发布历史 STATUS）；当前规模/审计以本文件与 `VERSION` 为准。
- 归档模块保留原内容与统一版权头，可随时移回 `QC/` 并恢复 import（见 `archive/README.md`）。
