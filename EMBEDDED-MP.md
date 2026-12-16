# 嵌入内容说明：MP 项目（P vs NP 伴生工程）

本仓库是 **QC 项目的独立发布载体**。QC 的全部可见内容（`QC/` 下的模块）在本仓库内自足：除
Mathlib（`lakefile.toml` 中的 `leanprover-community/mathlib`，rev `v4.32.2`）外不依赖任何外部工程。

MP 工程（`../mp`，P vs NP 系列论文的 Lean 工程）与 QC 是**两个独立发布物**。QC 不 vendored
MP 的源码，也不在默认构建中依赖 MP；QC 对 MP 内容的关系是"嵌入/引用"，具体如下。

## 1. 已并入 QC 的 MP 结果

以下定理的机检证明在 MP 工程中（`Mp/QuantumChoice.lean` 等），QC 在论文/文档中按其全名引用：

| 定理（MP 工程） | 内容 |
|---|---|
| `Mp.QChoice.bqp_ne_P_F` | 框架内分离：存在 $L \in \mathbf{BQP}_F$ 且 $L \notin \mathbf P_F$（见证 = 含 $\alpha$ 的符号对齐串） |
| `Mp.QChoice.p_F_subset_bqp` | $\mathbf P_F \subseteq \mathbf{BQP}_F$（对齐域、磁带语义） |
| `Mp.QChoice.subsetSum_in_bqp` | 子集和 ∈ 对齐域 BQP（"一次选择 + 确定性验证"模型） |
| `Mp.QChoice.bqp_not_subset_p_restricted` | 列表语义版框架内分离 |
| `Mp.P_F_neq_NP_F` / `Mp.P_atm_neq_NP_atm` | MP 工程的框架内 P/NP 分离（经典传递已由 MP 自身放弃） |

**边界**：这些是**框架内**（CBTM/F4 对齐语义）的分离（Choice.lean 的构建需要 MP 框架的已编译产物，见 README.md），不是经典 $\mathbf P \ne \mathbf{BQP}$ /
$\mathbf P \ne \mathbf{NP}$；引用时必须连同其语义限定一并引用。QC 自身的
`archive/Complexity.lean`（历史模块，已归档；不参与当前构建）给出了经典侧的校准定理（$\mathbf P=\mathbf{PSPACE}\Rightarrow\mathbf P=\mathbf{BQP}$ 等）。

## 2. 若要改为工程级依赖（可选，非默认）

当 MP 工程取得可发布版本后，可在 `lakefile.toml` 追加一个本地/git 依赖，使 QC 的模块可以直接
`import Mp.QuantumChoice`：

```toml
# 可选：嵌入 MP 工程（本地路径或 git URL 二选一）
[[require]]
name = "mp"
path = "../mp"            # 本地并列目录

# [[require]]
# name = "mp"
# git = "https://github.com/zhengbojin/mp"
# rev = "main"
```

注意：MP 工程本身依赖 Mathlib（同版本），因此该依赖只复用已有缓存、不引入新的工具链要求。

## 3. QC 自足的量子机制层

`QC/QuantumMechanics.lean`（Mathlib 版，同一项目内）把量子计算四个**具体机制**独立形式化：
振幅（`ℂ` 模平方）、叠加（`|+⟩`、`(1+i|1⟩)/√2` 归一化、`H|0⟩=|+⟩`）、
幺正演化（$X,Z,S,H,T$ 幺正、**内积与模平方保持** `ip_mulVec`/`normSq_preserved`）、
采样（Born 规则概率和、坍缩态归一化、`[0,1)` 阈值采样器的区间测度定理）。
该模块不依赖 MP，是 QC 独立发布内容的一部分。
