# 十阶正交阵列的对称群上界与三阶分解

XFDG · 2026-12-26 · [原题讨论 #10561](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10561) · [English](#review-request)

**原题未解。** 这是供同行审阅的中间结果。希望维护者优先评估 A 能否在 Goldbach 研究台独立立题，并告知如何私下提交核验。B 附有可独立复核的通用工具。C 是对原帖结论的复核。

## A　反例的完整自同构群至多三阶

设 $X$ 有 100 行、5 列，每列取值于十个符号。任取两列，100 行恰好覆盖全部 100 个有序符号对各一次。

称 $X$ 合格，若存在题设的列置换和逐列符号重标号，使交叉归一化中的 $b,c$ 均为偶置换，并且 $b,c,c\circ b^{-1}$ 至少有一个不含二循环。精确的交叉等式见 [Normal 和 Good](ReviewStatements.lean#L19-L28)。

令 $G(X)$ 由所有满足下式的行、列置换对 $(r,\sigma)$ 组成。要求存在逐列符号置换 $p_i$，使所有 $t,i$ 都满足

$$
X_{r(t),\sigma(i)}=p_i(X_{t,i}).
$$

每对 $(r,\sigma)$ 只计一次，包含恒等对。这里计的是完整群，单看列置换的像会漏掉固定每一列的对称。

**[SymmetryBound](ReviewStatements.lean#L30-L36)**　如果 $X$ 不合格，则 $\lvert G(X)\rvert\le 3$。因此，自同构群至少有四个元素的合法阵列均满足原题要求。剩下的一、二、三阶情形仍需处理。

## B　三阶旋转下的有向边分解

考虑两个固定列 $i,j$，符号分别由 $p,q$ 置换。另外三列 $k,l,d$ 循环，行置换 $r$、符号置换 $p,q$ 的三次方均为恒等。具体方向约定见 [Rotation](ReviewStatements.lean#L38-L47)。

只取 $i,j$ 上的符号都被移动的行。若某行在 $k,l,d$ 上为 $(a,b,c)$，则该行与两次旋转产生三条不同的有向边 $a\to b$、$b\to c$、$c\to a$。允许自环。不同组的边集不交，并覆盖这部分行给出的全部边。

| 两个固定列的固定符号数 | 被选中的行数 | 三边组数 |
|---|---:|---:|
| 1 和 4 | 54 | 18 |
| 1 和 1 | 81 | 27 |

[RotationBlocks](ReviewStatements.lean#L49-L62) 给出这两个特例。分解是必要条件，两个分支仍未在 Lean 中排除。

## C　十个可选原点

[Relestic 在原帖](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10561) 已经报告有一个方向的十条线各参与偶归一化交叉。这里的 [TenOrigins](ReviewStatements.lean#L64-L71) 固定第一坐标列，每个符号分别给出一个不同的原点。第二坐标列和重标号可以随符号变化。这些交叉尚无消除二循环的保证。相关基础工作包括 quietsmile 的[偶置换归一化](../../../lean/Conjectures/Goldbach/MolsTenEvenCrossNormalization.lean)与[符号相容性限制](../../../lean/Conjectures/Goldbach/MolsTenCompatibleSignRestrictions.lean)。

## Review request

**The parent problem is open in this work.** I would welcome review of A as a separate Goldbach research task and guidance on the private verification channel. The statements are in [ReviewStatements.lean](ReviewStatements.lean).

- **A. Symmetry bound.** For a strength-two, index-one array on ten symbols with five columns, count the row/column permutation pairs admitting per-column symbol permutations as in the displayed equation. If no relabelling realizes the required even cross with at least one of the three relative permutations free of 2-cycles, this group has order at most three. The kernel of the action on columns is included.
- **B. Edge decomposition.** In the specified order-three model, the rows moving in both fixed coordinates give disjoint directed three-edge blocks. Fixed-symbol counts of (1,4) and (1,1) give 18 and 27 blocks respectively. Loops are allowed. This gives a necessary constraint, leaving existence open.
- **C. Ten origins.** I checked the full-direction coverage observation previously reported by Relestic. Each first-coordinate value may have its own second direction and relabelling. No priority claim is intended.

## 复核范围和命令 · Reproduction

**可公开复核的通用定理**　[OrderThreeEdgePartition.lean](../../../lean/Conjectures/Goldbach/OrderThreeEdgePartition.lean) 只依赖 Mathlib，可独立编译和重放。它适用于任意类型上的不变有限集，假定旋转三次复原、集合内无不动点、边标记单射且首尾相接。当前未被主站收录为受信模块。

**Public theorem.** The generic tool partitions the injectively labelled edges of a finite invariant set under a cubic permutation moving each point of that set. The endpoint condition makes each block a closed walk of length three. It uses only Mathlib. The reusable definitions are in `Conjectures.Goldbach.OrderThreeEdgePartition_aux`. See [local replay output](tool-replay.txt).

From the root of this revision with its pinned dependencies and Mathlib cache installed, run the following commands.

```bash
sha256sum -c research/notes/mols-ten-order-three/SHA256SUMS
cd lean
lake build Conjectures.Goldbach.OrderThreeEdgePartition
lake env lean ../research/notes/mols-ten-order-three/CheckTool.lean
lake env lean ../research/notes/mols-ten-order-three/ReviewStatements.lean
```

**三条命题的证明范围**　公开的声明文件仅定义命题。私密包用相同文件逐项核对了证明类型，三个入口均通过本地重放与公理检查。[本地输出](local-claims-audit.txt) 供比对。744 个底层依赖分阶段核对，本次重编了两个复核入口。依照[贡献指南](../../../CONTRIBUTING.md#L41)，待正式核验的题目证明源码保留在本地。以上结果没有获得主站验收或积分。

**Statement checks.** The public definitions type-check without access to private files. Their proofs are in a separate local bundle. The same statement file was used to check all three private declarations and replay the wrapper. The local transcript is a report of that check. Independent certification of A–C requires reviewing the underlying proof sources. The 744 dependencies were checked in stages. This review rebuilt the statements and wrapper against those dependencies. There is no official acceptance or trusted import here.

| Item | Value |
|---|---|
| Lean | 4.36.0, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Local proof archive SHA-256 | `b83620608a9d0d7381ecad69d25153d5ed38d8bdac929df56a1a5d39fe716a66` |
| Dependency manifest SHA-256 | `02150854f4d29e721eec2f88d092c10b4037eb876464a22a24d30b173f21f367` |
