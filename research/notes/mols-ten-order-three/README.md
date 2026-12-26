# 十阶五列正交阵列的三阶情形与反例群阶上界

XFDG · 2026-12-27 · [主站题面](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-mols-ten-cross-avoiding-shared-transpositions) · [原题讨论 #10561](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10561) · [English](#review-request)

**本地 Lean 结论**　若原题有反例，其完整自同构群只能有 **1 或 2** 个元素。上一版保留的三阶情形已经排除。**原题仍未解决**，一阶、二阶反例仍待排除。这份研究记录尚未经过主站验收。

## 希望独立复核的命题

设 $X$ 有 100 行、5 列，每列取值于十个符号。任取两列，100 行恰好覆盖全部 100 个有序符号对各一次。

如果存在题设允许的列置换和逐列符号重标号，使交叉归一化中的 $b,c$ 均为偶置换，并且 $b,c,c\circ b^{-1}$ 至少有一个不含二循环，就称 $X$ 合格。精确的交叉等式见 [Normal 和 Good](ReviewStatements.lean#L19-L28)。

令 $G(X)$ 由所有满足下式的行、列置换对 $(r,\sigma)$ 组成。要求存在逐列符号置换 $p_i$，使所有 $t,i$ 都满足

$$
X_{r(t),\sigma(i)}=p_i(X_{t,i}).
$$

每对 $(r,\sigma)$ 只计一次，包含恒等对。这里计的是完整群，单看列置换的像会漏掉固定每一列的对称。

| [Lean 命题](ReviewStatements.lean#L73-L102) | 结论 | 本地核验依据 |
|---|---|---|
| D · `OrderThree` | 完整群恰有三个元素的阵列合格 | `Remaining43.three` |
| E · `CounterexampleOrders` | 反例的完整群阶为 1 或 2 | `Remaining43.cases_left` |
| F · `FaithfulOnColumns` | 若反例的某个自同构固定每一列，其行置换必为恒等 | `Tree41.pure` |
| G · `ProjectionOrders` | 任取三列，两个群阶满足下文的联合限制 | `Group218.paired` |

**申请优先复核 E**，请维护者评估能否单独立题并指明私密核验渠道。 D 直接处理三阶，E 将它与[先前上界 A](https://github.com/XFDG/goldbach-proofs/blob/6a1073c32763c8fea01162eb112d633941ef805a/research/notes/mols-ten-order-three/README.md)合并。F 还说明，二阶反例的唯一非恒等对称必定移动列。

### 为什么三阶可以排除

考虑列作用 $\rho:G(X)\to S_5$，令 $K=\ker\rho$。若完整群有三个元素，核的阶只能是 1 或 3。

1. 当核平凡时，列作用的像有三个元素。更一般地，`R34.projected_three` 证明，核平凡且像的阶被 3 整除时，题设结论成立。
2. 当核有三个元素时，存在固定每一列、但移动某些行的自同构。`Tree41.pure` 已覆盖所有具有这种对称的阵列。该步骤先在 Lean 内证明剩余边界编码表的覆盖，再对表内 1,822 个编码分 114 批核验，最后由 `Book41.close` 汇总。覆盖与逐项排除缺一不可。

因此任何三阶反例都会产生矛盾。结论没有排除合格阵列具有三阶对称，也没有断言五列阵列存在。

### 三列投影的区别

任取三个不同的列，得到一个以行、列、符号为三个角色的拉丁方。记 $m$ 为只允许分别重标三个角色时的自同位群阶，$n$ 为还允许交换角色时的主同位群阶。G 只要求原来的五列阵列满足两两投影双射，无须假设它是反例。

$$
(m\mid 4 \,\land\,n\mid 24)\quad\lor\quad(m=3 \,\land\,n\mid 18).
$$

所以 $m\in\lbrace 1,2,3,4\rbrace$ 且 $n\le 24$。G 不要求三列上的对称能延伸到全部五列，故这里仍允许 $m=3$。四个不动点的三阶投影核验涉及 68,842 个代表，另有从满足该不动点条件的投影归约到这份清单的证明。这个计数与完整群证明的 1,822 个边界编码分属两项检查。

## 上一版的辅助结果

A · [SymmetryBound](ReviewStatements.lean#L30-L36) 给出的上界为 3，现已由 E 加强。以下保留 B、C 的定义、工具及归属。

### B　三阶旋转下的有向边分解

考虑两个固定列 $i,j$，符号分别由 $p,q$ 置换。另外三列 $k,l,d$ 循环，行置换 $r$、符号置换 $p,q$ 的三次方均为恒等。具体方向约定见 [Rotation](ReviewStatements.lean#L38-L47)。

只取 $i,j$ 上的符号都被移动的行。若某行在 $k,l,d$ 上为 $(a,b,c)$，则该行与两次旋转产生三条不同的有向边 $a\to b$、$b\to c$、$c\to a$。允许自环。不同组的边集不交，并覆盖这部分行给出的全部边。

| 两个固定列的固定符号数 | 被选中的行数 | 三边组数 |
|---|---:|---:|
| 1 和 4 | 54 | 18 |
| 1 和 1 | 81 | 27 |

[RotationBlocks](ReviewStatements.lean#L49-L62) 给出这两个特例。分解本身是必要条件。上面的完整群结论还用到了其他证明步骤。

### C　十个可选原点

[Relestic 在原帖](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10561) 已经报告有一个方向的十条线各参与偶归一化交叉。这里的 [TenOrigins](ReviewStatements.lean#L64-L71) 固定第一坐标列，每个符号分别给出一个不同的原点。第二坐标列和重标号可以随符号变化。这些交叉尚无消除二循环的保证。相关基础工作包括 quietsmile 的[偶置换归一化](../../../lean/Conjectures/Goldbach/MolsTenEvenCrossNormalization.lean)与[符号相容性限制](../../../lean/Conjectures/Goldbach/MolsTenCompatibleSignRestrictions.lean)。

## Review request

**The parent problem remains open.** I would welcome independent review of [E](ReviewStatements.lean#L77-L80) as a separate task on the Goldbach desk and advice on the private verification channel.

- **D–F.** For a five-column strength-two array of index one on ten symbols, let $G(X)$ be the group of row and column permutation pairs in the displayed equation. A counterexample must have full group order one or two, with faithful action on the five columns. At order three, either the action on columns is faithful or every column is fixed. Both cases now imply the desired cross.
- **G.** For any three distinct columns of a valid five-column array, the autotopism and paratopism group orders $m,n$ satisfy the paired divisibility bounds above. The definition of a projection symmetry does not require an extension to all five columns.
- **Earlier work.** The [previous revision](https://github.com/XFDG/goldbach-proofs/blob/6a1073c32763c8fea01162eb112d633941ef805a/research/notes/mols-ten-order-three/README.md) documents A–C, including the directed edge decomposition and Relestic’s ten-origin observation.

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

### 本地核验边界 · Scope of verification

[命题文件](ReviewStatements.lean)只定义 A–G。上述命令可核对定义、文件摘要和通用分解工具。题目相关证明依照[主仓贡献指南](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/CONTRIBUTING.md)保留私密。[D–G 类型与公理记录](order-three-audit.txt)来自将本版公开定义对接到已有私密证明的两个入口。[旧记录](local-claims-audit.txt)对应上一版 A–C。

D–F 的私有归档含 1,768 个项目模块。封存时逐一核对对象摘要，从解包副本重新编译并重放其中五个模块，其他依赖复用已核对的缓存。G 使用另一组依赖。下表归档摘要只对应 D–F 所用的原始证明图，不包含 G 或后加的声明核对入口。

The public file defines the propositions. The local transcript records the types, axioms and LeanChecker replay of the two private wrappers against previously checked dependencies. Independent verification of the problem-specific proofs requires those private sources. The archive identified below covers the original D–F proof graph only. Five of its 1,768 project modules were rebuilt from the unpacked snapshot during the archive check. There has been no official acceptance.

| Item | Value |
|---|---|
| Lean | 4.36.0, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Frozen parent statement SHA-256 | `69fb87a3b241d3ed3e3fe5819215af7ada30edf755d7d9d515a022ceee5d305f` |
| D–F proof archive SHA-256 | `e84cfa86a8e3368d216dc68e5d65dc30f579e7b142f04a2af5be2145ab1f716b` |
| D–F module manifest SHA-256 | `50afb935bf8748fcdd436986ba1319dab35cf3f12a9458b099e455ebf3fa6dcb` |
