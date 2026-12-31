# 植树问题的 875 阶段与覆盖估计

本文记录上游移植和独立的等号分类。后续的[条带双向计数](Depth.zh.md) 和[端点与公共点](Endpoint.zh.md)把本仓库的最大值阈值先后降到 $828$ 和 $794$。[外排与公共支撑](Outer.zh.md) 进一步降到 $762$，等号分类的阈值仍为 $1776$。

检索日期为 2026 年 12 月 28 日。设 $P\subset\mathbb R^2$ 有 $n$ 个互异点，$N_j$ 是恰含 $j$ 个点的直线条数，$T(n)=\lfloor n(n-3)/6\rfloor+1$。

**本仓库已在 Lean 4.37.1 中验证了从 875 起的最大值定理。** 该证明来自公开 Lean 项目 [ky-reflection/orchard-problem v1.1.0](https://github.com/ky-reflection/orchard-problem/tree/v1.1.0)。核对版本为 [46a95e2](https://github.com/ky-reflection/orchard-problem/commit/46a95e221073f48e6b0b34f914ef445ecb0571b7)。上游使用 Lean 4.36.0。这里固定提交移植证明，验证范围包括从实平面点集构造条带、反向计数、较大点数的分支和达到公式的构造。

[移植脚本](../port875.py) 从该提交读取 `Orchard.ReverseUpper` 及其全部本地依赖，共 242 个 `Orchard` 模块和 24 个 `research/triples` 模块。为与本仓库共存，脚本迁移模块头和导入路径，将 `Orchard` 前缀改为 `KyOrchard`，去掉上游的 `#print axioms` 输出命令。十九点证书的 `arm` 和 `throughCenter` 两个辅助定义改为公开，以便新版模块系统归约公开的 `marked`。证明项从源码重新编译。上游项目根目录未附许可文件，本仓库只发布迁移程序和本地证明，构建时从上游获取源码。

[Port875.lean](../Orchard/Port875.lean) 的 `line_eq` 证明不同的两点按行列式定义的直线与仿射直线包含同样的点。由 `carrier_injective`、`lines_of_size_eq` 和 `count_eq`，两种定义对任意重数给出相同的去重计数。`formula_eq` 比较整数除法与自然数除法，`attainable_eq` 证明整个可达值集合相等。上界和最大值有两个可分开检查的入口。`upper` 在 875 至 985 的区间直接使用几何估计，`maximum` 直接移植上游的最大值证明。

## 1　哪些区间有哪种证据

| 范围 | 结论与适用条件 |
|---|---|
| $n\ge875$ | [Maximum 的定义](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/Basic.lean) 对实平面点集取可达值的最大元。[maximum_from_875](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/ReverseUpper.lean#L31-L52) 只有点数假设。连同 [19 点达到 52 条的构造](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/NineteenResult.lean)，这一步给出最小连续阈值属于 $[20,875]$。|
| $n\ge1776$ | [本地补充证明](Cover1776.lean) 同时证明最大值和极值集的陪集结构，使用本仓库 Lean 4.37.1，不依赖外部项目。|
| $n\ge75$ | 对方的 [Lean 数值排除](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/research/triples/orchard_75.lean) 仍需证明每个几何反例都能产生规定的输入。[未完成的几何归约](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/research/triples/geometry-audit.md) 包含同时成立的计数界和整数标号。|
| $n=60$ 或 $n\ge62$ | [研究草稿](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/research/triples/README.md) 在附加几何条件下给出数值排除，61 单独留下。|
| $n=20$ | 对方的 [小规模结果登记表 S20](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/docs/formalization/SMALL_CASES.md) 记录了 Lean 上界 59 和工作稿上界 58。58 条的分支只排除了一部分。|

## 2　能直接借用的覆盖估计

[Green–Tao 命题 5.1](https://arxiv.org/pdf/1208.4714v3#page=32) 对普通线数至多 $Kn$ 的点集给出 $500K$ 条三次曲线覆盖。这里研究更强的前提 $N_3\ge T(n)$，特别区分严格反例和等号。

在严格反例 $N_3>T(n)$ 中，记

$$D=\binom n2-3N_3\le n-4.$$

$H$ 为落在至少一条四点或更多点直线上的点数。以 $p$ 为中心时，将一段连续的规则方向及其对应点称为一个条带。每个条带有一条过 $p$ 的三次曲线包含其全部对应点。令 $b_p$ 为条带数，$h_p$ 为除 $p$ 外未分配给这些条带的点数。对 $n\ge12$，[rim_charge](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/RimUpper.lean#L21-L40) 及其 [计数说明](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/docs/formalization/RIMS.md) 给出

$$J=\sum_p(8b_p+h_p),\qquad J+288+90H\le90D.$$

**推论。** 某个中心的 $8b_p+h_p$ 至多为 89。若 $n<648$，则至多为 88。由 [条带的支撑曲线](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/StripSystem.lean)，实际漏点数至多为 $h_p$。将漏点每八个分一组，连同中心共至多九点，由 [九点插值](../Orchard/Interpolation.lean#L86) 再取一条三次曲线。这样总条数至多为 $\lceil(8b_p+h_p)/8\rceil$，分别得到 **12 条和 11 条**。这些曲线可以可约，均过同一个中心。只保证逐点覆盖。此推论是本次换算，见第 4 节中的条件定理。

**875 的关键。** 在 $875\le n<986$，[覆盖分量的计数](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/CrossPopulation.lean) 先排除过大的曲线。对有序点对 $(p,x)$，把从两个方向看到的条带长度分别计分，加入反对称的分差。对所有有序点对求和，分差相消。每个条带的有限估计给出系数 1277，[反向计数](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/docs/formalization/REVERSE.md) 导出

$$128(n-H)(n-1)+2122D\le1277J.$$

将 $J$ 的上界和 $D\le n-4$ 代入，左边减去右边至少为

$$8+3058H+(n-875)\big(128(n-H)-936\big).$$

由于 $J\ge0$，有 $n-H\ge8$。`Port875.margin` 因此给出下界 $8+3058H+88(n-875)$，与反向计数矛盾。最紧的数值情形 $n=875,H=0,D=871,J=78102$ 只多 8，`Port875.boundary` 对它作独立验算。$n\ge986$ 由[前一阶段的论证](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/RimUpper.lean) 处理。这一阈值只保证最大值。对方 [缺陷数至多 $n$ 的分类](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/research/translation/StrongOrchard.lean#L52) 从 1800 起成立。

还有一项适用于已知曲线的结果。若一条不含直线分量的三次曲线上有 $m$ 个原点为光滑点，其余 $k=n-m$ 个点包括可能的奇点，则 $m\ge70$ 且 $m\ge4k+14$ 已足够推出上界，也可单独用 $70m\ge239k+10200$。[RestoreUpper.lean](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/RestoreUpper.lean)

## 3　其他文献和二十点完备性

* [Sarkar，定理 1.5 和第 11 节](https://arxiv.org/pdf/2612.21250#page=27) 在每条直线上至多 $k$ 个点、$k$ 固定、$n$ 充分大、$N_2\le\eta_k n^2$ 时，得到一条不可约三次曲线，漏点数至多 $C_k(1+N_2/n)$。文中没有给出小规模的起始值。单由 $D\le n-4$ 得到的长直线限制会随 $n$ 增长。
* [Thrubwell，附录 A 推论 A.3](https://hexagonmath.org/pdf/2612.01655v1#page=54) 对固定共线点上限讨论全部共线三元组。四点线在该指标中贡献四个三元组，在 $N_3$ 中贡献零。[投稿页](https://hexagonmath.org/2612.01655v1) 标明 AI 生成，未列出经人核阅的部分。
* [Elekes–Szabó，定理 2.2](https://arxiv.org/pdf/1302.5777#page=3) 要求点集已经在一条固定次数的不可约代数曲线上，不能直接从一般点集导出小阈值。
* 二十点的 [three_directions_20](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/SmallDirections.lean) 只在至少 59 条时适用。它可作为独立归约交叉核对 59 条分支。对于 58 条，直接缺口仍是[本项目的匹配完备性](../Search/README.md)。
* [Haislip，第 8 节](https://hexagonmath.org/pdf/2612.03837v1#page=10) 及其 [Lean 仓库](https://github.com/michaelhaislip/13-line-arrangements-public) 提供了在内核中合并同构搜索状态的先例。处理的是 13 条直线和 24 个三重点。值得借鉴的是合并前后保留全部可实现分支的证明。对二十点反转路径，状态等价还须保留可续接操作、终点匹配和剪枝条件。

## 4　本地独立分类与复核

[Cover1776.lean](Cover1776.lean) 是基于本仓库 bcd985b 的独立补充。运行 `lake build Research.Cover1776` 可单独构建。两条证明的关键声明见[公理检查摘录](CoverageCheck.txt)，完整复核步骤见[项目说明](../README.md)与[验证记录](../Verification.txt)。

* `fifteen` 和 `sixteen` 在 $N_3\ge T(n)$、$n\ge3$ 时分别给出至多 15 条三次曲线的逐点覆盖和至多 16 条过同一中心的逐点覆盖。它们不要求每条经过中心的直线都完整落入同一个成员，因而与原有 `cover19` 的逐线覆盖有区别。
* `Competitive.joint_price` 将同一对扫线方向的起点界和联合估计相加。令 $k\ge9$，$s_p$ 为保留的曲线数，$q_p$ 为漏点数，$\delta$ 沿用[原证明](../Proof.zh.md)的定义。新的不等式为
$$6\sum_p(ks_p+q_p)+(8k+30)\delta+54k\le(82k+75)n.$$
* 取长直线截断值 18。若所有不可约三次曲线都至多有 134 个点，每条覆盖曲线在截断后除中心外至多贡献 133 个点。原来的权重 133 和 43 排除了这种情况。设最大不可约三次曲线含 $v\ge135$ 个点，删点数为 $z$。`balance` 得到 $6v(n-v)+3346z+432\le759n$。若 $135\le v\le137$，必有 $z<19$，故 $z=0$。
* 在 $v=135,136,137$ 时分别选 $k=14,10,9$。曲线上中心的 $ks_p+q_p$ 分别至少为 $196,140,117$，曲线外中心分别至少为 $205,150,137$。这些界使用 $n-1\le(v-1)s_p+q_p$，曲线外再用 $v\le9s_p+q_p$。代入上式，在 $n=1776$ 时三组下界分别超出允许值 $5898,1260,30$，之后差值递增。因此 $v\ge138$，再用 `balance` 得到 $n-v\le137$。`exact_maximum` 与 `competitive_exact` 分别给出最大值和极值结构。
* `external_cover_test` 假设已取得相应的加权覆盖。`ReverseTest.allowance` 复核 1277 的两个有限范围并验证 $m=47$ 取等。`reverse_gap` 从两个计数不等式推出矛盾。这三项各自只处理所列前提。875 的完整上界另由 `Port875.strip_bounds` 从几何反例同时导出两项估计，再用 `Port875.margin` 排除。
