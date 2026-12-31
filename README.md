# OrchardProblem　植树问题与普通直线

针对 Ben Green 与 Terence Tao 的 [On sets defining few ordinary lines，arXiv:1208.4714v3](https://arxiv.org/abs/1208.4714v3)。

对实平面有限点集 $P$，记 $N_k(P)$ 为恰好包含 $k$ 个给定点的直线条数。本工程在 Lean 中无条件证明了定理 1.3。一个充分阈值和对应的最大值为

$$
n_0=762,\qquad
\max_{|P|=n} N_3(P)=\left\lfloor n(n-3)/6\right\rfloor+1\quad(n\ge n_0).
$$

[定理入口](Orchard/Complete.lean) 中的 `theorem_1_3` 和 `orchard_exact` 只要求 $n\ge762$。在端点 $n=762$，最大值是 **96394**。[独立验收](Statement.lean) 把计数展开为取不同点对、生成仿射直线、去重并筛选恰有三个给定点的直线。结合十九点反例，最小阈值 $n_*$ 满足 $20\le n_*\le762$。

**新增 31 个点数。** [外排与公共支撑](Research/Outer.zh.md) 排除了 $762\le n\le791$ 和 $n=793$ 的全部严格反例。原来单独解决的 $792$ 已纳入连续区间。$763$、$792$、$793$ 的最大值依次为 $96647$、$104149$、$104412$。特别是，[旧估计留下的 793 点候选](Research/Boundary793.lean) 不能由实点实现。

[Outer.upper](Orchard/OuterBound.lean) 在反向条带的外排补足第十个公共点。在严格反例假设下，对含至少 100 个给定点且没有直线分量的三次曲线，又证明它们在原点集上有相同的零点集。这使单条带费用可以按两档估计，较高一档每个中心只需计入一次。

**759 至 761 点。** [Outer.frontier](Orchard/OuterBound.lean) 证明，若存在严格反例，则恰比公式多一条三点直线，且没有五点共线。四点直线条数分别至多为 4、6、4。[候选计数与当前方法的限制](Research/Outer.zh.md) 说明了尚待排除的情形。

**证明来源与适用范围**　875 的证明来自 [ky-reflection/orchard-problem v1.1.0](https://github.com/ky-reflection/orchard-problem/tree/46a95e221073f48e6b0b34f914ef445ecb0571b7)。本项目将其完整证明依赖移植到 Lean 4.37.1。[Port875](Orchard/Port875.lean) 证明两种直线计数等价，并在本项目的点集定义上推导关键估计。独立的 [Cover1776](Research/Cover1776.lean) 在 $n\ge1776$ 时还给出等号时的陪集结构。$762\le n<1776$ 的最大值已确定，等号分类尚未覆盖这一区间。

[最小阈值](Orchard/Range.lean) 的区间已经由 Lean 验证。$n=7,11,16,19$ 各有一个超过公式的构造。$19$ 点的例子至少有 $52$ 条三点直线，公式只给 $51$。对于 $20\le n\le761$，本工程给出潜在反例必须满足的几何限制，尚未排除全部反例。对所有落在同一条三次曲线上的点集，已从 $n=20$ 开始证明上界。这里允许可约曲线和奇点。

**二十点已排除 60 条三点线。** 对任意二十个实平面点，[Degrees](Orchard/Degrees.lean) 证明 $N_3\le59$，已知构造达到 57。若存在反例，$(N_2,N_3,N_4)$ 只能是 $(13,59,0)$、$(10,58,1)$ 或 $(16,58,0)$。见[例外与适用范围](Examples.zh.md)。

**二十点的独立计算结果为 57，Lean 无条件上界为 59。** [十个搜索分支](Search/README.md)的投影归约、反转次序和部分剪枝规则已有 Lean 证明。内核还逐条排除了外部枚举导出的 76,688 条记录。[独立 Lean 枚举器](Search/Words.lean) 的 `twenty_covered` 证明真实反例必落入某个可执行的配对枚举。四点线分支已用 Lean 单独运行，并以 [quad_disjoint](Search/QuadData.lean) 验证了两份具体终点表没有匹配。还需将枚举结果与已验证的数据完整对应，见 [TwentyReduction](Orchard/TwentyReduction.lean) 的 `twenty_unlisted`。这一缺口不影响 $n\ge762$ 的证明。

[几何证明](Geometry.zh.md) 说明命题 5.3 在 $K=1$ 时的弱化形式及不可约实三次曲线的弦切群律。[覆盖与反向计数](Research/Coverage.zh.md) 说明 $875$ 的推导和 $1776$ 的等号分类。[计数与阈值](Proof.zh.md) 保留原有 $1799$ 证明的详细推导。工程另有涉及定理 1.2、1.4、1.5 和推论 1.6 的结果，完整结构定理 1.5 的正向分类仍是独立的待证问题。

## 复现与审计

工程锁定 [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1) 和 [mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/releases/tag/v4.37.1)。后者的提交为 `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`。保留 `lake-manifest.json` 可固定传递依赖。请先安装 elan、Git 和 Python 3.10 或更新版本，然后在项目根目录运行以下命令。

```sh
lean --version
python -B port875.py
lake exe cache get
lake build
lake env lean -DwarningAsError=true Statement.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Research/Boundary793.lean
lake env lean -DwarningAsError=true Search/Words.lean
```

[port875.py](port875.py) 首次运行时获取上游标签 `v1.1.0`，仅从提交 `46a95e221073f48e6b0b34f914ef445ecb0571b7` 的 Git 对象读取 `Orchard.ReverseUpper` 的 266 个传递依赖模块（含入口）。脚本将模块写入 `.lake/port875/KyOrchard`，按模块名和内容校验整个目录。清除 `.lake` 后需重新运行。已有上游 Git 仓库时，可运行 `python -B port875.py --repo PATH` 离线生成。加上 `--check` 可逐文件核对而不改写 Lean 源码。

全量构建包含约 23 MB 的十六个数据模块。需要限制并发时，PowerShell 中可在构建前运行 `$env:LEAN_NUM_THREADS = '2'`。只需定理 1.3 及其等号条件时，可运行 `lake build Orchard.Complete`，该目标不载入二十点数据。

首次获取依赖与缓存需要网络。Git 仓库包含移植脚本和本地证明。构建时从上游读取 Lean 源码后，在本机编译全部移植模块。Python 负责准备文件和辅助验收。源码入口为 [Orchard.lean](Orchard.lean)。

[Audit.lean](Audit.lean) 同时打印主要声明的类型、外部前提的定义、内核公理依赖和阈值十进制展开。最近一次运行记录见 [Verification.txt](Verification.txt)。源码没有 `sorry`、`admit`、自行声明的公理或 `native_decide`。`Statement.lean` 和 `Audit.lean` 共检查 329 条声明，`Research/Boundary793.lean` 另检查 2 条，`Search/Words.lean` 和 `Search/QuadData.lean` 分别检查 7 条和 1 条。`#print axioms` 列出的公理均限于 `propext`、`Classical.choice` 和 `Quot.sound`。**定理的参数不会出现在公理列表里**，需要一并查看 `#check` 和 `#print`。

[verify.py](verify.py) 提供可选的隔离复验。在 `lake build` 完成的工程中运行 `lake env python -X utf8 verify.py`。脚本把原有项目编译目录移出搜索路径，在临时目录重编 420 个模块（含全部 266 个移植模块），运行两份验收文件并逐项比对公理清单。旧版 793 点的边界推论和独立枚举器按上方最后两条命令另外验收。四点线分支的运行及数据检查命令见[搜索说明](Search/README.md)。脚本另输出所检查的源码和构建输入的 SHA-256，便于对照记录。可用环境变量 `ORCHARD_WORKERS` 指定隔离复验的并行进程数，默认值为 2。

## 主要结果

所有名称均在 `Orchard` 命名空间下。表内“无外部前提”允许定理本身正常的数学假设，例如点集不共线。

| 原文 | Lean 声明 | 验证范围 |
| --- | --- | --- |
| 定理 1.1 | `sylvester_gallai` | 无外部前提。最小正高度法证明每个非共线有限实点集都有普通直线 |
| 定理 1.2 | `dirac_motzkin`，`theorem_1_2` | 由 `FullStructure` 推出充分大时 $2N_2(P)\ge n$。给出 `StructureAtOne b` 时，阈值可取 $61b+109$ |
| 定理 1.2 取等 | `dirac_attain` | 无外部前提。对任意 $m\ge4$，构造 $2m$ 个非共线实点，恰有 $m$ 条普通直线 |
| 定理 1.3 具体阈值 | `orchard_real`，`orchard_max` | 无外部前提。`theorem_1_3` 和 `orchard_exact` 给出含实数下取整的上界及 `IsGreatest` 最大值 |
| 定理 1.3 构造与反例 | `attain`，`four_exceptions`，`least_cutoff` | 无外部前提。所有 $n\ge3$ 均可达到 $T(n)$。七、十一、十六和十九点的构造超过 $T(n)$，最小阈值属于 $[20,762]$ |
| 小规模与潜在反例 | `seven_exact`，`sixteen_exact`，`possible_exception`，`possible_sizes` | 七点最大值为 6，十六点最大值为 37。给出 $n\ge20$ 时潜在反例的三次曲线与陪集限制 |
| 三次曲线与附近的点集 | `all_cubics`，`near_irreducible`，`near_reducible` | $n\ge20$ 时同一三次曲线上的点集满足上界。若有 $b$ 个曲线外点，不可约时 $n\ge10b+32$ 足够，可约时 $n\ge7b+16$ 足够 |
| 删点和补点 | `edited_coset`，`one_replacement` | 给出对删除数和添加数的统一条件。$n\ge20$ 时，从闭合陪集中任意替换一个点不能构成反例 |
| 二十点 | `twenty_upper`，`twenty_refined`，`twenty_split`，`twenty_sixteen`，`twenty_centres` | 无条件上界为 59，并给出三种候选的投影和普通直线关联限制 |
| 二十点的投影和证书 | `Gaps.clean_paths`，`Gaps.short_paths`，`Gaps.Words.twenty_covered`，`Gaps.Cert.catalogue_excluded`，`Gaps.twenty_unlisted` | 反例必须有指定预算的两条路径，且不能满足任何一条导出记录的关联条件。尚待证明两侧操作串的所有可实现匹配均由导出表覆盖 |
| 普通直线 | `ordinary_four_mul` | 若 $n$ 为 4 的正倍数且没有四点共线，则 $N_2\ge n/2+1$ |
| 第 9 节等号 | `extremal_coset`，`extremal_iff` | 无外部前提。对 $n\ge 1776$，达到 $T(n)$ 当且仅当是满足 $3g\in H$ 的三次曲线陪集 $H+g$ 并且 $N_2(P)<n$ |
| 定理 1.4 | `theorem_1_4` | 由 `FullStructure` 得到至多 $BK$ 个例外点，可约三次曲线也允许 |
| 定理 1.5 正向 | `FullStructure` | 已形式化命题，尚未证明。三类模型为共线集、正多边形及其方向点、三次曲线陪集 |
| 定理 1.5 逆向 | `model_bound` | 对任一模型 $X$ 和点集 $P$，无外部前提证明 $N_2(P)\le(10+2\lvert X\triangle P\rvert)\lvert P\rvert$。若修改数为 $O(K)$ 且 $K\ge1$，得到 $O(Kn)$ |
| 推论 1.6 | `corollary_1_6` | 由 `FullStructure` 推得，每个 $\varepsilon>0$ 对充分大的 $n$ 至多须修改 $\varepsilon n$ 个点。所得模型满足 $N_2(X)\le \lvert X\rvert+21$ |

推论中的增长条件写为 $K\ge1,\ \exp(\exp(K^d))\le n$，即 $K\le(\log\log n)^{1/d}$。这里沿用修改后点集的大小 $|X|$ 来表述模型的普通直线数。定理 1.2 的阈值依赖单独的结构常数，$762$ 只用于定理 1.3。

## 定理 1.3 的证明入口

[Complete.lean](Orchard/Complete.lean) 给出的上界类型如下。对 $n\ge3$，$\lfloor\cdot\rfloor_+$ 在这里与通常的向下取整相同。

```lean
theorem theorem_1_3 (P : Finset (ℝ × ℝ)) (hn : 762 ≤ P.card) :
    N P 3 ≤ ⌊(P.card : ℝ) * (P.card - 3) / 6⌋₊ + 1
```

* [Port875](Orchard/Port875.lean) 的 `count_eq` 对所有重数证明行列式定义和仿射子空间定义给出相同的直线数，`attainable_eq` 证明可达值集合相等。`maximum` 将上游的 [maximum_from_875](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/ReverseUpper.lean) 转换为本项目的最大值定理。
* [Outer.upper](Orchard/OuterBound.lean) 证明 $762\le n<794$。每个普通中心的基本权重为 $26$，对同一中心的所有条带按每条 $1812$ 计费，另有至多 $101$ 个中心各需 $109$ 的一次性补额。反向求和得到 $208(n-H)(n-1)+3208D\le1812J+88072$。
* [Edge.upper](Orchard/EndBound.lean) 的逐条带上界为 $290$，基本权重为 $4$。得到 $16(n-H)(n-1)+258D\le145J$ 后，在 $n=792$ 用 $D\le786$，在 $794\le n<828$ 用 `Edge.margin` 得出矛盾。
* [Depth.upper](Orchard/DepthBound.lean) 用每个条带的上界 $2120$ 和每个普通中心的基本权重 $28$，得到 $224(n-H)(n-1)+3792D\le2120J$。在 $n=828$ 使用 $D\le822$，在 $829\le n<875$ 用 `Depth.margin` 排除反例。可达性来自 [attain](Orchard/Sharp.lean)。
* `Port875.upper` 对 $875\le n<986$ 由 `strip_bounds` 取得同一几何配置的两项估计，`margin` 证明右端允许值至少短缺 $8+3058H+88(n-875)$，其中 $H$ 是落在至少一条含四点或更多点直线上的点数。对 $n\ge986$，直接使用已移植的 [upper_from_986](https://github.com/ky-reflection/orchard-problem/blob/v1.1.0/Orchard/RimUpper.lean)。
* [Cover1776](Research/Cover1776.lean) 将本地的扫线估计与三种整数权重结合，得到 `competitive_exact`。下面各项说明这一路线的基础。
* [Prices](Orchard/Prices.lean) 给出总数至多 $19n$ 的完整覆盖。[Blocked](Orchard/Blocked.lean)、[Front](Orchard/Front.lean) 和 [Savings](Orchard/Savings.lean) 在扫线图中计算相邻交点的贡献，加强部分覆盖的估计。[Joint](Orchard/Joint.lean) 同时估计起点和中断，把权重为 9 时的系数从 824 降到 813。[ConicRuns](Orchard/ConicRuns.lean) 利用未覆盖的直线与二次曲线的交数，把不含直线分量的二次曲线上的点数限制在 115 以内。
* [Refine](Orchard/Refine.lean) 用权重 $135,43,9$ 依次控制长直线的影响、找到至少含 137 个点的不可约三次曲线、把曲线外点数压到 136 以内。[Pencil](Orchard/Pencil.lean) 和 [Extremal](Orchard/Extremal.lean) 再证明取等时不会留下曲线外点。这给出了原先从 $n=1799$ 起的统一论证。
* `intermediate : IntermediateStructure` 在 [LocalCover](Orchard/LocalCover.lean) 中证明。[命题 5.3](https://arxiv.org/pdf/1208.4714v3#page=36) 的第二种覆盖只保留直线并集外的点数上界。`proposition_5_3_weak` 展开三个分支。利用这三个分支得到的旧阈值 $2^{134}$ 保留在 `coarseThreshold` 中。新证明直接使用局部覆盖的计数，避开了三分支中的大常数。
* `cubic_law : CubicLaw` 在 [GroupLaw](Orchard/GroupLaw.lean) 中证明。先证明存在光滑实拐点，再化到 Weierstrass 方程，用 mathlib 的光滑点群实现 [GroupChart](Orchard/Structure.lean)。包含带奇点的不可约三次曲线和无穷远点。见[原文第 2 节](https://arxiv.org/pdf/1208.4714v3#page=15)。
* [Torsion](Orchard/Torsion.lean) 的 `GroupChart.torsion` 证明两种挠点界。[Extremal](Orchard/Extremal.lean) 与 [Cosets](Orchard/Cosets.lean) 给出刚性和等号条件。计数部分的参数化引理保留在名称后缀为 `_of_inputs` 或 `_of_geometry` 的声明中。
* [Asymptotic](Orchard/Asymptotic.lean) 的 `main_results` 另行研究完整分类的推论。这里的 `FullStructure` 不出现在定理 1.3 的证明链中。

用 PowerShell 对所有项目模块额外执行内核重放时，可用以下命令限制同时导入 mathlib 的任务数。

```powershell
$env:LEAN_NUM_THREADS = '1'
lake env leanchecker -v KyOrchard
lake env leanchecker -v Orchard Research
```

## 阅读代码

* [Sweep](Orchard/Sweep.lean)、[Wedge](Orchard/Wedge.lean)、[Match](Orchard/Match.lean)、[Count](Orchard/Count.lean) 和 [Ends](Orchard/Ends.lean) 证明直线排列中的三角形计数和末端损失估计。[Chasles](Orchard/Chasles.lean)、[Hexagon](Orchard/Hexagon.lean)、[Strip](Orchard/Strip.lean) 和 [Run](Orchard/Run.lean) 证明单条三次曲线沿规则排列延伸。[StarCover](Orchard/StarCover.lean)、[ConicCover](Orchard/ConicCover.lean) 和 [Intermediate](Orchard/Intermediate.lean) 完成三种覆盖的计数。
* [Odd](Orchard/Odd.lean)、[SmoothFlex](Orchard/SmoothFlex.lean) 和 [SingularFlex](Orchard/SingularFlex.lean) 分别处理连续奇函数和两类实拐点。[Normal](Orchard/Normal.lean)、[WSPoints](Orchard/WSPoints.lean) 和 [WSChords](Orchard/WSChords.lean) 证明标准形、光滑点对应和弦切关系。[Intersection](Orchard/Intersection.lean) 给出所需的交点数上界。
* [Plane](Orchard/Plane.lean) 使用 `Finset (ℝ × ℝ)` 和真正的仿射直线，同一条线只计一次。[Transport](Orchard/Transport.lean) 证明射影换坐标保持每个 $k\ge2$ 的 $N_k$。[Sylvester](Orchard/Sylvester.lean) 给出定理 1.1。
* [Defect](Orchard/Defect.lean) 的 `missing_matching` 是显式计数的关键。[Triples](Orchard/Triples.lean)、[Chords](Orchard/Chords.lean)、[Pencil](Orchard/Pencil.lean) 和 [Threshold](Orchard/Threshold.lean) 分别处理重复点、几何三点线、例外点和阈值运算。
* [Polar](Orchard/Polar.lean)、[Discriminant](Orchard/Discriminant.lean) 和 [Tangents](Orchard/Tangents.lean) 证明奇点至多一个，并用次数至多六的非零判别式控制切线条数。
* [CubicParam](Orchard/CubicParam.lean) 与 [Sharp](Orchard/Sharp.lean) 给出循环群的平面实现。[Cosets](Orchard/Cosets.lean) 保留陪集中的实际拐点数，并验证 v3 命题 2.6 平移计数的两个例外。[Seven](Orchard/Seven.lean) 逐条验证七点反例。[Algebraic](Orchard/Algebraic.lean)、[Certificate](Orchard/Certificate.lean) 和 [Examples](Orchard/Examples.lean) 用精确代数坐标验证其余三个反例。[Small](Orchard/Small.lean) 证明最小阈值至少为 20，[Extensions](Orchard/Extensions.lean) 研究在三次曲线陪集上增加点能否产生其他反例。
* [Diagonal](Orchard/Diagonal.lean)、[AllCubics](Orchard/AllCubics.lean) 和 [Nearby](Orchard/Nearby.lean) 给出三次曲线上的上界和曲线外点的限制。[Edits](Orchard/Edits.lean) 允许同时删点和补点。[Twenty](Orchard/Twenty.lean) 用偶数点集的关联计数筛选二十点反例。
* [Axes](Orchard/Axes.lean) 把普通直线送到无穷远。[Gaps](Orchard/Gaps.lean) 和 [Wiring](Orchard/Wiring.lean) 跟踪投影次序中相邻点的升降。[Sector](Orchard/Sector.lean)、[Matching](Orchard/Matching.lean) 和 [Degrees](Orchard/Degrees.lean) 由两侧分别计数排除二十点的 60 条三点线。[IncidenceTests](Orchard/IncidenceTests.lean) 证明无基准线时的选点定理、帕普斯共线性和正数乘积的排除判据。
* [SearchPath](Orchard/SearchPath.lean) 处理反转交换与分数剪枝。[ChartPaths](Orchard/ChartPaths.lean) 处理有基准线的投影。[Prefix](Orchard/Prefix.lean)、[Single](Orchard/Single.lean)、[Arcs](Orchard/Arcs.lean)、[Flanks](Orchard/Flanks.lean) 和 [Pivot](Orchard/Pivot.lean) 处理无基准线的分支。[TableCheck](Orchard/TableCheck.lean) 和 [Realize](Orchard/Realize.lean) 解释并排除[表中](Orchard/Catalogue.lean)的已列记录。
* [Polygon](Orchard/Polygon.lean)、[Wheel](Orchard/Wheel.lean)、[PolygonFacts](Orchard/PolygonFacts.lean) 和 [Even](Orchard/Even.lean) 处理正多边形及方向点。[Ordinary](Orchard/Ordinary.lean) 和 [Regular](Orchard/Regular.lean) 控制增删点对普通直线的影响。
* [Geometry](Orchard/Geometry.lean) 中的三次式是非零三线性型的对角取值，`irred` 排除整条实射影直线。有限射影模型和给定点集用共同仿射坐标图表示。[Consequences](Orchard/Consequences.lean) 和 [Corollary](Orchard/Corollary.lean) 处理结构定理的应用。
