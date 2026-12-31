# 从 875 到 828　条带上的双向计数

本节记录从 875 降至 828 的证明。[端点与公共点](Endpoint.zh.md) 已将结论推进至 794，也排除了下文第 5 节的全部 827 点候选。

本阶段证明，对每个 $n\ge828$，实平面 $n$ 点集所确定的恰含三个给定点的直线数，最大值为

$$
T(n)=\left\lfloor\frac{n(n-3)}6\right\rfloor+1.
$$

[最终声明](../Orchard/Complete.lean) 的 `theorem_1_3` 给出上界，`orchard_exact` 给出最大值。[独立验收](../Statement.lean) 展开了从点对生成直线、去重和筛选的操作。达到 $T(n)$ 的构造沿用 [Sharp](../Orchard/Sharp.lean) 的 `attain`。$n\ge875$ 的分支沿用[移植的证明](Coverage.zh.md)。下文处理新覆盖的 **47 个点数**，并分析再往下的第一个点数。

## 1　把反例转化成两条不等式

设 $827\le n<875$，反设 $N_3>T(n)$。记

* $D=\binom n2-3N_3$ 为不在三点直线上的无序点对数。
* $Y=N_4$，$X=\sum_{k\ge5}\binom k2 N_k$，因而 $D=N_2+6Y+X$。
* $H$ 为落在至少一条含四点或更多点直线上的点数。其余点称为普通中心。这里的普通中心与普通直线是两个概念。
* 对每个中心 $p$，条带数为 $b_p$，未被条带覆盖的其他点数为 $h_p$。令 $J=\sum_p(8b_p+h_p)$。

由严格反例和整除性，$D\le n-4$。若 $3\mid n$，则 $D\le n-6$。[DepthBound](../Orchard/DepthBound.lean) 的 `rim` 从移植证明的 `regular_credit`、`rim_joint` 等引理取得一套带几何见证的条带，保留四点直线的贡献，得到

$$
J+288+360Y+67X\le90D.
$$

由 $2H\le8Y+X$ 得 $J+288+90H+22X\le90D$。本文证明的另一条不等式为

$$
\boxed{224(n-H)(n-1)+3792D\le2120J.}
$$

`Depth.bounds` 中两条不等式使用**同一套条带**。关键是把每条带的总费用限制到 2120，同时保证所有有序点对的平均费用足够高。

## 2　长条带的几何约束

一个有 $m$ 列的条带含有 $2m$ 个互异的伙伴点。每列的 $p,q_i,r_i$ 恰好组成一条三点直线，$0\le i<m$。

若最长直线含至少 38 个给定点，则 $X\ge703$，第一条估计推出 $J\le72(n-H)$。此时上游 `System.whole_step` 取 $t=9$、最低费用下界 0 即排除反例，其中 $9\cdot72\cdot9^2\le64\cdot827$。故最长直线至多有 37 点。利用上游 `smooth101`，每条不含直线分量的三次曲线上至多有 101 个给定的光滑点。

对普通中心，$m\ge38$ 时，[DepthBill](../Orchard/DepthBill.lean) 的 `supported` 从条带的分解情形得到这样的三次曲线。两排伙伴和四个辅助位置共占至少 $2m+4$ 个光滑点，故 $m\le48$。以下在该曲线光滑实点的群模型中记中心标号为 $P$，两排标号为

$$
Q_i=Q_0+i\delta,\qquad R_i=R_0-i\delta.
$$

令 $k,l$ 分别是从 $P$ 沿 $+\delta,-\delta$ 走，第一次碰到伙伴或离开给定光滑点集的步数。先前走过的两个间隔只在 $P$ 处重合，故 $2m+k+l-1\le101$。相邻辅助点给出 $k\ge2$。条带还带有一排额外的三点直线，`gap_three` 证明它们的公共点标号为 $P-2\delta$，也不在伙伴中，故 $l\ge3$。

### 从另一端看同一列

对第 $i$ 列，左端距离为 $i$，右端距离为 $j=m-1-i$。当 $i,j\ge2$ 时，若以 $q_i$ 为中心的另一条带在内部经过 $p$，上游 `Interior.transverse_inside` 利用十个公共点把它转到同一条三次曲线上，步长也是 $\pm\delta$。以 $r_i$ 为中心时同理。缺少反向内部列时，反向得分为零。

[DepthStrip](../Orchard/DepthStrip.lean) 的 `contact` 给出沿 $+\delta$ 行走的步数上界。两栏分别表示以 $q_i$、$r_i$ 为中心时，从伙伴 $p$ 出发的长度。

| 首次接触 | 第一栏 | 第二栏 |
| --- | --- | --- |
| $Q_0$ | $k+i-2$ | $\lfloor(k+i-1)/2\rfloor$ |
| $R_{m-1}$ | $\lfloor(k+j-1)/2\rfloor$ | $k+j-2$ |
| 离开点集 | $k-1$ | $k-1$ |

第一行的第一栏减 2，是因为反向条带不能走到自己的中心 $Q_i$，也不能以辅助点 $Q_i-\delta$ 为伙伴。第二栏利用相向行进的两排伙伴不能相交。沿 $-\delta$ 行走时交换两排，并用 $l$ 代替 $k$。每个方向的接触类型对所有列相同，这使得逐列估价之后可以对整个条带统一求和。

### 两次都碰到同一排

假设正向碰到 $Q_0$，负向碰到 $Q_{m-1}$。[DepthOrbit](../Orchard/DepthOrbit.lean) 的 `cycle` 证明，整排 $Q$ 连同中心两侧的间隔正好组成长度

$$
L=m+k+l-1
$$

的完整轨道。$R_0$ 不在这条轨道上。`Cycle.reserve` 证明从第二条轨道上取不超过 $L$ 个连续点，全都要另占位置。

令 $s=102-2m-k-l$。当 $s\le3$ 时，由 $k+l\ge5$ 得 $m+s+1\le L$。此时若第二排还能多走 $s+1$ 步，两条轨道就至少要占 $L+m+s+1=102$ 个光滑点，矛盾。因此，以 $q_i$ 为中心的反向条带在正负两个方向的长度还分别受 $j+s$、$i+s$ 限制。这一步由 `Cycle.limits` 和 `arm_bound` 实现。两次碰到 $R$ 排时交换两排即可。

## 3　用第三个点分配费用

用 [DepthTable](../Orchard/DepthTable.lean) 的 `score` 给距离 $(i,j)$ 打分。先排序，再把两项分别截到 24。分值只取 $0,1,7,9,12$，随两个距离单调不减，端点的分值为零。对有序对 $(p,q)$，令 $v_{pq}$ 为所有有几何见证、以 $p$ 为中心且含伙伴 $q$ 的内部列的最高分，无见证时取零。取最大值的范围在整个点集上固定。

对三点直线 $p,q,r$，交换两排不改变分值，因此

$$
A=v_{pq}=v_{pr},\quad B=v_{qp}=v_{qr},\quad C=v_{rp}=v_{rq}.
$$

令 $U_{pq}=A+\max(A,C)$。其中 $C$ 就是从第三个点 $r$ 看到的分值。若 $p,q$ 形成缺陷点对，令 $U_{pq}=0$。把普通中心的基本费用 $K_p$ 取为 28，其他中心取 0。定义

$$
w_{pq}=\max(0,K_p+U_{qp}-U_{pq}).
$$

对所有有序点对求和时，两个方向的 $U$ 相消，故总费用至少为 $28(n-H)(n-1)$。只需给每条带的费用求上界。

普通中心处，$U$ 至多为 24，截断不影响等式。由 `column_eq`，

$$
w_{pq}+w_{pr}=56+B+C+2\max(B,C)-2A-\max(A,B)-\max(A,C).
$$

右边至多为 $80-2A$。当 $A=12$ 时，精确值为 $8+B+C+2\max(B,C)$，两个反向得分都小时会进一步减少。

* $m\le37$ 时，设 $O_m=2\sum_{i=0}^{m-1}\operatorname{score}(i,m-1-i)$。`short_test` 验证 $80m-O_m\le2120$。
* $38\le m\le48$ 时，每个内部列的 $A$ 均为 12。对 $i,j\ge2$ 的列，用上一节的长度界计算 $B,C$ 的上界，并将 $B+C+2\max(B,C)$ 的上界求和为 $I$。另四个边界列保持 $80-2A$ 的估价。`cases_test` 验证 $80m+I\le2120+O_m+48(m-4)$。
* 其余中心的基本费用为零，每个伙伴的费用至多为 $24-2v_{pq}$。两端距离均至少为 18 时得分为 12，这些列不产生费用。`high_bound` 因此不需要假设该条带有三次曲线支撑。

有限检查中，$m<45$ 时忽略轨道的额外限制，将剩余位置全给负方向。$m\ge45$ 时用 $\min(s,4)$ 保留有限余量，截到 4 时不用轨道限制。由单调性，放大 $l$ 只会放宽估计。`cases_test` 共覆盖 1575 组满足前提的长度、间隔和方向类型。分值的寻找用到了线性规划，复验只需要 Lean 源码中的小整数和 `decide +kernel`，无须信任求解器。

## 4　求和与端点

中心 $p$ 有 $d_p$ 个缺陷邻点，它们一定未被覆盖。普通漏点费用至多为 52，缺陷漏点费用至多为 28。用 $h_p\ge d_p$，`account` 得到

$$
8\sum_{q\ne p}w_{pq}+1896d_p\le2120(8b_p+h_p).
$$

即使条带有重叠，上界仍成立，因为费用非负。对中心求和，利用 $\sum_p d_p=2D$，就得到第 1 节的方框不等式。

设 $\Delta=224(n-H)(n-1)+3792D-2120J$。反例要求 $\Delta\le0$。由 $J\ge0$ 及第一组估计知 $n-H\ge8$。当 $n\ge829$ 时，代入 $D\le n-4$ 得

$$
\Delta\ge85248+5328H+256(n-829)>0.
$$

当 $n=828$ 时，利用 $D\le822$ 得 $\Delta\ge275328+5552H>0$。由此排除整个新区间。端点的最大值是 $T(828)=113851$。

## 5　仅用内部列时 827 的缺口

`Depth.at827` 证明，若 $827$ 个点超过 $T(827)=113575$，则

$$
(N_2,N_3,N_4)=(823-6t,113576,t),\qquad 0\le t\le12,\qquad N_k=0\ (k\ge5).
$$

具体地，总量估计给出 $X\le6$，而任何一条五点或更多点直线就贡献至少 10，故 $X=0$。再由点对恒等式、保留 $360Y$ 的不等式及 $H\le4Y$ 得出上述 13 组可能计数。这里未声称任何一组能在实平面上实现。

从 `Depth.bounds` 还可以直接读出一个适合继续研究的条件。把 $D=823$ 和 $X=0$ 代入，令 $u=73782-360t-J\ge0$。把两条不等式相减并整理，得到

$$
23104t+185024(4t-H)+2120u\le282176.
$$

因为 $4t-H$ 计数了四点直线在给定点上的重复关联，所以最多只能有一次重复。若 $t\ge5$，连一次重复都不允许。若 $t=12$，则 $u\le2$。若 $t=0$，则 $u\le133$。因而要从第一条估计入手，证明所有这些情形都至少能再省 134 个单位就足够了。

<details>
<summary>展开查看已单独编译的两个 Lean 推论</summary>

```lean
import Orchard.DepthBound

open Orchard KyOrchard.RealRows

example (S : Finset Orchard.Point) (hn : S.card = 827) (h : 113575 < N S 3) :
    let t := N S 4
    let H := (highPoints S).card
    H ≤ 4*t ∧ 4*t ≤ H+1 ∧ (5 ≤ t → H = 4*t) := by
  have hf : orchardNumber S.card = 113575 := by rw [hn]; decide
  obtain ⟨_,_,_,_,_,hc,hr⟩ := Depth.bounds (S := S) (by omega) (by omega) (by omega)
  have hh := highPoints_bound S
  rw [Orchard.Port875.count_eq] at hh
  have he := KyOrchard.pair_equation S
  rw [hn,Port875.triples_eq] at he
  rw [hn] at hr
  norm_num at hr he
  have ht := (Depth.at827 S hn).resolve_left (by omega)
  have hx : KyOrchard.richCost S = 0 := by
    unfold KyOrchard.defects KyOrchard.ordinaryLines at he
    rw [Port875.count_eq,Port875.count_eq] at he
    omega
  dsimp only
  omega

example (t H J : ℤ) (hb : J+288+360*t ≤ 90*823)
    (hr : 224*(827-H)*826+3792*823 ≤ 2120*J) :
    0 ≤ 73782-360*t-J ∧ 23104*t + 185024*(4*t-H) + 2120*(73782-360*t-J) ≤ 282176 := by omega
```

</details>

`Depth.relaxed827` 核对了 $H=X=Y=0,D=823,J=73782$。这些整数满足 $J=8\cdot9017+2D=90D-288$，而 $\Delta=-282176$。仅凭第 1 节的不等式无法推出矛盾。

[Audit](../Audit.lean) 还核对了两行取等的计算。保持分值表的形状，令所有分值同乘 $z$，普通中心的基本费用改为 $K$，每条带上界改为 $C$。长度 37 的短条带和长度 46 的周期条带分别要求

$$
C\ge74K+48z,\qquad C\ge92K-456z.
$$

第一式乘 19，第二式乘 2，相加化简得 $7C\ge530K$。本阶段 $K=28,C=2120$ 正好取等。这一限制使上述 827 点的整数例子对所有这样的非负缩放仍能通过总量检查。它只说明单独调节这两个参数的局限。

长度 46 这一行值得单独检查。原始间隔可取 $k=2,l=3$，两次都碰到 $Q$ 排，轨道长度为 $46+2+3-1=50$。光滑点上限 101 容得下两个完整的 50 点轨道。此时还剩 5 个位置，而第二排只要再走 4 步就能填满整个轨道，所以不能直接套用 `Cycle.limits` 的矛盾。即便不把余量截到 4，按同一套计分规则算出的 $I$ 仍是 1512，这一点也在 [Audit](../Audit.lean) 中验算过。下一步可研究这种局部结构在同一个点集中能出现多少次，以及它是否会迫使其他中心产生更多漏点。

最小统一阈值目前由 [least_cutoff](../Orchard/Range.lean) 和[后续证明](Outer.zh.md)限制在 $[20,762]$。其中下界来自十九点构造。$n\ge1776$ 的等号分类和[二十点的枚举问题](../Search/README.md) 各有独立的证明范围。
