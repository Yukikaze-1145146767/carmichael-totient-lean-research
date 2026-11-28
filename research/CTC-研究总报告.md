# Carmichael 欧拉函数猜想研究总报告

2026 年 11 月 28 日

Carmichael 欧拉函数猜想（CTC）断言，对每个正整数 $a$，都有一个不同的正整数 $b$ 满足 $\varphi(b)=\varphi(a)$。猜想仍未解决。本文给出同值伙伴的显式构造和适用范围、按比值分类的全部同值数对，以及单原像值与最小反例必须满足的条件。

[成果索引](#成果索引) · [127 的三个分支](#127-的三个分支) · [有限计算与搜索证书](#有限计算与搜索证书) · [公理与验证范围](#公理与验证范围) · [外部进展](#外部进展) · [展望](#展望)

**有界同值伙伴定理。** 若 $x$ 是 $4$ 的正倍数，且不被 $3557^2,3823^2,37339^2$ 中任何一个整除，则存在与 $x$ 不同的偶数 $y$，满足 $\varphi(y)=\varphi(x)$ 和 $2x/3\le y\le3x/2$。在区间 $[x/C,Cx]$ 的表述中，$x=4$ 给出最优常数 $C=3/2$。[证明及八个显式替换](127-素因子平方与原像.md#同值偶数可以取多近)

对任一既约比值 $a/b$，按素数递减分解成 $\prod_p(p/(p-1))^{e_p}$，可以判定是否存在 $\varphi(y)=\varphi(x)$ 且 $y/x=a/b$ 的数对。只要存在，就能求出两个互素的平方自由整数 $D,E$，使全部解恰为 $(x,y)=(bDt,aDt)$、$\gcd(t,E)=1$。这个判据同时给出单条替换的最小样例、完整适用范围和自然密度。[比值分类与证明](127-素因子平方与原像.md#一个给定比值究竟覆盖哪些整数)

下文用 $n$ 表示假设存在的最小反例。它是 $\varphi(n)$ 的唯一正整数原像，而每个比它小的正整数都有同值伙伴。记 $S(x)$ 为 $x$ 的素因子集合，$\nu_q(x)$ 为素数 $q$ 在 $x$ 中的指数。

对任意单原像值 $m$，有 $n\varphi(m)\le m^2$，且取等当且仅当 $m=\varphi(n)$。因此 $\varphi(n)$ 的每个正真约数若有原像，便至少有两个。若 $127^2\parallel n$，则 $37339^2\mid n$，且 $\varphi(n/127^2)$ 至少有三个原像。对 $2\le\nu_{127}(n)\le6$ 的全部情形，至少有 $37339,870967,602224603,98334674299$ 之一的平方整除 $n$。[较小函数值定理与证明](最小反例与较小函数值.md) · [$127$ 的平方整除与前五层](127-素因子平方与原像.md) · [较小函数值的 Lean 定理](../CTC/SmallerTotientFiber.lean) · [平方整除转移的 Lean 定理](../CTC/CofactorTransfer.lean)

## 成果索引

对任意正整数 $x$，只要 $3557^2,3823^2,37339^2$ 均不整除 $x$，就存在 $y\ne x$ 满足 $\varphi(y)=\varphi(x)$。这里 $x$ 无需满足最小性。对最小反例还有二选一结论：$127\mid n$ 蕴涵 $3557^2\mid n$ 或 $37339^2\mid n$。[三素数判据与完整证明](127-素因子平方与原像.md#对任意输入的三素数判据)

| 路线 | 主要结论 | 证明与证据 |
|---|---|---|
| 模 $8$ 归约 | CTC 等价于每个 $a\equiv4\pmod 8$ 都有同值伙伴。若 $4\mid a$ 且 $a$ 有同值伙伴，则 $2a$ 也有同值伙伴。 | [倍增与归约](../CTC/Reduction.lean) |
| 完整逆欧拉函数 | 对 $m>0$ 和有限素数集 $\mathcal S$，令 $D=\prod_{q\in\mathcal S}(q-1)$、$R=\prod_{q\in\mathcal S}q$。当且仅当 $D\mid m$ 且 $S(m/D)\subseteq\mathcal S$ 时，存在素因子集合恰为 $\mathcal S$ 的原像，且唯一原像为 $R(m/D)$。CTC 等价于每个非空原像集合至少含两个元素。 | [支持集定理](../CTC/SupportParametrization.lean) |
| 奇数原像归约 | CTC 等价于 `OddFiberCore`。若 $a$ 是 $\varphi(a)$ 的唯一奇原像，且不存在满足 $2^j\varphi(b)=\varphi(a)$ 的奇数 $b$ 和 $j\ge1$，则 $2\varphi(a)$ 有奇原像。 | [等价定理](../CTC/OddFiber.lean) |
| 最小反例结构 | $4\parallel n$，$S(n)=S(\varphi(n))$。每个素因子 $q$ 满足 $q^2\mid n$ 及 $S(q-1)\subseteq S(n)$。$\varphi(n)/4$ 没有正整数原像。经典整除引理给出 $2^2 3^2 7^2 43^2\mid n$。 | [最小性证明](../CTC/MinimalCounterexample.lean) · [四分之一函数值](../CTC/UniversalTotientMultiplier.lean) · [经典整除引理，Ford 式 (1.2)](https://www.ford126.web.illinois.edu/wwwpapers/recurs.pdf) |
| 同值伙伴的构造 | 素数交换、前驱提升、约数比值提升与复合因子联合提升给出不同的同值构造。$\varphi(1764)=\varphi(559)=\varphi(635)=504$。其中 $559$ 可用于 $21$ 的联合提升，得到 $\varphi(37044)=\varphi(18963)=10584$，而 $635$ 缺少所需的约数比值 $12$。 | [素数交换](../CTC/PrimeExchange.lean) · [前驱提升](../CTC/PredecessorLift.lean) · [约数比值](../docs/DIVISOR-RATIO-LIFT.md) · [复合提升](../docs/COMPOSITE-RATIO-LIFT.md) |
| 下降与刚性 | 平方丰满数的不同同值原像必须引入新素数。素数立方下降、精确平方下降和互素分块下降限制较小原像的素因子。若 $27\mid n$，则 $\varphi(n/3)$ 至少有三个不同原像。另有针对费马素数及假设存在的例外素数的条件定理。 | [支持集刚性](../CTC/SupportRigidity.lean) · [立方下降](../CTC/ReplacementDescent.lean) · [精确平方](../CTC/LinearPrimeFiber.lean) · [分块下降](../CTC/CollectiveDescent.lean) · [27 整除分支](../CTC/PredecessorLift.lean) · [费马素数](../CTC/FermatDescent.lean) · [例外素数](../CTC/ExceptionalPrime.lean) |
| 指数与整除判据 | 若 $\nu_7(n)=2$，则 $29^2\mid n$。$77659\mid n$ 当且仅当 $43^3\mid n$，且 $3613,77659$ 至少一个整除 $n$。Ford 标记分类刻画了被替换因子为 $d$ 或 $4d$ 的情形。 | [四倍素数幂](../CTC/FourTimesPrimePower.lean) · [43 的指数及其他判据](CTC-研究简报.md#用乘数判定-43-的指数) · [Ford 标记](../CTC/FordMarker.lean) |
| 直接排除 | $73,337,8233,14449$ 均不能整除 $n$。模其中任一数余 $1$ 的素数也被排除。$757$ 与 $47629$ 不能同时整除 $n$，因此模 $36055153$ 余 $1$ 的素数也不能整除 $n$。 | [排除定理](../CTC/UniversalTotientMultiplier.lean) |
| 通用乘数 | $U(m)$ 表示对每个 $b>0$，都有 $b$ 的正倍数 $y$ 满足 $\varphi(y)=m\varphi(b)$。若 $p$ 为 $m>1$ 的最大素因子，$m=p^at$ 且 $p\nmid t$，则 $U(m)$ 等价于 $U(t)$、$p-1\mid t$、$U(t/(p-1))$ 同时成立。构造所得的 $y/b$ 只含 $m$ 的素因子。 | [递推证明与 14449 的应用](CTC-研究简报.md#按最大素因子判定乘数) · [Lean 构造](../CTC/UniversalTotientMultiplier.lean) |
| 多个素数共用一个原像 | 单素数判据可迫使多个指定素数同时整除同一个较小原像。乘积判据迫使一组候选中至少一个出现。取指数最大的表示后，满足乘数条件的候选可给出平方整除。 | [1873 的两组替换](../CTC/JointBlockCollision.lean) · [一般定理](../CTC/UniversalTotientMultiplier.lean) · [127 的三个分支](#127-的三个分支) |
| 局部原像分类 | 对素数 $p\equiv3\pmod4$ 及 $h\ge1$，$p^h(p-1)$ 的原像有 $p^{h+1},2p^{h+1}$。当 $Q=1+p^h(p-1)$ 为素数时另有 $Q,2Q$。同时删去一组完整素数幂后，另有受限原像分类及函数值加倍后恰有三个或五个原像的分类。 | [素数幂分层](../CTC/PrimePowerLayers.lean) · [受限原像及加倍分类](CTC-研究简报.md#形式化与结论范围) |
| 较小原像的指数下界 | 若 $p=3049\mid n$，则 $\nu_p(\varphi(n/p^{\nu_p(n)}))\ge2$。若 $p^4\mid n$，该下界提高到 $5$。特别地，$3049$ 不能是 $n$ 的最大素因子。 | [一般判据、数值证明和模幂素性证书](CTC-研究简报.md#从同一个原像同时推出多项整除关系) |

## 127 的三个分支

### 三分支定理

若 $127\mid n$，则至少有一项成立。

1. $37339^2\mid n$。
2. $870967^2\mid n$。
3. 存在 $127\mid y$ 的正整数 $y$，使 $\varphi(n)=126\cdot127^4\varphi(y)$。

第三项给出商 $\varphi(n)/(126\cdot127^4)$ 的原像。三项允许同时成立。[Lean 定理 `LeastCounterexample.alternatives_127`](../CTC/UniversalTotientMultiplier.lean)

**证明。** 写 $n=p^{s+1}w$，其中 $p=127$、$p\nmid w$。平方整除给出 $s\ge1$。由最小性，$w$ 有一个不同的同值伙伴 $b$。若 $p\nmid b$，则 $p^{s+1}b$ 是 $n$ 的不同同值伙伴，故 $b=p^{r+1}c$，其中 $p\nmid c$。于是

$$
\varphi(w)=p^r\cdot126\,\varphi(c),\qquad
\varphi(n)=p^{r+s}126^2\varphi(c).
$$

在这些表示中取最大的 $r$。这是可行的，因为 $r\le\nu_p(\varphi(w))$。记 $J=r+s$，令 $Q_1=37339=1+294p$、$Q_2=870967=1+54p^2$。两者都是素数，且 $294\cdot54=126^2$。对前三层取下列 $x,h$，各有 $\varphi(x)h=p^J126^2$。

| $J$ | $x$ | $h$ |
|---|---|---|
| $1$ | $Q_1$ | $54$ |
| $2$ | $Q_2$ | $294$ |
| $3$ | $Q_1Q_2$ | $1$ |

对这三个 $h$，通用乘数的构造都给出 $k$，使 $\varphi(kc)=h\varphi(c)$ 且 $S(k)\subseteq S(h)$。这里 $54=3^3\cdot2$、$294=7^2\cdot6$，分别用 $2$ 和 $6$ 作为递推的较小乘数。$h$ 的素因子均小于 $p$，而 $x$ 的素因子均大于 $p$，所以 $p\nmid k$ 且 $\gcd(x,k)=1$。若 $\gcd(x,c)=1$，则

$$
\varphi(xkc)=\varphi(x)h\varphi(c)=\varphi(n),\qquad p\nmid xkc.
$$

这与 $n$ 的唯一性矛盾。因此 $x$ 的某个素因子 $Q$ 整除 $c$。写 $Q-1=p^j d$，其中 $d$ 为 $294$ 或 $54$。若 $Q$ 在 $c$ 中仅出现一次，写 $c=Qu$，则可取 $u$ 的正倍数 $u'$，使 $p\nmid u'$、$\varphi(u')=d\varphi(u)$。此时 $\varphi(w)=p^{r+j}\cdot126\,\varphi(u')$，得到指数 $r+j$ 的表示，与最大性矛盾。故 $Q^2\mid c$，从而 $Q\mid\varphi(c)\mid\varphi(n)$，由最小反例的结构得到 $Q^2\mid n$。

若 $J\ge4$，取 $y=p^{J-3}c$，则 $p\mid y$ 且 $126p^4\varphi(y)=p^J126^2\varphi(c)=\varphi(n)$。

### 第三分支的纸面推论

**奇原像。** 假设 $127^5\nmid n$。第三项的每个原像 $y$ 都满足 $\gcd(y,21)=1$ 和 $4\nmid y$。因此可取同值的奇原像 $y_0$，使 $127\mid y_0$ 且 $\gcd(y_0,42)=1$。

若 $3,7$ 均整除 $y$，先在必要时将 $y$ 加倍使它为偶数，函数值不变，再乘 $126$，便得到 $\varphi(v)=126\varphi(y)$。若只有 $3\mid y$，取 $v=3\cdot7^2 y$，放大倍数为 $3\cdot42=126$。若只有 $7\mid y$，取 $v=3^3\cdot7y$，放大倍数为 $18\cdot7=126$。三种情形都保留 $127\mid v$，所以 $127^4v$ 是 $\varphi(n)$ 的一个原像，且被 $127^5$ 整除。唯一性迫使它等于 $n$，矛盾，故 $\gcd(y,21)=1$。

若 $4\mid y$，令 $v=y/2$。则 $v$ 为偶数，$\varphi(v)=\varphi(y)/2$，且仍有 $127\mid v$ 和 $\gcd(v,21)=1$。由 $\varphi(3^2 7^2)=6\cdot42=252$，得到

$$
\varphi(127^4\cdot3^2 7^2 v)=127^4\cdot252\,\varphi(v)=\varphi(n).
$$

这个原像同样被 $127^5$ 整除，故 $4\nmid y$。若 $y$ 是奇数，取 $y_0=y$。若 $y$ 为偶数，则 $2\parallel y$，取 $y_0=y/2$，仍有 $\varphi(y_0)=\varphi(y)$。

**剥去 $127$ 后的指数。** 写 $y_0=127^a z$，其中 $a\ge1$、$127\nmid z$，则 $\varphi(n)=127^{a+3}126^2\varphi(z)$。令 $A=\nu_3(n)$、$B=\nu_7(n)$。在 $\varphi(n)$ 中，$\varphi(3^A)$ 提供 $A-1$ 个因子 $3$，而 $7-1,43-1,127-1$ 共再提供四个。$\varphi(7^B)$ 提供 $B-1$ 个因子 $7$，而 $43-1,127-1$ 各再提供一个。扣掉 $126^2$ 的贡献后，

$$
\nu_3(\varphi(z))\ge A-1,\qquad \nu_7(\varphi(z))\ge B-1.
$$

由于 $A,B\ge2$，有 $21\mid\varphi(z)$，而 $z$ 与 $2,3,7,127$ 都互素。故 $z$ 至少有一个素因子模 $3$ 余 $1$，并且至少有一个素因子模 $7$ 余 $1$。同一个素因子可以提供两项贡献。

**仅乘入因子无法恢复目标函数值。** 对任意正整数 $y$，若 $127\mid y$ 且 $\gcd(y,21)=1$，则不存在 $y$ 的正倍数 $X$ 使 $\varphi(X)=126\cdot127^4\varphi(y)$。这个结论只用 $y$ 的整除条件。

若 $X$ 是这样的倍数，已有素因子增加指数时只贡献自身的幂，引入 $2$ 也只贡献 $2$ 的幂。每个新奇素数 $q$ 至少通过 $q-1$ 贡献一个因子 $2$。比值 $126\cdot127^4$ 中的 $2$ 只出现一次，故最多能引入一个新奇素数。没有新奇素数便得不到 $3,7$。若 $q=3$，比值缺少 $7$。若 $q=7$，则 $q-1$ 只提供一个 $3$。其余情形下，$2\cdot3^2\cdot7$ 必须都由 $q-1$ 提供，故 $q=1+126\cdot127^i$，其中 $0\le i\le4$。$i=0$ 给出已有的 $127$，而 $i=1,2,3,4$ 时分别有真因子 $13,5,29,61$。因此任何目标原像都必须降低 $y$ 的某个素因子指数。

## 有限计算与搜索证书

对 $1\le m\le1000$，逆函数递归、欧拉函数筛和支持集枚举逐项一致，共得到 **291 个非空原像集合、1,941 个原像**。$m=720$ 的原像最多，共 49 个。由 $x\le2\varphi(x)^2$，筛到 $2{,}000{,}000$ 已覆盖该范围的全部原像。约数比值与复合提升另有 $b\le2001$ 的独立计算记录，复合分类覆盖 1,144 个与 $21$ 互素的 $b$，其中含 572 个奇数。[逆欧拉函数枚举](../docs/INVERSE-TOTIENT-EXPERIMENT.md) · [约数比值](../docs/DIVISOR-RATIO-LIFT.md) · [复合提升](../docs/COMPOSITE-RATIO-LIFT.md)

### 素数组合搜索

脚本枚举 $q=1+d p^j$ 形式的素数，其中 $j\ge1$、$d\mid(p-1)^2$。对每组不同素数，要求 $\sum j=J$、$\prod d\mid(p-1)^2$，且余下的商是通用乘数。每组证书排除该层与候选乘积互素的 $c$。[搜索脚本](search_top_blocks.py)

| $p$ | 单个候选素数上界 | $J=1$ | $J=2$ | $J=3$ | $J=4$ | $J=5$ | $J=6$ | 证书 |
|---|---|---|---|---|---|---|---|---|
| $127$ | $1\,810\,000\,000$ | 1 | 1 | 3 | 1 | 1 | 0 | [汇总定理](../TopBlockSearch.lean) |
| $37$ | $6000$ | 3 | 4 | 3 | 1 | 未搜索 | 未搜索 | [汇总定理](../TopBlockSearch.lean) |

$127$ 的第 4 层证书使用 $2287,1806673807$，第 5 层使用 $870967,602224603$。第 6 层在给定上界及搜索条件下没有证书。$37$ 的第 3 层包含三素数组合 $149,223,1999$，其三个指数 $j$ 都是 $1$，系数乘积 $4\cdot6\cdot54=36^2$，所以余下的乘数是 $1$。[批量生成与构建说明](../docs/TOP-BLOCK-SEARCH.md)

**$37$ 的纸面推论。** 若 $37^3\parallel n$，则 $5477^2\mid n$，且 $149,223,1999$ 中至少两个的平方整除 $n$。写 $n=37^3w$，其中 $37\nmid w$。由最小性可取 $\varphi(w)=37^r\cdot36\,\varphi(c)$，其中 $37\nmid c$。用 $36=3^2\cdot4$ 的通用乘数构造取 $k$，使 $S(k)\subseteq\{2,3\}$ 且 $\varphi(kc)=36\varphi(c)$。于是 $37^{r+3}kc$ 与 $n$ 同值。由唯一性及 $37\nmid kc$ 得 $r=0$、$kc=w$，故 $J=2$。该层四条证书要求 $5477\mid c$，且 $149,223,1999$ 中任意一对至少有一个整除 $c$。由此得到的每个素因子都整除 $w=kc$，故其平方整除 $n$。[第 2 层证书](TopBlocks37.lean)

## 公理与验证范围

| 检查范围 | 结果 |
|---|---|
| 26 个基础模块 | 在独立目录中从源码逐个编译，26 个均退出 0。 |
| 核心模块公理依赖 | 导入上述产物，按环境中声明的所属模块选取 412 个 `thmInfo`，包含内部和辅助定理。对每个定理调用 `Lean.collectAxioms`，依赖并集为 `[Classical.choice, Quot.sound, propext]`，依赖 `sorryAx` 的定理为 0。 |
| 新的数论定理 | 有界同值伙伴、单原像值的乘积界与唯一取等条件、三个原像、平方转移和 $127$ 的二选一结论均已通过内核检查。各主定理仅依赖同样三项标准公理。 |
| 搜索证书 | $127$ 的 7 条和 $37$ 的 11 条证书均通过构建。两个汇总定理仅依赖同样三项标准公理，`sorryAx` 为 0。 |
| 源码占位符 | 核心模块、`CTC.lean` 和 `Main.lean` 均无 `sorry`、`admit` 占位符及自定义 `axiom` 声明。英文注释中提到的 `axiom` 属于说明文字。 |

`propext` 允许把逻辑等价的命题视为相等，`Classical.choice` 从非空类型中选择元素，`Quot.sound` 使商关系联系的代表元在商中相等。`sorry` 和 `admit` 会用 `sorryAx` 填补缺失的证明。`#print axioms` 与上面的逐定理统计都追踪传递依赖，因此可以发现经由引用引入的 `sorryAx`。[Lean 公理参考](https://lean-lang.org/doc/reference/latest/Axioms/) · [证明检查](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

### 结论与方法的局限

`LeastCounterexample n` 是条件定理的显式前提。如果 CTC 为假，`exists_least_counterexample` 保证存在这样的 $n$。`Conjecture` 和 `OddFiberCore` 是命题定义，二者等价已证明。要完成 CTC，仍需证明所有非空原像集合都含至少两个元素，或证明其中任一等价表述。[命题定义](../CTC/Basic.lean) · [最小反例存在定理](../CTC/MinimalCounterexample.lean) · [奇原像等价定理](../CTC/OddFiber.lean)

通用乘数递推的必要性、$3049$ 的数值指数下界、加倍后恰有三个或五个原像的分类、$127$ 第三分支的加强和 $37^3\parallel n$ 的推论均为纸面证明。有限枚举的范围由目标值或候选素数上界给定。

- 对任意有限组固定的正整数系数 $c$，存在一条共同的指数等差数列，使所有 $1+cp^k$ 都为合数。[共同合数等差数列](../CTC/CompositeProgression.lean)
- $\varphi(12348)=\varphi(29\cdot127)$ 的替换需要同时引入 $29$ 与 $127$。把候选素因子限制为原集合加上其中一个时，均无相应替换。[双素数替换的证书与证明](../docs/JOINT-PRIME-OBSTRUCTION.md)
- $\varphi(324)=\varphi(378)$，但 $324$ 没有单位群同构的不同伙伴。要求保持单位群结构会排除可用的同值替换。[单位群例子](../docs/UNIT-GROUP-OBSTRUCTION-324.md)

## 外部进展

Palomar 于 2026 年 11 月 23 日登记的 v1 条目列出 14 个对照定理，含唯一原像 $x$ 的纯 Lean 下界 $x>10^{10117}$ 及 Ford 归约等结果。作者另报告 $x>10^{100000160994}$ 和 $\varphi(x)>10^{100000160994}$。这两个界使用 Lean 之外的精确整数证书，后者还用到论文第 3 节的素数倒数和估计。[Palomar 登记](https://palomar-registry.org/entry?id=PALOMAR-2026-11-23-000023&version=1) · [登记版本的源码](https://github.com/mathdiscoveries/carmichael-totient/tree/dda5359be7001d87eff993046e7b9a632474dbf1) · [作者说明](https://mathdiscoveries.org/results/carmichael-totient)

Ford 的 $k=6$ 归约对应 `no_k6_witness_implies_carmichael`。若每个欧拉函数值都有一个不被 $6$ 整除的原像，则 CTC 成立。在 $127$ 的第三分支且 $127^5\nmid n$ 时，商 $m=\varphi(n)/(126\cdot127^4)$ 有一个与 $42$ 互素的奇原像。这就排除了该商作为「所有原像都被 $6$ 整除」的见证。[固定版本的 `Challenge.lean`](https://github.com/mathdiscoveries/carmichael-totient/blob/dda5359be7001d87eff993046e7b9a632474dbf1/Challenge.lean)

## 展望

已排除 $2\le\nu_{127}(n)\le4$ 且 $37339,870967$ 均不整除 $n$ 的全部情形：$7^3\mid n$ 时必须有 $37339^2\mid n$；$7^2\parallel n$ 时，显式辅助原像把层数确定为 $\nu_{127}(n)-1$，前三层每层都要求上述两素数至少出现一个。两素数均缺席且 $127\mid n$ 的剩余分支因此满足 $7^2\parallel n$、$3557^2\mid n$、$127^5\mid n$。[按指数的证明](127-素因子平方与原像.md#用-7-的指数消去辅助分支)

在三素数判据留下的三个整除类中，可按比值的完整适用范围寻找随输入变化的联合替换。任何固定有限素数集 $T$ 都无法处理 $(\prod_{p\in T}p)^2$ 的倍数，仅扩大一张固定替换表不能完成这个存在性证明。[剩余类与比值判据](127-素因子平方与原像.md#一个给定比值究竟覆盖哪些整数)

三分支的构造还给出一个可用于别的奇素数 $p\mid n$ 的纸面判据。取不同的素数 $Q_i=1+d_ip^{j_i}$，其中 $j_i>0$，各 $d_i$ 与 $p$ 互素且都是通用乘数。若对每个 $1\le J\le L$ 都能选出一组指标 $I$，满足 $\sum_{i\in I}j_i=J$ 且 $\prod_{i\in I}d_i$ 整除 $(p-1)^2$、所得商为通用乘数，则某个 $Q_i^2\mid n$，或存在 $p\mid y$ 使 $\varphi(n)=(p-1)p^{L+1}\varphi(y)$。对 $J\le L$，用 $x=\prod_{i\in I}Q_i$ 和对应的乘数重复三分支的构造。对 $J\ge L+1$，取 $y=p^{J-L}c$。由于 $Q_i-1$ 为偶数，每组至多含 $2\nu_2(p-1)$ 项。

全局目标是为每个满足现有必要条件的 $n$ 构造一个与 $S(n)$ 不同、对 $\varphi(n)$ 合法的素数集合。沿复合提升的路线，可以按支持集考察较小目标值的全部原像，寻找至少一个满足所需约数比值的原像。替换集合可以随 $n$ 和较小原像变化，仍需证明存在一组可用的替换。[开放问题及 559、635 的例子](../docs/COMPOSITE-RATIO-LIFT.md)
