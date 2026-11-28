# Carmichael 欧拉函数猜想研究简报

2026 年 11 月 28 日

[研究总报告](CTC-研究总报告.md)汇集各条路线的结果、公理依赖和未决问题，并给出 $127$ 的三种可能结论及其证明。

**主结论。** 如果 Carmichael 欧拉函数猜想存在反例，设其中最小者为 $n$，则 $337\nmid n$，而且每个满足 $r\equiv1\pmod{337}$ 的素数 $r$ 都不能整除 $n$。另一项排除结果是 $757$ 与 $47629$ 不能同时整除 $n$，因此每个满足 $r\equiv1\pmod{36\,055\,153}$ 的素数 $r$ 也不能整除 $n$。

对任一素数 $p\mid n$，同时考察较小原像中的若干素数，可以证明其中至少一个素数的平方整除 $n$，具体条件见[同时整除定理](#从同一个原像同时推出多项整除关系)。其指数估计给出一个例子：若 $3049\mid n$，则 $n$ 必有一个模 $3049^2$ 余 $1$ 的素因子，或至少两个不同的模 $3049$ 余 $1$ 的素因子。

## 问题与方法

### 按最大素因子判定乘数

对正整数 $m$，记 $U(m)$ 为如下性质：对每个正整数 $b$，存在 $b$ 的正倍数 $y$ 满足 $\varphi(y)=m\varphi(b)$。有 $U(1)$。若 $m>1$，设 $p$ 是 $m$ 的最大素因子，写 $m=p^a r$，其中 $p\nmid r$。则有充要条件
$$
U(m)\quad\Longleftrightarrow\quad U(r),\quad p-1\mid r,\quad U\bigl(r/(p-1)\bigr)
$$
（右侧三项同时成立）。两个递归参数都小于 $m$。

**充分性。** 若 $p\mid b$，先乘入 $p^a$，再使用乘数 $r$。若 $p\nmid b$，先乘入 $p^{a+1}$，再使用乘数 $r/(p-1)$。两种构造都保留了 $b$ 的整除性。

**必要性。** 记 $P(m)$ 为 $m$ 的素因子集合。先给出一个等价的有限判据：对每个 $S\subseteq P(m)$，必须能选出 $T\subseteq P(m)\setminus S$，使
$$
J_T=\prod_{q\in T}(q-1)\mid m,\qquad P(m/J_T)\subseteq S\cup T.\tag{1}
$$
若判据成立，给定 $b$，取 $S=P(b)\cap P(m)$，则 $y=b(m/J_T)\prod_{q\in T}q$ 就是所需倍数。反过来，给定 $S$，让 $b$ 为 $S$ 中各素数与所有满足 $q\nmid m,\ q-1\mid m$ 的素数之积。这是有限乘积，因为 $q\le m+1$。在 $b\mid y$ 的任何实现中，每个新素数 $q$ 均须满足 $q-1\mid m$；上述选择已将不整除 $m$ 的此类素数全部放进 $b$。因此实际引入的素数组成某个 $T\subseteq P(m)\setminus S$。由欧拉乘积公式，新素数首次出现贡献 $J_T$，剩余乘数的素因子只能来自 $S\cup T$，即得 (1)。

现对 $r$ 的任意试验集合 $S_0\subseteq P(r)$，以 $S=S_0\cup\{p\}$ 应用 (1)。所有 $q\in T$ 都小于 $p$，故 $J_T$ 与 $p$ 互素。约去 $p^a$ 后恰得 $r$ 的判据，所以 $U(r)$。另一方面，若 $p\notin S$，则 $p$ 必须属于 $T$，因为任何 $q\le p$ 的前驱 $q-1$ 都不含 $p$，$p$ 会留在 $m/J_T$ 中。因此 $p-1\mid r$。置 $r'=r/(p-1)$。对任意 $S_1\subseteq P(r')$，取 $S=S_1\cup(P(r)\setminus P(r'))$。此时 $T\setminus\{p\}$ 只能从 $P(r')\setminus S_1$ 中选。约去 $p^a$ 和 $p-1$，剩下正是 $r'$ 的判据，故 $U(r')$。

**对最小反例的应用。** 若 $U(m)$ 且 $p=4m+1$ 为素数，则 $p$ 不能整除最小反例 $n$。若 $p\mid n$，写 $n=p^e w$、$p\nmid w$；由最小性取 $w$ 的不同同值原像 $b$，必有 $p\mid b$，否则乘回 $p^e$ 即得到 $n$ 的不同原像。由 $U(m)$ 取 $b\mid y$、$\varphi(y)=m\varphi(b)$。于是 $p\mid y$，从而 $\varphi(p^{e-1}y)=\varphi(n)/4$，与四分之一函数值无原像矛盾。

一个具体结果是 $14449\nmid n$。由递推得到 $U(2),U(4),U(12),U(84),U(3612)$：后三步的最大素因子分别为 $3,7,43$，剩余参数分别为 $(4,2),(12,2),(84,2)$。而 $14449=4\cdot3612+1$ 是素数。此前的局部约数判据要求 $\varphi(\operatorname{rad}(p-1))\mid p-1$；此处 $\varphi(2\cdot3\cdot7\cdot43)=504$ 含有 $3^2$，而 $14448=2^4\cdot3\cdot7\cdot43$ 只含一个 $3$。由前驱闭合性，满足 $s\equiv1\pmod{14449}$ 的素数 $s$ 也全部排除。

更一般地，$U(2),U(6),U(42)$，依次用素数 $3,7,43$ 作递推，得每个 $2\cdot3\cdot7\cdot43^j$（$j\ge1$）都是乘数。乘数可复合，且 $2$ 的任意幂都是乘数。因此对所有 $s\ge3,j\ge1$，凡 $1+2^s\cdot3\cdot7\cdot43^j$ 为素数，均不能整除 $n$。递推的充分方向、$3612$ 的构造和 $14449$ 的排除已通过 Lean 检查，公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`；必要方向的证明如上。

欧拉函数 $\varphi(n)$ 计数从 $1$ 到 $n$ 与 $n$ 互素的整数。猜想断言，对每个正整数 $n$，总有另一个正整数 $m\ne n$ 满足 $\varphi(m)=\varphi(n)$。最小反例因而具有两个性质：它是自己函数值的唯一原像，而每个比它小的正整数都有同值伙伴。

这两个性质可以配合使用。设 $p\mid n$ 为素数，写成 $n=p^e w$，其中 $p\nmid w$。取 $w$ 的同值伙伴 $b$。必有 $p\mid b$，否则乘法公式给出 $\varphi(p^e b)=\varphi(n)$，与唯一性矛盾。此时若能构造 $p\mid X$ 且 $\varphi(X)=(p-1)\varphi(b)$，就有 $\varphi(p^{e-1}X)=\varphi(n)$，唯一性迫使 $X=pw$。这把较小原像的构造转化成了对 $n$ 的整除约束。

### 用平方乘数迫使另一素数出现

若 $p=4m+1$、$q=m+1$ 都是素数，且 $U(m^2)$ 成立，则 $p\mid n$ 蕴涵 $q\mid n$。证明仍从 $n=p^e w$ 和 $w$ 的一个不同原像 $b$ 出发，故 $p\mid b$。假设 $q\nmid n$，由前驱闭合性得 $q\nmid\varphi(n)$，从而 $q\nmid\varphi(b)$。若 $q\nmid b$，取 $y=qb$。若 $q\mid b$，则 $q$ 在 $b$ 中恰出现一次，写 $b=qt$。此时 $p\mid t$，且 $m\varphi(b)=m^2\varphi(t)$；用 $U(m^2)$ 取 $t$ 的倍数 $y$ 实现这个函数值。两种情形均有 $p\mid y$、$\varphi(y)=m\varphi(b)$，故 $p^{e-1}y$ 是 $\varphi(n)/4$ 的原像，矛盾。一般定理 `LeastCounterexample.prime_of_square_multiplier` 已通过 Lean 检查，公理依赖为 `propext`、`Classical.choice`、`Quot.sound`。

例如，**$707953\mid n$ 蕴涵 $176989\mid n$**。两数分别为 $4m+1,m+1$，其中 $m=4\cdot3\cdot7^3\cdot43$；试除至各自平方根即可验证素性。这里 $U(m)$ 失败：在最大素数 $43$ 处，第二个递归参数是 $2\cdot7^2$，而 $7-1\nmid2$。但 $m^2=16\cdot3^2\cdot7^6\cdot43^2$ 的两个递归参数为 $16\cdot3^2\cdot7^6$ 和 $8\cdot3\cdot7^5$。再剥去 $7$，分别得到 $(144,24)$ 和 $(24,4)$，它们均为乘数。这项整除关系也不能直接从 $p-1$ 的素因子读出，因为 $176989\nmid707952$。

## 从同一个原像同时推出多项整除关系

设 $n$ 是最小反例，$p$ 是它的任一素因子，写成 $n=p^{s+1}w$，其中 $p\nmid w$。由最小反例的平方整除性质，$s\ge1$。将 $w$ 的一个不同同值原像写成 $p^{r+1}c$，就得到
$$
p\nmid c,\qquad \varphi(w)=p^r(p-1)\varphi(c).\tag{2}
$$
下文的乘数 $h$ 允许对任意 $c$ 选择 $k$，使 $\varphi(kc)=h\varphi(c)$ 且 $k$ 的每个素因子都整除 $h$。前文判据 (1) 中的构造具有这一性质。

**同时整除定理。** 固定满足 (2) 的同一对 $r,c$。对每个 $1\le i\le s$，若 $dh=p-1$、$h$ 为乘数、$Q=1+dp^{r+i}$ 为素数，则 $Q\mid c$。当 $i=s$ 时，取 $dh=(p-1)^2$ 也成立。

若 $Q\nmid c$，取上面的 $k$。由 $p<Q$ 且 $h\mid(p-1)^2$，有 $p,Q\nmid k$。在 $dh=p-1$ 的情形，$\varphi(Qkc)=p^i\varphi(w)$，所以 $p^{s-i+1}Qkc$ 与 $n$ 有相同的函数值。两者所含 $p$ 的指数不同，产生矛盾。在 $dh=(p-1)^2$ 且 $i=s$ 的情形，直接有 $\varphi(Qkc)=\varphi(n)$，而 $p\nmid Qkc$。

**从 $c$ 回到 $n$。** 在 (2) 的所有表示中取最大的 $r$，它至多为 $\nu_p(\varphi(w))$。若 $c=tu$、$\gcd(t,u)=1$、$\varphi(t)=p^jD$ 且 $j>0$、$p\nmid D$，则 $D$ 不可能是乘数。否则可取 $k$ 满足 $\varphi(ku)=D\varphi(u)$、$p\nmid ku$。把 (2) 中的 $c$ 换为 $ku$，就得到指数 $r+j$ 的表示。

由此得到一个对任意有限组素数有效的推论。设不同的素数 $Q_a\mid c$ 满足 $Q_a-1=p^{j_a}d_a$，其中 $j_a>0$、$p\nmid d_a$。若 $\prod_a d_a$ 是乘数，且这组素数非空，则**至少有一个 $Q_a$ 的平方同时整除 $c$ 和 $n$**。若每个 $Q_a$ 在 $c$ 中都只出现一次，就可取 $t=\prod_a Q_a$，其余因子与 $t$ 互素，而 $\varphi(t)=p^{\sum_a j_a}\prod_a d_a$，与最大性矛盾。因此有 $Q_a^2\mid c$，进而 $Q_a\mid\varphi(c)\mid\varphi(n)$。最小反例的素因子整除性质给出 $Q_a^2\mid n$。

例如，取 $p=127$，若 (2) 中最大的 $r$ 满足 $r+s=3$，则
$$
1806673807^2\mid n\quad\text{或}\quad5420021419^2\mid n.
$$
这两个素数分别等于 $1+882\cdot127^3$ 和 $1+2646\cdot127^3$。因 $882\cdot18=2646\cdot6=126^2$，而 $18,6$ 都是乘数，故两素数同时整除 $c$。由 (1)，$882$ 与 $2646$ 各自都不满足乘数条件。它们的积 $2^2\cdot3^5\cdot7^4$ 满足条件，去掉 $7^4$ 后的两个递归参数为 $4\cdot3^5$ 和 $2\cdot3^4$。因此可对两素数的乘积应用上段推论。两数的素性可用下表所用的乘法阶判据检验：两者均有 $2^{Q-1}\equiv1\pmod Q$，$2^{(Q-1)/127}\bmod Q$ 分别为 $1219046005$ 和 $1456465058$，两余数减一后各与对应的 $Q$ 互素。

同一条件下还有 $602224603^2\mid n$。这里 $Q=1+294\cdot127^3$，$294\cdot54=126^2$，$294$ 与 $54$ 都是乘数，故可对 $Q$ 单独使用推论。素性证书为 $2^{Q-1}\equiv1\pmod Q$、$2^{(Q-1)/127}\equiv465921724\pmod Q$，且 $\gcd(465921723,Q)=1$。因此这个分支至少有两个不同的模 $127^3$ 余 $1$ 的素因子整除 $n$。

**一个对全部指数成立的结论。** 若 $3049\mid n$，取 $p=3049$，则 $p^2\mid\varphi(w)$。若 $p^4\mid n$，则进一步有 $p^5\mid\varphi(w)$。特别地，$3049$ 不能是 $n$ 的最大素因子。更确切地说，$n$ 必有一个模 $3049^2$ 余 $1$ 的素因子，或至少两个不同的模 $3049$ 余 $1$ 的素因子。

证明中只需普通的整数整除。记 $H=\nu_p(\varphi(w))$。任取上述候选中若干不同的素数 $Q$，由 $\prod Q\mid c$ 得 $\prod(Q-1)\mid\varphi(c)$，从而 $H\ge r+\sum_Q\nu_p(Q-1)$。下表各数均为素数，且 $h=3048/d$ 分别取 $6,1,6,4,6$，均为乘数。

| $j$ | $d$ | $Q=1+dp^j$ | $2^{(Q-1)/p}\bmod Q$ |
|---:|---:|---:|---:|
| 1 | 508 | 1548893 | 1017337 |
| 1 | 3048 | 9293353 | 7437746 |
| 2 | 508 | 4722571709 | 1256353848 |
| 2 | 762 | 7083857563 | 5284403106 |
| 5 | 508 | 133860004143561046493 | 81154003906902755543 |

表中每行均有 $2^{Q-1}\equiv1\pmod Q$，且最后一列的数减一与 $Q$ 互素。因此对每个素因子 $v\mid Q$，$2$ 模 $v$ 的乘法阶是 $p^j$ 的倍数。于是 $v\ge p^j+1>\sqrt Q$，足以证明素性。$3049$ 本身试除至 $55$ 即可。

当 $r=0$ 时，$i=1$ 给出前两行，故 $H\ge2$。当 $r=1$ 时，$i=1$ 给出第三行，故 $H\ge3$。其余 $r$ 直接给出 $H\ge r\ge2$。若 $s\ge3$，则 $r=0$ 时前四行给出 $H\ge6$；$r=1$ 时两行 $j=2$ 给出 $H\ge5$；$2\le r\le4$ 时可取 $i=5-r$，由最后一行得 $H\ge r+5$；其余 $r$ 已有 $H\ge5$。最后，由 $p\nmid w$ 有 $H=\sum_{v\mid w,\ v\text{ 为素数}}\nu_p(v-1)$，即得关于 $n$ 的素因子的断言。

## 用乘数判定 43 的指数

设 $A=\nu_3(n),B=\nu_7(n),C=\nu_{43}(n)$。三者均至少为 $2$：由 $4\mid n$ 依次对 $2,6,42$ 使用 Carmichael 整除引理，每一步得到下一素数 $3,7,43$ 的平方整除 $n$。[Ford，式 (1.2)](https://www.ford126.web.illinois.edu/wwwpapers/recurs.pdf)

$$
\begin{aligned}
3613\mid n &\quad\Longleftrightarrow\quad \min(A,B,C)=2,\\
77659\mid n &\quad\Longleftrightarrow\quad C\ge3,\\
155317\mid n &\quad\Longleftrightarrow\quad C\ge3\text{ 且 }(A=2\text{ 或 }B=2\text{ 或 }C=3).
\end{aligned}
$$

特别地，**$3613$ 与 $77659$ 至少有一个整除 $n$**。由于两者都模 $43$ 余 $1$，最小反例中必有比 $43$ 大的素因子 $r$ 满足 $43\mid r-1$。若 $3613\nmid n$，则 $3^3,7^3,43^3$ 必须同时整除 $n$。

$77659\mid n\iff43^3\mid n$ 以及 $3613\mid n\lor77659\mid n$ 已分别通过 Lean 检查，声明为 `LeastCounterexample.detect_43_cube` 和 `LeastCounterexample.dvd_3613_or_77659`，公理依赖为 `propext`、`Classical.choice`、`Quot.sound`。关于 $3613$ 和 $155317$ 的完整双向条件由下面的约数计算给出。

**一般判据。** 设 $p$ 为素数，$U(p-1)$ 成立。令 $d$ 是 $n$ 中所有整除 $p-1$ 的素数的完整幂之积，写 $n=dy$。则
$$
p\mid n\quad\Longleftrightarrow\quad \exists z\mid d,\quad \varphi(d)=(p-1)\varphi(z).
$$
先前要求 $\varphi(\operatorname{rad}(p-1))\mid p-1$ 的证明不能直接用于上面三个素数，因为 $504=\varphi(2\cdot3\cdot7\cdot43)$ 含 $3^2$，而三个前驱各只含一个 $3$。

若 $p\mid n$，写 $y=p^e v$，$p\nmid v$。取 $dv$ 的一个不同原像 $b$，由唯一性知 $p\mid b$。由乘数的有限判据 (1)，可取 $k$ 使 $\varphi(kb)=(p-1)\varphi(b)$，且 $k$ 的每个素因子都整除 $p-1$。将 $p^{e-1}$ 乘回得 $kb=pdv$。因 $pv$ 与 $k$ 互素，$pv\mid b$，于是 $b=pvz$、$kz=d$。约去 $\varphi(v)$ 得所需比值。反过来，若有这样的 $z$ 而 $p\nmid n$，则 $pzy$ 与 $n$ 同值，矛盾。这一适用于支持受限乘数的一般判据及其递推构造已通过 Lean 检查，声明为 `LeastCounterexample.prime_iff_supported_ratio` 和 `supportedMultiplier_prime_step`。

**计算。** 任取 $k\ge1$。$42\cdot43^k$ 是乘数，因为 $U(1),U(42)$ 均成立；乘以 $2$ 仍是乘数。于是对于 $p=1+2^s\cdot3\cdot7\cdot43^k$ 为素数的情形（$s=1,2$），可取 $d=4\cdot3^A7^B43^C$。在任何比值 $\varphi(d)/\varphi(z)$ 中，因子 $43$ 只能由 $43^C$ 提供，所以必须 $C\ge k+1$。若 $s=1$，这已经足够：保留所有奇素因子，将 $2,3,7,43$ 的指数分别降低 $1,1,1,k$ 即可。

若 $s=2$，$2$ 的部分至多提供一个因子 $2$，故至少有一个奇素因子从 $z$ 完全消失。删去 $43$ 必有 $C=k+1$；删去 $7$ 必有 $B=2$，因为 $7^{B-1}$ 要整除目标比值；删去 $3$ 同理要求 $A=2$。任意两个不能同时删去：删去 $7,43$ 各从前驱提供一个 $3$，删去 $3$ 本身又会提供 $3^{A-1}$。反过来，若 $C=k+1$，删去 $43$ 并降低 $2$ 的指数一次即成；若 $B=2$，删去 $7$ 并将 $2,43$ 的指数降低 $1,k$；若 $A=2$，删去 $3$ 并将 $2,7,43$ 的指数降低 $1,1,k$。代入 $(s,k)=(2,1),(1,2),(2,2)$ 即得三式，对应素数的素性可分别试除至平方根。

### 任意长度的同类素数链

上述指数判定还适用于下列一般情形。令 $q_1=3$，取正指数 $a_1,\ldots,a_k$，并要求每个 $q_{i+1}=1+2\prod_{h\le i}q_h^{a_h}$（$i<k$）都是素数。记 $M=\prod_{i=1}^kq_i^{a_i}$，$E_i=\nu_{q_i}(n)$。设条件 $H$ 表示存在一个 $j$，使 $E_j=a_j+1$，并且每个 $i>j$ 都满足 $E_i\ge a_i+1$。对两种候选数分别只在其为素数时使用相应一式：
$$
\begin{aligned}
1+2M\mid n &\quad\Longleftrightarrow\quad H\ \text{或}\ (\forall i,\ E_i\ge a_i+1),\\
1+4M\mid n &\quad\Longleftrightarrow\quad H .
\end{aligned}
$$

乘数递推每次取 $h=1$：在引入 $q_i$ 前，$q_i-1$ 已是乘数，故 $(q_i-1)q_i^{a_i}$ 仍是乘数。由归纳得 $U(2M)$，再乘 $2$ 得 $U(4M)$。两式因此可用局部约数判据证明。在比值中删去奇素数 $q_j$，贡献恰为
$$q_j^{E_j-1}\cdot 2\prod_{i<j}q_i^{a_i}.$$
删去两个不同奇素数会使因子 $3$ 超额：若两者均大于 $3$，它们各贡献 $3^{a_1}$；若其中之一就是 $3$，它还要贡献 $3^{E_1-1}$，而 $E_1\ge2$。故只能删去一个奇素数。删去 $q_j$ 时，所有较小素数所需的幂已由 $q_j-1$ 完整提供，$q_j$ 自身给出等式 $E_j=a_j+1$，较大素数则须保留至少一次，恰得 $H$。这种情形对 $2M$ 和 $4M$ 都可实现，由 $4$ 的约数调整所差的一个因子 $2$。若所有奇素数均保留，就只能从 $4$ 的部分取得至多一个因子 $2$，仅在第一式中可行。反向使用 $H$ 时，$q_j\mid n$ 本身已由前驱闭合性保证所有较小链素数都在 $n$ 中。

## 排除 337 及一族素因子

凡 $p=1+336m$ 为素数且 $m\ge1$ 的全部素因子都属于 $\{2,3,7\}$，必有 $p\nmid n$。这里 $p-1=28m\varphi(42)$，且 $p-1$ 的全部素因子整除 $42$。因此已证的乘数整除定理给出：若 $p\mid n$，则 $28m\cdot42=8\cdot147m\mid n$，与 $8\nmid n$ 矛盾。取 $m=1$，得到 $337\nmid n$。若 $r\mid n$ 为素数且 $337\mid r-1$，则前驱闭合性又将迫使 $337\mid n$。所以整个素数同余类 $r\equiv1\pmod{337}$ 均被排除。

## 为什么 757 与 47629 不能共存

记 $A=\nu_3(n)$、$B=\nu_7(n)$，其中 $\nu_q$ 表示素数 $q$ 的指数。最小反例满足 $\nu_2(n)=2$ 且 $A,B\ge2$。对于形如 $p=1+4\cdot3^a7^b$ 的素数（$a,b\ge1$），取 $d=4\cdot3^A7^B$。由于 $\varphi(42)=12\mid p-1$，局部约数判据给出

$$
p\mid n\quad\Longleftrightarrow\quad
\exists z\mid d,\qquad \varphi(d)/\varphi(z)=4\cdot3^a7^b.
$$

对每个 $q^E\parallel d$，若 $z$ 保留 $q^j$（$j\ge1$），该部分对比值贡献 $q^{E-j}$；若完全去掉 $q$，则贡献 $q^{E-1}(q-1)$。逐项相乘，右侧等价于 $(A=a+1,B\ge b+1)$ 或 $(A\ge a,B=b+1)$。两对条件中的逗号均表示同时成立。

| 假设 | $p-1$ 的分解 | 推出的必要条件 |
|---|---|---|
| $757\mid n$ | $4\cdot3^3\cdot7$ | $A=4$ 或 $B=2$ |
| $47629\mid n$ | $4\cdot3^5\cdot7^2$ | $A\ge5$ 且 $B\ge3$ |

两行条件互斥。再用最小反例的前驱闭合性：若素数 $r\mid n$，则 $r-1$ 的每个素因子都整除 $n$。因此 $757\cdot47629\mid r-1$ 就排除了 $r\mid n$。

## 去掉一个素数幂后，哪些原像仍能被 9 整除

设 $j\ge1$，$p=4\cdot7^j+1$ 为素数，且 $p\mid n$。写 $n=p^e w$，其中 $p\nmid w$，记 $B=\nu_7(w)$。由前驱闭合性，$7\mid n$，进一步由 $3\mid7-1$ 得 $3\mid n$。素因子的平方整除性和 $\nu_2(n)=2$ 给出 $B\ge2$、$9\mid w$ 和 $4\parallel w$。

**定理。** 在 $\varphi(w)$ 的所有正整数原像中，只有 $w$ 能被 $7$ 整除。能被 $9$ 整除的原像恰为

$$
\begin{cases}
\{w\}, & B\ne j+1,\\
\{w,\ 3pu,\ 6pu\}, & B=j+1,\quad w=4\cdot7^{j+1}u.
\end{cases}
$$

**证明。** 取任意不同于 $w$ 的原像 $b$。由上文的唯一性论证，$p\mid b$。若 $b$ 为偶数，取 $v=b$；若 $b$ 为奇数，取 $v=2b$。于是 $v$ 为偶数，$p\mid v$，且 $\varphi(v)=\varphi(w)$。

若 $7\mid v$，取 $X=4\cdot7^j v$。因为 $2,7$ 均已整除 $v$，有 $\varphi(X)=(p-1)\varphi(v)$，故 $X=pw$。左边被 $8$ 整除，右边的 $2$ 指数恰为 $2$，矛盾。因此 $7\nmid v$，也就证明了第一个结论。

若另有 $9\mid b$，写 $v=3t$。此时 $6\mid t$，$7\nmid t$，$p\mid t$。取 $X=2\cdot7^{j+1}t$。由互素乘法公式及 $2,3\mid t$，

$$
\varphi(X)=6\cdot7^j\cdot2\varphi(t)
=4\cdot7^j\varphi(v).
$$

再次得到 $X=pw$。比较 $7$ 的指数得 $B=j+1$。代入 $w=4\cdot7^{j+1}u$ 得 $t=2pu$、$v=6pu$，故 $b$ 只能取 $3pu$ 或 $6pu$。

反过来，当 $B=j+1$ 时，$u$ 为奇数，$9\mid u$，且 $7,p\nmid u$。两个候选都被 $9$ 整除，均不含因子 $7$。直接计算得

$$
\varphi(6pu)=\varphi(3pu)=3(p-1)\varphi(u)
=12\cdot7^j\varphi(u)=\varphi(w).
$$

两者确实都是原像，分类得证。特别地，$p=29$ 时分界在 $B=2$，$p=197$ 时分界在 $B=3$。在其余指数下，$w<n$ 的最小性仍保证至少有一个不同原像，而每个这样的原像都必须含 $p$、不含 $7$、且不被 $9$ 整除。

## 只出现一次的素因子

沿用上节的 $n,p,j,w,B$，记 $A=\nu_3(w)\ge2$。考虑素数
$$q=1+2^k3^a7^s,\qquad k,a\ge1,\quad s\ge0.$$
在所有不同于 $w$ 的正原像 $b$ 中，至少有一个满足 $q\parallel b$，当且仅当
$$k=1,\qquad a=A,\qquad B=j+s+1,\qquad q\nmid w.$$
这些条件一旦成立，写 $w=4\cdot3^A7^B u$，满足 $q\parallel b$ 的不同原像恰为 $pqu$ 和 $2pqu$。特别地，$k\ge2$ 或 $a=1$ 就足以排除 $q$ 只出现一次的情形，与 $w$ 的大小无关。

**证明。** $q=7$ 已由上节排除，且此时右侧条件亦不成立。其余情形下 $q\ne p$，因为 $3\mid q-1$ 而 $3\nmid p-1$。将 $b$ 如上节化为偶数 $v=qt$，得到 $2\mid t$、$p\mid t$、$q,7\nmid t$，以及 $\varphi(v)=2^k3^a7^s\varphi(t)$。下列三个构造覆盖全部情形：

| 条件 | 正整数 $X$ |
|---|---|
| $a=1$ | $2^{k+1}7^{j+s+1}t$ |
| $a\ge2$ 且 $3\mid t$ | $2^{k+1}3^{a-1}7^{j+s+1}t$ |
| $a\ge2$ 且 $3\nmid t$ | $2^k3^a7^{j+s+1}t$ |

每行均有 $p\mid X$ 和 $\varphi(X)=4\cdot7^j\varphi(v)$。前两行用 $\varphi(7^{j+s+1})=6\cdot7^{j+s}$，再把已有素因子的增加次数直接计入乘数。第三行还用 $\varphi(3^a)=2\cdot3^{a-1}$。由唯一性，三行均须满足 $X=pw$。前两行有 $8\mid X$，与 $4\parallel pw$ 矛盾。第三行比较 $2$ 的指数得 $k=1$ 且 $2\parallel t$，比较 $3,7$ 的指数得 $a=A$、$B=j+s+1$。又因 $q\nmid X$，故 $q\nmid w$。把 $w=4\cdot3^A7^B u$ 代回，得 $t=2pu$ 和 $v=2pqu$，只留下所列两个候选。

反过来，在所列条件下 $u$ 与 $2,3,7,p,q$ 均互素。于是
$$\varphi(pqu)=(4\cdot7^j)(2\cdot3^A7^s)\varphi(u)
=8\cdot3^A7^{B-1}\varphi(u)=\varphi(w).$$
$pqu$ 为奇数，加倍保持函数值。两个原像均含 $p$，均不同于 $w$，且 $q$ 恰好出现一次。

**对剩余原像的限制。** 若 $9\nmid b$，由 $3\mid\varphi(w)=\varphi(b)$ 可知至少一个素因子 $q\mid b$ 满足 $3\mid q-1$。否则欧拉乘积中只有 $3$ 自身的幂可能贡献因子 $3$，而 $9\nmid b$ 排除了它。若选到的 $q$ 在 $b$ 中重复，则 $q\mid\varphi(w)\mid\varphi(n)$，从而 $q\mid n$。若它只出现一次，上述定理表明：或者 $q-1$ 含有 $2,3,7$ 之外的素因子，或者 $q$ 必须恰为 $1+2\cdot3^A7^{B-j-1}$，且后一情形要求 $B\ge j+1$。因此对固定的 $n,p$，前驱只含 $2,3,7$ 的这种一次素因子至多有一个。

### 新素因子必须共同提供的 3 和 7 的幂

上述必要条件可以加强到只涉及 $n$ 之外的素数。设 $b\ne w$、$\varphi(b)=\varphi(w)$ 且 $9\nmid b$。令 $E$ 为整除 $b$ 而不整除 $n$ 的素数集合，$D$ 为整除 $w$ 而不整除 $b$ 的素数集合。则有精确等式
$$
\begin{aligned}
\sum_{q\in E}\nu_3(q-1)&=A-1+\sum_{r\in D}\nu_3(r-1)\ \ge A,\\
\sum_{q\in E}\nu_7(q-1)&=B-1-j+\sum_{r\in D}\nu_7(r-1).
\end{aligned}
$$
对任意素数 $\ell$，$\nu_\ell(\varphi(m))$ 等于 $\max(\nu_\ell(m)-1,0)+\sum_{r\mid m,\ r\text{ 为素数}}\nu_\ell(r-1)$。把它用于 $b,w$ 并消掉共同素因子的项。$b$ 比 $w$ 多出的素因子恰为 $E\cup\{p\}$，而 $p-1=4\cdot7^j$。再用 $9\nmid b$、$7\nmid b$ 就得到两式。第一式中 $7\in D$ 单独贡献 $\nu_3(6)=1$，给出下界。每个 $q\in E$ 在 $b$ 中只出现一次，否则 $q\mid\varphi(b)=\varphi(w)\mid\varphi(n)$ 将迫使 $q\mid n$。

因此，即使 $b$ 含有许多已整除 $n$ 的素数，它仍须从 $n$ **以外**取得至少 $A$ 个因子 $3$（按重数计）。除上节精确列出的两个原像外，令 $E_3=\{q\in E:3\mid q-1\}$，则
$$3^A\mid\prod_{q\in E_3}(q-1),\qquad
\forall q\in E_3\ \exists\text{ 素数 }r\notin\{2,3,7\}:\ r\mid n,\ r\mid q-1.$$
其中 $r\mid n$ 来自 $r\mid q-1\mid\varphi(b)\mid\varphi(n)$ 与最小反例的支持闭合性。若 $B\ne j+1$，最小性必给出至少一个不同原像，而且每个不同原像都满足 $9\nmid b$。若再有 $B<j+1$，上节的两个例外也自动排除，且第二式迫使被舍去的素数共同满足 $\sum_{r\in D}\nu_7(r-1)\ge j+1-B$。

### 从外部素数的前驱重建原像

仍设 $9\nmid b$ 且 $b\ne w$，写 $w=4\cdot3^A7^B u$。这里 $u$ 与 $2,3,7,p$ 互素。将 $b$ 化为偶数 $v$（奇数时加倍），保留上节 $E_3$ 的记号。下列两类恰好覆盖全部可能：

1. 若存在 $q\in E_3$，使 $q-1$ 在 $2,3,7$ 以外的每个素因子都整除 $v$，则 $B\ge j+1$，而且 $b$ 可按下式完整列出。令 $h$ 遍历 $u/\operatorname{rad}(u)$ 的正约数，其中 $\operatorname{rad}(u)$ 是 $u$ 的不同素因子的乘积。保留使 $q=1+2\cdot3^A7^{B-j-1}h$ 为素数且 $q\nmid n$ 的 $h$。对应的两个原像为
   $$ b=pq(u/h)\quad\text{或}\quad b=2pq(u/h). $$
   两者都只有一个来自 $n$ 以外的素因子 $q$。
2. 其余情形中，对**每个** $q\in E_3$，都存在素数 $r\notin\{2,3,7\}$ 同时满足 $r\mid w$、$r\nmid b$、$r\mid q-1$。这些 $q$ 仍共同提供至少 $A$ 个因子 $3$。

**证明。** 在第一类中写 $q-1=2^k3^a7^s h$，其中 $h$ 与 $42$ 互素。由 $q\parallel v$ 写 $v=qt$。因 $q\nmid h$，$h$ 的每个素因子均已整除 $t$。将前表三行的 $X$ 分别乘以 $h$，其欧拉函数值也恰好乘以 $h$。于是仍只有第三行可能，且有 $k=1,\ 2\parallel t,\ 3\nmid t,\ a=A,\ B=j+s+1$。从 $X=pw$ 得 $ht=2pu$。因 $p\mid t$ 而 $p\nmid u$，得 $p\nmid h$；对每个素因子 $r\mid h$，由 $r\mid t$ 得 $\nu_r(h)\le\nu_r(u)-1$。这正是 $h\mid u/\operatorname{rad}(u)$，且 $v=2pq(u/h)$。

反过来，给定这样的 $h,q$，$u/h$ 保留了 $u$ 的每个素因子，故 $h\varphi(u/h)=\varphi(u)$。由互素乘法公式，$\varphi(pq(u/h))=8\cdot3^A7^{B-1}\varphi(u)=\varphi(w)$，奇数加倍给出另一个原像；两者均与 $3$ 互素。若第一类的前提不成立，每个 $q\in E_3$ 都有一个 $2,3,7$ 以外的前驱素因子 $r\nmid v$。闭合性给出 $r\mid n$；因 $p\mid v$，有 $r\ne p$，故 $r\mid w$。这证明了第二类。

### 每个外部素数还必须满足的整除条件

对每个 $q\in E$，存在素数 $r\mid n$、$s\in D$，使
$$r^{\nu_r(n)}\mid q-1,\qquad r\mid s-1.$$
这个条件对 $3\nmid q-1$ 的外部素数同样成立。特别地，若 $S$ 是最大的被舍去素数，则每个 $q\in E$ 的前驱必须含有某个 $r<S$ 在 $n$ 中的完整素数幂。

事实上，$q-1\mid\varphi(w)\mid\varphi(n)$，故 $q-1$ 的素因子都整除 $n$。若其每个指数都严格小于在 $n$ 中的指数，令 $y=n/(q-1)$，则 $y$ 仍保留 $n$ 的全部素因子。于是 $\varphi(qy)=(q-1)\varphi(y)=\varphi(n)$，而 $q\nmid n$，矛盾。这给出了所需的 $r$。若没有 $s\in D$ 满足 $r\mid s-1$，从 $w$ 到 $b$ 消去共有素因子的前驱项后，$q-1$ 对 $\nu_r(\varphi(b))$ 的贡献至少为 $\nu_r(n)$，而 $w$ 一侧仅剩 $\max(\nu_r(w)-1,0)<\nu_r(n)$。这与 $\varphi(b)=\varphi(w)$ 矛盾。

## 与 $29$ 是否整除无关的推论

**$\varphi(n)/4$ 没有正整数原像。** 因 $4,9\mid n$，有 $4\mid\varphi(n)$。若 $\varphi(z)=\varphi(n)/4$，把 $z$ 化为同值的偶数 $v$，便有 $\varphi(4v)=4\varphi(v)=\varphi(n)$。唯一性迫使 $n=4v$，与 $8\nmid n$ 矛盾。

这给出一族可直接强迫出现的素因子。将 $n$ 写成 $4Tu$，其中 $T>1$、$T,u$ 均为奇数且互素。取任意 $h\mid u/\operatorname{rad}(u)$。若 $q=1+h\varphi(T)/2$ 为素数，必有 $q\mid u$，从而 $q^2\mid n$。因为 $\varphi(u)=h\varphi(u/h)$，若 $q\nmid u$，则 $q(u/h)$ 正是 $\varphi(n)/4$ 的一个原像。

特别地，取 $T=3^A7^B$，便得到
$$
q=1+2\cdot3^A7^{B-1}h\ \text{为素数}
\quad\Longrightarrow\quad q^2\mid n
\qquad(h\mid u/\operatorname{rad}(u)).
$$
这个 $3,7$ 特例也由 Carmichael–Klee 引理得到：取 $d=7^B$、$e=3^{A-1}h$，则 $1+e\varphi(d)=q$。例如只要 $B=2$，就有 $127^2\mid n$：直接取 $d=49$、$e=3$，用 $9\mid n$ 和 $1+3\varphi(49)=127$ 即可。上述四分之一函数值的证明则适用于任意奇数互素分解 $Tu$。[Ford，《The Distribution of Totients》，引理 7.2](https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf)

## 形式化与结论范围

### 同时删去一组素数幂后的全部原像

设 $n$ 是最小反例。任取一组整除 $n$ 的素数 $p$，要求 $4\mid p-1$，且 $p-1$ 的素因子均属于 $\{2,3,7\}$。删去所选素数在 $n$ 中的全部幂，得到 $w$。再删去 $w$ 中的 $4$ 和全部 $3$ 的幂，写作 $w=4\cdot3^A t$，其中 $A\ge2$，$t$ 与 $6$ 互素。则
$$
\{b>0:\ 36\mid b,\ \varphi(b)=\varphi(w)\}=\{w\},
\qquad
\{z>0:\ \varphi(z)=\varphi(t)\}=\{t,2t\}.
$$
例如，若 $29,197$ 都整除 $n$，可以同时删去两者的全部幂。两个结论对 $7$ 在 $n$ 中的每一种指数都成立。

**第一式。** 取 $36\mid b$ 且 $\varphi(b)=\varphi(w)$。令 $I$ 是所选素数中整除 $b$ 的那些。若 $I$ 为空，把删去的全部幂乘回 $b$，由互素乘法公式所得整数与 $n$ 同值，唯一性给出 $b=w$。

若 $I$ 非空，令 $c=\prod_{p\in I}(p-1)/4$，此处整个乘积只除以一次 $4$。写成 $c=2^i3^k7^j$。构造 $x$ 使 $\varphi(x)=c\varphi(b)$。当 $j=0$ 或 $7\mid b$ 时取 $x=cb$；乘数的每个素因子已经整除 $b$。其余情形取
$$x=2^i3^k7^{j+1}(b/6).$$
因 $36\mid b$，$b/6$ 仍被 $2,3$ 整除，$\varphi(b)=6\varphi(b/6)$。又因 $7\nmid b$，$\varphi(7^{j+1})=6\cdot7^j$ 给出所需等式。两种构造都保留 $b$ 中每个所选素数，也都没有引入新的所选素数，因为这些素数均不在 $\{2,3,7\}$ 中。

记 $e_p=\nu_p(n)$。对 $p\in I$ 把 $p^{e_p-1}$ 乘入 $x$，对其余所选素数把 $p^{e_p}$ 乘入 $x$。前者使欧拉函数值乘以 $p^{e_p-1}$，后者使之乘以 $p^{e_p-1}(p-1)$。最终函数值恰为 $\varphi(n)/4$，与其没有原像矛盾。

**第二式。** 对任何满足 $\varphi(z)=\varphi(t)$ 的 $z$，若 $z$ 为奇数就加倍，得到同值的偶数 $v$。若 $3\mid v$，则 $4\cdot3^{A-1}v$ 是 $36$ 的倍数，函数值等于 $4\cdot3^{A-1}\varphi(t)=\varphi(w)$。第一式迫使它等于 $w$，但左侧被 $8$ 整除而 $4\parallel w$。故 $3\nmid v$。此时 $2\cdot3^A v$ 也是 $36$ 的倍数，且有同一函数值，故 $2\cdot3^A v=w$，即 $v=2t$。这只允许 $z=t$ 或 $2t$，两者确实同值。

**函数值减半。** $\varphi(t)$ 还是其奇数部分相同的所有欧拉函数值中最小的一个。若 $\varphi(t)/2$ 是函数值，取它的一个偶原像 $v$，则 $2v$ 是 $\varphi(t)$ 的一个被 $4$ 整除的原像，与第二式矛盾。任意欧拉函数值都可以通过先取偶原像、再乘以 $2$ 而加倍，因此更低的整次二分也不可能是函数值。

若有 $k$ 个素数可供删去，各个子集给出 $2^k$ 个不同的 $\varphi(t)$。事实上，两种选择不同之处的任一素数 $p$ 均不属于 $\{2,3,7\}$，其在 $n$ 中的指数 $e_p\ge2$。保留它会向函数值贡献 $p^{e_p-1}$，其他可删素数的前驱均不含 $p$，因此两种选择所得函数值中 $p$ 的指数不同。

### 再把函数值加倍：三个或五个原像

沿用上述任意一组被删素数 $F$。写 $t=7^B u$，其中 $7\nmid u$；最小反例满足 $B\ge2$。令 $p_*=1+12\cdot7^{B-1}$。则
$$
\varphi^{-1}(2\varphi(t))=
\begin{cases}
\{3t,4t,6t,p_*u,2p_*u\},&p_*\in F,\\
\{3t,4t,6t\},&p_*\notin F .
\end{cases}
$$
若 $p_*$ 为合数，自然属于第二种情况。比如 $B=2$ 时 $p_*=85$，无论删去哪一组，都只有三个原像。

**证明。** $3t,4t,6t$ 直接满足等式。若 $4\mid b$ 且 $\varphi(b)=2\varphi(t)$，则 $b/2$ 是 $\varphi(t)$ 的偶原像，只能等于 $2t$。其余原像成对出现：一个奇数 $b$ 及其两倍。若 $3\mid b$，则 $2\cdot3^{A-1}(2b)$ 是 $36$ 的倍数，函数值为 $\varphi(w)$，故它等于 $w$，解得 $b=3t$。

余下只需处理与 $6$ 互素的 $b$。令 $y=2\cdot3^A b$，则 $\varphi(y)=\varphi(w)$，且 $2\parallel y$。设 $I=\{p\in F:p\mid b\}$。若 $I$ 为空，乘回全部删去的素数幂得 $y=w$，与 $4\parallel w$ 矛盾。写 $H=\prod_{p\in I}(p-1)=2^s3^a7^j$，有 $s\ge2|I|$。对任何只涉及与 $y$ 相同的所选素数、且满足 $\varphi(X)=H\varphi(y)$ 的 $X$，按前节方法乘回各素数幂，由唯一性并约去共同因子得到
$$ X=w\prod_{p\in I}p. $$
若 $j=0$ 或 $7\mid b$，取 $X=Hy$ 即与右侧恰含两个因子 $2$ 矛盾。否则 $7\nmid b$ 且 $j>0$。取
$$ X=2^{s-1}3^a7^{j+1}(y/3). $$
因 $9\mid y$ 且 $y/3$ 为偶数，欧拉乘积公式给出 $\varphi(X)=H\varphi(y)$。比较 $X$ 与右侧中 $2,3,7$ 的指数，依次得到 $s=2$、$A-1+a=A$、$j+1=B$。因而 $I$ 恰有一个素数，它只能是 $p_*$；代入等式得 $b=p_*u$。反之，若 $p_*\in F$，则 $p_*\nmid u$，而 $\varphi(p_*u)=12\cdot7^{B-1}\varphi(u)=2\varphi(t)$。它与其两倍均不含 $7$，因此与前三个原像不同。

### 指定素因子时的精确判据

记 $S(L)$ 为 $L$ 的素因子集合。对任意正整数 $c,L$ 和包含 $S(c)\cup S(L)$ 的有限素数集 $S$，存在素因子集合恰为 $S$ 且函数值为 $c\varphi(L)$ 的正整数，当且仅当
$$
J=\prod_{r\in S\setminus S(L)}(r-1)
\quad\text{整除}\quad K=cL/\operatorname{rad}(L).
$$
若整除成立，原像就是 $(K/J)\prod_{r\in S}r$。这是因为 $K/J$ 的每个素因子都在 $S$ 中，而 $\varphi(L)=(L/\operatorname{rad}(L))\prod_{r\mid L,\ r\text{ 为素数}}(r-1)$。反之，任何具有所给素因子集合的原像都必须提供全部这些 $r-1$，约去已有素因子的贡献即得 $J\mid K$。

因此若 $\varphi(n)/4=\varphi(d)\varphi(y)$，取 $L=\operatorname{lcm}(d,y)$、$c=\varphi(\gcd(d,y))$，有 $\varphi(d)\varphi(y)=c\varphi(L)$。对上述每个 $S$，必有 $J\nmid K$，否则将直接构造出 $\varphi(n)/4$ 的原像。

### 核验情况

同一表示中的两项整除判据见 `Counterexample.stripped_prime_window` 和 `Counterexample.top_window_prime_dvd`。取最大指数及由一组素数推出平方整除的定理见 `LeastCounterexample.maximal_stripped_core` 和 `LeastCounterexample.stripped_block_prime_square`。这四项的公理依赖为 `propext`、`Classical.choice`、`Quot.sound`。$127$ 与 $3049$ 的数值推论在正文中给出了算术证明。[Lean 源文件](../CTC/UniversalTotientMultiplier.lean)

指定素因子的充要条件及其四分之一函数值推论分别对应 `scaled_support_iff` 和 `LeastCounterexample.quarter_support_obstruction`。同时删去一组素数幂后的两个原像结论对应 `LeastCounterexample.stripped_group_unique_on_36` 和 `LeastCounterexample.stripped_group_odd_fiber`。以上均通过 Lean 检查，只依赖 `propext`、`Classical.choice`、`Quot.sound`。加倍后的三个或五个原像已给出纸面证明。

$337$ 及相应同余类的排除见 `LeastCounterexample.exclude_336_family`、`LeastCounterexample.exclude_progression_337`。四分之一函数值无原像及奇数互素分解的推论见 `LeastCounterexample.not_four_times_totient`、`LeastCounterexample.half_block_prime`。四项声明均通过 Lean 检查，公理依赖为 `propext`、`Classical.choice`、`Quot.sound`。

两个排除结论对应 Lean 声明 `LeastCounterexample.incompatible_757_47629` 和 `LeastCounterexample.exclude_progression_757_47629`。文件末尾附有各自的 `#print axioms` 查询。已核验的公理依赖为 `propext`、`Classical.choice`、`Quot.sound`。最小反例是定理的显式假设。[Lean 源文件](../CTC/UniversalTotientMultiplier.lean)

偶原像导致 $8\mid n$ 的排除引理及 $q-1=6d$ 的一次因子排除引理分别对应同一文件中的 `LeastCounterexample.exclude_even_scaled_preimage` 与 `LeastCounterexample.exclude_simple_six_factor`。两项已通过 Lean 检查，公理依赖均为 `propext`、`Classical.choice`、`Quot.sound`。完整的原像分类及指数等式在本文给出纸面证明。上述结果排除了特定候选及原像；完整证明还须覆盖其余候选。局部约数判据的证明、其他已排除情形及相关模块见[完整研究记录](minimal-counterexample.md)。
