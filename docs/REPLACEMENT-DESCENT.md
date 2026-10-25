# 素数替换的整除约束与最小反例下降

2026-10-17。

## 被删素数与新增素数

设正整数 n、k 满足 φ(k)=φ(n)。记

\[
S=\operatorname{Supp}(n)\setminus\operatorname{Supp}(k),\qquad
T=\operatorname{Supp}(k)\setminus\operatorname{Supp}(n),
\]

并记 `R_U=∏_{p∈U}p`、`D_U=∏_{p∈U}(p−1)`。
Euler 公式消去共同支持集，得到

\[
kR_SD_T=nR_TD_S. \tag{1}
\]

若 p 是素数、p²∣n、p∤k，则 p∈S。乘积 R_S 中 p 恰出现一次，
k 和 R_T 都不被 p 整除。比较式 (1) 的 p 进赋值得到

\[
v_p(D_T)=v_p(n)-1+v_p(D_S)\geq1. \tag{2}
\]

因此，必有一个 q∈T 满足 p∣q−1，特别地 q>p。这适用于任意正整数 n、k，
仅要求被删的 p 在 n 中至少出现两次，无需假设 n 的其他素因子指数。

`CTC/ReplacementDescent.lean` 形式化式 (1)、整除结论 `p∣D_T`，
以及上述 q 的存在性。式 (2) 的精确赋值等式在此给出数学证明，未单独形式化。

## 最小反例中的素数立方

假设 n 是最小正整数反例，p 是素数且 p³∣n。令 a=n/p，则

\[
0<a<n,\qquad p^2\mid a,\qquad \varphi(n)=p\varphi(a).
\]

由最小性，存在 b>0、b≠a，满足 φ(b)=φ(a)。

如果 p∣b，便有 φ(pb)=pφ(b)=φ(n)。反例的唯一性要求 pb=n=pa，
从而 b=a，矛盾。因此 p∤b。

将上一节用于 a、b，得到素数 q，满足

\[
q\mid b,\qquad q\nmid a,\qquad p\mid q-1,\qquad q>p.
\]

由于 n=pa 且 q≠p，还可得 q∤n。

此外，q²∤b。否则 q∣φ(b)=φ(a)，而 a∣n 蕴涵 φ(a)∣φ(n)。
此前已形式化的最小反例性质 `LeastCounterexample.totient_support`
将推出 q∣n，与 q∤n 矛盾。

因此本节得到确切的存在性结论：

\[
\boxed{\exists b,q:\quad
b\ne n/p,\quad \varphi(b)=\varphi(n/p),\quad p\nmid b,\quad
q\mid b,\quad q\nmid n,\quad q^2\nmid b,\quad p\mid q-1,\quad q>p.}
\]

其中 b 为正整数，q 为素数。这是
`LeastCounterexample.prime_cube_descent` 的内容。

## 下降步骤的适用范围

这里得到的 b 与 n/p 有相同的 φ 值。直接乘回 p 时，因为 p∤b，实际等式为

\[
\varphi(pb)=(p-1)\varphi(b)=(p-1)\varphi(n/p),
\]

尚不能给出与 n 同 φ 值的不同整数。新素数 q 的指数恰为 1，也不满足再次
应用素数立方下降所需的条件。上述推导因此没有形成排除最小反例的无限上升矛盾。

本文件记录的定理是反例必要条件，没有证明 `Carmichael.Conjecture`。

## 文献核对

[Saunders，Diophantine Equations Involving the Euler Totient Function，命题 2](https://arxiv.org/pdf/1902.01638)
证明 φ 在正的平方丰满整数上是单射。本文的替换约束与该结论相容；
本次不作数学新颖性声明。

## 形式化条目

- `support_exchange_balance`：消去共同支持集后的等式。
- `removed_prime_dvd_new_predecessors`：被删素数必须整除新增素数减一项的乘积。
- `exists_new_prime_above_removed`：出现更大的新增素数。
- `Counterexample.factor_fiber_avoids_prime`：较小原像的不同分支必须避开被除去的素数。
- `LeastCounterexample.divisor_fiber_external_prime_not_sq_dvd`：外部素数至多出现一次。
- `LeastCounterexample.prime_cube_descent`：最小反例下的完整存在性结论。

## 验证结果

2026-10-25，本模块随默认项目构建通过，退出码 0。根入口 `CTC.lean` 已导入该模块。

新增六项定理的公理审计均为 `[propext, Classical.choice, Quot.sound]`，
不含 `sorryAx`。新增源文件未使用 `sorry`、`admit`、新增 `axiom` 或 `native_decide`。
包括既有模块在内，当前默认项目构建包含四十四项公理审计。

同日根入口检查退出码为 0。完整范围见 [VERIFICATION.md](../VERIFICATION.md)。
