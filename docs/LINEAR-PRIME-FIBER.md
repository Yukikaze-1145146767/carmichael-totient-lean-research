# 素数指数恰为二时的完整内部原像分类

2026-10-17。

## 一般定理

设 p 为素数、t 为正整数，满足：

- p∤t；
- t 的每个素因子都至少出现两次；
- p−1 的每个素因子都整除 t。

令 `Supp(a)` 表示 a 的素因子集合。则

\[
\{k>0:\varphi(k)=\varphi(pt),\ \operatorname{Supp}(k)\subseteq
\operatorname{Supp}(pt)\}
=\{pt,(p-1)t\}. \tag{1}
\]

两数严格满足 `(p−1)t<pt`，因此式 (1) 恰有两个元素。
`CTC/LinearPrimeFiber.lean` 中的 `linear_prime_internal_fiber`
证明双向条件，`linear_replacement_lt` 证明严格不等式。

## 证明

记 `a=pt`、`b=(p−1)t`、`N=p²t`。由于 p∤t，

\[
\varphi(a)=(p-1)\varphi(t).
\]

由于 p−1 的素因子全部出现在 t 中，

\[
\varphi(b)=(p-1)\varphi(t)=\varphi(a).
\]

同时 `Supp(b)=Supp(t)`，b 与 N 都平方丰满。

取式 (1) 左侧任意 k。

若 p∣k，则

\[
\varphi(pk)=p\varphi(k)=p\varphi(a)=\varphi(N).
\]

pk 的素因子都属于 N 的支持集。应用已形式化的平方丰满支持集刚性定理，
得到 `pk=N=p²t`，所以 `k=pt`。

若 p∤k，则 `Supp(k)⊆Supp(t)=Supp(b)`，且 `φ(k)=φ(b)`。
对平方丰满的 b 应用同一定理，得到 `k=b=(p−1)t`。

反向，两数为正，素因子都在 `Supp(pt)` 内，且已经验证 totient 相等。
故双向条件成立。由 t>0 和 p−1<p，两数严格不同。

## 最小反例的平方分支

若 n 是最小正整数反例，且 `n=p²t`、p∤t，则一般定理的条件全部成立：

1. n>0 推出 t>0。
2. 任意素数 q∣t 均满足 q≠p。最小反例性质给出 q²∣n；
   利用 q² 与 p² 互素，得到 q²∣t。
3. 若素数 q∣p−1，最小反例的前驱支持集性质给出 q∣n。
   因 q≠p，得到 q∣t。

`LeastCounterexample.prime_square_internal_fiber` 因而证明：

\[
\boxed{
0<k\ \land\ \varphi(k)=\varphi(n/p)\ \land\
\operatorname{Supp}(k)\subseteq\operatorname{Supp}(n)
\quad\Longleftrightarrow\quad
k=n/p\ \lor\ k=(p-1)n/p^2.}
\]

这里的最小反例是假设；定理没有断言此类反例实际存在。

## 对下降步骤的具体含义

在平方分支中，较小输入 n/p 已有明确的另一原像 `(p−1)n/p²`，
全部素因子都来自 n。应用最小性取得的第二原像可以恰好是这个整数。

任何第三个不同原像都必须引入 n 之外的素数。要利用第三原像，必须另行建立
其存在性及返回原目标值 `φ(n)` 的构造。式 (1) 完整刻画的对象是较小目标值
`φ(n/p)` 在旧支持集中的原像；`Carmichael.Conjecture` 不在本次已证明定理之列。

## 验证

2026-10-25，本模块随默认项目构建通过，退出码 0。模块已由 `CTC.lean` 导入。

三项新增定理均通过公理审计：严格不等式依赖 `[propext, Quot.sound]`，
两个分类定理依赖 `[propext, Classical.choice, Quot.sound]`。
源文件未使用 `sorry`、`admit`、新增 `axiom` 或 `native_decide`。
当前根入口构建直接或间接覆盖十二个项目模块，包含四十四项公理审计。

同日入口检查退出码为 0。完整范围见 [VERIFICATION.md](../VERIFICATION.md)。
