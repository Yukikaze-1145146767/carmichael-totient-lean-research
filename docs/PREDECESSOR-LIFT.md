# 较小原像的提升公式与 27 整除分支

2026-10-24。

记 `rad(d)` 为 d 的所有不同素因子的乘积，`rad(1)=1`。
以下反例性质均为带假设的定理；本文件没有证明 `Carmichael.Conjecture`。

## 提升公式

设 p 为素数，p∣a，p∤c，且 p−1 的所有素因子都整除 c。若

\[
\varphi((p-1)c)=\varphi(a),
\]

则

\[
\begin{aligned}
\varphi(p^2c)
 &=p(p-1)\varphi(c)\\
 &=p\varphi((p-1)c)\\
 &=p\varphi(a)\\
 &=\varphi(pa).
\end{aligned}
\]

对应定理为 `prime_predecessor_lift_totient`。
得到原目标值之后，还须检查 `p²c≠pa`，才能得到不同的原像。

## 立方分支的整除限制

设 n=pa 是反例，p²∣a，且 b>0、b≠a、φ(b)=φ(a)。则

\[
p\nmid b,\qquad (p-1)\operatorname{rad}(p-1)\nmid b. \tag{1}
\]

第一项来自已经核验的 `Counterexample.factor_fiber_avoids_prime`：
若 p∣b，pb 就是 n 的不同原像。

证明第二项，假设 b=(p−1)rad(p−1)t，令 c=rad(p−1)t。
于是 c>0，p∤c，且 p−1 的全部素因子都整除 c。
提升公式给出 φ(p²c)=φ(n)。n 的原像唯一性迫使 n=p²c。
另一方面，写 a=p²u，便有 p³u=p²c，消去 p² 得 c=pu。
这与 p∤c 矛盾，故式 (1) 成立。

对应定理为 `Counterexample.factor_fiber_predecessor_budget`。
该结论适用于每一个不同原像 b，量词没有限制在某个选定见证上。

## 素数 3 的结论

取 p=3，则 `(p−1)rad(p−1)=4`。因此，若 3a 是反例且 9∣a，
所有满足 b>0、b≠a、φ(b)=φ(a) 的 b 都满足

\[
3\nmid b,\qquad 4\nmid b. \tag{2}
\]

进一步假设 n 是最小反例且 27∣n。令 a=n/3，最小性给出 a 的不同原像 k。
由式 (2)，k 是奇数或奇数的两倍。取其奇数部分 b，得到

\[
b>0,\qquad b\text{ 为奇数},\qquad 3\nmid b,
\qquad \varphi(b)=\varphi(a).
\]

于是 a、b、2b 是三个不同的正整数原像：a 被 3 整除，b 和 2b 均不被 3 整除；
b>0 保证 b≠2b。因此

\[
\#\{k>0:\varphi(k)=\varphi(n/3)\}\ge 3. \tag{3}
\]

同时，立方下降产生的素数 q 在取奇数部分后仍然保留，因为 q>3。它满足

\[
q\mid b,\qquad q\nmid n,\qquad q^2\nmid b,
\qquad 3\mid q-1,\qquad q>3.
\]

对应定理为 `LeastCounterexample.three_cube_odd_descent` 和
`LeastCounterexample.three_cube_lower_fiber_card`。

式 (3) 的目标值是 φ(n/3)。原目标值 φ(n) 的第二原像并未由这些结论构造出来。
本轮证明给出了提升公式及其整除限制，没有排除假设中的最小反例。

## 核验状态

2026-10-24，独立检查退出码为 0；2026-10-25，又随默认项目构建通过。
五项定理全部通过 Lean 内核检查。
五项公理审计均为 `[propext, Classical.choice, Quot.sound]`。

独立复现命令（先完成默认项目构建）：

```sh
lake env lean CTC/PredecessorLift.lean
```

源码没有使用 `sorry`、`admit`、新增公理或 `native_decide`。
