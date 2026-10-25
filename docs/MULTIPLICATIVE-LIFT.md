# 奇素数倍的 totient 提升与整除关系

2026-10-24。本文给出一般性证明；对应 Lean 源码已通过内核检查。

## 定理

设 b>0，p 为奇素数，b∣k，且 φ(k)=pφ(b)，则 p∣b。

等价地，若 p∤b，则对每个非负整数 c，

\[
\varphi(cb)\ne p\varphi(b). \tag{1}
\]

## 证明

固定 b 与 p，假设 p∤b。对乘子 c 作强归纳，证明式 (1)。
记 F=φ(b)>0。c=0 时左侧为 0；c=1 时左侧为 F，两者都不等于 pF。

设 c>1，取素因子 q，写 c=qd。则 0<d<c。
因为 b∣db，欧拉函数的整除性质给出 φ(db)=tF，其中 t 是正整数。

若 q∣db，则

\[
\varphi(cb)=q\varphi(db)=qtF.
\]

假设该值等于 pF，消去 F 得 qt=p。由 p、q 都为素数，得到 q=p、t=1。
由于 p∤b，p∣db 推出 p∣d，因而 pb∣db。再次使用欧拉函数的整除性质：

\[
(p-1)F=\varphi(pb)\mid\varphi(db)=F.
\]

这不可能，因为 p≥3 且 F>0。

若 q∤db，则

\[
\varphi(cb)=(q-1)\varphi(db)=(q-1)tF.
\]

假设该值等于 pF，消去 F 得 `(q−1)t=p`。于是 q−1=1 或 q−1=p。
后一种情况意味着 q=p+1，是大于 2 的偶数，违背 q 为素数。
前一种情况给出 q=2、t=p，从而 φ(db)=pF，与 d<c 时的归纳假设矛盾。
归纳完成。对 b∣k 写 k=cb，即得定理。

## 对最小反例下降的作用

设最小反例 n=pa，p 为奇素数且 p²∣a。
已有下降论证产生 b>0、b≠a、φ(b)=φ(a)，并强制 p∤b。
又因 p∣a，φ(n)=pφ(a)=pφ(b)。由本定理，任何满足 φ(k)=φ(n) 的 k 都不能是 b 的倍数。

因此，从这个 b 出发构造原目标值的原像，必须允许删去或替换 b 的因子。
这个限制覆盖所有整数乘子；它没有断言删因子构造一定存在，也没有排除最小反例。

## 形式化状态

`CTC/MultiplicativeLift.lean` 按上述归纳证明写出了
`not_prime_totient_multiple` 和 `prime_dvd_of_totient_ratio_of_dvd`。
2026-10-24，独立检查退出码为 0，两项定理的公理审计均为
`[propext, Classical.choice, Quot.sound]`。源码已导入 `CTC.lean`。
源码没有使用 `sorry`、`admit`、新增公理或 `native_decide`。

2026-10-25，本模块随默认项目构建通过。独立复现命令（先完成默认项目构建）：

```sh
lake env lean CTC/MultiplicativeLift.lean
```
