# 完整原像集合与多素数联合替换

2026-10-11。

## Lean 定理

文件：`CTC/SupportParametrization.lean`，由根入口 `CTC.lean` 导入。

对正整数 m 和有限素数集合 S，定义

\[
R_S=\prod_{p\in S}p,\qquad D_S=\prod_{p\in S}(p-1).
\]

`AdmissibleSupport m S` 的条件为：S 中每个元素都是素数，
`D_S ∣ m`，且 `Supp(m/D_S) ⊆ S`。重建函数为

\[
W_m(S)=R_S\frac{m}{D_S}.
\]

源文件给出以下定理：

- `supportWitness_spec`：合法支持集重建出正整数，素因子集合恰为 S，totient 恰为 m。
- `supportWitness_primeFactors`：对每个正整数 n，以其 totient 和素因子集合重建，结果恰为 n。
- `admissibleSupport_subset_candidates`：合法支持集包含于有限集合 `{p : p 是素数且 p−1 ∣ m}`；其中 p≤m+1。
- `mem_inverseTotient`：`n ∈ inverseTotient m ↔ 0 < n ∧ φ(n)=m`，适用于任意正整数 m。
- `hasMate_iff_admissibleSupport`：n 存在不同原像，当且仅当存在不同于 `n.primeFactors` 的合法支持集。
- `conjecture_iff_inverseTotient_card`：CTC 等价于对所有正整数 m，`inverseTotient m` 的元素个数不等于 1。

`inverseTotient` 枚举有限候选素数集合的全部子集，检查合法性并重建原像。
这是搜索完整性规范，适合检查外部算法给出的结果。其通用完整性定理没有设置数值上界。

数值定理检查 `inverseTotient 1 = {1,2}`、
`inverseTotient 12 = {13,21,26,28,36,42}`，以及 `HasMate 12348` 的联合支持集证书。
数值归约使用 Lean 的 `decide +kernel`。

## 可复用的算法脚手架

[Alekseyev 的原始论文](https://cs.uwaterloo.ca/journals/JIS/VOL19/Alekseyev/alek5.pdf)
使用受限 Dirichlet 级数计算乘性函数的原像、原像数量及极值。
[作者的 invphi.gp 源码](https://raw.githubusercontent.com/maxale/gpscripts/main/invphi.gp)
提供 `invphi`、`invphiNum`、`invphiMin`、`invphiMax`。
其中 `cook_phi` 构造候选素数幂，`dynamicNum` 在目标值的约数集合上累计原像数量。

源码中的候选素数筛选调用 `ispseudoprime`。用于证明时需要核验素数证书、输入分解
和最终数学断言。源码还有 `INV_SQUARE_FREE`、`INV_COPRIME_TO` 等全局筛选设置，
使用时需要明确结果的定义域。本次已阅读源码；没有安装或运行 PARI/GP。

## 联合素数集合的精确分解

以下为数学推导；这一计数恒等式尚未写入 Lean。

固定正整数 m、有限素数集合 S，假设 `Supp(m) ⊆ S`。定义

\[
E=\{q\notin S:q\text{ 是素数且 }q-1\mid m\},
\qquad
F_S(d)=\#\{a>0:\operatorname{Supp}(a)\subseteq S,\ \varphi(a)=d\}.
\]

对 T⊆E，记 `D_T=∏_{q∈T}(q−1)`。则

\[
\#\varphi^{-1}(m)
=\sum_{\substack{T\subseteq E\\D_T\mid m}}
F_S\!\left(\frac m{D_T}\right).
\]

证明：若 φ(k)=m，且 q∣k、q∉S，则 q∤m。若 q²∣k，
由 Euler 公式可得 q∣φ(k)，矛盾。因此每个外部素因子只出现一次。
唯一分解给出 `k=a∏_{q∈T}q`，其中 `Supp(a)⊆S`、T⊆E，
并且 a 与该乘积互素。于是 `φ(k)=φ(a)D_T`。
反向对每个满足整除条件的 T，以及每个计入 `F_S(m/D_T)` 的 a，
同一乘积构造出原像。两种构造互逆，计数公式成立。

## 联合替换证书

取 `n=12348=2²·3²·7³`，则 `φ(n)=3528`。
集合 `T={29,127}` 满足

\[
D_T=28\cdot126=3528,\qquad m/D_T=1,
\qquad W_m(T)=29\cdot127=3683.
\]

`joint_support_example` 通过合法支持集定理验证 `HasMate 12348`。
相应数学等式为 `φ(3683)=φ(12348)=3528`。

在计数分解中，以 S={2,3,7} 为旧支持集，T={29} 要求 `F_S(126)>0`，
T={127} 要求 `F_S(28)>0`；这两个数量均为 0。
T={29,127} 对应 `F_S(1)=2`，产生 3683 和 7366。
单独两个数量为 0 的证明见 `JOINT-PRIME-OBSTRUCTION.md`。

## 尚需解决的全局存在性

对平方丰满的 n，令 m=φ(n)、S=Supp(n)，并假设 `Supp(m)⊆S`。
支持集刚性给出 `F_S(m)=1`。由上述分解，构造不同原像的目标是证明存在

\[
\varnothing\ne T\subseteq E,\qquad D_T\mid m,
\qquad F_S(m/D_T)>0.
\]

现有最小反例必要条件允许把 CTC 的反证研究限制到这一类 n。
上述非空集合 T 的普遍存在性仍未证明，CTC 的完整证明仍未完成。

## 验证结果

2026-10-25，本模块随默认项目构建通过，入口检查通过，退出码均为 0。
新增模块的八项公理审计全部为 `[propext, Classical.choice, Quot.sound]`。
`CTC.lean` 已导入新增模块。
完整范围及可移植复现命令见 [VERIFICATION.md](../VERIFICATION.md)。
