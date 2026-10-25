# Carmichael Totient：Lean 形式化研究

本仓库保存 Carmichael's Totient Conjecture（CTC）的辅助定理、等价归约、逆欧拉函数枚举和研究笔记。**本仓库没有给出 CTC 的完整证明，也没有给出其反例。**

CTC 的正整数表述是：对每个 `n > 0`，存在正整数 `k ≠ n`，满足 `φ(k) = φ(n)`。Lean 中的目标定义为 `Carmichael.Conjecture`。定义一个命题和证明它是不同的工作；本项目没有 `Carmichael.Conjecture` 的证明项。

## 已完成的形式化内容

| 内容 | 源码 | 已证明结论及适用范围 |
| --- | --- | --- |
| 基础与模 8 归约 | [Basic](CTC/Basic.lean)、[Reduction](CTC/Reduction.lean) | 不被 4 整除的正整数有另一原像；CTC 等价归约到 `n ≡ 4 (mod 8)` |
| 反例的必要条件 | [Propagation](CTC/Propagation.lean)、[CollectiveDescent](CTC/CollectiveDescent.lean)、[MinimalCounterexample](CTC/MinimalCounterexample.lean) | 条件性素数平方传播、互素下降、最小反例的支持集与平方整除性质 |
| 奇原像归约 | [OddFiber](CTC/OddFiber.lean) | `HasMate (4*a)` 的三分支刻画及 `Conjecture ↔ OddFiberCore` |
| 完整逆像枚举 | [SupportParametrization](CTC/SupportParametrization.lean) | 合法支持集重建与完整性；`n ∈ inverseTotient m ↔ 0 < n ∧ φ(n)=m`，其中 `m>0` |
| 支持集刚性 | [SupportRigidity](CTC/SupportRigidity.lean) | 正整数 `n` 平方丰满时，同 totient 且素因子支持包含于 `n` 的正整数只能为 `n` |
| 替换与下降 | [ReplacementDescent](CTC/ReplacementDescent.lean) | 删除平方素因子必须引入更大素数；最小反例的素数立方下降 |
| 旧支持集内的原像 | [LinearPrimeFiber](CTC/LinearPrimeFiber.lean) | 在文件明确列出的条件下，`φ(pt)` 在旧支持集内恰有 `pt`、`(p−1)t` 两个原像 |
| 减一项提升 | [PredecessorLift](CTC/PredecessorLift.lean) | 条件提升公式及整除限制；若最小反例 `n` 满足 `27 ∣ n`，则较小目标值 `φ(n/3)` 至少有三个原像 |
| 乘法提升的限制 | [MultiplicativeLift](CTC/MultiplicativeLift.lean) | 若 `b>0`、`p` 为奇素数、`b ∣ k` 且 `φ(k)=pφ(b)`，则 `p ∣ b` |

已形式化的数值证书包括：

- `inverseTotient 1 = {1,2}`；
- `inverseTotient 12 = {13,21,26,28,36,42}`；
- `HasMate 12348`，证书使用 `φ(12348)=φ(29·127)=3528`。

另外保留 [PrimeDescent](CTC/PrimeDescent.lean)、[FermatDescent](CTC/FermatDescent.lean)、[PrimeExchange](CTC/PrimeExchange.lean)、[ExceptionalPrime](CTC/ExceptionalPrime.lean) 四个扩展模块。它们不由默认入口导入，验证范围见 [VERIFICATION.md](VERIFICATION.md)。`ExceptionalPrime` 是带显式假设的条件定理，不证明满足这些假设的素数存在。

这里的成果是可检查的形式化及研究材料。不主张已知必要条件、辅助论证或数值例子的数学新颖性；文献线索保存在相应笔记与 [REFERENCES.md](REFERENCES.md)。

## 证明边界与公理

`OddFiberCore` 仍是待证命题定义。精确枚举定理也没有证明所有非空原像集合至少有两个元素。较小目标值 `φ(n/p)` 的多个原像，不能直接视为原目标值 `φ(n)` 的多个原像。

已审计定理的公理依赖限于 Lean 的 `propext`、`Classical.choice`、`Quot.sound`，具体范围、含义与条件假设见 [AXIOMS.md](AXIOMS.md)。本项目不通过新增 CTC 公理、`sorry` 或 `admit` 补齐目标。

`docs/` 同时包含已经形式化的定理说明和未形式化的纸面推导，各文档标明其范围。纸面例子对若干较强构造命题给出障碍，不能用于宣称 CTC 已解决。

## 复现

工具链固定为 Lean `v4.34.0`，mathlib 固定为 `v4.34.0`，具体提交见 `lake-manifest.json`。在已有 Git 与 elan 的环境中，于仓库根目录运行：

```sh
lake exe cache get
lake build
lake lean Main.lean
lake build CTC.PrimeDescent CTC.FermatDescent CTC.PrimeExchange CTC.ExceptionalPrime
```

前三条覆盖默认项目及入口，最后一条构建四个扩展模块。命令中的构建成功只说明已写出的定理通过检查；不会证明仅被定义的 CTC 目标。发布时的本地验证记录和干净环境复现边界见 [VERIFICATION.md](VERIFICATION.md)。

有限实验使用 Node.js 的内置模块：

```sh
node research/inverse_totient.mjs
```

脚本会重新生成 `research/inverse-totient-results.json`。原始实验针对 `1 ≤ m ≤ 1000`，利用 `n ≤ 2m²` 的覆盖界，交叉比较三种算法；记录包含 1,941 个原像、291 个非空原像集合，最大集合大小为 49。它是有限计算，未经 Lean 认证。详情见 [实验报告](docs/INVERSE-TOTIENT-EXPERIMENT.md)。

## 阅读顺序

1. [完整原像集合](docs/EXACT-FIBER-RESEARCH.md)和[奇原像归约](docs/ODD-FIBER-PROOF.md)。
2. [替换下降](docs/REPLACEMENT-DESCENT.md)、[旧支持集原像](docs/LINEAR-PRIME-FIBER.md)。
3. [减一项提升](docs/PREDECESSOR-LIFT.md)和[乘法提升限制](docs/MULTIPLICATIVE-LIFT.md)。
4. [数学路线](docs/MATHEMATICAL-ROUTES.md)、[多素数替换障碍](docs/JOINT-PRIME-OBSTRUCTION.md)、[单位群路线障碍](docs/UNIT-GROUP-OBSTRUCTION-324.md)。

发布副本只包含筛选后的研究文件，不含原工作区历史、账户配置、依赖缓存或原始执行日志。脱敏范围见 [PRIVACY.md](PRIVACY.md)。
