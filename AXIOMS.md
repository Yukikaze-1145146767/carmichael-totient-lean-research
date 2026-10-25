# 公理依赖与显式假设

Lean 源码使用 `#print axioms` 检查指定定理的传递公理依赖，包括其调用的引理。完整审计名单来自各文件末尾的指令；默认入口共包含 44 项。

## 标准基础公理

| 名称 | 含义 |
| --- | --- |
| `propext` | 命题外延性：逻辑等价的命题相等 |
| `Classical.choice` | 从非空类型中选择元素的经典选择原则 |
| `Quot.sound` | 商类型中，满足相应关系的元素具有相同的商像 |

这些依赖属于 Lean/mathlib 使用的逻辑基础，不是假设 CTC 成立。这里没有声称形式化结果“完全不依赖公理”。Lean 内核、编译工具链及计算机执行环境仍属于验证的信任基础。

## 默认入口的审计覆盖

表中的“标准三项”指上面的三个名称，不包含其他公理。

| 模块 | 审计项数 | 公理集合 |
| --- | ---: | --- |
| `Basic` | 5 | 标准三项 |
| `Reduction` | 2 | 标准三项 |
| `Propagation` | 3 | 标准三项 |
| `OddFiber` | 2 | 标准三项 |
| `SupportParametrization` | 8 | 标准三项 |
| `CollectiveDescent` | 2 | 标准三项 |
| `MinimalCounterexample` | 5 | 标准三项 |
| `SupportRigidity` | 1 | 标准三项 |
| `ReplacementDescent` | 6 | 标准三项 |
| `LinearPrimeFiber` | 3 | `linear_replacement_lt` 为 `[propext, Quot.sound]`；其余两项为标准三项 |
| `PredecessorLift` | 5 | 标准三项 |
| `MultiplicativeLift` | 2 | 标准三项 |
| **合计** | **44** | **均不超出标准三项** |

这是指定导出结论的依赖审计；不等同于逐一打印 mathlib 或本项目每一个内部辅助声明。扩展模块的验证单独记录在 [VERIFICATION.md](VERIFICATION.md)。

## 条件定理的前提

`Counterexample n`、`LeastCounterexample n`、素性、正性、互素性和支持集包含等条件写在具体定理的类型中。Lean 验证的是“这些前提推出结论”。`#print axioms` 不会把定理参数列为额外公理，阅读时仍须检查完整类型。

尤其需要注意：

- `Carmichael.Conjecture`、`Carmichael.OddFiberCore` 和 `Main.lean` 中的 `CTC` 都是命题定义；没有在本项目中获得其证明。
- `conjecture_iff_odd_fiber_core` 证明等价关系，不提供等价式任一侧的证明。
- `counterexample_of_exceptional_prime` 带有明确条件，不证明满足条件的对象存在。
- 在假想最小反例下证明较小目标值有多个原像，并不自动产生原目标值的第二原像。

## 源码检查

发布的 Lean 文件中未使用 `sorry`、`admit`、自定义 `axiom`、`native_decide` 或 `ofReduceBool`。数值证书使用 `decide +kernel`。审计中未出现 `sorryAx`。

纸面笔记与 JavaScript 实验不受上述 Lean 公理审计认证；它们各自的假设、计算范围和未形式化部分须按文档阅读。
