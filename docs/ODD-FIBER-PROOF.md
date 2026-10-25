# Odd inverse-totient fibre reduction

本文件对应 `CTC/OddFiber.lean`，只记录已经写入该文件的形式化结论，
不把最后的核心命题误写成 Carmichael 猜想的证明。

## 2 进分解与三个分支

对正整数 `x`，使用 `Nat.exists_eq_two_pow_mul_odd` 写成

`x = 2^k b`，其中 `b` 为奇数。若 `b` 为奇数且 `k > 0`，则

`φ(2^k b) = φ(2^k) φ(b) = 2^(k-1) φ(b)`。

对奇数 `a`，还有 `φ(4a)=2φ(a)`。因此 `x` 是 `4a` 的伴随原像时：

- `k=0` 或 `k=1` 给出奇正 `b`，满足 `φ(b)=2φ(a)`；
- `k=2` 给出奇正 `b≠a`，满足 `φ(b)=φ(a)`；
- `k≥3`，令 `j=k-2≥1`，给出奇正 `b` 和 `j`，满足
  `2^j φ(b)=φ(a)`。

反向构造分别取 `x=b`、`x=4b` 和 `x=2^(j+2)b`。最后一个候选不等于
`4a`：若相等，约去 `4` 会得到 `a=2^j b`，从而 `a` 为偶数，
与 `a` 为奇数矛盾。

Lean 中的主结论是：

`Carmichael.hasMate_four_mul_odd_iff`。

它将三个分支完整地表达为 `OddPositive b := 0 < b ∧ Odd b`，并且没有
引入计数函数或额外公理。

## 与猜想的核心命题等价

文件定义 `OddFiberCore` 为：对每个奇正 `a`，若

1. 任意奇正 `b` 满足 `φ(b)=φ(a)` 都有 `b=a`；
2. 不存在奇正 `b` 和 `j≥1` 满足 `2^j φ(b)=φ(a)`；

则存在奇正 `c` 满足 `φ(c)=2φ(a)`。

已形式化的等价是：

`Carmichael.conjecture_iff_odd_fiber_core`：

`Conjecture ↔ OddFiberCore`。

正向利用 `HasMate (4a)` 的三个分支排除第二、第三支。反向利用
`CTC.Reduction` 中已经证明的 `conjecture_iff_mod_eight_four`，将
`n % 8 = 4` 写成 `n=4a` 且 `a` 奇，再按三个分支构造伴随原像。

## 数学缺口

`OddFiberCore` 本身在本文件中只作为待证命题出现；本文件证明的是它与
`Conjecture` 的等价性，而不是 `OddFiberCore`。因此这里没有 `sorry`、
`axiom`、`admit` 或 `native_decide`，也没有声称已经完成 Carmichael
猜想的证明。
