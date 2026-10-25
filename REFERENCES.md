# 文献与归属

本项目不主张所整理必要条件和辅助数学论证的新颖性。下列资料为研究笔记采用的文献线索；链接存在不意味着对应论文已经被完整形式化。

- Kevin Ford, *The distribution of totients*：[作者论文](https://www.ford126.web.illinois.edu/wwwpapers/totients.pdf)。特别参见 Lemma 7.2；项目中的传播条件采用适合 Lean 的无除法表达。
- Kevin Ford, *Sieving very thin sets of primes, and Pratt trees with missing primes*：[arXiv:1212.3498](https://arxiv.org/abs/1212.3498)。递归素数集与稀疏性；不提供本项目所缺的第二原像存在性证明。
- V. L. Klee：[1947 年论文 DOI](https://doi.org/10.1090/S0002-9904-1947-08940-0)。Carmichael 猜想的经典必要条件背景。
- Carl Pomerance, *On Carmichael's conjecture*：[作者论文](https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf)。必要条件与相关支持集论证背景。
- J. C. Saunders, *Diophantine Equations Involving the Euler Totient Function*：[arXiv:1902.01638](https://arxiv.org/abs/1902.01638)，[期刊 DOI](https://doi.org/10.1016/j.jnt.2019.09.001)。Proposition 2 与平方丰满数上的刚性有关；项目证明的精确范围以 Lean 定理为准。
- Max A. Alekseyev, *Computing the inverses, their power sums, and extrema for Euler's totient and other multiplicative functions*：[arXiv:1401.6054](https://arxiv.org/abs/1401.6054)，[期刊全文](https://cs.uwaterloo.ca/journals/JIS/VOL19/Alekseyev/alek5.pdf)。逆乘性函数算法背景。
- Andrew R. Booker and Carl Pomerance, *Squarefree smooth numbers and Euclidean prime generators*：[arXiv:1607.01557](https://arxiv.org/abs/1607.01557)。生成素因子的结果不直接提供精确 totient 替换。
- Florian Luca and Carl Pomerance, *On the range of Carmichael's function*：[作者论文](https://www.math.dartmouth.edu/~carlp/rangeoflambda12.pdf)。单位群指数与 Carmichael 函数的背景公式。

Lean 和 mathlib 是本仓库的外部依赖，其代码没有随发布副本复制；各自的许可证与归属由对应上游项目维护。
