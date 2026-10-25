# 验证记录

日期：2026-10-25。

默认项目在原研究环境中完成构建：`Build completed successfully (1301 jobs).`，退出码为 0；`Main.lean` 入口检查退出码为 0。默认入口直接或间接覆盖 12 个 CTC 模块，输出 44 项公理审计，具体列表见 [AXIOMS.md](AXIOMS.md)。

发布副本的 18 个 Lean 源文件（16 个模块及两个入口）与原研究源码逐文件 SHA256 比较一致。四个非默认导入模块 `PrimeDescent`、`FermatDescent`、`PrimeExchange`、`ExceptionalPrime` 保留为扩展研究源码；发布时额外构建尚未返回最终结果，因此不将它们算入上述已完成的 12 模块、44 项审计范围。

本地验证使用固定的 Lean 4.34.0 工具链。mathlib 工作副本仅有缓存工具 `Cache/Hashing.lean` 的局部修改；该缓存修改、依赖缓存和本机启动脚本均未进入发布副本。发布副本未在全新环境重新安装依赖构建，不能把原环境的成功记录称作干净环境复现成功。

可移植复现命令见 [README.md](README.md)。固定依赖版本见 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json`。

`research/inverse-totient-results.json` 是既有有限实验记录，本次发布整理没有重新运行该实验。纸面推导与 JavaScript 计算不受 Lean 内核认证。

本仓库没有 CTC 本体的证明项；等价归约、条件定理与有限数值证书的验证范围须分别理解。
