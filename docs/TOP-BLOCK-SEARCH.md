# Top-block search

这条流水线搜索满足

\[
q-1=p^j d
\]

的候选素数，并生成 `TopBlockSearch/` 下的 Lean 排除证书。证书由 Lean 检查，搜索范围本身不是 CTC 的全称证明。

## 默认运行

在项目根目录执行：

```powershell
python research\build_top_blocks.py
```

默认范围为：

| 素数 `p` | 层数上限 `J` | 候选上限 `q` | 证书数（J=1..J） |
| ---: | ---: | ---: | ---: |
| 37 | 4 | 6000 | 3, 4, 3, 1 |
| 127 | 6 | 1810000000 | 1, 1, 3, 1, 1, 0 |

脚本会重写生成的 Lean 文件，然后调用与 `lean-toolchain` 匹配的 Lake 编译 `TopBlockSearch`。只生成源码而不编译时加上：

```powershell
python research\build_top_blocks.py --generate-only
```

## 指定范围

单独搜索并输出一个未拆分文件：

```powershell
python research\search_top_blocks.py `
  --prime 127 --layers 6 --limit 1810000000 `
  --output .lake\top-blocks-127.lean
```

批量生成指定案例时使用 `P:J:Q`：

```powershell
python research\build_top_blocks.py --case 37:4:6000 --case 127:6:1810000000
```

## Lean 构建

生成文件已经纳入 `lakefile.toml` 的默认目标。完成生成后，项目根目录的一条命令会同时构建 `CTC` 和 `TopBlockSearch`：

```powershell
.\lake-local.ps1 build
```

`TopBlockSearch.lean` 对每个批量证书调用 `Lean.collectAxioms`，允许集合只有 `propext`、`Classical.choice` 和 `Quot.sound`；出现其他公理时构建失败。
