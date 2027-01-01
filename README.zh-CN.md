# TOPP 27 · 凸双立方十面体情形的证明

[项目主页](https://hexahedralmesh.com) · [论文 PDF](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf) · [English](README.md) · [Lean 主定理](lean/bound488/S488/Bound.lean#L62) · [构造与代码对照](docs/construction.md) · [BibTeX](#引用)

**我们证明了 [TOPP 27 六面体化问题](https://topp.openproblem.net/p27) 的凸双立方十面体情形。** 任意符合条件的凸双立方十面体，都能剖分为**至多 488 个凸六面体**。每个单元的六张面都是平面四边形，原来的十张外面全部完整保留。

本仓库收录 Hongyang Lin 和 Rui Xu 的论文 [Every Convex Bicuboid Admits a Geometric Hex Mesh](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf)、定理 3.1 的 [Lean 4 证明](lean/README.md)和[精确有理数构造代码](bicuboid/api.py)。

论文还处理了一般实体。严格星形的实体若有偶数 `F` 张边界四边形，就有恰好 `385F/2` 个单元的网格。对任意拓扑、边界四边形严格凸的实体，网格存在当且仅当 `F` 为偶数，且每个在实体内为边界的模 2 边界棱圈长度都是偶数。[Zheng Yu 同期的 PolyHex 项目](https://github.com/lililii124/PolyHex-/tree/087a778b77e2c7400285c19f48dfbf3810f86081)用不同的构造证明了同一判据，并有完整的 Lean 形式化。我们的 Lean 证明包括双立方十面体的上界、给定曲面数据时的星形情形，以及最后的拼接步骤。尚未形式化的部分见[一般情形导读](lean/general/README.md)（英文）。

![腰环不共面的双立方十面体、跨过四条腰棱的鞍面，以及六面体网格的平面截面](docs/waist.png)

想象两个立方体沿一个面粘在一起。它们的外表面一共十张，中间一圈有四个顶点。只要这四个点不共面，原来那张公共面就无法继续充当平面四边形。中间的鞍面展示了困难所在。右图是[放大内部核心的网格](examples/expanded.hex.gz)，外边界和默认样例完全相同，内部顶点的位置有所不同。平面 `x − 2y + z = 1` 恰好切过 176 个单元。

## TOPP 27 中为什么会出现十面体？

[The Open Problems Project 的第 27 题](https://topp.openproblem.net/p27)问道，如果一个单连通多面体的表面已经划分成偶数个四边形，能否保留每一张边界四边形，用六面体填满内部？对严格凸的平面边界四边形，答案是肯定的。[Zheng Yu](https://github.com/lililii124/PolyHex-/tree/087a778b77e2c7400285c19f48dfbf3810f86081)在 2026 年 12 月给出了证明，问题页面已收录。

在 [Bern、Eppstein 和 Erickson 的归约](https://arxiv.org/pdf/cs/0108020#page=10)中，两块相邻区域之间有一张翘曲的公共面。去掉这张面，两边各留下五张平面四边形，合起来就围成了一个双立方十面体。这正是他们提出的第 2 个开放问题研究的对象。本文解决了其中全部**凸**的情形，包括腰环不共面的情况。论文中的一般情形不走这条归约路线，而是直接把实体切成凸块。

## 先试两个例子

从仓库根目录运行。只需 Python 3.12 标准库，请保留断言，避免使用 `-O` 和 `-OO`。

```sh
python3.12 -m bicuboid examples/ten-faces.json two.hex.gz
python3.12 -m bicuboid examples/asymmetric.json result.hex.gz
python3.12 -m bicuboid --verify examples/asymmetric.json result.hex.gz
python3.12 -m bicuboid --bound 488 examples/asymmetric.json smaller.hex.gz
```

| 输入 | 腰环 | 网格顶点 | 六面体 | 完整外面 |
| --- | --- | ---: | ---: | ---: |
| [四棱柱](examples/ten-faces.json) | 四点共面 | 12 | 2 | 10 |
| [非对称十面体](examples/asymmetric.json) | 高度在 +½ 和 −½ 之间交替 | 528 | 496 | 10 |
| 同一输入，加 `--bound 488` | | 520 | 488 | 10 |
| [PolyHex 公布的边界](examples/polyhex-axis.json)，加 `--bound 488` | 高度在 +1 和 −1 之间交替 | 520 | 488 | 10 |

**默认构造最多用 496 个单元，因为它的单元形状通常更好。** 加上 `--bound 488` 后，单元数降到已证明的上界。测试中有 45 个输入从 496 格降到 488 格，它们最薄的单元都薄了很多。另有 12 个输入从 490 格降到 482 格，其中 6 个的最薄单元变好，6 个变差。原本少于 490 格的输入，两种设置得到同一个网格。

生成命令在验证通过后才创建网格文件，并拒绝覆盖已有文件。第三条命令从文件重新检查网格，无需重新构造。把其中的 `result.hex.gz` 换成 `examples/expanded.hex.gz`，就能核对首页插图中的网格。

## 在 Python 中读取

```python
from bicuboid import generate, read_mesh, verify_mesh

source = "examples/asymmetric.json"
report = generate(source, "my-mesh.hex.gz")
points, cells = read_mesh("my-mesh.hex.gz")
assert (len(points), len(cells), report.outer_quads) == (528, 496, 10)
first_cell = [points[i] for i in cells[0]]  # 每个坐标都是精确分数
assert verify_mesh(source, "my-mesh.hex.gz") == report
```

在仓库外使用时，运行 `python3.12 -m pip install .` 安装包和 `bicuboid` 命令。也可以直接向 [generate](bicuboid/api.py) 传入点列表或包含顶点和面表的字典。需要较少的单元时传入 `bound=488`。

## 输入自己的十面体

输入必须是具有给定连接关系的三维紧凸实体。每张外面都是平面严格凸四边形，各面恰好沿指定的公共边或公共顶点接触。相邻的面可以共面。

- **只有顶点时**，参考 [asymmetric.json](examples/asymmetric.json)。依次填写第一端、腰环、另一端三圈顶点，每圈四个，绕行次序一致。编号从 0 开始，`i`、`i+4`、`i+8` 位于同一条纵向边链上，`i` 取 0 到 3。
- **顶点顺序不固定时**，参考 [ten-faces.json](examples/ten-faces.json)。填写十二个 `vertices` 和十张 `faces`。每张面沿边界顺时针或逆时针绕一圈，允许调整面的先后顺序。
- 支持整数、JSON 有限小数和 `"54/41"` 这样的分数字符串。直接传 Python 对象时可用整数、字符串或 `fractions.Fraction`。舍入坐标可能破坏共面性。

输出为 gzip 压缩的 ASCII 文本。第一行写顶点数与单元数。每行顶点 `x y z w` 表示 `(x/w, y/w, z/w)`，其中 `w` 为正整数。每行单元写八个从零开始的顶点编号，前后各四个组成两张相对的面，位置一一对应。

## Lean 证明

从 [paper488](lean/bound488/S488/Bound.lean#L62) 开始读。它就是论文定理 3.1 的第一个结论。[paper496](lean/statement/BoundaryInput.lean#L442) 是此前 496 格的版本，两者只有单元数不同。定理保证各单元覆盖原实体，内部互不相交，只沿完整的公共面、边或顶点接触。每张输入四边形都保留为一张完整的单元面，边界上没有新增顶点。每格的三线性映射在闭参考立方体上是到该单元的同胚，Jacobian 行列式处处非零。

在 macOS 或 Linux 上准备好 Git、Bash 和 Elan，使用仓库外的新目录。首次获取 Lean 及锁定版本的依赖需要联网。

```sh
elan toolchain install leanprover/lean4:v4.24.0
python3.12 lean/prepare.py ../lean-deps
python3.12 lean/prove.py --packages ../lean-deps/.lake/packages --work ../lean-run --jobs 3
```

完整检查结束时应当看到 `PASS paperBounds, paper496, paper488 and paper482`。最后一个定理说明，如果某一端的面与相邻四面共面，482 格就够了。随后还会检查一般情形，最后显示 `PASS the general case`。详见 [Lean 导读](lean/README.md)。

## 复现实验

| 命令 | 检查内容 |
| --- | --- |
| `python3.12 -m unittest discover -v` | 六种构造路径、两种星形块、插图截面、错误输入、损坏的网格和命令行接口 |
| `python3.12 -m tests.trace` | Lean 与 Python 的面表、换序关系和[八个网格的单元编号](examples/construction.json) |
| `python3.12 -m tests.rounding` | 将坐标转为双精度后精确检查角点行列式，并与[逐例记录](tests/fixtures/binary64.csv)核对 |
| `python3.12 -m tests.regression --jobs 3` | 68 组有序输入、30,516 个单元、7,347,937 对单元及输出摘要 |
| `python3.12 -m tests.regression --bound 488 --jobs 3` | 同样的输入，采用较小的上界，共 30,060 个单元、7,124,389 对单元 |

想了解 496 格的来源，可以对照[构造导读](docs/construction.md)阅读非对称样例的四部分，格数依次为 20、108、159 和 209。导读第 4 节说明如何把 159 换成 151，得到 488。

## 适用范围与数值精度

488 是统一上界，尚未证明最优，也没有统一的单元形状质量保证。Lean 证明针对实数上的几何构造。Python 实现另外通过独立的坐标复算和精确的几何测试检验。

**请保留有理数坐标用于复验。** 默认参数可能产生很薄的单元。论文的舍入实验中，68 组自适应构造结果有 18 组在转为双精度后，至少有一格的角点 Jacobian 行列式非正。使用 `--bound 488` 时为 24 组。即使八个角点都通过，仍需检查整个单元。导出到数值模拟软件后应重新检验。

## 许可证

Python 实现、Lean 证明与验证脚本采用 [MIT 许可证](LICENSE)。论文与插图不在本软件许可范围内。Lean、Mathlib 等外部依赖各自遵循其许可证。

## 引用

使用本构造或形式化证明时，可引用[论文手稿](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf)。仓库另提供 [CITATION.cff](CITATION.cff)。

```bibtex
@unpublished{lin2026bicuboid,
  author = {Lin, Hongyang and Xu, Rui},
  title  = {{Every Convex Bicuboid Admits a Geometric Hex Mesh}},
  year   = {2026},
  note   = {Manuscript},
  url    = {https://hexahedralmesh.com}
}
```
