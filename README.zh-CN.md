# TOPP 27 · 凸双立方十面体情形的证明

[项目主页](https://hexahedralmesh.com) · [论文 PDF](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf) · [English](README.md) · [Lean 主定理](lean/statement/BoundaryInput.lean#L442) · [构造与代码对照](docs/construction.md) · [BibTeX](#引用)

**我们证明了 [TOPP 27 六面体化问题](https://topp.openproblem.net/p27) 的凸双立方十面体情形。** 任意符合条件的凸双立方十面体，都能剖分为**至多 496 个凸六面体**。每个单元的六张面都是平面四边形，原来的十张外面全部完整保留。

本仓库收录 Hongyang Lin 和 Rui Xu 的论文 [Every Convex Bicuboid Admits a Geometric Hex Mesh](Every-Convex-Bicuboid-Admits-a-Geometric-Hex-Mesh.pdf)、定理 3.1 的 [Lean 4 证明](lean/README.md)和[精确有理数构造代码](bicuboid/api.py)。

![腰环不共面的双立方十面体、跨过四条腰棱的鞍面，以及六面体网格的平面截面](docs/waist.png)

想象两个立方体沿一个面粘在一起。它们的外表面一共十张，中间一圈有四个顶点。只要这四个点不共面，原来那张公共面就无法继续充当平面四边形。中间的鞍面展示了困难所在。右图是[放大内部核心的网格](examples/expanded.hex.gz)，外边界和默认样例完全相同，内部顶点的位置有所不同。平面 `x − 2y + z = 1` 恰好切过 176 个单元。

## TOPP 27 中为什么会出现十面体？

[The Open Problems Project 的第 27 题](https://topp.openproblem.net/p27)问道，如果一个单连通多面体的表面已经划分成偶数个四边形，能否保留每一张边界四边形，用六面体填满内部？如果进一步要求每张单元面的四个顶点共面，一般情形仍然开放。

在 [Bern、Eppstein 和 Erickson 的归约](https://arxiv.org/pdf/cs/0108020#page=10)中，两块相邻区域之间有一张翘曲的公共面。去掉这张面，两边各留下五张平面四边形，合起来就围成了一个双立方十面体。这正是他们提出的第 2 个开放问题研究的对象。本文解决了其中全部**凸**的情形，包括腰环不共面的情况。要沿这条路线推广到一般三维球体，还需要保证归约既保留原边界，又能让所得的每个局部块都满足凸性。

## 先试两个例子

从仓库根目录运行。只需 Python 3.12 标准库，请保留断言，避免使用 `-O` 和 `-OO`。

```sh
python3.12 -m bicuboid examples/ten-faces.json two.hex.gz
python3.12 -m bicuboid examples/asymmetric.json result.hex.gz
python3.12 -m bicuboid --verify examples/asymmetric.json result.hex.gz
```

| 输入 | 腰环 | 网格顶点 | 六面体 | 完整外面 |
| --- | --- | ---: | ---: | ---: |
| [四棱柱](examples/ten-faces.json) | 四点共面 | 12 | 2 | 10 |
| [非对称十面体](examples/asymmetric.json) | 高度在 +½ 和 −½ 之间交替 | 528 | 496 | 10 |

前两条命令在验证通过后创建网格文件。程序会拒绝覆盖已有文件。第三条命令从文件重新检查网格，无需重新构造。把最后一个路径换成 `examples/expanded.hex.gz`，就能核对首页插图中的网格。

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

在仓库外使用时，运行 `python3.12 -m pip install .` 安装包和 `bicuboid` 命令。也可以直接向 [generate](bicuboid/api.py) 传入点列表或包含顶点和面表的字典。

## 输入自己的十面体

输入必须是具有给定连接关系的三维紧凸实体。每张外面都是平面严格凸四边形，各面恰好沿指定的公共边或公共顶点接触。相邻的面可以共面。

- **只有顶点时**，参考 [asymmetric.json](examples/asymmetric.json)。依次填写第一端、腰环、另一端三圈顶点，每圈四个，绕行次序一致。编号从 0 开始，`i`、`i+4`、`i+8` 位于同一条纵向边链上，`i` 取 0 到 3。
- **顶点顺序不固定时**，参考 [ten-faces.json](examples/ten-faces.json)。填写十二个 `vertices` 和十张 `faces`。每张面沿边界顺时针或逆时针绕一圈，允许调整面的先后顺序。
- 支持整数、JSON 有限小数和 `"54/41"` 这样的分数字符串。直接传 Python 对象时可用整数、字符串或 `fractions.Fraction`。舍入坐标可能破坏共面性。

输出为 gzip 压缩的 ASCII 文本。第一行写顶点数与单元数。每行顶点 `x y z w` 表示 `(x/w, y/w, z/w)`，其中 `w` 为正整数。每行单元写八个从零开始的顶点编号，前后各四个组成两张相对的面，位置一一对应。

## Lean 证明

从 [paper496](lean/statement/BoundaryInput.lean#L442) 开始读。定理保证各单元覆盖原实体，内部互不相交，只沿完整的公共面、边或顶点接触。每张输入四边形都保留为一张完整的单元面，边界上没有新增顶点。每格的三线性映射在闭参考立方体上是到该单元的同胚，Jacobian 行列式处处非零。

在 macOS 或 Linux 上准备好 Git、Bash 和 Elan，使用仓库外的新目录。首次获取 Lean 及锁定版本的依赖需要联网。

```sh
elan toolchain install leanprover/lean4:v4.24.0
python3.12 lean/prepare.py ../lean-deps
python3.12 lean/prove.py --packages ../lean-deps/.lake/packages --work ../lean-run --jobs 3
```

完整检查结束时应当看到 `PASS paperBounds and paper496`。详见 [Lean 导读](lean/README.md)。

## 复现实验

| 命令 | 检查内容 |
| --- | --- |
| `python3.12 -m unittest discover -v` | 六种构造路径、插图截面、错误输入、损坏的网格和命令行接口 |
| `python3.12 -m tests.trace` | Lean 与 Python 的面表、换序关系和[六个网格的单元编号](examples/construction.json) |
| `python3.12 -m tests.rounding` | 将坐标转为双精度后精确检查角点行列式，并与[逐例记录](tests/fixtures/binary64.csv)核对 |
| `python3.12 -m tests.regression --jobs 3` | 68 组有序输入、30,516 个单元、7,347,937 对单元及输出摘要 |

想了解 496 格的来源，可以对照[构造导读](docs/construction.md)阅读非对称样例的四部分，格数依次为 20、108、159 和 209。

## 适用范围与数值精度

496 是统一上界，尚未证明最优，也没有统一的单元形状质量保证。Lean 证明针对实数上的几何构造。Python 实现另外通过独立的坐标复算和精确的几何测试检验。

**请保留有理数坐标用于复验。** 默认参数可能产生很薄的单元。论文的舍入实验中，68 组自适应构造结果有 18 组在转为双精度后，至少有一格的角点 Jacobian 行列式非正。即使八个角点都通过，仍需检查整个单元。导出到数值模拟软件后应重新检验。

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
