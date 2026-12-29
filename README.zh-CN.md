# 全局 Polyak–Łojasiewicz 不等式下的精确最坏速率

**[研究成果展示网站](https://qwenchc.github.io/pl-rates/)** · [中文纪实](https://qwenchc.github.io/pl-rates/story.html) · [English story](https://qwenchc.github.io/pl-rates/story.html?lang=en) · [中英双语 PDF](https://qwenchc.github.io/pl-rates/article.pdf)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25726065.svg)](https://zenodo.org/records/25726065)

**整套成果（所有版本）** [10.5281/zenodo.25726065](https://doi.org/10.5281/zenodo.25726065) · **引用 v1.0.1** [10.5281/zenodo.25726066](https://doi.org/10.5281/zenodo.25726066) · [Zenodo 归档](https://zenodo.org/records/25726066)

**Qinqi Sun** · 六篇研究稿 · [English](README.md) · [研究过程与 AI 披露](DISCLOSURE.md)

## 从一个公开问题出发

对全空间满足 PL 不等式的光滑函数，在同一个目标上做 $N$ 步梯度下降后，初始目标差距最多还会剩下多少？

[Cortild 与 Ketels 的预印本第 5 节，第 7 页](https://arxiv.org/pdf/2612.26582v1#page=7) 提出了普通梯度下降中间步长的精确最坏速率问题。令 $p=\mu/L$、$h=\gamma L$，待解决的范围是 $1<h<2-p$。

**第一篇解决了这个问题。** 论文给出匹配的上界和下界，并构造一个在所有步数上都能取等的二维函数。例如 $p=1/2$、$h=4/3$ 时，二次函数给出的单步比值为 $1/9$，已有显式上界为 $2/9$。全局 PL 函数类的精确最坏比值严格介于 $0.18256153979902109155$ 和 $0.18256153979902109156$ 之间。[查看 Lean 主定理](verification/formal/Family/Global.lean#L73)

## 第一篇与五个拓展方向

第四篇还回答了同一预印本中的大步长近端梯度问题。关心自适应算法与随机化的读者可从第三篇读到第六篇。

| 篇目 | 论文 PDF | 主要结果 | 源码 |
|---|---|---|---|
| I | [梯度下降的精确最坏速率](papers/pdf/01-gradient-descent.pdf) | 精确有限步速率与二维取等构造 | [TeX](papers/source/01-gradient-descent/main.tex) · [Lean](verification/formal/Papers/Paper01.lean) |
| II | [插值与性能估计](papers/pdf/02-interpolation.pdf) | 何种有限观测可延拓为全局 PL 函数 | [TeX](papers/source/02-interpolation/main.tex) · [Lean](verification/formal/Papers/Paper02.lean) |
| III | [两次一阶查询](papers/pdf/03-two-queries.pdf) | 确定性极小极大值与一枚公平硬币带来的严格改进 | [TeX](papers/source/03-two-queries/main.tex) · [Lean](verification/formal/Papers/Paper03.lean) |
| IV | [近端梯度法](papers/pdf/04-proximal-gradient.pdf) | 光滑项加凸正则项时的精确常步长速率 | [TeX](papers/source/04-proximal-gradient/main.tex) · [Lean](verification/formal/Papers/Paper04.lean) |
| V | [相对梯度误差](papers/pdf/05-relative-errors.pdf) | 化归到精确梯度问题并求最优步长 | [TeX](papers/source/05-relative-errors/main.tex) · [Lean](verification/formal/Papers/Paper05.lean) |
| VI | [固定查询预算](papers/pdf/06-fixed-budgets.pdf) | 小参数渐近、随机化与梯度误差的共同影响 | [TeX](papers/source/06-fixed-budgets/main.tex) · [Lean](verification/formal/Papers/Paper06.lean) |

## 形式化核验

[Lean 项目](verification/formal/Papers.lean) 含 4,210 个本地模块和 22,584 条具名定理与引理。全部本地模块已在 trial28 中冷编译并重放，另做了从空内核环境开始的导入复查。[74 条编号结论](verification/coverage/claims-dev4210.md)中，73 条按原命题证明，第三篇引理 6 有反例，已证明校订后的版本。上表 PDF 已包含修订。

下载仓库后，在根目录用 Python 3.11 或以上版本执行以下命令，可离线检查文件与历史证据。

```sh
python -X utf8 -B verify.py
```

[中文版验收报告](verification/output/pdf/PL01-verification.pdf) · [勘误详情](verification/ERRATA.md) · [本地打开逐条索引](verification/INDEX.html) · [重新编译与重放](verification/REPRODUCE.md)

## 研究披露

Qinqi Sun 发起项目并选择最优化领域。OpenAI Codex 选择具体公开问题，提出数学结果和证明，编写并运行核验代码，起草研究稿。六篇均保留各自的[研究披露](DISCLOSURE.md)。数学、代码和文献仍待独立人工审阅。

## 授权说明

论文、LaTeX 源码、原创插图、研究报告及披露采用 [CC BY 4.0](papers/LICENSE.md)，署名 **Qinqi Sun**。Lean 形式化证明、证书模块和程序采用 [Apache License 2.0](LICENSE)。第三方材料保留原有许可与署名，详见 [NOTICE](NOTICE) 和[第三方来源](verification/third_party/README.md)。
