# 六篇最优化论文的 Lean 验收记录

[打开离线核验索引](INDEX.html)　[三页中文报告](output/pdf/PL01-verification.pdf)　[完整记录](evidence/acceptance-trial28.json)　[复跑步骤](REPRODUCE.md)

> 下文记录 trial28 历史验收。仓库改用无单位的实名 PDF，原始 PDF 散列仅供追溯。

## 结论

按 **dev4210** 的源文件逐一冻结，**trial28** 在空目录冷编译并重放全部 4,210 个本地模块。六个入口均可达。记录的编译警告数为零，项目未新增公理。该次重放对应 [六篇入口](formal/Papers.lean) 和 [4,210 个文件的散列清单](evidence/trial28/check.json)。

原稿共 74 条编号结论，73 条按原命题证明。第三篇第 4 节引理 6 的原始一般形式有反例，按校订后的输出定义已证明。另有第 6 节的正文矩公式勘误。第二篇的行次用词和第四篇的小数记号已分别校订。详见 [勘误与适用范围](ERRATA.md)。

## 同一快照的交叉核验

| 阶段 | 对应版本 | 本地模块 | 公开具名定理与引理 | 声明记录 | 结果 |
|---|---|---:|---:|---:|---|
| [trial25](evidence/trial25/check.json) | [dev3696](evidence/dev3696/status.json) | 3,696 | 19,681 | 58,446 | [通过](evidence/audit-diff-trial25.json) |
| [trial26](evidence/trial26/check.json) | [dev3831](evidence/dev3831/status.json) | 3,831 | 21,258 | 61,995 | [通过](evidence/audit-diff-trial26.json) |
| [trial27](evidence/trial27/check.json) | [dev3997](evidence/dev3997/status.json) | 3,997 | 22,010 | 64,251 | [通过](evidence/audit-diff-trial27.json) |
| [trial28](evidence/trial28/check.json) | [dev4210](evidence/dev4210/status.json) | 4,210 | 22,584 | 66,274 | [通过](evidence/audit-diff-trial28.json) |

较早通过的记录各自保留。[trial25](evidence/trial25/check.json) 对应暂停前的 dev3696，不能单独替代本次最终验收。不同试验的模块数量不可相加。

- [最终重放日志](evidence/trial28/kernel.log) 逐项列出所有本地模块。清单中的名称互不重复，与源码模块集合相同。每个模块以它自己的导入环境为基础，检查新声明并核对生成的构造器与递归器。使用与项目一致的 Lean 内核实现。
- [内核检查范围](evidence/scope-trial28.json) 另查 Lean 重放器对部分定义的标准过滤。此项目被排除的 87 个编译器递归辅助项均以 `._unsafe_rec` 命名。其余本地声明未引用这些项，没有定理被这一规则排除。
- [阶段比对](evidence/audit-diff-trial28.json) 对齐全部 22,584 条具名定理记录，包括类型、源码位置和传递公理。全部 66,274 条声明审计记录逐行匹配，比较保留重复项的出现次数。
- [开发版审计](evidence/dev4210/status.json) 含 66,274 条声明记录，66,138 个不同声明名。共 107 个自动生成的辅助定理名出现在多个模块，它们的本地引用和传递公理集合相同。重复项也参加逐行比对。
- [逐篇打印结果](evidence/entries-dev4210/review.json) 涵盖 1,072 项。[在冻结目录重新打印](evidence/printed-trial28.json) 后，六个入口的输出逐字节一致。核查表共 1,009 处引用、1,005 个不同声明。每项均核对原稿标签、位置、入口导入关系和实际 Lean 类型。所用公理限于 `propext`、`Classical.choice`、`Quot.sound`。
- [依赖清单](coverage/chains-dev4210.json) 覆盖所有编号项。对照时还检查了 [85 条具体路径](coverage/paths-dev4210.json)。

## 从空内核环境复查导入依赖

[整库重放记录](evidence/fresh/trial28/result.json)和[原始日志](evidence/fresh/trial28/kernel.log)已核对。运行 `leanchecker --verbose --fresh Papers` 时，Lean 从空内核环境开始，将六篇入口可达的本地声明和导入的数学库声明一起重放。检查器以 0 退出。编译对象来自同一次 trial28，前后两次核对了全部 4,210 个本地对象的合并散列，另从冻结目录重新计算，结果相同。

这次检查仍使用固定版本的 Lean 内核和标准过滤规则。数学库使用已编译的固定版本，未从头构建其全部源文件。两种重放的复跑方法见[说明](REPRODUCE.md)。

## 阅读时应保留的限定

1. 第三篇的两个主结论保持成立。原始扰动的失效有明确的参数范围，校订后的算法及证明见 [校订稿](../papers/pdf/03-two-queries.pdf)。第三篇第 6 节的错误不是第二个编号条目。
2. 第二篇按一阶可定义性表述全局次解析性。形式化给出实际有限维坐标上的受限解析公式，未另行形式化其与几何定义等价的一般理论。
3. 第六篇固定参数的公平硬币比较针对 R059 的指定表。充分小正参数下优于全部确定性算法另有证明。全部 15 张确定性表的最坏值区间宽度为 10⁻⁴⁰，全部 15 对公平表用实际 54 位小数系数核验。第 3 节的连续积分与中点规则对一般起点和尺度成立。
4. 原稿与形式化命题的对应依据逐项审读和类型核对。没有把文献归属、整篇行文、图形或独立人工同行评议列为 Lean 结论。

## 原稿与辅助计算

历史验收时原始校验清单 的 139 个文件保持一致。四个补丁的联合应用经逆向恢复验证，五个 TeX 文件发生预定变化。原稿与新 PDF 的 77 页逐页比较，只有六页发生预定变化，三篇编译均无警告。

[第三篇生成模块](evidence/regenerated-III.json) 991 个，[其他生成模块](evidence/regenerated.json) 176 个，均已在独立临时目录生成并逐字节比对。第三、四、六篇原始整数和区间程序另有 [复算记录](evidence/numerics/) 和 [数表复核](evidence/VI-R059-R060-R064/checked.json)。这些记录补充数据来源与可复现性。正式结论以 Lean 内部证明为准。

[固定环境](evidence/environment.json) 使用 Lean 4.34.0-rc2。第三方适配涉及 16 个文件，见 [上游及适配映射](third_party/adaptations.json) 和 [许可与来源](third_party/README.md)。便携包提供离线核验记录与完整项目源码，重新运行内核需指定的工具链和数学库。

最终一轮复核的 UTC 记录为 2026-12-28 08:01:18 至 2026-12-28 11:53:18。脚本另用单调时钟记录了源码构建（2 小时 1 分 5 秒）与内核重放（1 小时 56 分 6 秒）。两个阶段的读数之和比 UTC 首尾差多约 313 秒，故保留两种原始记录，不据此推算审计时长。
