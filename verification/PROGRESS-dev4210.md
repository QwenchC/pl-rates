# dev4210 开发快照

[六个入口与公理审计](evidence/dev4210/status.json) 通过。4,210 个本地模块、22,584 条具名定理和引理，66,274 条声明记录，66,138 个不同声明名。每个入口显式打印本篇引用到的全部声明的传递公理。六篇合计 1,072 个打印项，对照表中 1,009 处引用关联到 1,005 个不同 Lean 声明。

- [逐项对照](coverage/claims-dev4210.md) 覆盖原稿 74 个编号环境。73 条按原结论证明。第三篇引理 6 的一般形式有反例，保留其原始状态并验证修订版。[逐条原文与声明类型](coverage/review-dev4210.json) 和 [入口复核](evidence/entries-dev4210/summary.json) 同时包含校订后的原文位置。
- 第二篇 [坐标符号判据](formal/Papers/CypressClassify.lean) 明确使用有限正交基下的数据坐标和实常数。可变参数版的 [受限解析公式](formal/Papers/CypressVariable.lean) 保留 p>0 的全文前提，也允许 ℓ=p。全局次解析性采用可定义性表述。
- 第六篇 [整段参数的误差检验](formal/Papers/BasilSpan.lean) 和 [采样规则](formal/Papers/BasilResult.lean) 证明 0<p≤10⁻⁶ 时的统一上界、实际连续积分和规定中点数的 p^(5/3) 系数以及 O(p²) 余项。[一般起点](formal/Papers/BasilPhysical.lean) 换回 L、μ、最小值和起点，含初始差距为零。[多表预算](formal/Papers/BasilLots.lean) 直接给出 0<p≤1/17 和每个 K≥1 下的定量结论。

本记录只报告本版的开发审计。独立冷编译和内核重放由精确匹配的版本单独记录。原稿及历史目录保留。首次预检因说明文字含检查器拦截的词而未生成快照，改写说明文字后原检查原样通过。
