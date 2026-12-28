# 第四篇 §12 的 Lean 证明路线

入口为 [BankSharp.lean](formal/Papers/BankSharp.lean)。验证目标是径向与直线分支各自的积分预算。下文用稿件的符号解释如何审读新证明，精确定义以 Lean 文件为准。

## 两个预算如何汇合

设 \(B\) 为一条接触弧，\(F_0=F(-z)>0\)，\(\alpha=S(-z)\)，\(q=z^2\)，\(m=z/v\)，\(h=z\alpha/F_0\)。径向分支使用 \(k=L\)，直线分支使用 \(k=\mathrm{initial}\)。令 \(T=B.\mathrm{tiltMap}\)，\(U=(w/n)F+ST\)，\(\tau=\alpha T(z)/U(z)\)。径向需证明积分至多为 \(L(1-\tau)\)，直线需证明积分至多为 \(k\)。[BankFare.lean](formal/Papers/BankFare.lean) 中的 `tax_eq` 连接径向退出费用。[BankIntegral.lean](formal/Papers/BankIntegral.lean) 将两式送入同一积分比较定理。

## 从原始密度到区间符号

在 \(-z\le t\le z\) 写 \(y=t/z\)，\(w=1-t^2\)，\(n=1-\ell t^2\)，\(\gamma=\sqrt{w/n}\)，\(R=\sqrt{wn}\)。下标 \(z\) 指端点。换元及导数为

\[
 s=\frac{(1+q)(1+y)}{2(1+qy)},\qquad
 s'=\frac{(1+q)(1-q)}{2z(1+qy)^2}.
\]

[BankChange.lean](formal/Papers/BankChange.lean) 证明 \(s(-z)=0,s(z)=1,s'>0\)。设 \(G=9+qy(8-y)\)，\(C=\ell yGw+8(1+y)n\)，定义

\[
 Z=\gamma_z R G nU/F_0,\qquad
 P=F-\ell tS.
\]

[BankReserve.lean](formal/Papers/BankReserve.lean) 将 \(ZF_0\) 改写为
\(\gamma_z(GwRP+CzRS)\)。[BankDensity.lean](formal/Papers/BankDensity.lean) 把原密度乘以正数 \((1+q)(1-myS)Z\)，精确得到
\(ks'\,18m(1-S)(1+qy)^2w\)。这一等式直接在原变量上验证，不涉及近似积分。

由 \((RS)'=\gamma P\) 与 \(P\) 单调，\(C\ge0\) 时采用弦线平均 \((\gamma_z+\gamma_t)/2\)，\(C\le0\) 时采用中点切线给出的上界 \(\gamma_{(t-z)/2}\)。[BankTangent.lean](formal/Papers/BankTangent.lean) 和 [BankAverage.lean](formal/Papers/BankAverage.lean) 分别给出支撑线和导数比较。[BankSlope.lean](formal/Papers/BankSlope.lean) 证明下式关于高度 \(H\) 的斜率非负。对于 \(0\le H\le h\) 可取

\[
 Z\ \ge\ (1+\ell H)\gamma_z\{GwR+Cq(1+y)A\}+C(1-q)H .
\]

[BankRadicand.lean](formal/Papers/BankRadicand.lean) 用 \(e=1280n+2000w\) 和 \(p=256n^2+2400nw+625w^2\) 处理根式。代入 \(w=g^2n\) 后 \(p-gne=n^2(4-5g)^4\ge0\)。因此 \(we/p\le g\le p/(ne)\)。[BankShare.lean](formal/Papers/BankShare.lean) 对另一个因子利用

\[
 S\ \ge\ s_0=
 \frac{(1-\ell)q(1+y)(1-q)}
      {w(1-\ell q)+(1-q)n}
\]

和 \(m\le M\le1\) 比较相应分式。所有乘除和根式替换使用的符号均在内核中证明。

## 七种包络与十四个符号检验

| 名称 | q 区间 | 次数 | M | H | 积分上界 |
| --- | --- | ---: | --- | --- | --- |
| S | [0, 3/4] | 2 | 41q/32 | 0 | 1 |
| A | [0, 5/8] | 9 | 1 | 3−4q | 1−(101/200−14q/25) |
| B | [5/8, 3/4] | 3 | 1 | 3−4q | 1−H/3 |
| C | [5/8, 7/8] | 4 | 1 | 1/2 | 5/6 |
| D | [3/4, 7/8] | 5 | 1 | 0 | 1 |
| G | [7/8, 1] | 5 | 1 | 0 | 1 |
| H | [7/8, 1] | 2 | 1 | 1/2 | 5/6 |

[BankPlots.lean](formal/Papers/BankPlots.lean) 给出系数及对应的整数计算表达式。每行有两个检验，分别处理 \(C\) 的两种符号。区间参数 \(x,r,u\in[0,1]\) 满足 \(q=q_l+(q_h-q_l)x,\,y=2u-1\)。前五行取 \(\ell=1-r/4\)，末两行取 \(\ell=1-2r(1-q)\)。后者依赖接触点的角落不等式。闭盒的极限边界只用于已清分母的多项式，原密度的除法始终在 \(0<q<1\) 内使用。

用 A 行举例。[BankBitsA.lean](formal/Papers/BankBitsA.lean) 内核判定两式。[BankBoxA.lean](formal/Papers/BankBoxA.lean) 将其提升到实数闭区间。[BankEnvA.lean](formal/Papers/BankEnvA.lean) 证明非负性、齐次式换元、显式原函数和端点预算。其余六行同样处理。

[BankBlend.lean](formal/Papers/BankBlend.lean) 在线性高度区间中同时控制分母和包络乘积。[BankPolicy.lean](formal/Papers/BankPolicy.lean) 依照 \(q,h\) 选择包络。直线使用 S、D、G。径向小 \(q\) 取 A。其余区域在 \(h\ge1/2\) 时取 C 或 H，较低的高度在 B、D、G 与 C、H 之间插值。[BankPay.lean](formal/Papers/BankPay.lean) 和 [BankDensity.lean](formal/Papers/BankDensity.lean) 得到密度不超过 \(ks'P_{\rm env}(s)\)。最终对原函数与换元的复合应用微积分基本定理，得到两项预算。

## 证明边界

该推导证明原稿高曲率引理所需的权重符号。原稿中的具体区间细分程序没有被翻译成 Lean。低曲率使用独立的分段权重构造，其与原稿整弧 Riccati 引理的差别单列于 [逐项对照表](coverage/claims-dev4210.md)。
