# 勘误和适用范围

[合并补丁核验](corrections/all-check.json)　[PDF 核验](corrections/typeset-check.json)　[校订后 TeX 源码](../papers/source/)

四个补丁只涉及五个 TeX 文件。对原稿副本应用后检查全部编号环境、标签和交叉引用，再逆向应用，121 个源文件逐字节恢复。归档记录中的 PDF 散列对应更换署名格式前的版本。此仓库提供六篇仅保留实名的 PDF，最新散列见 [SHA256SUMS](../SHA256SUMS)。其余三篇无需这些修订。

## III　两次查询

### 引理 6 所用的扰动与两分支算法

[校订稿第 7 页](../papers/pdf/03-two-queries.pdf#page=7)　[式（4.4）及第 8 节补丁](corrections/III-perturbation.patch)　[原式适用区间和反例](formal/Papers/ElderCorrection.lean)　[唯一性](formal/Papers/ElderUnique.lean)

第 4 节在式（4.4）定义扰动。把原定义代回引理 6 会多出一项 \(\Delta h\,u_2\langle \widetilde G_0,\widetilde G_2\rangle\)。在引理允许的有符号松弛下，这一项不能直接删除。对实际权重，在 \(0<p<1\) 内原始一般式恰在 \(p\le p_1\) 时成立，其中

\[
0.13196539675140 < p_1 < 0.13196539675141 .
\]

若 \(p>p_1\)，负的 \(\Delta h\) 可给出一维反例。Lean 已单列 \(p=1/2\)。保留引理左端，改用

\[
\widetilde x_2=\widetilde x_1-b_{\rm out}\widetilde G_1
 -(\delta-\eta-u_2\Delta h)\widetilde G_0 .
\]

这抵消了所缺项。要求同一线性修正在两个相反方向的扰动下均满足完整有符号路径界时，系数唯一。修正后引理适用于整段 \(0<p<1\)。第 8 节同时把输出末项写为 \(\sigma\zeta(u_2+\lambda J_2)g\)，见 [第 15 页](../papers/pdf/03-two-queries.pdf#page=15)。确定性极小极大值与等概率策略严格改进两个主结论成立。这里反驳的是原始一般扰动引理，不推断一切未校正的具体算法均失败。

### 第 6 节的零阶矩

[校订稿第 11 页](../papers/pdf/03-two-queries.pdf#page=11)　[矩公式补丁](corrections/III-moment.patch)　[Lean 证据](formal/Papers/OasisNu.lean)

按稿中含加号的 \(\nu\) 定义，应写为
\[
m_0(v,H,K)=A-v\bigl(\nu(vH)-\nu(vK)\bigr),
\]
其中 \(A\) 如原文式（3.3）。取 \(v=H=1,K=0\)，印刷式右端减去正确的矩正好等于 \(1/2\)。这是正文公式，未另计为编号结论。

## II　插值与有限优化

[校订稿第 22 页](../papers/pdf/02-interpolation.pdf#page=22)　[行次补丁](corrections/II-rows.patch)　[数值与顺序](formal/Papers/GentianTable.lean)

第 11 节比较两种步长顺序的是最后两行。两种排列分别为 \((5/4,29/20)\) 和 \((29/20,5/4)\)，实际最坏值区间不相交。表内数值不变。

## IV　近端梯度

[校订稿第 1 页](../papers/pdf/04-proximal-gradient.pdf#page=1)　[舍入记号补丁](corrections/IV-rounding.patch)　[精确区间](formal/Papers/JuncoResult.lean)

第 1 节 \(p=2/3,\ell=0\) 的最优比率严格在 \((0.26440641036644899217,0.26440641036644899218)\) 内。0.2644064104 是正确的十位舍入值。为避免把末位误读为精确小数前缀，校订稿标出近似号。
