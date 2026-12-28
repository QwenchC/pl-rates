# 六篇稿件逐项对照 · dev4210

[验证说明](../PROGRESS-dev4210.md)　[含定理全名、源文件、行号和哈希的索引](index-dev4210.json)

按稿件顺序列出带编号的定理、引理、推论和命题。第五篇第 5 节两条无标签命题依出现次序编号。表内“已证”按每条说明的数学范围认定。程序核验标签、引用与入口可达性，文字和公式是否对应还需结合定理类型审读。

| 论文 | 合计 | 已证 | 有条件 | 部分 | 主结论另证 | 勘误 | 待证 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [第 1 篇](#paper1)　常步长梯度下降 | 21 | 21 | 0 | 0 | 0 | 0 | 0 |
| [第 2 篇](#paper2)　插值与有限优化 | 12 | 12 | 0 | 0 | 0 | 0 | 0 |
| [第 3 篇](#paper3)　两次查询 | 8 | 7 | 0 | 0 | 0 | 1 | 0 |
| [第 4 篇](#paper4)　近端梯度 | 10 | 10 | 0 | 0 | 0 | 0 | 0 |
| [第 5 篇](#paper5)　相对误差 | 12 | 12 | 0 | 0 | 0 | 0 | 0 |
| [第 6 篇](#paper6)　固定查询预算 | 11 | 11 | 0 | 0 | 0 | 0 | 0 |
| 合计 | 74 | 73 | 0 | 0 | 0 | 1 | 0 |

## 需继续核查的项目

- [3 · 有符号松弛与扰动项](#item39)　勘误

<a id="paper1"></a>

## 第 1 篇　常步长梯度下降

[Lean 入口](../formal/Papers/Paper01.lean)　[本篇 JSON](01.json)

<a id="item1"></a>

### 01　常步长的精确最坏比率　·　已证

§02　第 43 行　`t:fixed`

任意实步长和有限轮数。上界对实 Hilbert 空间成立，平面上的同一实例对所有轮数取等。分段函数通过 rate 的定义、两个逆函数的规格和严格单调性给出。已核准 p=1/2、ℓ=−1、h=4/3 的五轮最坏值小数开区间。

[`Family.worst_case`](../formal/Family/Global.lean#L73)　[`Family.global_sharp`](../formal/Family/Global.lean#L53)　[`Family.exact_rate`](../formal/Family/Endpoints.lean#L99)　[`Family.factor_low`](../formal/Family/Rate.lean#L33)　[`Family.factor_crit`](../formal/Family/Rate.lean#L50)　[`Family.factor_high`](../formal/Family/Rate.lean#L59)　[`Family.critical_zero_pos`](../formal/Family/ShortStep.lean#L118)　[`Family.critical_mono`](../formal/Family/Derivative.lean#L75)　[`Family.lowD_mono`](../formal/Family/ShortStep.lean#L107)　[`Family.boundary_eq`](../formal/Family/Ray.lean#L22)　[`Family.boundary_lt`](../formal/Family/Ray.lean#L35)　[`Family.lowSolve_spec`](../formal/Family/Rate.lean#L16)　[`Family.critSolve_spec`](../formal/Family/Rate.lean#L20)　[`Search.five`](../formal/Papers/FennelFree.lean#L41)

<a id="item2"></a>

### 02　二次基准、凸性与唯一最优步长　·　已证

§02　第 62 行　`t:best`

振幅取 rate 的非负平方根。严格差距区间、全局凸性、弧段严格凸性、比率的严格凸性，以及两个端点类型的闭式最优值分别验证。第 2 节表中 14 个数字均按八位小数的舍入误差核准。

[`Bend.compare`](../formal/Papers/Amplitude.lean#L56)　[`Bend.exact_base`](../formal/Papers/Amplitude.lean#L44)　[`Bend.global_convex`](../formal/Papers/GlobalConvex.lean#L68)　[`Bend.strict_arc`](../formal/Papers/Amplitude.lean#L83)　[`Bend.rate_strict`](../formal/Papers/Amplitude.lean#L108)　[`Family.star_characterization`](../formal/Family/Optimal.lean#L68)　[`Family.star_interval`](../formal/Family/Optimal.lean#L48)　[`Family.star_root`](../formal/Family/Optimal.lean#L59)　[`Family.optimal_N`](../formal/Family/Optimal.lean#L201)　[`Family.optimum_interior`](../formal/Family/Zigzag.lean#L109)　[`Family.endpoint_values`](../formal/Papers/EndpointValues.lean#L11)　[`Search.origin_range`](../formal/Papers/FennelParameter.lean#L24)　[`Search.phase_low`](../formal/Papers/FennelParameter.lean#L43)　[`Search.phase_high`](../formal/Papers/FennelParameter.lean#L61)　[`Search.table`](../formal/Papers/FennelTable.lean#L25)

<a id="item3"></a>

### 03　同一路径给出一族二次上界　·　已证

§03　第 15 行　`l:flow`

在起点移到原点、初始权重归一化后得到原式。对每个固定球，证明给出统一的显式误差上界。路径速度连续。

[`Family.common_path`](../formal/Papers/FlowUniform.lean#L24)　[`Family.translate_error`](../formal/Papers/FlowUniform.lean#L13)

<a id="item4"></a>

### 04　停止条件推出单步比较界　·　已证

§04　第 38 行　`p:compare`

从切向量的区间积分与停止向量等式推出坐标证书，分别处理零曲率和非零曲率。用于比较的平面与被比较的模型可在不同空间。

[`FreeArc.integral`](../formal/Papers/FreeIntegral.lean#L137)　[`FreeArc.coord`](../formal/Papers/StopRule.lean#L17)　[`FreeArc.cvx`](../formal/Papers/StopRule.lean#L31)　[`FreeArc.compare`](../formal/Papers/StopRule.lean#L56)　[`Pattern.step_bound`](../formal/Family/Upper.lean#L146)

<a id="item5"></a>

### 05　转角余弦下界　·　已证

§06　第 23 行　`l:cone`

cone 在正 m 时正是原式右端，证明还覆盖扇区内任意两条切向量。

[`Pattern.cosine`](../formal/Family/Turn.lean#L45)　[`Pattern.sector_cos`](../formal/Family/Turn.lean#L90)

<a id="item6"></a>

### 06　曲线及顶点处的支撑　·　已证

§06　第 51 行　`l:planes`

提升空间采用闭凸包。曲线上每个纤维有指定的最低能量，顶点使用与弱凸次梯度等价的支撑不等式。

[`Pattern.supported`](../formal/Papers/LiftHeights.lean#L36)　[`Pattern.lifted_curve`](../formal/Papers/LiftHeights.lean#L46)　[`Pattern.lifted_vertex`](../formal/Papers/LiftHeights.lean#L66)　[`Trace.least_raw`](../formal/Papers/LiftHeights.lean#L22)

<a id="item7"></a>

### 07　最早接触点与 PL 下界　·　已证

§06　第 70 行　`l:earliest`

对闭凸包内的任意支撑点证明能量下界。另对正 m 的截断曲线证明取等时接触点和切向量的位置。

[`Trace.support_pl`](../formal/Family/Earliest.lean#L130)　[`Trace.objective_pl`](../formal/Family/Earliest.lean#L240)　[`Family.residual`](../formal/Family/Earliest.lean#L94)　[`Ties.identify`](../formal/Papers/Identify.lean#L13)

<a id="item8"></a>

### 08　实直线的精确界与平面的严格差距　·　已证

§07　第 5 行　`p:one`

本节限定 0<h<2。实直线结论形式化到所有正步长。结合严格差距区间和平面取等实例，得到最小维数的判定。

[`Family.line_family`](../formal/Papers/RealLine.lean#L9)　[`Bend.compare`](../formal/Papers/Amplitude.lean#L56)　[`Family.global_sharp`](../formal/Family/Global.lean#L53)

<a id="item9"></a>

### 09　有限步取等时的不可微性　·　已证

§07　第 18 行　`t:regular`

严格差距区间内，若正初值取等，则每个非末端点的梯度均不具有 Fréchet 导数。

[`Family.irregular`](../formal/Papers/Irregular.lean#L47)　[`Family.irregular_orbit`](../formal/Papers/Irregular.lean#L64)

<a id="item10"></a>

### 10　实解析与光滑子类的上确界　·　已证

§07　第 57 行　`t:analytic`

平面、唯一极小点、逐个固定有限轮数。使用高斯平滑，重新减去极小值，控制 PL 和下曲率。严格差距区间中排除解析及至少二阶连续可微函数取等。

[`Gauss.preservation`](../formal/Papers/GaussMin.lean#L41)　[`Gauss.approximate`](../formal/Papers/GaussLimit.lean#L49)　[`Gauss.analytic_sup`](../formal/Papers/AnalyticSharp.lean#L99)　[`Gauss.smooth_sup`](../formal/Papers/AnalyticSharp.lean#L103)　[`Gauss.analytic_excluded`](../formal/Papers/RegularLimits.lean#L26)　[`Gauss.smooth_excluded`](../formal/Papers/RegularLimits.lean#L30)

<a id="item11"></a>

### 11　截断模型的局部强凸性　·　已证

§07　第 65 行　`l:local`

验证极小点两侧的二次界，并给出同一邻域内任意两点之间的强凸不等式。

[`Tail.both`](../formal/Papers/EndpointValues.lean#L39)　[`Tail.strong_local`](../formal/Papers/TailBasin.lean#L178)　[`Tail.local_quadratic`](../formal/Papers/TailBasin.lean#L154)　[`Tail.basin`](../formal/Papers/TailBasin.lean#L198)

<a id="item12"></a>

### 12　极限点、渐近比率及其锐性　·　已证

§07　第 114 行　`t:limit`

0<h<2 时给出轨道收敛、极限处梯度可微时的最终上界，以及逐步取等导致的不可微性。平面标量二次函数展示锐性。

[`PL01.orbit_limit`](../formal/PL01/Orbit.lean#L41)　[`Family.terminal_rate`](../formal/Papers/RegularLimits.lean#L36)　[`Family.terminal_quadratic`](../formal/Papers/EndpointValues.lean#L24)　[`Family.terminal_irregular`](../formal/Papers/RegularLimits.lean#L52)

<a id="item13"></a>

### 13　临界分支的取等刚性　·　已证

§08　第 10 行　`t:rigid`

对正临界参数验证相邻梯度的能量及夹角、两步后的梯度向量恒等式、整个取等轨道的仿射维数至多为二。最优参数时夹角余弦为零。

[`Peak.gradient_energy`](../formal/Family/Energy.lean#L76)　[`Peak.next_energy`](../formal/Family/Energy.lean#L95)　[`Peak.angle`](../formal/Family/Energy.lean#L99)　[`Peak.rigidity`](../formal/Family/PeakForce.lean#L50)　[`Family.peak_chain`](../formal/Papers/OrbitPlane.lean#L12)　[`Family.on_plane`](../formal/Papers/OrbitPlane.lean#L34)　[`Family.zig_cos`](../formal/Family/Zigzag.lean#L49)

<a id="item14"></a>

### 14　有限测试点共享同一二次上界　·　已证

§08　第 30 行　`l:sharing`

各测试点使用同一个中心。误差可任意小，无需假定当前点取等。

[`Family.simultaneous_finite`](../formal/Papers/FiniteCenter.lean#L18)　[`Pattern.share_finite`](../formal/Papers/FiniteCenter.lean#L57)

<a id="item15"></a>

### 15　全局精确线搜索和并列规则　·　已证

§09　第 4 行　`t:line`

分别核查平面鞍点、唯一搜索、四维 C∞ 逼近、恰好两点等高且取较远点、最短步长与唯一点的充要条件。较远点的构造先延拓有界提升的闭凸包，再以两侧二次界拼接，证明整条实线上其余参数均严格较差。补充显式的有限步搜索模型。任意并列选择对应最大值，另两种规则有相同上确界。一轮时都能取到。对 N≥2 在仅要求前 N 轮唯一的模型中证明同样的取等充要条件。

[`Family.global_saddle`](../formal/Family/ELSearch.lean#L31)　[`Family.line_one`](../formal/Family/ELSearch.lean#L144)　[`Remote.plane_run`](../formal/Family/FullLine.lean#L69)　[`Remote.smooth_line`](../formal/Papers/SmoothLine.lean#L122)　[`Ties.farther`](../formal/Papers/TwoMinima.lean#L50)　[`Family.exact_line`](../formal/Family/FullLine.lean#L131)　[`Family.selection`](../formal/Family/Selection.lean#L75)　[`Family.chosen_iff`](../formal/Family/Selection.lean#L26)　[`Param.general_blocks`](../formal/Family/Obstruction.lean#L49)　[`Family.general_line_supremum`](../formal/Family/Obstruction.lean#L138)　[`Search.arbitrary_attainment`](../formal/Papers/FennelResults.lean#L30)　[`Search.all_rules`](../formal/Papers/FennelResults.lean#L51)　[`Search.finite_iff`](../formal/Papers/FennelResults.lean#L60)　[`Search.one_step`](../formal/Papers/FennelOnce.lean#L13)　[`Search.criterion`](../formal/Papers/FennelOnce.lean#L50)

<a id="item16"></a>

### 16　有限或可数次观测的紧性　·　已证

§13　第 13 行　`t:compact`

在归一化实 Hilbert 模型上，对由固定梯度表达式给出的值和内积进行联合观测。指标集可数。

[`Ultra.compact_range`](../formal/Family/Observations.lean#L12)　[`Ultra.compact_observations`](../formal/Family/Observations.lean#L24)　[`Point.attain`](../formal/Family/Observations.lean#L35)

<a id="item17"></a>

### 17　极大化模型给出共同导数　·　已证

§13　第 35 行　`l:common`

固定测量表达式，假设所有取等模型的方向导数相同。验证最坏值函数在零点的双侧导数。

[`Point.common_derivative`](../formal/Family/Observations.lean#L99)　[`Point.variation`](../formal/Family/Observations.lean#L85)　[`Point.uniform_slope`](../formal/Family/Observations.lean#L66)

<a id="item18"></a>

### 18　任意有限实步长序列的乘法判据　·　已证

§14　第 4 行　`t:schedule`

对非零项直接给出三种全局情形和其余情形的严格改进。全短步构造用 Fin (N+2) 上的欧氏空间。

[`Schedule.schedule_result`](../formal/Papers/ScheduleCases.lean#L34)　[`Schedule.product_iff`](../formal/Family/Classify.lean#L88)　[`Schedule.short_sharp`](../formal/Family/Assemble.lean#L79)　[`Schedule.strict`](../formal/Family/Schedule.lean#L106)

<a id="item19"></a>

### 19　最终梯度修正的一阶变分　·　已证

§15　第 10 行　`t:derivative`

任意有限长度、正临界参数和实系数。证明终点表达式、取到最大值、零点值和包含奇偶项的导数公式。

[`Critical.corrected_point`](../formal/Papers/FirstVariation.lean#L20)　[`Critical.overlap_formula`](../formal/Papers/FirstVariation.lean#L26)　[`Critical.first_variation`](../formal/Papers/FirstVariation.lean#L33)

<a id="item20"></a>

### 20　两步重启动量严格改进　·　已证

§15　第 29 行　`c:gain`

同一小正参数可用于任意轮数。偶数与奇数长度分别给出上界，并同所有固定步长的最坏值比较。

[`Family.restart_gain`](../formal/Family/Restart.lean#L33)　[`PairBound.repeat`](../formal/Family/Restart.lean#L55)　[`PairBound.odd`](../formal/Family/Restart.lean#L64)　[`Family.compare_constant`](../formal/Family/Restart.lean#L72)

<a id="item21"></a>

### 21　两步法的半正定矩阵证书　·　已证

§15　第 44 行　`p:matrix`

两个开放临界参数，第一查询位移可任取实数。三阶矩阵允许奇异，经过有限维子空间论证后适用于任意实 Hilbert 空间。

[`Triple.full_psd`](../formal/Papers/Semidefinite.lean#L34)　[`Family.matrix_bound`](../formal/Papers/Semidefinite.lean#L45)　[`Family.matrix_critical`](../formal/Papers/Semidefinite.lean#L61)


<a id="paper2"></a>

## 第 2 篇　插值与有限优化

[Lean 入口](../formal/Papers/Paper02.lean)　[本篇 JSON](02.json)

<a id="item22"></a>

### 22　任意曲率符号下的闭包判据与重建　·　已证

§02　第 13 行　`ip:closure`

非空样本集可任意大。用 m=−ℓ/(1−ℓ)、平移高度 E+m‖Y‖²/2 存储节点。支撑、中点、后继、重建的下确界和可数抽取均已证明。这里核对的是定理中显示的 rτ。

[`Interp.given_parameters`](../formal/Family/IPResult.lean#L140)　[`Interp.interpolation`](../formal/Family/IPResult.lean#L135)　[`Interp.necessary`](../formal/Family/IPForce.lean#L103)　[`Rules.realizes`](../formal/Family/IPResult.lean#L127)　[`Interp.support_iff`](../formal/Family/IPBasis.lean#L95)　[`Interp.energy_half`](../formal/Family/IPBasis.lean#L74)　[`Rules.original_inf`](../formal/Papers/CountableRules.lean#L47)　[`Interp.countable_witness`](../formal/Papers/CountableRules.lean#L39)

<a id="item23"></a>

### 23　每个深度的有限半正定可行性　·　已证

§02　第 72 行　`ip:levels`

在有限的非空样本上给出有限索引的 Rows 约束，初始块用 Y、g 表示。固定有限维时要求秩不超过环境维数，允许扩大空间时去掉秩上界。包括奇异矩阵和初始块对齐。

[`Interp.level_finite`](../formal/Family/IPTree.lean#L75)　[`Interp.fixed_dimension`](../formal/Family/IPFinite.lean#L69)　[`Interp.arbitrary_dimension`](../formal/Family/IPMerge.lean#L181)　[`FiniteGram.realize`](../formal/Papers/GramAlign.lean#L42)　[`FiniteGram.rotate`](../formal/Papers/GramAlign.lean#L18)　[`Rep.window`](../formal/Papers/GramWindows.lean#L33)　[`Rep.rows`](../formal/Papers/GramWindows.lean#L19)　[`FiniteGram.capped`](../formal/Papers/GramProgram.lean#L39)　[`FiniteGram.uncapped`](../formal/Papers/GramProgram.lean#L55)

<a id="item24"></a>

### 24　p 等于 1 时的退化情形　·　已证

§02　第 81 行　`ip:one`

非空数据，ℓ≤1。检验零剩余高度、所有有序样本对的支撑，以及 ℓ>0 时的公共 Y。

[`Interp.unit_interpolation`](../formal/Family/IPUnit.lean#L105)　[`Interp.walls_of_unit`](../formal/Family/IPUnit.lean#L21)

<a id="item25"></a>

### 25　非负下曲率的路径充要条件　·　已证

§03　第 3 行　`ip:walks`

无样本数上界，非空指标类型。路径按各自半径重参数化到 [0,1]，ℓ>0 时要求公共起点。

[`Interp.walks_iff`](../formal/Family/IPCross.lean#L125)　[`Rules.chain`](../formal/Family/IPCross.lean#L79)　[`Interp.weak_limit`](../formal/Family/IPWeak.lean#L22)　[`Rules.rough`](../formal/Family/IPCross.lean#L91)

<a id="item26"></a>

### 26　凸情形的两点闭式　·　已证

§04　第 3 行　`ip:closed`

两个次序均检验。端点采用稿中的零除约定，闭式由投影、截断和反正弦原函数给出。

[`PairTest.closed_test`](../formal/Family/IPClosed.lean#L128)　[`PairTest.check_iff`](../formal/Family/IPClosed.lean#L110)　[`PairTest.closed_int`](../formal/Family/IPClosed.lean#L52)　[`PairTest.closest`](../formal/Family/IPSegment.lean#L88)　[`PairTest.criterion`](../formal/Family/IPSegment.lean#L135)

<a id="item27"></a>

### 27　给定极小点时的角度判据　·　已证

§05　第 12 行　`ip:anchored`

0<ℓ<p<1。固定极小点和一个观测点，在原空间中证明充分及必要性，含退化时间与不需要额外角度检验的区间。

[`Anchor.normalized`](../formal/Papers/Anchored.lean#L49)　[`Ends.sharp`](../formal/Papers/SharpTurn.lean#L73)　[`Ends.need`](../formal/Papers/SharpTurn.lean#L20)　[`Ends.enough`](../formal/Papers/SharpTurn.lean#L56)

<a id="item28"></a>

### 28　有限维曲壁与直壁的有限分段表示　·　已证

§06　第 15 行　`ip:finiteall`

驻留、单位直线和两类显式弧的连接，段数上界 2^(M+1)+1。有限一阶式允许实数量词，覆盖逐段壁约束和零时长。右侧不再量化未知路径。

[`Billiard.finiteall`](../formal/Papers/ArcCount.lean#L62)　[`StepArc.speed`](../formal/Papers/ArcEdges.lean#L37)　[`Billiard.curved_stroke`](../formal/Papers/ArcCoordinates.lean#L34)　[`Billiard.linear_stroke`](../formal/Papers/ArcCoordinates.lean#L45)　[`Billiard.time_angle`](../formal/Papers/ArcCoordinates.lean#L18)　[`Test.finite_test`](../formal/Papers/ArcFormula.lean#L109)　[`Test.zero_time`](../formal/Papers/ArcZero.lean#L17)　[`Room.trace`](../formal/Papers/AllLegs.lean#L66)

<a id="item29"></a>

### 29　仿射壁的独立有限化　·　已证

§07　第 9 行　`ip:finiteformal`

先投影到梯度张成空间。链由至多 2^m 层的二叉分解描述，给出 2^(2^m)−1 段上界，允许横向速度系数范数小于 1。

[`Law.finite`](../formal/Family/ABlock.lean#L52)　[`Arcs.necessity`](../formal/Family/ARoute.lean#L81)　[`Arcs.formula_iff`](../formal/Family/ATravel.lean#L126)　[`Arcs.finite_test`](../formal/Family/ACritical.lean#L141)　[`Arcs.reduced_test`](../formal/Family/AProject.lean#L52)　[`Interp.finite_interpolation`](../formal/Family/AProject.lean#L169)

<a id="item30"></a>

### 30　半代数分类及可变参数关系　·　已证

§08　第 4 行　`ip:classification`

固定维数和样本数都至少为 2 时，在有限正交基下，用位置、梯度、函数值和实常数生成的多项式环，给出存在有限多项式符号检验的充要条件。已验证投影消元。对允许任意等距线性嵌入的版本也有必要性结果。变量参数满足 0<p<1、0≤ℓ≤p 时，包含 ℓ=p 在内的插值关系有一阶定义，只用有序环、受限解析函数图、布尔运算和实变量量词。全局次解析性采用可定义性表述，没有单独形式化与几何定义等价的一般理论。

[`RealSigns.project`](../formal/Papers/Projection.lean#L36)　[`Sector.fold_good`](../formal/Papers/SectorFormula.lean#L45)　[`Charts.obstruction`](../formal/Papers/DefinableMaximum.lean#L69)　[`Charts.extract`](../formal/Papers/DefinableMaximum.lean#L51)　[`Charts.classification`](../formal/Papers/DefinableMaximum.lean#L75)　[`Charts.subanalytic`](../formal/Papers/VariableData.lean#L31)　[`Charts.obstruction_after`](../formal/Papers/IlexHost.lean#L66)　[`Coordinates.translated`](../formal/Papers/CypressRestricted.lean#L49)　[`Coordinates.polynomial`](../formal/Papers/CypressRing.lean#L47)　[`Coordinates.coordinate_test`](../formal/Papers/CypressClassify.lean#L31)　[`Coordinates.sign_criterion`](../formal/Papers/CypressClassify.lean#L41)　[`Coordinates.subanalytic`](../formal/Papers/CypressVariable.lean#L26)

<a id="item31"></a>

### 31　平面小子集检验的反例　·　已证

§09　第 4 行　`ip:arity`

独立的离散多边形构造。对每个 k 给出至多 k+3 个平面样本，任取至多 k 个都能以零为唯一极小点进行插值。全部样本即便放大空间也不相容。

[`Flow.signed_path`](../formal/Papers/SignedWalk.lean#L42)　[`Trail.reconstruct`](../formal/Papers/SafeHull.lean#L70)　[`Layout.impossible`](../formal/Papers/AllImpossible.lean#L41)　[`Layout.repairs`](../formal/Papers/PlanarArity.lean#L31)　[`PlaneTest.obstruction`](../formal/Papers/PlanarArity.lean#L44)　[`PlaneTest.planar_arity`](../formal/Papers/PlanarArity.lean#L63)

<a id="item32"></a>

### 32　固定系数表的双边逼近和取到性　·　已证

§11　第 27 行　`ip:rate`

证明最坏值能取到、充分大 k 的误差界和加倍后的单调性。下界单调在该层下界可行时叙述，充分大时同时证明可行。第 11 节的四行算例全部核验，包含路径内证、外部上界、下上网格值与实际最坏值的夹逼以及单步还原。两种变步长顺序的真实最坏值至少相差 0.001110891745。

[`Table.bounds`](../formal/Family/IPCaps.lean#L56)　[`Table.repair_all`](../formal/Papers/Estimate.lean#L38)　[`Table.estimate`](../formal/Papers/Estimate.lean#L73)　[`Table.compressed`](../formal/Papers/Compress.lean#L95)　[`Table.maximum`](../formal/Papers/Attain.lean#L53)　[`Table.doubling`](../formal/Papers/Nested.lean#L72)　[`Table.two_sided`](../formal/Papers/Attain.lean#L66)　[`Path.lower_witness`](../formal/Papers/GentianLower.lean#L22)　[`Form.sound`](../formal/Papers/GentianGram.lean#L54)　[`Report.sound`](../formal/Papers/GentianReport.lean#L31)　[`Invoice.upper`](../formal/Papers/GentianPrice.lean#L93)　[`Invoice.actual`](../formal/Papers/GentianPrice.lean#L97)　[`Example.samples`](../formal/Papers/GentianSchedules.lean#L19)　[`Example.schedule_set`](../formal/Papers/GentianSchedules.lean#L46)　[`Example.performance_table`](../formal/Papers/GentianTable.lean#L38)　[`Example.order_effect`](../formal/Papers/GentianTable.lean#L59)　[`Example.disjoint`](../formal/Papers/GentianTable.lean#L64)　[`Example.short`](../formal/Papers/GentianTable.lean#L67)　[`Row0.certified_inner`](../formal/Papers/GentianBelow0.lean#L274)　[`Row0.certified_outer`](../formal/Papers/GentianAbove0.lean#L281)　[`Row1.certified_inner`](../formal/Papers/GentianBelow1.lean#L402)　[`Row1.certified_outer`](../formal/Papers/GentianAbove1.lean#L412)　[`Row2.certified_inner`](../formal/Papers/GentianBelow2.lean#L210)　[`Row2.certified_outer`](../formal/Papers/GentianAbove2.lean#L220)　[`Row3.certified_inner`](../formal/Papers/GentianBelow3.lean#L210)　[`Row3.certified_outer`](../formal/Papers/GentianAbove3.lean#L220)

<a id="item33"></a>

### 33　精确率图像和特殊值的代数性质　·　已证

§12　第 5 行　`ip:ratealg`

速率图像及任意正整数次幂的半代数分类与两类算术结论均已证明。ℓ=0 使用 Hermite–Lindemann。ℓ≠0 的非有理分支在第一象限内将复幂与指数对应，使用 Gelfond–Schneider。两个数论定理经适配后都已在同一固定工具链中核验，最终结论不再要求传入这两个命题。另证有限实代数系数半定规划的有限上下确界必为代数数，连到速率的超越性。核准 ℓ=−1、p=1/7 时的代数例子，含整段短支、R(4/3)=14641/21609、最优根与最优率的四次方程及精确小数区间。

[`Rates.rate_graph`](../formal/Papers/RateDecision.lean#L26)　[`Rates.scale`](../formal/Papers/RateDecision.lean#L33)　[`Rates.classification`](../formal/Papers/RateDecision.lean#L42)　[`Rates.algebraic_values`](../formal/Papers/RateNumbers.lean#L42)　[`Rates.transcendental_values`](../formal/Papers/RateAlgebra.lean#L19)　[`Rates.angular_reduction`](../formal/Papers/LocalInputs.lean#L25)　[`Rates.angle_obstruction`](../formal/Papers/LocalInputs.lean#L59)　[`Rates.flat_only`](../formal/Papers/LocalInputs.lean#L75)　[`Rates.mixed_only`](../formal/Papers/LocalInputs.lean#L86)　[`Complex.transcendental_exp`](../formal/Papers/LWBasic.lean#L231)　[`Setup.gelfondSchneider`](../formal/Papers/GSStatement.lean#L26)　[`Rates.flat_algebraic`](../formal/Papers/LWHermite.lean#L14)　[`Rates.power_exclusion`](../formal/Papers/RateTranscendental.lean#L17)　[`Rates.transcendental_rate`](../formal/Papers/RateTranscendental.lean#L46)　[`Seventh.first_boundary`](../formal/Papers/HyssopShort.lean#L10)　[`Seventh.inversion`](../formal/Papers/HyssopShort.lean#L21)　[`Seventh.short_value`](../formal/Papers/HyssopShort.lean#L30)　[`Seventh.four_thirds`](../formal/Papers/HyssopShort.lean#L38)　[`Seventh.half_angle`](../formal/Papers/HyssopQuartic.lean#L20)　[`Seventh.root_polynomial`](../formal/Papers/HyssopQuartic.lean#L37)　[`Seventh.strict_poly`](../formal/Papers/HyssopQuartic.lean#L47)　[`Seventh.unique_root`](../formal/Papers/HyssopQuartic.lean#L54)　[`Seventh.value_root`](../formal/Papers/HyssopValue.lean#L25)　[`Seventh.Q_digits`](../formal/Papers/HyssopValue.lean#L46)　[`Seventh.H_digits`](../formal/Papers/HyssopValue.lean#L61)　[`Semidefinite.project_vector`](../formal/Papers/IlexVariables.lean#L63)　[`Semidefinite.cone`](../formal/Papers/IlexCone.lean#L18)　[`Semidefinite.algebraic_sup`](../formal/Papers/IlexBounds.lean#L36)　[`Semidefinite.algebraic_inf`](../formal/Papers/IlexBounds.lean#L45)　[`Program.finite_optimum`](../formal/Papers/IlexBounds.lean#L78)　[`Semidefinite.obstruction`](../formal/Papers/IlexResult.lean#L20)


<a id="paper3"></a>

## 第 3 篇　两次查询

[Lean 入口](../formal/Papers/Paper03.lean)　[本篇 JSON](03.json)

<a id="item34"></a>

### 34　确定性两次查询的极小极大值　·　已证

§01　第 19 行　`tq:main`

覆盖所有 0<p<1。已证三项系数的符号、原始 L、μ、最小值及任意起点下的策略上界、一般策略六维取等、首查固定五维取等及张成限制三维取等，另证 p=1 的一步结论。归一化相容性覆盖任意长的自适应观测历史。证据含形状方程、解析分支与唯一性、切换点、两条路径的对偶证书和所有首步的形变覆盖。整数检查覆盖 445 段参数、440 处段内拼接和 2,771 个形变分段。低端退化因子的消去、中段切点相消及高端截断路径均已连接回原变量。

[`Certificate.upper`](../formal/Papers/TwoValue.lean#L47)　[`Planar.minimax`](../formal/Papers/Uniform.lean#L55)　[`First.margins`](../formal/Papers/PetalMargins.lean#L25)　[`Second.margins`](../formal/Papers/PetalMargins.lean#L52)　[`West.first`](../formal/Papers/PetalWestCost.lean#L73)　[`East.second`](../formal/Papers/PetalEastCost.lean#L63)　[`West.truncated`](../formal/Papers/PetalAdmit.lean#L14)　[`East.pair_only`](../formal/Papers/PetalAdmit.lean#L17)　[`Pattern.regular`](../formal/Papers/PetalAdmit.lean#L20)　[`Needs.cover`](../formal/Papers/PetalTogether.lean#L32)　[`Fit.signs`](../formal/Papers/AsterSigns.lean#L30)　[`Stationary.balance`](../formal/Papers/AsterShape.lean#L60)　[`Stationary.certificate`](../formal/Papers/AsterPrice.lean#L49)　[`Stationary.upper`](../formal/Papers/AsterMethod.lean#L34)　[`Stationary.third_identity`](../formal/Papers/AsterDepth.lean#L58)　[`Stationary.third_bounds`](../formal/Papers/AsterDepth.lean#L67)　[`Stationary.base`](../formal/Papers/AsterRadius.lean#L34)　[`Stationary.plane`](../formal/Papers/AsterAttain.lean#L12)　[`Stationary.attain`](../formal/Papers/AsterAttain.lean#L41)　[`Stationary.exact_value`](../formal/Papers/AsterMinimax.lean#L28)　[`Correct.mul`](../formal/Papers/SlateProduct.lean#L10)　[`Correct.quot`](../formal/Papers/SlateWiden.lean#L43)　[`Correct.root`](../formal/Papers/SlateSqrt.lean#L50)　[`Correct.phi`](../formal/Papers/SlatePower.lean#L58)　[`Expr.link`](../formal/Papers/SlateExpr.lean#L42)　[`Tube.analytic`](../formal/Papers/SlateBranch.lean#L44)　[`Shrink.nonsingular`](../formal/Papers/SlateNonsingular.lean#L31)　[`Tested.system`](../formal/Papers/SlateReal.lean#L62)　[`Tested.isolated`](../formal/Papers/SlateReal.lean#L68)　[`Tested.positive_value`](../formal/Papers/SlateVerdict.lean#L25)　[`Tested.negative_value`](../formal/Papers/SlateVerdict.lean#L30)　[`Tested.observe_complex`](../formal/Papers/SlateVerdict.lean#L35)　[`Delta.regular`](../formal/Papers/CedarDPath.lean#L12)　[`Delta.solution`](../formal/Papers/CedarDPath.lean#L19)　[`Gamma.regular`](../formal/Papers/CedarGPath.lean#L23)　[`Gamma.solution`](../formal/Papers/CedarGPath.lean#L30)　[`Beta.regular`](../formal/Papers/CedarBPath.lean#L23)　[`Beta.solution`](../formal/Papers/CedarBPath.lean#L30)　[`Alpha.regular`](../formal/Papers/CedarAPath.lean#L23)　[`Alpha.solution`](../formal/Papers/CedarAPath.lean#L30)　[`Upper.regular`](../formal/Papers/CedarUPath.lean#L23)　[`Upper.solution`](../formal/Papers/CedarUPath.lean#L30)　[`JoinOne.same`](../formal/Papers/OpalFirst.lean#L28)　[`JoinTwo.same`](../formal/Papers/OpalDouble.lean#L65)　[`Alpha.solve`](../formal/Papers/OpalMiddle.lean#L36)　[`Beta.solve`](../formal/Papers/OpalMiddle.lean#L22)　[`Gamma.solve_if`](../formal/Papers/OpalMiddle.lean#L53)　[`JoinThree.same`](../formal/Papers/FlaxJoin.lean#L44)　[`JoinThree.same_shape`](../formal/Papers/FlaxJoin.lean#L47)　[`Gamma.solve`](../formal/Papers/FlaxJoin.lean#L59)　[`Delta.solved`](../formal/Papers/FlaxShape.lean#L48)　[`Delta.solve`](../formal/Papers/FlaxJoin.lean#L12)　[`JoinHalf.same_shape`](../formal/Papers/OasisHalf.lean#L48)　[`Upper.solve`](../formal/Papers/OasisStationary.lean#L37)　[`Slate.solution_all`](../formal/Papers/OasisAll.lean#L16)　[`Slate.guaranteed`](../formal/Papers/OasisAll.lean#L24)　[`Disk.convex_bound`](../formal/Papers/GroveTangent.lean#L29)　[`Holds.derivative`](../formal/Papers/GroveLinearRow.lean#L59)　[`Guide.accept`](../formal/Papers/GroveGuide.lean#L71)　[`Sweep.transfer`](../formal/Papers/HazelSweep.lean#L40)　[`Delta.routes`](../formal/Papers/HazelDPath.lean#L476)　[`Gamma.routes`](../formal/Papers/HazelGPath.lean#L849)　[`Beta.routes`](../formal/Papers/HazelBPath.lean#L474)　[`Alpha.routes`](../formal/Papers/HazelAPath.lean#L1439)　[`Upper.routes`](../formal/Papers/HazelUPath.lean#L527)　[`Small.limit`](../formal/Papers/IrisLimit.lean#L16)　[`Delta.low`](../formal/Papers/IrisDirect.lean#L69)　[`Variation.sag_slope`](../formal/Papers/LarkIntegral.lean#L14)　[`Solved.level`](../formal/Papers/JuniperLevel.lean#L32)　[`Delta.within`](../formal/Papers/JuniperLevel.lean#L40)　[`Delta.full`](../formal/Papers/JuniperFull.lean#L44)　[`Delta.exact`](../formal/Papers/JuniperExact.lean#L22)　[`Pattern.bill_mono`](../formal/Papers/JettyLoss.lean#L32)　[`Free.first`](../formal/Papers/JettyPaths.lean#L18)　[`Free.second`](../formal/Papers/JettyPaths.lean#L31)　[`Along.price_rate`](../formal/Papers/MapleBalance.lean#L40)　[`Along.stationary`](../formal/Papers/MapleStationary.lean#L51)　[`Along.compare_deriv`](../formal/Papers/MapleLoose.lean#L28)　[`Along.lock`](../formal/Papers/MapleLock.lean#L17)　[`Legal.proper`](../formal/Papers/MyrtleLegal.lean#L48)　[`Safe.showAt`](../formal/Papers/MyrtleAccept.lean#L63)　[`Slide.alpha_end`](../formal/Papers/NettleShoulder.lean#L16)　[`Motion.gamma_full`](../formal/Papers/NettleGamma.lean#L14)　[`Motion.beta_full`](../formal/Papers/NettleBeta.lean#L13)　[`Motion.alpha_full`](../formal/Papers/NettleAlpha.lean#L13)　[`Motion.first_half`](../formal/Papers/NettleHalf.lean#L13)　[`Motion.half_exact`](../formal/Papers/NettleHalf.lean#L31)　[`Pattern.cost_falling`](../formal/Papers/KelpGradient.lean#L43)　[`Side.realize`](../formal/Papers/KelpClamp.lean#L40)　[`Free.dock`](../formal/Papers/KelpPermit.lean#L34)　[`Plane.guide_sound`](../formal/Papers/PineCertificate.lean#L32)　[`Certified.routes`](../formal/Papers/PinePath.lean#L462)　[`Good.energy_eq`](../formal/Papers/QuartzMerit.lean#L50)　[`Good.balanced`](../formal/Papers/QuartzBalance.lean#L59)　[`Record.physical`](../formal/Papers/QuartzTangency.lean#L28)　[`Reference.right`](../formal/Papers/QuartzEnds.lean#L45)　[`High.upper_full`](../formal/Papers/QuartzFull.lean#L11)　[`High.complete`](../formal/Papers/QuartzFull.lean#L18)　[`High.minimax`](../formal/Papers/QuartzFull.lean#L24)　[`Slate.exact_all`](../formal/Papers/RaftRank.lean#L38)　[`Slate.prescribed`](../formal/Papers/RaftResult.lean#L28)　[`Slate.deterministic`](../formal/Papers/RaftResult.lean#L35)　[`TwoQuery.outside`](../formal/Papers/RaftOrthogonal.lean#L13)　[`Covered.infinite`](../formal/Papers/RaftSpace.lean#L14)　[`TwoQuery.by_rank`](../formal/Papers/RaftRank.lean#L20)　[`Class.upper`](../formal/Papers/DahliaUpper.lean#L43)　[`Physical.transcript`](../formal/Papers/DahliaReplies.lean#L30)　[`Physical.minimax`](../formal/Papers/DahliaMinimax.lean#L45)　[`Physical.at_one`](../formal/Papers/DahliaBenchmark.lean#L64)

<a id="item35"></a>

### 35　两个等概率策略的严格改进　·　已证

§01　第 28 行　`tq:coin`

已从全部参数的参考构型得到两个固定系数策略和正的统一改进量，适用于任意实 Hilbert 空间。使用第 4、8 节的修正扰动。定理不再要求外加根或张成条件。已将等概率二选一的严格改进还原到原始函数、梯度与任意起点。

[`Coin.from_geometry`](../formal/Papers/Geometry.lean#L34)　[`Coin.implements`](../formal/Papers/JointRuns.lean#L33)　[`Coin.probe`](../formal/Papers/JointRuns.lean#L40)　[`Coin.joint`](../formal/Papers/JointRuns.lean#L48)　[`Fit.visible`](../formal/Papers/AsterVisible.lean#L31)　[`Fit.profile`](../formal/Papers/AsterVisible.lean#L41)　[`Stationary.coin`](../formal/Papers/AsterMethod.lean#L39)　[`Slate.regular_rates`](../formal/Papers/OpalRates.lean#L47)　[`Slate.lower_half_rates`](../formal/Papers/FlaxHalf.lean#L49)　[`Slate.coin`](../formal/Papers/OasisAll.lean#L28)　[`Physical.fair_coin`](../formal/Papers/DahliaMinimax.lean#L55)

<a id="item36"></a>

### 36　最优值曲线、接点与改进幅度　·　已证

§01　第 35 行　`tq:profile`

Expansion.profile 汇总全部结论。最优曲线在 0<p<1 严格递减、严格凸且为 C¹，除三个切点外实解析。在 p₁ 和 p₂ 处不存在二阶导数，在 p₃ 处为 C² 且三阶导数不存在。已证步长差零点唯一、相对改进唯一最大点和端点展开。含高端六元系统、雅可比行列式 −c⁵、Q 至十次项及 O(t¹¹) 余项、h−b、δ 和相对改进的展开，t=1−p。原第 6 节引用的 m₀ 公式已单独反驳并校订。380 个区间的相对改进导数、六个单侧导数界、表 1 的 28 个数及附录舍入扰动均有证明。

[`Profile.reference`](../formal/Papers/ProfileGain.lean#L10)　[`Profile.gain_identity`](../formal/Papers/ProfileGain.lean#L14)　[`Profile.gain_limit`](../formal/Papers/ProfileSmall.lean#L28)　[`Profile.positive_small`](../formal/Papers/ProfileSmall.lean#L40)　[`Profile.root_series`](../formal/Papers/ProfileSeries.lean#L31)　[`Profile.gain_series`](../formal/Papers/ProfileEnd.lean#L13)　[`Profile.leading_gain`](../formal/Papers/ProfileEnd.lean#L42)　[`Delta.locate`](../formal/Papers/OpalDZero.lean#L34)　[`Gamma.locate`](../formal/Papers/OpalGZero.lean#L24)　[`Beta.locate`](../formal/Papers/OpalBZero.lean#L24)　[`Alpha.locate`](../formal/Papers/OpalAZero.lean#L24)　[`Slate.thirdDigits`](../formal/Papers/OpalMarks.lean#L24)　[`Slate.secondDigits`](../formal/Papers/OpalMarks.lean#L28)　[`Slate.firstDigits`](../formal/Papers/OpalMarks.lean#L32)　[`Slate.stepDigits`](../formal/Papers/OpalMarks.lean#L36)　[`Slate.moment_discrepancy`](../formal/Papers/OasisNu.lean#L25)　[`Slate.printed_moment_false`](../formal/Papers/OasisNu.lean#L30)　[`Slate.corrected_moment`](../formal/Papers/OasisNu.lean#L21)　[`Upper.recovery`](../formal/Papers/OasisStationary.lean#L38)　[`Chart.envelope`](../formal/Papers/SpruceEnvelope.lean#L24)　[`Chart.policy_deriv`](../formal/Papers/SpruceEnvelope.lean#L54)　[`JoinHalf.nearby`](../formal/Papers/SpruceHalf.lean#L35)　[`JoinTwo.value`](../formal/Papers/SpruceCorner.lean#L26)　[`JoinTwo.price`](../formal/Papers/SpruceCorner.lean#L28)　[`Slate.slope`](../formal/Papers/SpruceGlobal.lean#L22)　[`Slate.decreasing`](../formal/Papers/SpruceGlobal.lean#L28)　[`Slate.convex`](../formal/Papers/SpruceGlobal.lean#L33)　[`Slate.continuously_differentiable`](../formal/Papers/SpruceGlobal.lean#L41)　[`Slate.shape_of_value`](../formal/Papers/SpruceAnalytic.lean#L30)　[`Pattern.variation`](../formal/Papers/RiverSlack.lean#L26)　[`Stationary.compare`](../formal/Papers/RiverCompare.lean#L20)　[`Pattern.envelope_at`](../formal/Papers/RiverSlope.lean#L14)　[`Root.actual`](../formal/Papers/TansyOut.lean#L45)　[`Delta.step_negative`](../formal/Papers/TansyStart.lean#L33)　[`Start.solution`](../formal/Papers/TansySolution.lean#L38)　[`Start.difference_zero`](../formal/Papers/TansySolution.lean#L43)　[`Upper.step_positive`](../formal/Papers/TansySigns.lean#L21)　[`Slate.first_shorter`](../formal/Papers/TansyOrder.lean#L17)　[`Slate.first_longer`](../formal/Papers/TansyOrder.lean#L28)　[`Slate.step_equal`](../formal/Papers/TansyOrder.lean#L23)　[`Slate.step_unique`](../formal/Papers/TansyOrder.lean#L40)　[`Tested.curvature`](../formal/Papers/WillowBounds.lean#L45)　[`CornerThreeD.bound`](../formal/Papers/WillowCheck0.lean#L187)　[`CornerThreeG.bound`](../formal/Papers/WillowCheck1.lean#L252)　[`CornerTwoG.bound`](../formal/Papers/WillowCheck2.lean#L252)　[`CornerTwoB.bound`](../formal/Papers/WillowCheck3.lean#L274)　[`CornerOneB.bound`](../formal/Papers/WillowCheck4.lean#L274)　[`CornerOneA.bound`](../formal/Papers/WillowCheck5.lean#L285)　[`Slate.first_jump`](../formal/Papers/WillowJump.lean#L29)　[`Slate.second_jump`](../formal/Papers/WillowJump.lean#L16)　[`Follows.contact`](../formal/Papers/YarrowStability.lean#L43)　[`Key.fixed`](../formal/Papers/YarrowPartial.lean#L32)　[`Boundary.flat`](../formal/Papers/YarrowContact.lean#L40)　[`Boundary.path_match`](../formal/Papers/YarrowContact.lean#L51)　[`Boundary.exact_rate`](../formal/Papers/YarrowPrice.lean#L12)　[`Boundary.twice`](../formal/Papers/YarrowJunction.lean#L34)　[`Boundary.at_third`](../formal/Papers/YarrowJunction.lean#L38)　[`Boundary.no_third`](../formal/Papers/YarrowJunction.lean#L49)　[`Partner.matching`](../formal/Papers/ZephyrRoot.lean#L49)　[`Partner.verdict`](../formal/Papers/ZephyrGlobal.lean#L29)　[`Profit.transfer`](../formal/Papers/ZephyrIndicator.lean#L35)　[`Profit.increasing`](../formal/Papers/ZephyrPeak.lean#L37)　[`Profit.decreasing`](../formal/Papers/ZephyrPeak.lean#L47)　[`Profit.peak_digits`](../formal/Papers/ZephyrLocate.lean#L61)　[`Profit.gain_digits`](../formal/Papers/ZephyrDigits.lean#L23)　[`Profit.high_bound`](../formal/Papers/ZephyrHigh.lean#L36)　[`Profit.maximum`](../formal/Papers/ZephyrMaximum.lean#L27)　[`Profit.unique_peak`](../formal/Papers/ZephyrMaximum.lean#L35)　[`Expansion.proved`](../formal/Papers/AcornProof.lean#L38)　[`Expansion.junction`](../formal/Papers/AcornTrial.lean#L35)　[`Expansion.residual`](../formal/Papers/AcornRoot.lean#L11)　[`Expansion.track`](../formal/Papers/AcornRoot.lean#L28)　[`Expansion.actual`](../formal/Papers/AcornRoot.lean#L34)　[`Expansion.score_series`](../formal/Papers/AcornOutputs.lean#L16)　[`Expansion.endpoint`](../formal/Papers/AcornScore.lean#L25)　[`Expansion.relative`](../formal/Papers/AcornScore.lean#L33)　[`Expansion.leading`](../formal/Papers/AcornScore.lean#L38)　[`Expansion.step_expansion`](../formal/Papers/AcornMethod.lean#L28)　[`Expansion.retained_expansion`](../formal/Papers/AcornMethod.lean#L37)　[`Expansion.absolute`](../formal/Papers/AcornAbsolute.lean#L12)　[`Expansion.profile`](../formal/Papers/AcornProfile.lean#L41)　[`Jacobian.jacobian`](../formal/Papers/BloomResult.lean#L20)　[`Jacobian.determinant`](../formal/Papers/BloomResult.lean#L25)　[`Decimals.matched`](../formal/Papers/CloverMatch.lean#L15)　[`Decimals.close_of_check`](../formal/Papers/CloverCheck.lean#L19)　[`Decimals.table`](../formal/Papers/CloverTable.lean#L17)　[`Decimals.lipschitz`](../formal/Papers/CloverLipschitz.lean#L39)　[`Decimals.displacement`](../formal/Papers/CloverPerturb.lean#L39)　[`Decimals.rounded`](../formal/Papers/CloverRounding.lean#L35)　[`Decimals.implementation`](../formal/Papers/CloverRounding.lean#L50)　[`Class.rounded`](../formal/Papers/DahliaUpper.lean#L52)　[`Class.printed`](../formal/Papers/DahliaUpper.lean#L58)　[`Physical.reference_methods`](../formal/Papers/DahliaBenchmark.lean#L55)　[`Physical.strictly_better`](../formal/Papers/DahliaBenchmark.lean#L34)　[`Physical.gain_pos`](../formal/Papers/DahliaBenchmark.lean#L51)

<a id="item37"></a>

### 37　有限数据的路径插值判据　·　已证

§02　第 12 行　`tq:path`

实 Hilbert 空间中的两向等价。

[`TwoQuery.interpolation`](../formal/Papers/ScaledWalk.lean#L101)

<a id="item38"></a>

### 38　权重、支撑集与矩条件　·　已证

§04　第 8 行　`tq:wt`

已证明抽象权重单调，给定矩条件和参考等式可校准最后一项。四个弧段积分已证，包括终点分母为零时的可积性。在引理所用的参考构型和标量等式下已构造两个右连续累积权重和 Stieltjes 测度，连接到原路径和对偶律，核对闭支撑上的取等、端点与额外原子、两种 K 定义及矩阵积分。截断构型将 s 取为实际截断参数 κ 并令 γ₀ 为零。

[`Weight.monotone`](../formal/Papers/Layer.lean#L34)　[`Balance.calibrate`](../formal/Papers/Billing.lean#L46)　[`Sector.inv_eq`](../formal/Papers/PetalSector.lean#L27)　[`Sector.area_eq`](../formal/Papers/PetalSector.lean#L32)　[`Sector.first_eq`](../formal/Papers/PetalSector.lean#L42)　[`Sector.second_eq`](../formal/Papers/PetalSector.lean#L57)　[`Fit.regular`](../formal/Papers/AsterDirections.lean#L12)　[`Fit.follows₀`](../formal/Papers/AsterDirections.lean#L48)　[`Fit.follows₁`](../formal/Papers/AsterDirections.lean#L36)　[`Fit.weight_lemma`](../formal/Papers/AsterHit.lean#L35)　[`Fit.atom₀`](../formal/Papers/AsterTerminal.lean#L53)　[`Fit.atom₁`](../formal/Papers/AsterTerminal.lean#L49)　[`Fit.before₀`](../formal/Papers/AsterTerminal.lean#L22)　[`Fit.before₁`](../formal/Papers/AsterTerminal.lean#L38)　[`Fit.K₀`](../formal/Papers/AsterMasses.lean#L21)　[`Fit.K₁`](../formal/Papers/AsterMasses.lean#L25)　[`Fit.moment`](../formal/Papers/AsterMasses.lean#L44)

<a id="item39"></a>

### 39　有符号松弛与扰动项　·　勘误

§04　第 61 行　`tq:slacklem`

给定证书，原扰动恒等式多出 Δh·u₂·⟪G₀,G₂⟫。若 u₂>0 且 Δh<0，允许负松弛的情形有一维常路径反例。加入 u₂Δh 后得到修订式。对两个相反非零步长和任意有符号路径都要求精确费用上界时，该线性修正系数唯一。进一步在任意实 Hilbert 空间证明 Lipschitz 路径几乎处处在范数意义下可微。将速度代价精确拆成平方误差和非负的速度余量，直接得到含原文导数积分的修订引理。用全部参数下的实际权重证明 u₂=0 当且仅当 p≤p₁。故原式在此区间仍成立，p₁<p<1 时任何负 Δh 都有一维反例，p=1/2 单列。保留原式左端时，修正输出所需的线性系数唯一。

**仍需核对**　原稿一般形式为假。勘误及适用区间已核准，修订式在 0<p<1 成立。见 corrections/III-perturbation.patch。

[`Certificate.original`](../formal/Papers/Billing.lean#L57)　[`Dual.counterexample`](../formal/Papers/MissingTerm.lean#L51)　[`Certificate.signed_iff`](../formal/Papers/PerturbationUnique.lean#L12)　[`Certificate.unique_repair`](../formal/Papers/PerturbationUnique.lean#L23)　[`Certificate.master`](../formal/Papers/Master.lean#L43)　[`Dual.disappears`](../formal/Papers/MissingTerm.lean#L70)　[`Speed.differentiable_ae`](../formal/Papers/ElderDerivative.lean#L32)　[`Dual.summable_ratios`](../formal/Papers/ElderWeights.lean#L28)　[`Dual.trajectory`](../formal/Papers/ElderEnergy.lean#L18)　[`Dual.split_energy`](../formal/Papers/ElderEnergy.lean#L33)　[`Dual.square_integrable`](../formal/Papers/ElderEnergy.lean#L43)　[`Dual.full_le`](../formal/Papers/ElderCharge.lean#L26)　[`Dual.constant_full`](../formal/Papers/ElderCharge.lean#L35)　[`Certificate.with_square`](../formal/Papers/ElderCharge.lean#L47)　[`Dual.certified`](../formal/Papers/ElderThreshold.lean#L21)　[`Dual.threshold`](../formal/Papers/ElderThreshold.lean#L69)　[`Dual.repaired`](../formal/Papers/ElderCorrection.lean#L28)　[`Dual.strict_failure`](../formal/Papers/ElderCorrection.lean#L36)　[`Dual.original_iff`](../formal/Papers/ElderCorrection.lean#L48)　[`Dual.at_half`](../formal/Papers/ElderCorrection.lean#L54)　[`Dual.below_threshold`](../formal/Papers/ElderUnique.lean#L16)　[`Dual.unique_linear`](../formal/Papers/ElderUnique.lean#L22)

<a id="item40"></a>

### 40　延伸到较小和负步长　·　已证

§05　第 22 行　`tq:prelude`

在论文所设 x=B、r≤min(b,R)、d=S−x 及两条给定路径可行的假设下构造前置段，推出所有较小步长的覆盖。证明也处理 R<V。到达该端点的形变存在性在主定理的证明中给出。

[`Front.prelude`](../formal/Papers/Prelude.lean#L40)　[`Landing.from_paths`](../formal/Papers/PetalPrelude.lean#L24)　[`Pattern.prelude`](../formal/Papers/PetalPrelude.lean#L34)　[`Docked.extend`](../formal/Papers/PetalAdmit.lean#L29)

<a id="item41"></a>

### 41　正交切向变化与一阶驻点　·　已证

§07　第 9 行　`tq:tangent`

正交时遗漏项为零。给定证书、路径和可微条件，推出加权松弛上界及一阶导数消失。已将结论具体化到参数形变和四个有符号标量松弛量。

[`Certificate.tangent`](../formal/Papers/Master.lean#L69)　[`Dual.stationary`](../formal/Papers/Geometry.lean#L18)　[`Dual.disappears`](../formal/Papers/MissingTerm.lean#L70)　[`Stationary.tangent`](../formal/Papers/AsterTangent.lean#L21)　[`Stationary.vary`](../formal/Papers/AsterMinimax.lean#L32)


<a id="paper4"></a>

## 第 4 篇　近端梯度

[Lean 入口](../formal/Papers/Paper04.lean)　[本篇 JSON](04.json)

<a id="item42"></a>

### 42　常步长精确比率与同时取等　·　已证

§01　第 28 行　`th:main`

ℓ=p 和 p=1 分支分别使用一维取等构造。−1≤ℓ<p<1 且 p>0 时存在同一参数框架和唯一接合点，对每个 β>0 及每个自然数 N 给出实际可达最大值。中段的同一平面实例同时实现全部轮数。第 1 节数值用中点两列级数展开证明，逐项连接到 ODE 与传递矩阵。核对 p=2/3、ℓ=0、步长 3/2 时的二次模型上界 1/4、实际例子 152/605、真实最坏比率的 20 位开区间。补证有效域上每一步存在且唯一、零间隙处保持原位、ℓ≥p 时提高 PL 参数保持问题同值。变步长的有限步乘积上界和同一外段上的取等另列。

[`Outer.strong`](../formal/Papers/OuterValue.lean#L64)　[`Outer.unit`](../formal/Papers/OuterValue.lean#L68)　[`Outer.ends`](../formal/Papers/OuterValue.lean#L76)　[`Domain.sharp_all`](../formal/Papers/BankSharp.lean#L20)　[`Join.middle_lower`](../formal/Papers/ContactAttain.lean#L50)　[`Similar.horizons`](../formal/Papers/FanRepeat.lean#L39)　[`First.bounds`](../formal/Papers/JuncoSeries.lean#L73)　[`First.solves`](../formal/Papers/JuncoSystem.lean#L51)　[`First.evaluated`](../formal/Papers/JuncoSystem.lean#L69)　[`Columns.enclosure`](../formal/Papers/JuncoTail.lean#L62)　[`Record.correct`](../formal/Papers/JuncoExact.lean#L22)　[`Columns.verified`](../formal/Papers/JuncoCertified.lean#L37)　[`Columns.entries`](../formal/Papers/JuncoEntries.lean#L29)　[`Fixed.example_value`](../formal/Papers/JuncoFixed.lean#L207)　[`Columns.fixed_gap`](../formal/Papers/JuncoResult.lean#L35)　[`Columns.conventional`](../formal/Papers/JuncoQuadratics.lean#L57)　[`PG.example_ratio`](../formal/Family/PerspectiveStep.lean#L96)　[`Crossing.quadratic`](../formal/Family/Quad.lean#L120)　[`Split.well_defined`](../formal/Papers/KerriaExistence.lean#L99)　[`Split.target`](../formal/Papers/KerriaSchedules.lean#L16)　[`Split.stationary`](../formal/Papers/KerriaCases.lean#L18)　[`Split.raise_parameter`](../formal/Papers/KerriaCases.lean#L32)　[`PG.same_parameter`](../formal/Papers/KerriaCases.lean#L56)　[`Outer.maximum`](../formal/Papers/KerriaSchedules.lean#L39)　[`Outer.schedule`](../formal/Papers/KerriaSchedules.lean#L63)　[`SharpBand.iterate`](../formal/Family/Scalar.lean#L138)　[`PG.middle_theorem`](../formal/Papers/KerriaMain.lean#L52)

<a id="item43"></a>

### 43　两支的单调性、唯一接合点与最优步长　·　已证

§02　第 44 行　`prop:mon`

中段以 mark=1/2 给出唯一峰值，最优 β 同时适用于全部正轮数。九行中三列共 27 个八位舍入数均已核准。第 1 节开头更长的最优比率 0.2644064104 为四舍五入值，精确小数以 0.26440641036644899217 开头，原文的省略号需改为近似写法。将有界坐标显式换回论文的 Y，证明它严格递增、连续且右端趋于正无穷。Y=1 给出任意正轮数的唯一最优点。

[`Frame.junction`](../formal/Papers/Junction.lean#L75)　[`Join.radial_increasing`](../formal/Papers/RadialLaw.lean#L45)　[`Join.line_decreasing`](../formal/Papers/JoinLaws.lean#L41)　[`Join.crest`](../formal/Papers/BranchCrest.lean#L39)　[`Join.unique_best`](../formal/Papers/AngleFormula.lean#L57)　[`Outer.strong_opt`](../formal/Papers/OuterOpt.lean#L20)　[`Outer.unit_opt`](../formal/Papers/OuterOpt.lean#L34)　[`Columns.use_opt`](../formal/Papers/JuncoLocate.lean#L39)　[`Columns.quadratic_opt`](../formal/Papers/JuncoQuadratics.lean#L32)　[`Columns.quadratic_bound`](../formal/Papers/JuncoQuadratics.lean#L51)　[`Columns.entire_table`](../formal/Papers/JuncoTable.lean#L279)　[`Best.unique`](../formal/Papers/JuncoResult.lean#L12)　[`Columns.at_two_thirds`](../formal/Papers/JuncoResult.lean#L27)　[`Join.coordinate_strict`](../formal/Papers/KerriaSlope.lean#L36)　[`Join.coordinate_ct`](../formal/Papers/KerriaSlope.lean#L45)　[`Join.coordinate_end`](../formal/Papers/KerriaSlope.lean#L52)　[`Join.coordinate_radial`](../formal/Papers/KerriaSlope.lean#L69)　[`Join.coordinate_straight`](../formal/Papers/KerriaSlope.lean#L77)　[`Join.coordinate_best`](../formal/Papers/KerriaMain.lean#L21)　[`Join.unique_peak`](../formal/Papers/KerriaMain.lean#L34)　[`Join.at_peak`](../formal/Papers/KerriaMain.lean#L39)

<a id="item44"></a>

### 44　包络估计　·　已证

§03　第 23 行　`lem:env`

给出满足目标上界的具体可行点，取下确界得到文中估计。

[`Data.envelope`](../formal/Family/ProxBound.lean#L81)

<a id="item45"></a>

### 45　两个活跃斜率　·　已证

§06　第 16 行　`lem:two`

对非零点的两个支撑面证明距离估计和线段上全部凸组合的 PL 不等式。

[`FanLaw.two`](../formal/Papers/FanData.lean#L19)　[`FanLaw.pair`](../formal/Papers/FanContact.lean#L64)

<a id="item46"></a>

### 46　所有次梯度　·　已证

§06　第 67 行　`prop:all`

包含零点和全部次梯度的全局不等式。

[`FanLaw.all`](../formal/Papers/FanData.lean#L25)

<a id="item47"></a>

### 47　路径加权充分条件　·　已证

§08　第 42 行　`lem:suff`

以合法权重、预算和正则性表达径向与直线分支的充分条件，得到一步上界。

[`Round.upper`](../formal/Papers/ModeRoundResult.lean#L42)　[`Flat.upper`](../formal/Papers/ModeFlatResult.lean#L36)　[`Radial.upper`](../formal/Papers/ModeRadius.lean#L47)　[`Straight.upper`](../formal/Papers/ModeStraight.lean#L46)

<a id="item48"></a>

### 48　全弧 Riccati 证书　·　已证

§10　第 9 行　`lem:low`

在两条开分支构造同一个贯穿整弧的反向解。用八组有理多项式和 145 次闭区间符号检验证明负半弧的下界，在接触点比较导数。换回 y=θ/z 后得到 τ(1)=2/(1+q)、方程 (ric) 和 (tauineq) 全部三式。与高曲率的预算合并，经原稿的两项检查归约得到锐界。

[`Reed.ready`](../formal/Papers/ReedBarrier.lean#L11)　[`Reed.riccati`](../formal/Papers/ReedComparison.lean#L35)　[`Reed.normalize`](../formal/Papers/ReedCertificate.lean#L16)　[`Reed.backward_solution`](../formal/Papers/ReedCertificate.lean#L43)　[`Reed.both_radial`](../formal/Papers/ReedCertificate.lean#L46)　[`Spot.low_signs`](../formal/Papers/ReedSharp.lean#L11)　[`Join.all_checks`](../formal/Papers/ReedSharp.lean#L19)　[`Join.sharp_by_checks`](../formal/Papers/ReedSharp.lean#L26)

<a id="item49"></a>

### 49　高曲率显式权重的多项式符号　·　已证

§11　第 121 行　`lem:poly`

用内核整数检验得到符号与两支的内部条件。

[`Polys.polynomial_signs`](../formal/Papers/SignFinal.lean#L36)　[`Spot.signs`](../formal/Papers/CutoffZone.lean#L30)　[`Bend.radial`](../formal/Papers/ReturnHigh.lean#L32)　[`Bend.line`](../formal/Papers/ReturnHigh.lean#L37)

<a id="item50"></a>

### 50　高曲率两条积分预算　·　已证

§12　第 3 行　`lem:high`

以七个有理系数包络、十四个多项式检验、切线与弦线估计和原函数比较证明相同结论。区间细分程序不参与证明。

[`Bank.integrate`](../formal/Papers/BankIntegral.lean#L14)　[`Bank.line_budget`](../formal/Papers/BankIntegral.lean#L40)　[`Bank.round_budget`](../formal/Papers/BankIntegral.lean#L48)　[`Spot.high_signs`](../formal/Papers/BankSharp.lean#L9)　[`Join.sharp_all`](../formal/Papers/BankSharp.lean#L16)

<a id="item51"></a>

### 51　逆振幅导数与严格改进　·　已证

§13　第 4 行　`prop:der`

两支分别换元求导，接合点不要求可导。整个中间开区间均严格超过两条外段公式。

[`Spot.radial_change`](../formal/Papers/RadialLaw.lean#L23)　[`Spot.straight_change`](../formal/Papers/StraightLaw.lean#L19)　[`Change.derive`](../formal/Papers/BranchInverse.lean#L58)　[`Change.derive_neg`](../formal/Papers/BranchInverse.lean#L64)　[`Join.slopes`](../formal/Papers/AngleSlope.lean#L38)　[`Join.strict_amp`](../formal/Papers/AllOpt.lean#L36)


<a id="paper5"></a>

## 第 5 篇　相对误差

[Lean 入口](../formal/Papers/Paper05.lean)　[本篇 JSON](05.json)

<a id="item52"></a>

### 52　相对误差的精确最坏比率　·　已证

§02　第 5 行　`thm:main`

对任意实步长、非负误差和任意有限步数给出上界。同一个平面函数同时取等。包括移位方程正根的存在唯一性、根的上界及收缩区间。

[`Relative.global_upper`](../formal/Family/XGlobal.lean#L26)　[`Relative.global_sharp`](../formal/Family/XGlobal.lean#L41)　[`Relative.sharp`](../formal/Family/XSharp.lean#L43)　[`Relative.iterate`](../formal/Family/XContract.lean#L44)　[`Relative.stable`](../formal/Papers/LagBound.lean#L29)　[`Relative.joint_hit`](../formal/Papers/LagBound.lean#L38)　[`Relative.step_iff`](../formal/Family/XStep.lean#L18)　[`Relative.invert`](../formal/Family/XRoot.lean#L27)　[`Relative.lag_bound`](../formal/Papers/LagBound.lean#L15)　[`Relative.price_eq`](../formal/Family/XSharp.lean#L68)　[`Relative.negative`](../formal/Family/XBenchmark.lean#L14)　[`Relative.uncontrolled`](../formal/Family/XBenchmark.lean#L22)　[`Relative.small_eq`](../formal/Family/XBenchmark.lean#L29)　[`Relative.sq_amplitude`](../formal/Family/WArc.lean#L62)

<a id="item53"></a>

### 53　一维及二次函数基准与严格间隙　·　已证

§02　第 89 行　`thm:strict`

二次上界在实 Hilbert 空间上处理自伴 Hessian 并允许核空间。基准和严格比较以非负振幅的平方表达，端点以单调多项式的根表达。

[`Quadratic.bound`](../formal/Papers/QuadraticSharp.lean#L42)　[`Quadratic.scalar`](../formal/Papers/QuadraticSharp.lean#L51)　[`Quadratic.extremal`](../formal/Papers/QuadraticSharp.lean#L62)　[`Relative.strong_all`](../formal/Family/XLine.lean#L21)　[`Relative.strict_iff`](../formal/Family/XBenchmark.lean#L56)　[`Relative.boundary_high`](../formal/Family/XBoundary.lean#L46)　[`Relative.boundary_low`](../formal/Family/XBoundary.lean#L72)　[`Relative.bench_left`](../formal/Family/XLine.lean#L14)　[`Relative.benchmark_lower`](../formal/Family/WEnd.lean#L13)　[`Direct.end_poly`](../formal/Papers/DirectEnd.lean#L15)　[`Direct.end_exists`](../formal/Papers/DirectEnd.lean#L37)　[`Direct.stop_iff`](../formal/Papers/DirectEnd.lean#L55)

<a id="item54"></a>

### 54　匹配方程与振幅的双分支公式　·　已证

§03　第 39 行　`thm:direct`

在内部参数和 0≤e<1 下得到终点唯一、两段单调反演、连续性及准确的区间开闭性。

[`Direct.matching`](../formal/Papers/MatchedRange.lean#L53)　[`Direct.step_mono`](../formal/Papers/MatchOrder.lean#L30)　[`Direct.steps_order`](../formal/Papers/DirectSteps.lean#L48)　[`Direct.steps_continuous`](../formal/Papers/MatchedRange.lean#L40)　[`Direct.invert_steps`](../formal/Papers/DirectSteps.lean#L59)　[`Direct.steps_mem`](../formal/Papers/DirectSteps.lean#L44)　[`Direct.first_range`](../formal/Papers/DirectShort.lean#L51)　[`Direct.short_formula`](../formal/Papers/DirectShort.lean#L65)　[`Direct.long_formula`](../formal/Papers/MatchedRange.lean#L60)　[`Direct.stop_spec`](../formal/Papers/DirectEnd.lean#L50)

<a id="item55"></a>

### 55　末端的全局二次下支撑　·　已证

§04　第 4 行　`lem:terminal`

用 Touch 同时固定读数、两处梯度范数、夹角、函数值及末端的全局下支撑。

[`Direct.fit_exists`](../formal/Papers/DirectFit.lean#L25)　[`Fit.model`](../formal/Papers/TransferPattern.lean#L51)　[`Direct.terminal_support`](../formal/Papers/TransferPattern.lean#L62)　[`Relative.energy_evaluation`](../formal/Family/WBox.lean#L35)

<a id="item56"></a>

### 56　唯一最佳步长与一次线搜索　·　已证

§04　第 18 行　`thm:best`

严格最优性覆盖每个正步数，另证内点的匹配条件、凸情形简式、端点及整条直线上严格取极小值的例子。另证匹配终点和角度函数的连续性。第 1 节三行的最优步长、最优比率及 4/3 步长下的比率，全部九个十位小数已通过精确区间证明。

[`Relative.best_exists`](../formal/Family/WBest.lean#L35)　[`Relative.unique_best`](../formal/Family/WBest.lean#L72)　[`Best.every_budget`](../formal/Family/WBest.lean#L77)　[`Relative.best_iff_aligned`](../formal/Family/YLine.lean#L79)　[`Direct.unique_alignment`](../formal/Papers/DirectBest.lean#L36)　[`Direct.best_step`](../formal/Papers/DirectBest.lean#L44)　[`Flat.convex_best`](../formal/Papers/ConvexBest.lean#L61)　[`Relative.edge_best`](../formal/Family/WEnd.lean#L25)　[`Relative.strong_all`](../formal/Family/XLine.lean#L21)　[`Relative.line_saddle`](../formal/Family/YSaddle.lean#L53)　[`Relative.line_upper`](../formal/Family/YSaddle.lean#L47)　[`Decimal.arc`](../formal/Papers/LarchAtan.lean#L37)　[`Decimal.trig`](../formal/Papers/LarchAtan.lean#L58)　[`Roots.continuous_terminal`](../formal/Papers/LarchArc.lean#L41)　[`Roots.continuous_alignment`](../formal/Papers/LarchArc.lean#L52)　[`Roots.check`](../formal/Papers/LarchArc.lean#L24)　[`Roots.optimum`](../formal/Papers/LarchLocator.lean#L23)　[`Roots.fixed`](../formal/Papers/LarchLocator.lean#L37)　[`Decimal.printed_table`](../formal/Papers/LarchResult.lean#L30)　[`TableRow.actual`](../formal/Papers/LarchResult.lean#L37)

<a id="item57"></a>

### 57　给定横向误差的最优代价　·　已证

§04　第 66 行　`prop:angular`

最小代价用 IsLeast 表达。上界允许横向长度不超过给定值，平面轨迹用精确横向长度同时使每个步数取等。

[`Angular.prescribed`](../formal/Papers/AngularMinimax.lean#L75)　[`Angular.bound_ball`](../formal/Papers/AngularCost.lean#L38)　[`Angular.cost_hit`](../formal/Papers/AngularDomain.lean#L20)　[`Angular.exact_direction`](../formal/Papers/AngularDomain.lean#L63)

<a id="item58"></a>

### 58　不可微性与解析类上确界　·　已证

§05　第 16 行　`05:prop:1`

严格间隙内起点梯度 Fréchet 可微排除一步取等。单独处理具有唯一极小点的实解析平面目标在固定步数下的上确界。

[`Saturated.strict_nondiff`](../formal/Papers/ReadEnergy.lean#L62)　[`Return.analytic_sup`](../formal/Papers/NoisyAnalytic.lean#L21)　[`Return.analytic_excluded`](../formal/Papers/NoisyAnalytic.lean#L55)

<a id="item59"></a>

### 59　预定步长列表的取等分类　·　已证

§05　第 37 行　`05:prop:2`

内部参数、共同误差界下的任意有限列表。删除零步后验证三种情形，排除时证明最坏值严格小于乘积。

[`Lists.schedule`](../formal/Papers/ReadingSchedule.lean#L63)　[`Saturated.equality`](../formal/Papers/EnergyEquality.lean#L18)　[`Lists.greatest`](../formal/Papers/ReadingScale.lean#L84)　[`Lists.pull`](../formal/Papers/ReadingList.lean#L64)

<a id="item60"></a>

### 60　线搜索、平局规则及精确判据　·　已证

§06　第 4 行　`thm:search`

定义域可取任何包含全部正步长的实数集合。对唯一和允许平局两种规则证明上确界。对内部非凸参数，N≥2 时唯一搜索达界当且仅当 Ξ≤1。Ξ>1 时只规定第一步取最近者已足以得到严格不等式。用最优标量点构造轨道，显式换回原参数的 Ξ_e，统一给出同时取等、有限步唯一取等及首轮选择最近极小值时的严格损失。

[`Search.search_max`](../formal/Papers/SearchSup.lean#L31)　[`Search.convex`](../formal/Papers/LineConvex.lean#L29)　[`Search.four`](../formal/Papers/SearchFinal.lean#L39)　[`Route.touches`](../formal/Papers/FarChoice.lean#L62)　[`Route.remote`](../formal/Papers/FarChoice.lean#L57)　[`Search.criterion`](../formal/Papers/XiSearch.lean#L29)　[`Search.criterion_finite`](../formal/Papers/XiSearch.lean#L37)　[`Search.chain_strict`](../formal/Papers/XiObstruction.lean#L49)　[`Orbit.Xi_formula`](../formal/Papers/ObliquePrice.lean#L67)　[`Orbit.escape`](../formal/Papers/EscapePrice.lean#L55)　[`Decimal.formula`](../formal/Papers/LarchSearch.lean#L24)　[`Decimal.choices`](../formal/Papers/LarchSearch.lean#L34)　[`ScalePath.coupled`](../formal/Papers/OptimalOrbit.lean#L14)

<a id="item61"></a>

### 61　跨全部参数的统一阈值　·　已证

§07　第 3 行　`thm:cap`

验证 Ξ 的上确界、内部不取到、达到统一保证的充要条件及临界误差严格小数区间。两个多项式符号证书在内核内计算，覆盖 2160 和 1504 个系数位置。

[`Threshold.cap_sup`](../formal/Papers/UniformCap.lean#L15)　[`Threshold.threshold`](../formal/Papers/UniformCap.lean#L47)　[`Threshold.critical_digits`](../formal/Papers/CapRoot.lean#L42)　[`Threshold.critical_unique`](../formal/Papers/CapRoot.lean#L52)　[`Threshold.integral_formula`](../formal/Papers/SearchFinal.lean#L57)　[`Threshold.sufficient`](../formal/Papers/CapSufficient.lean#L43)　[`Threshold.early_sign`](../formal/Papers/CapSigns.lean#L10)　[`Threshold.late_sign`](../formal/Papers/CapSigns.lean#L20)　[`Threshold.checkA`](../formal/Papers/ThresholdBits.lean#L13)　[`Threshold.checkB`](../formal/Papers/ThresholdBits.lean#L12)　[`Threshold.c_lim`](../formal/Papers/MomentLimit.lean#L59)　[`Orbit.Xi_upper`](../formal/Papers/XiUpper.lean#L50)　[`Plot.check`](../formal/Papers/BoxTest.lean#L24)

<a id="item62"></a>

### 62　单次查询的随机与确定性界　·　已证

§08　第 8 行　`thm:call`

分别核验固定查询、确定性自由查询、随机自由查询的维度条件与上确界。两侧增益和固定参数下的阶在相应的可测策略模型中成立。

[`OneQuery.fixed_query`](../formal/Papers/OneValue.lean#L56)　[`OneQuery.deterministic`](../formal/Papers/OneValue.lean#L29)　[`Many.one_sup`](../formal/Papers/UnitLimit.lean#L70)　[`Haar.gains`](../formal/Papers/OneGains.lean#L19)　[`Haar.order`](../formal/Papers/OneGains.lean#L53)　[`Haar.left_gain`](../formal/Papers/GameUpper.lean#L83)　[`Haar.right_gain`](../formal/Papers/BlockHidden.lean#L52)

<a id="item63"></a>

### 63　单位 PL 参数下的多次查询　·　已证

§09　第 7 行　`thm:unit`

正整数维度，覆盖单次精确值、多次乘积下界及两个上界、固定查询次数的维度极限与阶、查询数不少于维度时的恢复和 e≥1 的精确值。

[`Many.one_exact`](../formal/Papers/UnitMinimax.lean#L23)　[`Many.unit_bounds`](../formal/Papers/UnitMinimax.lean#L32)　[`Many.unit_sup`](../formal/Papers/UnitLimit.lean#L51)　[`Many.unit_order`](../formal/Papers/UnitOrder.lean#L52)　[`Many.recovery`](../formal/Papers/CyclicAxes.lean#L71)　[`Many.value_exact`](../formal/Papers/UnitMinimax.lean#L48)　[`Many.integrated`](../formal/Papers/AdaptiveLower.lean#L78)


<a id="paper6"></a>

## 第 6 篇　固定查询预算

[Lean 入口](../formal/Papers/Paper06.lean)　[本篇 JSON](06.json)

<a id="item64"></a>

### 64　任意固定轮数的确定性最优表　·　已证

§02　第 23 行　`dt:det`

对固定 N≥2 及充分小正 p，证明最优增量表在 δ=0 解析且取值 2cᵢcⱼ，矩阵与乘子也解析。中央行约束活跃，拉格朗日函数的一阶 Fréchet 导数为零。通过全局上界和逐次响应的对手，证明确定性自适应值与单表值都为 1−δ²J，含三项展开及 O(p²) 余项。自由首查、零首查、梯度张成限制分别在 2N+2、2N+1、N+1 维取等。独立核准 R059 中 15 张指定表的实际最坏值。下界为同一个函数的实际反馈，上界计入非零驻点残差。15 个原档区间宽度皆为 10⁻⁴⁰，正文七行 17 位截断均获验证。

[`Core.tables`](../formal/Papers/CoreGuarantee.lean#L33)　[`Scale.free`](../formal/Papers/StepWitness.lean#L21)　[`Scale.zero`](../formal/Papers/StepWitness.lean#L24)　[`Scale.span`](../formal/Papers/StepWitness.lean#L27)　[`Steps.deterministic`](../formal/Papers/StepResult.lean#L41)　[`Saddle.triangular`](../formal/Papers/SailTriangle.lean#L56)　[`Selection.strict`](../formal/Papers/SailGlue.lean#L19)　[`Saddle.sector_inverse`](../formal/Papers/SailReversion.lean#L33)　[`Center.inverse`](../formal/Papers/SailLengths.lean#L19)　[`Route.length_sq`](../formal/Papers/SailLimit.lean#L29)　[`Route.cold_price`](../formal/Papers/SailLimit.lean#L34)　[`Solver.extend`](../formal/Papers/SailResult.lean#L17)　[`Saddle.length_solution`](../formal/Papers/SailResult.lean#L45)　[`Route.feasible`](../formal/Papers/WakeTest.lean#L31)　[`Segment.progress`](../formal/Papers/WakeMotion.lean#L34)　[`Route.weak_dual`](../formal/Papers/WakeDual.lean#L61)　[`Route.exact_test`](../formal/Papers/WakeOptimal.lean#L41)　[`Priced.row_test`](../formal/Papers/WakeEvidence.lean#L21)　[`Priced.arbitrary`](../formal/Papers/WakeEvidence.lean#L28)　[`Star.analytic_system`](../formal/Papers/SpireInvert.lean#L53)　[`Star.analytic_solution`](../formal/Papers/SpireSolution.lean#L39)　[`Point.diagonal`](../formal/Papers/SpireEquations.lean#L69)　[`Point.off`](../formal/Papers/SpireEquations.lean#L81)　[`Point.station`](../formal/Papers/SpireEquations.lean#L88)　[`Point.height`](../formal/Papers/SpireEquations.lean#L52)　[`Point.all`](../formal/Papers/SpireIdentity.lean#L22)　[`Point.pay`](../formal/Papers/SpireSpending.lean#L34)　[`Germ.upper`](../formal/Papers/SpireUpper.lean#L45)　[`Germ.bound`](../formal/Papers/SpireUpper.lean#L51)　[`Point.early`](../formal/Papers/LoomEliminate.lean#L59)　[`Point.later`](../formal/Papers/LoomEliminate.lean#L66)　[`Point.increment`](../formal/Papers/LoomTerms.lean#L56)　[`Point.cross`](../formal/Papers/LoomCross.lean#L25)　[`Star.couple`](../formal/Papers/ShoalCouple.lean#L47)　[`Star.differential_eq`](../formal/Papers/ShoalSlope.lean#L23)　[`Couple.defect`](../formal/Papers/ShoalStability.lean#L37)　[`Point.central`](../formal/Papers/LoomCentral.lean#L50)　[`Star.stay`](../formal/Papers/LoomSafety.lean#L18)　[`Star.nearby`](../formal/Papers/CoveMiddle.lean#L19)　[`Star.odd_rows`](../formal/Papers/CoveMiddle.lean#L32)　[`EvenPair.reflection`](../formal/Papers/TwinReverse.lean#L40)　[`EvenPair.fine`](../formal/Papers/TwinMargin.lean#L70)　[`EvenPair.exchange_zero`](../formal/Papers/TwinCancel.lean#L42)　[`EvenPair.mixed`](../formal/Papers/TwinExchange.lean#L23)　[`Couple.earlier`](../formal/Papers/TwinEntries.lean#L65)　[`EvenPair.difference_lim`](../formal/Papers/TwinImpact.lean#L28)　[`Approach.surplus_rate`](../formal/Papers/TwinSurplus.lean#L31)　[`Star.uniform_offset`](../formal/Papers/TwinUniform.lean#L36)　[`Star.neighbor`](../formal/Papers/TwinRows.lean#L13)　[`Star.all_rows`](../formal/Papers/TwinRows.lean#L41)　[`Star.parameters`](../formal/Papers/FleetParameters.lean#L25)　[`Play.attach`](../formal/Papers/KeelAttach.lean#L53)　[`Prefix.finish`](../formal/Papers/KeelEndRead.lean#L48)　[`Outer.done`](../formal/Papers/KeelContinue.lean#L43)　[`Prefix.escape`](../formal/Papers/KeelExit.lean#L32)　[`Play.hard`](../formal/Papers/KeelHard.lean#L34)　[`Play.free`](../formal/Papers/KeelHard.lean#L39)　[`Play.zero_first`](../formal/Papers/KeelHard.lean#L42)　[`Play.in_span`](../formal/Papers/KeelHard.lean#L45)　[`Play.fixed_budget`](../formal/Papers/KeelValue.lean#L30)　[`Play.value_at`](../formal/Papers/KeelValue.lean#L40)　[`AtPoint.normalized_derivative`](../formal/Papers/MastLagrange.lean#L74)　[`Couple.equations`](../formal/Papers/MastOptimal.lean#L33)　[`Couple.optimal_small`](../formal/Papers/MastOptimal.lean#L59)　[`Star.deterministic`](../formal/Papers/MastOptimal.lean#L82)　[`Printed.lowerC2E4`](../formal/Papers/LindenLower.lean#L23)　[`Printed.lowerC3E4`](../formal/Papers/LindenLower.lean#L25)　[`Printed.lowerC4E4`](../formal/Papers/LindenLower.lean#L27)　[`Printed.lowerC5E4`](../formal/Papers/LindenLower.lean#L29)　[`Printed.lowerC6E4`](../formal/Papers/LindenLower.lean#L31)　[`Printed.lowerC8E4`](../formal/Papers/LindenLower.lean#L33)　[`Printed.lowerC10E4`](../formal/Papers/LindenLower.lean#L35)　[`Printed.lowerC12E4`](../formal/Papers/LindenLower.lean#L37)　[`Printed.lowerC16E4`](../formal/Papers/LindenLower.lean#L39)　[`Printed.lowerC20E4`](../formal/Papers/LindenLower.lean#L41)　[`Printed.lowerC2E6`](../formal/Papers/LindenLower.lean#L43)　[`Printed.lowerC3E6`](../formal/Papers/LindenLower.lean#L45)　[`Printed.lowerC5E6`](../formal/Papers/LindenLower.lean#L47)　[`Printed.lowerC8E6`](../formal/Papers/LindenLower.lean#L49)　[`Printed.lowerC2E8`](../formal/Papers/LindenLower.lean#L51)　[`Available.lower`](../formal/Papers/HawthornLower.lean#L41)　[`Available.function`](../formal/Papers/HawthornLower.lean#L20)　[`Available.row`](../formal/Papers/HawthornTrail.lean#L40)　[`Major.positive`](../formal/Papers/HawthornPositive.lean#L14)　[`Run.valid`](../formal/Papers/TrellisCourse.lean#L55)　[`Loop.valid`](../formal/Papers/TrellisAdvance.lean#L17)　[`Guess.bounds`](../formal/Papers/TrellisSolve.lean#L43)　[`Angle.bounds`](../formal/Papers/TrellisTurn.lean#L105)　[`Printed.exactC2E4`](../formal/Papers/HeronTable.lean#L26)　[`Printed.exactC3E4`](../formal/Papers/HeronTable.lean#L29)　[`Printed.exactC4E4`](../formal/Papers/HeronTable.lean#L32)　[`Printed.exactC5E4`](../formal/Papers/HeronTable.lean#L35)　[`Printed.exactC6E4`](../formal/Papers/HeronTable.lean#L38)　[`Printed.exactC8E4`](../formal/Papers/HeronTable.lean#L41)　[`Printed.exactC10E4`](../formal/Papers/HeronTable.lean#L44)　[`Printed.exactC12E4`](../formal/Papers/HeronTable.lean#L47)　[`Printed.exactC16E4`](../formal/Papers/HeronTable.lean#L50)　[`Printed.exactC20E4`](../formal/Papers/HeronTable.lean#L53)　[`Printed.exactC2E6`](../formal/Papers/HeronTable.lean#L56)　[`Printed.exactC3E6`](../formal/Papers/HeronTable.lean#L59)　[`Printed.exactC5E6`](../formal/Papers/HeronTable.lean#L62)　[`Printed.exactC8E6`](../formal/Papers/HeronTable.lean#L65)　[`Printed.exactC2E8`](../formal/Papers/HeronTable.lean#L68)　[`Printed.fixed_table`](../formal/Papers/HeronTable.lean#L71)　[`Dual.identity`](../formal/Papers/LaurelIdentity.lean#L25)　[`Dual.single`](../formal/Papers/LaurelResidual.lean#L46)　[`Dual.assess`](../formal/Papers/LaurelResidual.lean#L37)　[`Accounts.upper`](../formal/Papers/DaisySingle.lean#L44)　[`Accounts.enclose_actual`](../formal/Papers/DaisyWorst.lean#L29)

<a id="item65"></a>

### 65　均匀随机位与多表改进　·　已证

§02　第 31 行　`dt:rand`

对任意固定 N≥2 及充分小正 p，两个固定增量表等概率选择，对所有允许函数给出 detValue(p,N)−c_N p⁴ 的统一上界，c_N>0。多表预算和任意可测策略的随机下界均已证明。对原文 r、m_K、χ_N，给出 0<p≤1/17 下同时适用于所有 K≥1 的显式界。另核准 R060 中 15 对实际 54 位小数表。等概率平均损失不超过各自的 42 位归档上界，相对于 R059 中指定表的最坏值，改进严格大于归档的对应数值。正文七行均已证明。固定参数算例中的比较对象仅为指定表。

[`Fixed.many_tables`](../formal/Papers/FixedResistance.lean#L59)　[`Roof.lower`](../formal/Papers/RoofLower.lean#L42)　[`Roof.lots`](../formal/Papers/RoofTables.lean#L24)　[`Roof.main_rate`](../formal/Papers/RoofSharp.lean#L50)　[`Fair.end_arc`](../formal/Papers/FlintLeg.lean#L11)　[`Fair.gain`](../formal/Papers/FlintGain.lean#L27)　[`Fair.price_window`](../formal/Papers/FlintWindow.lean#L58)　[`Play.sample`](../formal/Papers/FlintSample.lean#L29)　[`Play.displacement`](../formal/Papers/FlintEnergy.lean#L42)　[`Play.obstacle`](../formal/Papers/FlintTest.lean#L20)　[`Duo.before`](../formal/Papers/FlintSupport.lean#L20)　[`Duo.after`](../formal/Papers/FlintSupport.lean#L60)　[`Duo.split_dot`](../formal/Papers/FlintSolve.lean#L44)　[`Duo.two_sides`](../formal/Papers/FlintCross.lean#L42)　[`Duo.change_bill`](../formal/Papers/FlintRow.lean#L59)　[`Duo.receipts`](../formal/Papers/FlintAccount.lean#L40)　[`Fair.profit`](../formal/Papers/FlintProfit.lean#L17)　[`Fair.win_scaled`](../formal/Papers/FlintProfit.lean#L27)　[`Fair.mixture`](../formal/Papers/FlintMixture.lean#L19)　[`Fair.fair_bit`](../formal/Papers/FlintResult.lean#L15)　[`Printed.fairC2E4`](../formal/Papers/OrioleC2E4.lean#L31)　[`Printed.fairC3E4`](../formal/Papers/OrioleC3E4.lean#L33)　[`Printed.fairC4E4`](../formal/Papers/OrioleC4E4.lean#L35)　[`Printed.fairC5E4`](../formal/Papers/OrioleC5E4.lean#L37)　[`Printed.fairC6E4`](../formal/Papers/OrioleC6E4.lean#L39)　[`Printed.fairC8E4`](../formal/Papers/OrioleC8E4.lean#L43)　[`Printed.fairC10E4`](../formal/Papers/OrioleC10E4.lean#L47)　[`Printed.fairC12E4`](../formal/Papers/OrioleC12E4.lean#L51)　[`Printed.fairC16E4`](../formal/Papers/OrioleC16E4.lean#L59)　[`Printed.fairC20E4`](../formal/Papers/OrioleC20E4.lean#L67)　[`Printed.fairC2E6`](../formal/Papers/OrioleC2E6.lean#L31)　[`Printed.fairC3E6`](../formal/Papers/OrioleC3E6.lean#L33)　[`Printed.fairC5E6`](../formal/Papers/OrioleC5E6.lean#L37)　[`Printed.fairC8E6`](../formal/Papers/OrioleC8E6.lean#L43)　[`Printed.fairC2E8`](../formal/Papers/OrioleC2E8.lean#L31)　[`Printed.fair_table`](../formal/Papers/OrioleTable.lean#L25)　[`Pair.bound`](../formal/Papers/LichenDet.lean#L26)　[`Pair.extract`](../formal/Papers/LichenPair.lean#L12)　[`Stage.estimate`](../formal/Papers/LichenForce.lean#L28)　[`Duel.budget`](../formal/Papers/AlderBudget.lean#L42)　[`Duel.cancel`](../formal/Papers/CherryCancel.lean#L27)　[`Duel.gain`](../formal/Papers/CherryProfit.lean#L23)　[`Twin.fair`](../formal/Papers/CherryProfit.lean#L49)　[`Twin.transport`](../formal/Papers/CherryRounded.lean#L44)　[`Authorized.total`](../formal/Papers/CherryNet.lean#L38)　[`Part.start`](../formal/Papers/TopazStart.lean#L31)　[`Verify.certify`](../formal/Papers/TopazPrepare.lean#L19)　[`Tables.exponent`](../formal/Papers/BasilLots.lean#L21)　[`Tables.size`](../formal/Papers/BasilLots.lean#L32)　[`Tables.uniform`](../formal/Papers/BasilLots.lean#L35)

<a id="item66"></a>

### 66　固定表的转移估计　·　已证

§02　第 608 行　`dt:transfer`

三角消元所用内积上界含显式误差项，并用于后续传播与收缩。

[`Trial.transfer`](../formal/Papers/FixedTrial.lean#L80)　[`Scene.propagate`](../formal/Papers/FixedList.lean#L64)　[`Scene.collapse`](../formal/Papers/FixedCollapse.lean#L77)

<a id="item67"></a>

### 67　两次精确查询的随机最优值展开　·　已证

§03　第 10 行　`ra:main`

已证不限种子数的可测随机博弈值展开至 p^(5/3)，余项 O(p²)。按原文两原子加均匀区间的策略，证明实际连续损失和任意正数目中点的上界。对 0<p≤10⁻⁶，连续采样和 ⌈1/t⌉ 个中点具有同一渐近系数与余项上界。已换回一般 L、μ、起点及最小值，零初始差距时直接返回。下界将扰动与 p/(1−p) 分离，利用严格余量和维数上确界传到全博弈。第 3 节表格的六行 18 个数值界、6 个中点数、d_* 与第三项系数的 20 位区间、p=10⁻⁹ 示例的 3 个概率及 3 个距离均核准。

[`Shield.full_lower`](../formal/Papers/WashSandwich.lean#L24)　[`Shield.main_rate`](../formal/Papers/WashSharp.lean#L25)　[`Roof.two`](../formal/Papers/RoofBridge.lean#L63)　[`Valid.game`](../formal/Papers/NerineGame.lean#L42)　[`Valid.finite_game`](../formal/Papers/NerineGame.lean#L38)　[`Valid.midpoints`](../formal/Papers/NerineGame.lean#L48)　[`Valid.uniform`](../formal/Papers/NerineGame.lean#L53)　[`Valid.risks`](../formal/Papers/NerineGame.lean#L26)　[`Sample.retention`](../formal/Papers/NerineMesh.lean#L39)　[`Interval.convergence`](../formal/Papers/NerineRiemann.lean#L49)　[`Interval.combine`](../formal/Papers/NerineSquare.lean#L39)　[`Table.upper_table`](../formal/Papers/OrchidTable.lean#L20)　[`Table.star`](../formal/Papers/OrchidStar.lean#L11)　[`Table.distances`](../formal/Papers/OrchidExample.lean#L11)　[`Table.parameters`](../formal/Papers/OrchidIdentity.lean#L17)　[`Table.increment`](../formal/Papers/OrchidIdentity.lean#L12)　[`Certified.uniform`](../formal/Papers/OrchidReport.lean#L38)　[`Table.rescale`](../formal/Papers/OrchidScale.lean#L39)　[`Check.lower_table`](../formal/Papers/SaffronTable.lean#L18)　[`Input.value`](../formal/Papers/SaffronValue.lean#L27)　[`Checked.game`](../formal/Papers/SaffronValue.lean#L14)　[`Checked.eventual`](../formal/Papers/SaffronSteady.lean#L34)　[`Pass.permit`](../formal/Papers/SaffronTest.lean#L41)　[`Haven.universal`](../formal/Papers/PollenLarge.lean#L43)　[`Haven.integrated`](../formal/Papers/PollenSeeds.lean#L15)　[`Haven.match_condition`](../formal/Papers/PollenMatch.lean#L34)　[`Haven.first_exact`](../formal/Papers/PalmFirst.lean#L47)　[`Site.legal`](../formal/Papers/PalmHigh.lean#L56)　[`Uniform.span`](../formal/Papers/BasilSpan.lean#L10)　[`Uniform.convert_costs`](../formal/Papers/BasilBudget.lean#L25)　[`Uniform.size`](../formal/Papers/BasilRange.lean#L16)　[`Uniform.at_parameter`](../formal/Papers/BasilResult.lean#L33)　[`Uniform.accurate`](../formal/Papers/BasilResult.lean#L22)　[`Uniform.seed_rate`](../formal/Papers/BasilResult.lean#L48)　[`Uniform.seeds`](../formal/Papers/BasilResult.lean#L41)　[`Given.test`](../formal/Papers/BasilOrigin.lean#L55)　[`Given.branch`](../formal/Papers/BasilRun.lean#L40)　[`Given.actual`](../formal/Papers/BasilPhysical.lean#L26)

<a id="item68"></a>

### 68　线段上两个支撑余量的联合估计　·　已证

§03　第 273 行　`ra:slack`

覆盖收集到的整段接触数据。

[`Contact.linear_cost`](../formal/Papers/TrailArcSlack.lean#L25)　[`Contact.quadratic_cost`](../formal/Papers/TrailArcSlack.lean#L33)　[`Contact.slack`](../formal/Papers/TrailArcSlack.lean#L52)

<a id="item69"></a>

### 69　两种与三种种子的分离　·　已证

§03　第 430 行　`ra:three`

两种和三种种子的精确第三项系数不同，并给出九维和全维度上确界下的小参数显式差距。

[`Shield.bi_sharp`](../formal/Papers/WashSharp.lean#L22)　[`Shield.tri_sharp`](../formal/Papers/WashSharp.lean#L19)　[`Trails.ratio`](../formal/Papers/TrailRatio.lean#L18)　[`Trails.decimals`](../formal/Papers/TrailDecimals.lean#L6)　[`Shield.finite_gaps`](../formal/Papers/WashSharp.lean#L40)　[`Trails.separation`](../formal/Papers/TrailGaps.lean#L43)　[`Trails.separation_fine`](../formal/Papers/TrailGaps.lean#L51)

<a id="item70"></a>

### 70　变噪声联合渐近展开与极限模型　·　已证

§04　第 29 行　`theorem`

已证未缩放与缩放问题同值、取到最大值、有限松弛单调收敛，以及 H 严格递增、凹、连续、双边线性界、无穷远斜率极限和初始取等区间。对原始有理系数曲线完整验证全区间不等式，并用两组整数价格作反向估计。Lean 已证 16.4286686389<c*<16.4286763941 和 29.02763561<ℒ<29.02763987，含原稿的 𝒞、ℬ、H(1) 与 H(10) 小数界。原始含噪博弈的联合上界已无条件证明。定义 V 为维度上确界，允许随机首查、可测树策略和带历史的误差。对任意正 q，联合趋近时 V−benchmark≤q(p^(5/3)+pε)，无须固定两参数的相对速度。下界中，四维直线障碍到无限制可测博弈的旋转推广、有限弯折点的全区间切线余量、普通与弯折位置的平均读数界均已证明。四维支撑面、极小分布和轨迹都已从可行解构造。通过完整的含噪随机博弈得到了匹配下界及 V=1−Kp+p^(5/3)H(ε/p^(2/3))+o(p^(5/3)+pε) 的联合展开。可计算性采用有限单纯形和带严格余量的证书。上下界判定都归结为紧集上的有理区间检查。compute 是按正有理容差求值的可执行算法，已证明搜索终止，effective 对每个给定非负实数的有理近似过程给出 H 的同类近似过程。穷举不是复杂度保证。

[`Noise.exact_model`](../formal/Papers/NoiseDecode.lean#L61)　[`Noise.model`](../formal/Papers/NoiseThreshold.lean#L51)　[`Valid.geocost`](../formal/Papers/NoiseBend.lean#L76)　[`Noise.constants`](../formal/Papers/NoiseExact.lean#L13)　[`Noise.threshold_bounds`](../formal/Papers/NoiseThreshold.lean#L44)　[`Noise.slope_lo`](../formal/Papers/NoiseFloor.lean#L60)　[`Noise.slope_hi`](../formal/Papers/NoiseSlope.lean#L9)　[`Noise.extend_long`](../formal/Papers/NoiseExtend.lean#L33)　[`Noise.tail_bound`](../formal/Papers/NoiseLimit.lean#L46)　[`Noise.original_max`](../formal/Papers/NoiseAttain.lean#L51)　[`Noise.finite_limit`](../formal/Papers/NoiseAttain.lean#L60)　[`Noise.upper_mono`](../formal/Papers/NoiseUniform.lean#L62)　[`Best.forced_radius`](../formal/Papers/NoiseRadius.lean#L30)　[`Best.one_price`](../formal/Papers/NoiseOnePrice.lean#L19)　[`Noise.threshold_improved`](../formal/Papers/NoiseCertified.lean#L14)　[`Noise.slope_improved`](../formal/Papers/NoiseCertified.lean#L19)　[`Rule.chord_identity`](../formal/Papers/StampHook.lean#L41)　[`C067.good`](../formal/Papers/StampGood067.lean#L19)　[`C094.good`](../formal/Papers/StampGood094.lean#L13)　[`C067.lower_slope`](../formal/Papers/StampWall067.lean#L28)　[`C094.lower_threshold`](../formal/Papers/StampWall094.lean#L59)　[`Book.pay`](../formal/Papers/MintStack.lean#L55)　[`Game067.charge`](../formal/Papers/MintBank067.lean#L9)　[`Game094.charge`](../formal/Papers/MintBank094.lean#L9)　[`Price.upper_slope`](../formal/Papers/MintResult.lean#L24)　[`Price.upper_threshold`](../formal/Papers/MintResult.lean#L35)　[`Price.tight_initial`](../formal/Papers/MintResult.lean#L39)　[`Price.tight_slope`](../formal/Papers/MintResult.lean#L43)　[`Price.values`](../formal/Papers/MintDecimals.lean#L8)　[`OracleGame.exact_lower`](../formal/Papers/DuneValue.lean#L65)　[`OracleGame.resists`](../formal/Papers/DuneSeparate.lean#L10)　[`OracleGame.resistance`](../formal/Papers/DuneAll.lean#L20)　[`OracleGame.represented`](../formal/Papers/DuneWorld.lean#L36)　[`OracleGame.window`](../formal/Papers/DuneSlide.lean#L20)　[`Batch.drop_tilt`](../formal/Papers/RillDrop.lean#L13)　[`Batch.full_range`](../formal/Papers/RillMinimum.lean#L51)　[`Beam.feasible`](../formal/Papers/RillProgram.lean#L70)　[`Batch.bounded_noise`](../formal/Papers/RillUpper.lean#L13)　[`Batch.large_noise`](../formal/Papers/RillUpper.lean#L45)　[`Micro.uniform_upper`](../formal/Papers/RillEscape.lean#L86)　[`OracleGame.noisy_upper`](../formal/Papers/DuneResult.lean#L31)　[`Guard.lower`](../formal/Papers/ShaleResult.lean#L24)　[`Chain.connect`](../formal/Papers/CragConnect.lean#L65)　[`Origin.linked`](../formal/Papers/CragChain.lean#L14)　[`Ladder.small_deck`](../formal/Papers/CragList.lean#L46)　[`Ordinary.success`](../formal/Papers/CragBefore.lean#L38)　[`AtBend.bracket`](../formal/Papers/CragBracket.lean#L27)　[`AtBend.success`](../formal/Papers/CragBracket.lean#L56)　[`Sample.uniform`](../formal/Papers/FlumeLimit.lean#L25)　[`Deck.angular`](../formal/Papers/FlumePad.lean#L56)　[`Deck.run`](../formal/Papers/CairnWall.lean#L25)　[`Aim.readings`](../formal/Papers/CairnReadings.lean#L45)　[`Speed.realize`](../formal/Papers/CairnTravel.lean#L46)　[`Aim.direct`](../formal/Papers/CairnFlat.lean#L12)　[`Aim.local_instance`](../formal/Papers/CairnGuard.lean#L24)　[`Aim.guaranteed`](../formal/Papers/CairnGuard.lean#L51)　[`Aim.very_noisy`](../formal/Papers/CairnGuard.lean#L62)　[`Aim.payoff`](../formal/Papers/CairnExpansion.lean#L45)　[`Deck.finite_gain`](../formal/Papers/CairnProfit.lean#L11)　[`Deck.distant_gain`](../formal/Papers/CairnProfit.lean#L50)　[`OracleGame.correction_eq`](../formal/Papers/ValeSeed.lean#L24)　[`OracleGame.negligible`](../formal/Papers/ValeExact.lean#L26)　[`OracleGame.large`](../formal/Papers/ValeLarge.lean#L33)　[`OracleGame.noisy_lower`](../formal/Papers/ValeLower.lean#L36)　[`OracleGame.joint`](../formal/Papers/ValeJoint.lean#L12)　[`Stationary.exists_dual`](../formal/Papers/GladeDual.lean#L15)　[`Witness.works`](../formal/Papers/GladeBuild.lean#L45)　[`Sound.lower`](../formal/Papers/GladeBuild.lean#L62)　[`Compute.dense`](../formal/Papers/GladeDense.lean#L37)　[`Test.complete`](../formal/Papers/BerylSweep.lean#L46)　[`Probe.below_iff`](../formal/Papers/BerylOffer.lean#L18)　[`Outer.above_iff`](../formal/Papers/BerylAbove.lean#L32)　[`Compute.termination`](../formal/Papers/BerylSearch.lean#L15)　[`Compute.enclosure`](../formal/Papers/BerylSearch.lean#L40)　[`Compute.effective`](../formal/Papers/BerylResult.lean#L17)　[`Compute.all_precisions`](../formal/Papers/BerylResult.lean#L42)

<a id="item71"></a>

### 71　与两次确定性精确查询的临界比较　·　已证

§04　第 49 行　`compare`

由确定性值展开和沿噪声路径的联合渐近式推得比较极限 2m−bℒ，含 b=0。临界比值 0.95511823049<2m/ℒ<0.95511837037 已在 Lean 中证明。现在对论文的含噪随机博弈 V 无条件成立，同时给出低于和高于临界比值时的严格比较。

[`Noise.deterministic_limit`](../formal/Papers/NoiseDet.lean#L39)　[`Noise.scale_limit`](../formal/Papers/NoiseRatio.lean#L10)　[`Noise.noisy_limit`](../formal/Papers/NoiseCompare.lean#L38)　[`Noise.compare`](../formal/Papers/NoiseCompare.lean#L55)　[`Noise.comparison_bounds`](../formal/Papers/NoiseCertified.lean#L29)　[`Price.tight_critical`](../formal/Papers/MintResult.lean#L47)　[`OracleGame.along`](../formal/Papers/ValeJoint.lean#L24)　[`OracleGame.threshold`](../formal/Papers/ValeJoint.lean#L30)　[`OracleGame.separation`](../formal/Papers/ValeJoint.lean#L43)

<a id="item72"></a>

### 72　带噪声两次查询的增长控制　·　已证

§04　第 246 行　`growth`

从引理所设共同函数、读数与输出子空间下界出发，在原始观测上选择支撑，推出粗尺度到 χ 的回代估计。固定普通指标及有界弯折参数使用同一显式常数，两个向量为 O(√χ)，五个指定投影为 O(χ)。联合定理的证明另行处理从原始随机博弈提取共同函数。

[`Growth.output_support`](../formal/Papers/GustPlane.lean#L19)　[`Minor.test`](../formal/Papers/GustWall.lean#L16)　[`Growth.tel`](../formal/Papers/GustLedger.lean#L69)　[`Perturbed.gram`](../formal/Papers/GustProbe.lean#L77)　[`Shared.close_scale`](../formal/Papers/GustTight.lean#L73)　[`Shared.control`](../formal/Papers/GustUniform.lean#L24)　[`Scenario.shared`](../formal/Papers/GustScenario.lean#L37)　[`Scenario.uniform`](../formal/Papers/GustResult.lean#L20)　[`Growth.shared_growth`](../formal/Papers/GustResult.lean#L36)

<a id="item73"></a>

### 73　最小化分布的平均不等式　·　已证

§04　第 450 行　`average`

对任意满足准备条件的标签族、每个正误差阈值，先选足够大的截断，再选有限的有理网格。其后每个加密网格、所有 z≥0 和所有最小化概率律同时满足加权比较。另从极限模型的可行点构造满足条件的星点、严格扰动及两段连接。

[`Mean.expose`](../formal/Papers/MeanExpose.lean#L73)　[`Prepared.telescope`](../formal/Papers/MeanTail.lean#L20)　[`Prepared.finite_slab`](../formal/Papers/MeanSlab.lean#L44)　[`Prepared.beyond`](../formal/Papers/MeanLimit.lean#L27)　[`Prepared.average`](../formal/Papers/MeanLimit.lean#L58)　[`Mean.distributions`](../formal/Papers/MeanLaw.lean#L50)　[`Raw.prepare`](../formal/Papers/MeanRegular.lean#L13)　[`Adjusted.prepare`](../formal/Papers/MeanPrepared.lean#L61)　[`Mean.fixed_mean`](../formal/Papers/MeanAverage.lean#L26)　[`Mean.average_at_maximum`](../formal/Papers/MeanAverage.lean#L40)

<a id="item74"></a>

### 74　两枚公平随机位的有限参数分离　·　已证

§04　第 828 行　`finite`

当 0<p≤1/1000001，精确与受扰动的 3:1 混合分别取得 3p√p 与 2p√p 的比较余量。下界维数条件为首点张成维数加五。七位小数实例也已直接证明。取 p=1/1000001，对系数舍入、每次读数相对误差至多 10⁻⁷ 和 3 比 1 分支，期望损失严格小于 0.999988352186517847662，相应维数条件下的确定性最坏损失严格大于 0.999988354802604757112。

[`Range.lower`](../formal/Family/RStrict.lean#L92)　[`Range.upper`](../formal/Family/RStrict.lean#L87)　[`Range.robust`](../formal/Family/RRobust.lean#L46)　[`Range.robust_lower`](../formal/Family/RRobust.lean#L64)　[`Coin.separation`](../formal/Family/RStrict.lean#L105)　[`Coin.robust_separation`](../formal/Family/RRobust.lean#L76)　[`SevenPlace.digits`](../formal/Papers/MallowPolicy.lean#L26)　[`SevenPlace.included`](../formal/Papers/MallowResult.lean#L20)　[`SevenPlace.upper`](../formal/Papers/MallowResult.lean#L30)　[`SevenPlace.deterministic_lower`](../formal/Papers/MallowResult.lean#L39)　[`SevenPlace.gap`](../formal/Papers/MallowResult.lean#L46)
