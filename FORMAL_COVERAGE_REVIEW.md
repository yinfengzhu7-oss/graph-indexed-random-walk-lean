# 文稿证明的形式化覆盖

本报告对应独立新建的 Lean 4 项目，仅使用指定 PDF 和通用 mathlib。本发布包包含完整证明源码和可移植的复现配置。

**三个主目标已在 `GIRW/Main.lean` 获得无条件证明。** 中间条件式组合引理，在最终入口处均由实际图模型的定理实例化。构建、公理审计和源码版本以 `verification/verification.json` 及相邻日志为准。

| 文稿位置 | 形式化文件及关键接口 | 覆盖 |
|---|---|---|
| §1：模型、根、期望 | `HeightBasics`、`GraphModel`、`RangeTransport` | 整数值约束、有限性、适用域内非空性、真实 max−min、均匀期望及换根。 |
| Lemma 2.1 | `ZeroContraction`、`ZeroConditioning` | 实际零边图、连通分量商图、连通与二分性、完整样本纤维双射、保范围、条件均匀、零集权重下的期望恒等式。 |
| Lemma 2.2 | `Decimation`、`DecimationMarginal`、`CycleRankSurplus` | 真实公共邻点图；半高度为 lazy；每个限制函数可延拓；纤维基数精确为 `2^t`；实际推前概率和归一化。 |
| Proposition 2.3，(2.3)–(2.4) | `DecimationExpectation.standardExpectation_decimation` | 逐点范围恒等式接到真实均值；两侧无需独立；完整零集条件均值接到商图标准模型。 |
| Lemma 2.4 | `CommonNeighbourReflection`、`StandardContraction`、`DecimationForest` | 真实反射注入、单边等高概率 ≥1/2、部分识别纤维、森林事件下界及实际边缘分布解释。 |
| Lemma 3.1 | `FiniteComparison`、`GraphicRank` | 有限生成函数展开、均值盈余、真实生成树与图秩、端点；森林概率输入在两个实际应用中均已证明。 |
| Lemma 3.2 | `PathWalk`、`PathCounting`、`PathRange`、`PathEnvelope` | 路径标准样本与 ±1 步长双射、反射计数、真实 range 递推、`standard_path_expectation_eq_b`、余弦矩、积分包络与奇偶误差。 |
| Proposition 3.3 | `PathEnvelope.finite_forest_path_comparison` | 对真实连续积分证明正核比较，保留零点原子，得到完整误差式。 |
| Lemmas 3.4、5.4 | `PathEnvelopeBounds` | 实际积分换元与矩估计、Gamma 比率及递推、全部小维数、所有 d≥2 的两种严格误差界。 |
| Lemma 4.1 | `FourierBoundary.constant_boundary_maximizes` | 全部边权 λ≥2、每个分量有边界点的真实整数扩张权重比较；有限 Gram 正定性、子群 Cauchy–Schwarz、整数与有限循环群连接。 |
| Lemma 4.2 | `FixedForestExtension.fixed_forest_extension` | 预先固定的真实森林、边数、对所有零边子图成立的真实秩下界。 |
| Proposition 4.3 | `CycleGraphRank`、`CycleSelection`、`ActualCycleSurplus`、`CycleMarginalProbability`、`CycleEventPredicates`、`DecimationReroot`、`EvenCycleSurplus` | 真实圈选择、奇偶性、圈图秩、`2^t` 边权分解、λ≥2、偶圈两个事件的双射及权重比、换根、固定森林转移；`cyclic_actual_rank_surplus` 无概率或秩假设外露。 |
| Proposition 4.4 | `TreeIncrements`、`TreeProductMean`、`TreeDecimation`、`DecimationForest`、`Main.singleClassComponentBound` | 真实树增量双射、乘积权重比较；有圈分支严格积分比较；包括单顶点及 d=0、1。 |
| (4.14)–(4.15) | `BinomialBalancing` | 实际二项均值的凹性、两类规模平衡与路径精确恒等式，接到实际 `b`。 |
| Theorem 1.1 | `BHMInduction`、`Main.bhm_general`、`Main.bhm_verified` | 任意有限顶点类型及根上的强归纳；商图满足全部假设且严格变小；单点基例；精确原 BHM 目标闭合。 |
| Lemma 5.2 | `HeightBasics`、`ProbabilityBounds`、`ZeroContraction`、`LazyForestRank` | 输入相关交换对合与注入、真实高度纤维对数凹、单边 ≥1/3、部分收缩及全部森林事件下界。 |
| Lemma 5.3 | `LeafTreeDeficit`、`PartialZeroProbability`、`TwoConnectedRankSurplus`、`VertexSeparation`、`GeneralRankSurplus` | 真实生成树族、部分零集概率 ≥4/7、二连通情形；割点样本乘积、秩相加、圈保留、强归纳；一般含圈图的实际 Δ≥2/(7d)。 |
| (5.2)、Proposition 5.1 | `LazyPath`、`LazyPathMean`、`LazyForestRank`、`TreeComponentMean`、`TreeLNR` | 真实 lazy 路径步长双射、删除零步保 range、精确 Binomial(2/3) 混合；组件数比较；等号当且仅当树；此结果独立于 BHM。 |
| Proposition 5.5、Corollary 1.2 | `LNR`、`TreeLNR`、`Main.lnr_verified`、`Main.lnr_strict_verified` | 每个实际商图上调用已证明 BHM，得到一般 LNR 及含圈严格性；最终三个主目标均不带待证输入。 |

**真实对象对应。** `graphicRank` 是顶点基数减真实零图连通分量数；`b` 已证明等于标准路径真实均值；`decimationMass` 来自原 standard 样本纤维计数，总质量为 1；forestMoment 在应用中对应真实零边事件；商图由实际 ConnectedComponent 构造。所有最终使用的均值分母在相应有限、连通、二分假设下非零。

**等价路线。** 形式化验证全文数学证明链，不逐句照搬排版。四处主要变化：

1. Lemma 4.1 用显式 Gram／自相关分解替代 Fourier 展开的写法，再用 Cauchy–Schwarz 得到同一边界比较；整数提升仍完整证明。
2. 积分误差用光滑 arcsin 代换与实际余弦矩控制，避免直接处理奇异 Beta 端点；Gamma 常数联系仍完整证明。
3. 一般 lazy 图秩盈余用割点强归纳代替一次性 block-tree 叙述；样本乘积、秩与维数可加从真实图证明。
4. 平衡点路径恒等式从真实二项律与余弦矩推出；单独证明 `b` 等于实际路径期望，未留下随机游走对应假设。

上述变化没有增加输入假设、减弱结论或引入新公理。文献历史、优先权及原稿未证明的分布随机支配不属于本次验证范围。

**检查方式。** `Audit.lean` 审计所有项目声明的传递公理依赖，并检查三个无条件证明的原目标类型。允许的基础公理仅为 `propext`、`Classical.choice`、`Quot.sound`。`verify.py` 检查全部模块均导入并记录源码哈希；编译失败、非法公理、遗漏模块或验证中源码变化都会使验证失败。发布包的运行结果见 `verification/`；证明源码与独立验证项目逐字节一致，见 `provenance.json`。
