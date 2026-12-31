# Lean 证明与双语笔记

[English](README.md) · **简体中文** · [证明清单](proofs.json) · [最新进展](#最新进展) · [研究进展](#新增的本地证明与研究进展) · [复编 Lean](#复编-lean)

归档收录 91 个条目，其中 9 项由平台以 EthyleneC2H4 名义发布。每项附 Lean 源码和 AMS 格式的中英文 LaTeX 与 PDF。进展说明区分平台核验、公开采用、本地复编和外部计算。

## 最新进展

工作台快照为北京时间 2026 年 12 月 30 日 00:57。新增三个通过平台内核、收录为备选证明的题目，以及一个 13 至 16 态参考轨迹的精确界。详细说明与复编输入均在各命题目录。 [相邻素数网格](NeighborPrimeGridCriterion/) · [整数成本最终周期](IntegerCostEventualPeriod/) · [最优射线统一起点](OptimalRayThreshold/) · [参考轨迹上限](TmGoldbachReferenceTraceLimits/)

- BKLNW 表 8 的后 49 行和首行高端已接入上游 Main。首行余段归约为 224000001 个自然数端点条件。 [表 8 更新](BklnwTable8RowBounds/) · [Main 接合包](BklnwTable8RowBounds/checkpoints/main-link/)
- BMOR 覆盖界的已接合尾段始于 $6.4\cdot10^{11}$，$1.7\cdot10^{12}$ 起用更紧常数。小模数尾段和变宽去平滑已接入同一套上游依赖。李–刘短除数的已接合范围始于 $10^{30}$。 [覆盖界](BmorThm11PsiBlanket/) · [小模数](BmorPsiPerQSmall/) · [变宽去平滑](BmorVariableWidthSmoothing/) · [短除数](LiLiuRampFloor/)
- Büthe 表 1 的外部核验覆盖 17 行，至 $8\cdot10^{14}$。独立商值核验有 32 个检查点和 34 个极值见证。首百万平方根估计的拆题提案已进入上游题库。 [Büthe 表](ButheTable1RowBounds/) · [独立商值核算](WeightedLegendrePrimeCounts/) · [首百万证书](BmorThm19PsiSqrt/)
- 本地两步循环证明的说明已补上平台采用的独立 17 态真停机构造与参考轨迹结果。 [17 态两步循环](TmGoldbach17BlankSearch/)

## 按核验状态阅读

每一项都保留原有核验记录。先读对应的 PDF，再打开 Lean 文件与来源记录核对命题。

**示例**　[局部素数赋值压缩](LocalValuationCompression/) · [Lean](LocalValuationCompression/lean/Conjectures/LonelyRunner/LocalValuationCompression.lean) · [English PDF](LocalValuationCompression/proof.pdf) · [中文 PDF](LocalValuationCompression/proof.en.pdf)

<details>
<summary>本人获平台发布 (9)</summary>

**[局部素数赋值压缩](LocalValuationCompression/)**  
[Lean](LocalValuationCompression/lean/Conjectures/LonelyRunner/LocalValuationCompression.lean) · [English PDF](LocalValuationCompression/proof.pdf) · [EN TeX](LocalValuationCompression/latex/main.tex) · [中文 PDF](LocalValuationCompression/proof.en.pdf) · [中文 TeX](LocalValuationCompression/latex/main.en.tex)  
本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/42278d7b1679a331086400009b6b7d0f39e29c1c)

**[指定边界的分支证书](PinnedFaceBranchCertificate/)**  
[Lean](PinnedFaceBranchCertificate/lean/Conjectures/LonelyRunner/PinnedFaceBranchCertificate.lean) · [English PDF](PinnedFaceBranchCertificate/proof.pdf) · [EN TeX](PinnedFaceBranchCertificate/latex/main.tex) · [中文 PDF](PinnedFaceBranchCertificate/proof.en.pdf) · [中文 TeX](PinnedFaceBranchCertificate/latex/main.en.tex)  
本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/86432d5b7057ce23683fa112d8c9314f71b8c4e9)

**[齐次整除系统的有限归约](HomogeneousDivisibilityReduction/)**  
[Lean](HomogeneousDivisibilityReduction/lean/Conjectures/LonelyRunner/HomogeneousDivisibilityReduction.lean) · [English PDF](HomogeneousDivisibilityReduction/proof.pdf) · [EN TeX](HomogeneousDivisibilityReduction/latex/main.tex) · [中文 PDF](HomogeneousDivisibilityReduction/proof.en.pdf) · [中文 TeX](HomogeneousDivisibilityReduction/latex/main.en.tex)  
本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/40abcdf02a79903f0c8803cbcb67f08438d2bec5)

**[Erdős #1191 的加权短差证书](E1191WeightedShortLagPrefixCertificate/)**  
[Lean](E1191WeightedShortLagPrefixCertificate/lean/Conjectures/Erdos/E1191WeightedShortLagPrefixCertificate.lean) · [English PDF](E1191WeightedShortLagPrefixCertificate/proof.pdf) · [EN TeX](E1191WeightedShortLagPrefixCertificate/latex/main.tex) · [中文 PDF](E1191WeightedShortLagPrefixCertificate/proof.en.pdf) · [中文 TeX](E1191WeightedShortLagPrefixCertificate/latex/main.en.tex)  
本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3f5a99b61b559e661d4aadf54bf96bbf4de151e9)

**[从实截止行离差到三连光滑数密度](SmoothTriplesRealRowsToTripleLimit/)**<br>
[Lean](SmoothTriplesRealRowsToTripleLimit/lean/Conjectures/Erdos/SmoothTriplesRealRowsToTripleLimit.lean) · [中文 PDF](SmoothTriplesRealRowsToTripleLimit/proof.pdf) · [中文 TeX](SmoothTriplesRealRowsToTripleLimit/latex/main.tex) · [English PDF](SmoothTriplesRealRowsToTripleLimit/proof.en.pdf) · [EN TeX](SmoothTriplesRealRowsToTripleLimit/latex/main.en.tex)<br>
G012 · 本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e28ee451393065708c4ae5ab505a65887f5d7831) · [题面](https://www.goldbach.tech/api/v1/tasks/L-erdos-smooth-triples-real-rows-to-triple-limit)

**[三组调和族全覆盖的超量测度界](ThreeHarmonicGroupsExcessMeasure/)**<br>
[Lean](ThreeHarmonicGroupsExcessMeasure/lean/Conjectures/LonelyRunner/ThreeHarmonicGroupsExcessMeasure.lean) · [中文 PDF](ThreeHarmonicGroupsExcessMeasure/proof.pdf) · [中文 TeX](ThreeHarmonicGroupsExcessMeasure/latex/main.tex) · [English PDF](ThreeHarmonicGroupsExcessMeasure/proof.en.pdf) · [EN TeX](ThreeHarmonicGroupsExcessMeasure/latex/main.en.tex)<br>
G013 · 本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ad67c684023d28c5cbad458cf72634bf70b8348c) · [题面](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-three-harmonic-groups-excess-measure)

**[正整数幂乘积的素因子支撑](BealRadSupport/)**<br>
[Lean](BealRadSupport/lean/Conjectures/Goldbach/BealRadSupport.lean) · [中文 PDF](BealRadSupport/proof.pdf) · [中文 TeX](BealRadSupport/latex/main.tex) · [English PDF](BealRadSupport/proof.en.pdf) · [EN TeX](BealRadSupport/latex/main.en.tex)<br>
G015 · 本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c575aa86bf97d4183a2f59c5c695de4b0a4f4bbd) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-beal-rad-support)

**[半素数二次式可约与双素数表示等价](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/)**<br>
[Lean](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/lean/Conjectures/Goldbach/AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv.lean) · [中文 PDF](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/proof.pdf) · [中文 TeX](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/latex/main.tex) · [English PDF](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/proof.en.pdf) · [EN TeX](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/latex/main.en.tex)<br>
G017 · 本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cedfa86efc157e8822a849d9c644c49088dcf535) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-agf-poly-semiprime-quadratic-reducibility-goldbach-equiv)

**[任意正起点轨道与充分大偶数的双素数表示](LiJiaminEventualOrbitIff/)**<br>
[Lean](LiJiaminEventualOrbitIff/lean/Conjectures/Goldbach/LiJiaminEventualOrbitIff.lean) · [中文 PDF](LiJiaminEventualOrbitIff/proof.pdf) · [中文 TeX](LiJiaminEventualOrbitIff/latex/main.tex) · [English PDF](LiJiaminEventualOrbitIff/proof.en.pdf) · [EN TeX](LiJiaminEventualOrbitIff/latex/main.en.tex)<br>
G018 · 本人获平台发布 · [发布记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d0bf7565cf58b4903b9c1cb99f1e6b23141fd743) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-jiamin-eventual-orbit-iff)

</details>

<details>
<summary>本地阶段命题 (11)</summary>

**[有序三素因子池的总量上界](OrderedFactorTriplesMassBound/)**  
[Lean](OrderedFactorTriplesMassBound/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/OrderedTripleMass.lean) · [English PDF](OrderedFactorTriplesMassBound/proof.pdf) · [EN TeX](OrderedFactorTriplesMassBound/latex/main.tex) · [中文 PDF](OrderedFactorTriplesMassBound/proof.en.pdf) · [中文 TeX](OrderedFactorTriplesMassBound/latex/main.en.tex)  
本地阶段命题

**[切换三素因子计数的 Pan 余项界](SwitchedTriplePanEstimate/)**  
[Lean](SwitchedTriplePanEstimate/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/TriplePanEstimate.lean) · [English PDF](SwitchedTriplePanEstimate/proof.pdf) · [EN TeX](SwitchedTriplePanEstimate/latex/main.tex) · [中文 PDF](SwitchedTriplePanEstimate/proof.en.pdf) · [中文 TeX](SwitchedTriplePanEstimate/latex/main.en.tex)  
本地阶段命题

**[共同三素因子主量的加权余项界](WeightedAbsPanCommonPool/)**  
[Lean](WeightedAbsPanCommonPool/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/CommonMassPan.lean) · [English PDF](WeightedAbsPanCommonPool/proof.pdf) · [EN TeX](WeightedAbsPanCommonPool/latex/main.tex) · [中文 PDF](WeightedAbsPanCommonPool/proof.en.pdf) · [中文 TeX](WeightedAbsPanCommonPool/latex/main.en.tex)  
本地阶段命题

**[由 Rosser 余项推出的粗筛下界](RoughSieveLowerOfRosserTail/)**  
[Lean](RoughSieveLowerOfRosserTail/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/LowerSieveWeights.lean) · [English PDF](RoughSieveLowerOfRosserTail/proof.pdf) · [EN TeX](RoughSieveLowerOfRosserTail/latex/main.tex) · [中文 PDF](RoughSieveLowerOfRosserTail/proof.en.pdf) · [中文 TeX](RoughSieveLowerOfRosserTail/latex/main.en.tex)  
本地阶段命题

**[陈氏八区间权的见证计数不等式](EightBandWitnessCount/)**  
[Lean](EightBandWitnessCount/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/EightBandWeight.lean) · [English PDF](EightBandWitnessCount/proof.pdf) · [EN TeX](EightBandWitnessCount/latex/main.tex) · [中文 PDF](EightBandWitnessCount/proof.en.pdf) · [中文 TeX](EightBandWitnessCount/latex/main.en.tex)  
本地阶段命题

**[小于半水平的移位素数余项](SubhalfShiftedPrimeRemainder/)**  
[Lean](SubhalfShiftedPrimeRemainder/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/SubhalfRemainder.lean) · [English PDF](SubhalfShiftedPrimeRemainder/proof.pdf) · [EN TeX](SubhalfShiftedPrimeRemainder/latex/main.tex) · [中文 PDF](SubhalfShiftedPrimeRemainder/proof.en.pdf) · [中文 TeX](SubhalfShiftedPrimeRemainder/latex/main.en.tex)  
本地阶段命题

**[陈氏第一标记带的余项与主量替换](FirstMarkedBandRemainder/)**  
[Lean](FirstMarkedBandRemainder/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/FirstMarkedBand.lean) · [English PDF](FirstMarkedBandRemainder/proof.pdf) · [EN TeX](FirstMarkedBandRemainder/latex/main.tex) · [中文 PDF](FirstMarkedBandRemainder/proof.en.pdf) · [中文 TeX](FirstMarkedBandRemainder/latex/main.en.tex)  
本地阶段命题

**[陈氏第一带单标记的算术主项](FirstSingletonArithmeticMain/)**  
[Lean](FirstSingletonArithmeticMain/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/FirstSingleQuadrature.lean) · [English PDF](FirstSingletonArithmeticMain/proof.pdf) · [EN TeX](FirstSingletonArithmeticMain/latex/main.tex) · [中文 PDF](FirstSingletonArithmeticMain/proof.en.pdf) · [中文 TeX](FirstSingletonArithmeticMain/latex/main.en.tex)  
本地阶段命题

**[陈氏第一带单标记的真实计数上界](FirstSingletonDebitBound/)**  
[Lean](FirstSingletonDebitBound/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/FirstSingleCount.lean) · [English PDF](FirstSingletonDebitBound/proof.pdf) · [EN TeX](FirstSingletonDebitBound/latex/main.tex) · [中文 PDF](FirstSingletonDebitBound/proof.en.pdf) · [中文 TeX](FirstSingletonDebitBound/latex/main.en.tex)  
本地阶段命题

**[陈氏第二带单标记的算术主项](SecondSingletonArithmeticMain/)**  
[Lean](SecondSingletonArithmeticMain/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/SecondSingleQuadrature.lean) · [English PDF](SecondSingletonArithmeticMain/proof.pdf) · [EN TeX](SecondSingletonArithmeticMain/latex/main.tex) · [中文 PDF](SecondSingletonArithmeticMain/proof.en.pdf) · [中文 TeX](SecondSingletonArithmeticMain/latex/main.en.tex)  
本地阶段命题

**[保留带符号余项的 Rosser 上筛公式](SecondSingletonSignedSieve/)**  
[Lean](SecondSingletonSignedSieve/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/SecondSingleSigned.lean) · [English PDF](SecondSingletonSignedSieve/proof.pdf) · [EN TeX](SecondSingletonSignedSieve/latex/main.tex) · [中文 PDF](SecondSingletonSignedSieve/proof.en.pdf) · [中文 TeX](SecondSingletonSignedSieve/latex/main.en.tex)  
本地阶段命题

</details>

<details>
<summary>本地核验 (8)</summary>

**[五区间平方自由分解的阶乘重数](PortWangSquarefreeOccupationFactorialCount/)**  
[Lean](PortWangSquarefreeOccupationFactorialCount/lean/Conjectures/Goldbach/PortWangSquarefreeOccupationFactorialCount.lean) · [English PDF](PortWangSquarefreeOccupationFactorialCount/proof.pdf) · [EN TeX](PortWangSquarefreeOccupationFactorialCount/latex/main.tex) · [中文 PDF](PortWangSquarefreeOccupationFactorialCount/proof.en.pdf) · [中文 TeX](PortWangSquarefreeOccupationFactorialCount/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/4b7de3ff8dbd615354201602ce8081ca49448d3d)

**[标记素因子的公共缩放损失](AlpogeProbeMarkedPrimitiveLoss/)**  
[Lean](AlpogeProbeMarkedPrimitiveLoss/lean/Conjectures/Goldbach/AlpogeProbeMarkedPrimitiveLoss.lean) · [English PDF](AlpogeProbeMarkedPrimitiveLoss/proof.pdf) · [EN TeX](AlpogeProbeMarkedPrimitiveLoss/latex/main.tex) · [中文 PDF](AlpogeProbeMarkedPrimitiveLoss/proof.en.pdf) · [中文 TeX](AlpogeProbeMarkedPrimitiveLoss/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1c313f480de12e5debc62475632c43618df487ae)

**[标记计数的大平方因子尾部](AlpogeProbeMarkedAbundantTail/)**  
[Lean](AlpogeProbeMarkedAbundantTail/lean/Conjectures/Goldbach/AlpogeProbeMarkedAbundantTail.lean) · [English PDF](AlpogeProbeMarkedAbundantTail/proof.pdf) · [EN TeX](AlpogeProbeMarkedAbundantTail/latex/main.tex) · [中文 PDF](AlpogeProbeMarkedAbundantTail/proof.en.pdf) · [中文 TeX](AlpogeProbeMarkedAbundantTail/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/40b6a89573d41b67534e7191275a2471fd980b97)

**[奇异同余根的提升数](AlpogeProbeLiftSingularFan/)**  
[Lean](AlpogeProbeLiftSingularFan/lean/Conjectures/Goldbach/AlpogeProbeLiftSingularFan.lean) · [English PDF](AlpogeProbeLiftSingularFan/proof.pdf) · [EN TeX](AlpogeProbeLiftSingularFan/latex/main.tex) · [中文 PDF](AlpogeProbeLiftSingularFan/proof.en.pdf) · [中文 TeX](AlpogeProbeLiftSingularFan/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c5bf68d44acf9224162f8c28c2e36f3760828fd3)

**[二次同余的素数幂模根数](AlpogeProbeLiftRootCensus/)**  
[Lean](AlpogeProbeLiftRootCensus/lean/Conjectures/Goldbach/AlpogeProbeLiftRootCensus.lean) · [English PDF](AlpogeProbeLiftRootCensus/proof.pdf) · [EN TeX](AlpogeProbeLiftRootCensus/latex/main.tex) · [中文 PDF](AlpogeProbeLiftRootCensus/proof.en.pdf) · [中文 TeX](AlpogeProbeLiftRootCensus/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e3c5d747998752e0caaae92168da771931d541f7)

**[素数对的加法能量上界](AlpogeProbePairAdditiveEnergy/)**  
[Lean](AlpogeProbePairAdditiveEnergy/lean/Conjectures/Goldbach/AlpogeProbePairAdditiveEnergy.lean) · [English PDF](AlpogeProbePairAdditiveEnergy/proof.pdf) · [EN TeX](AlpogeProbePairAdditiveEnergy/latex/main.tex) · [中文 PDF](AlpogeProbePairAdditiveEnergy/proof.en.pdf) · [中文 TeX](AlpogeProbePairAdditiveEnergy/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8c9eb62ef7117768b51178c93cf458edf041b69d)

**[短整数关系约束下的好时间密度](ShortRelationsLowerDensity/)**  
[Lean](ShortRelationsLowerDensity/lean/Conjectures/LonelyRunner/ShortRelationsLowerDensity.lean) · [English PDF](ShortRelationsLowerDensity/proof.pdf) · [EN TeX](ShortRelationsLowerDensity/latex/main.tex) · [中文 PDF](ShortRelationsLowerDensity/proof.en.pdf) · [中文 TeX](ShortRelationsLowerDensity/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/470a2fcb12e2ecd2e4488a8a02c028150010d683)

**[短关系下共同单位的系数上界](ShortRelationCommonUnitCoefficientBound/)**  
[Lean](ShortRelationCommonUnitCoefficientBound/lean/Conjectures/LonelyRunner/ShortRelationCommonUnitCoefficientBound.lean) · [English PDF](ShortRelationCommonUnitCoefficientBound/proof.pdf) · [EN TeX](ShortRelationCommonUnitCoefficientBound/latex/main.tex) · [中文 PDF](ShortRelationCommonUnitCoefficientBound/proof.en.pdf) · [中文 TeX](ShortRelationCommonUnitCoefficientBound/latex/main.en.tex)  
本地核验 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/14d9b259cd94796f988f76bd0b770635741524b2)

</details>

<details>
<summary>本地加强版 (4)</summary>

**[齐次整除归约的改进维数界](TighterHomogeneousDivisibilityReduction/)**  
[Lean](TighterHomogeneousDivisibilityReduction/lean/Tighter.lean) · [English PDF](TighterHomogeneousDivisibilityReduction/proof.pdf) · [EN TeX](TighterHomogeneousDivisibilityReduction/latex/main.tex) · [中文 PDF](TighterHomogeneousDivisibilityReduction/proof.en.pdf) · [中文 TeX](TighterHomogeneousDivisibilityReduction/latex/main.en.tex)  
本地加强版

**[短关系好时间密度的加强界](StrongerShortRelationsLowerDensity/)**  
[Lean](StrongerShortRelationsLowerDensity/lean/Stronger.lean) · [English PDF](StrongerShortRelationsLowerDensity/proof.pdf) · [EN TeX](StrongerShortRelationsLowerDensity/latex/main.tex) · [中文 PDF](StrongerShortRelationsLowerDensity/proof.en.pdf) · [中文 TeX](StrongerShortRelationsLowerDensity/latex/main.en.tex)  
本地加强版

**[无需偶性假设的配对加法能量上界](PairEnergyAllN/)**  
[Lean](PairEnergyAllN/lean/AllN.lean) · [English PDF](PairEnergyAllN/proof.pdf) · [EN TeX](PairEnergyAllN/latex/main.tex) · [中文 PDF](PairEnergyAllN/proof.en.pdf) · [中文 TeX](PairEnergyAllN/latex/main.en.tex)  
本地加强版

**[任意素数模下的共同单位系数上界](ShortRelationCommonUnitCoefficientBoundAllPrimes/)**  
[Lean](ShortRelationCommonUnitCoefficientBoundAllPrimes/lean/AllPrimes.lean) · [English PDF](ShortRelationCommonUnitCoefficientBoundAllPrimes/proof.pdf) · [EN TeX](ShortRelationCommonUnitCoefficientBoundAllPrimes/latex/main.tex) · [中文 PDF](ShortRelationCommonUnitCoefficientBoundAllPrimes/proof.en.pdf) · [中文 TeX](ShortRelationCommonUnitCoefficientBoundAllPrimes/latex/main.en.tex)  
本地加强版

</details>

<details>
<summary>平台内核通过，独立稿 (2)</summary>

**[Granville 素数区间的扭转距离下界](GranvillePrimeBandDistance/)**  
[Lean](GranvillePrimeBandDistance/lean/Conjectures/Goldbach/GranvillePrimeBandDistance.lean) · [English PDF](GranvillePrimeBandDistance/proof.pdf) · [EN TeX](GranvillePrimeBandDistance/latex/main.tex) · [中文 PDF](GranvillePrimeBandDistance/proof.en.pdf) · [中文 TeX](GranvillePrimeBandDistance/latex/main.en.tex)  
平台内核通过，独立稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ca391aafa825a7481d3cd4527373032bc8fd8f36)

**[边界子格点上的闭坏弧计数](FaceSubgridClosedBadCount/)**  
[Lean](FaceSubgridClosedBadCount/lean/Conjectures/LonelyRunner/FaceSubgridClosedBadCount.lean) · [English PDF](FaceSubgridClosedBadCount/proof.pdf) · [EN TeX](FaceSubgridClosedBadCount/latex/main.tex) · [中文 PDF](FaceSubgridClosedBadCount/proof.en.pdf) · [中文 TeX](FaceSubgridClosedBadCount/latex/main.en.tex)  
平台内核通过，独立稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7dc0e934a2d5a950478b9438e82ea8af04ed2811)

</details>

<details>
<summary>本地归约，依赖上游定理 (1)</summary>

**[三个底数中的固定原根底数](HeathBrownArtinFixedBaseLimsup/)**  
[Lean](HeathBrownArtinFixedBaseLimsup/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup.lean) · [English PDF](HeathBrownArtinFixedBaseLimsup/proof.pdf) · [EN TeX](HeathBrownArtinFixedBaseLimsup/latex/main.tex) · [中文 PDF](HeathBrownArtinFixedBaseLimsup/proof.en.pdf) · [中文 TeX](HeathBrownArtinFixedBaseLimsup/latex/main.en.tex)  
本地归约，依赖上游定理 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9)

</details>

## 新增的本地证明与研究进展

同一目标的多轮推进收在相应命题目录。状态以工作台的核验记录为依据。有限区间核验、外部计算、带条件归约和未被采用的提交均有独立的结论范围，详见各篇说明。

<details>
<summary>独立稿获平台内核通过，平台采用先稿 (6)</summary>

**[平方自由模数 Kloosterman 和的公因子界](SquarefreeKloostermanCommonDivisor/)**<br>
[Lean](SquarefreeKloostermanCommonDivisor/lean/Conjectures/Goldbach/SquarefreeKloostermanCommonDivisor.lean) · [中文 PDF](SquarefreeKloostermanCommonDivisor/proof.pdf) · [中文 TeX](SquarefreeKloostermanCommonDivisor/latex/main.tex) · [English PDF](SquarefreeKloostermanCommonDivisor/proof.en.pdf) · [EN TeX](SquarefreeKloostermanCommonDivisor/latex/main.en.tex)<br>
G015 · 独立稿获平台内核通过，平台采用先稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/59a5eb447b8d79e8ee46e54b35d171a7cc349209) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-squarefree-kloosterman-common-divisor)

**[有理相位加权哥德巴赫和的零点判据](RationalTwistedGoldbachZeroTest/)**<br>
[Lean](RationalTwistedGoldbachZeroTest/lean/Conjectures/Goldbach/RationalTwistedGoldbachZeroTest.lean) · [中文 PDF](RationalTwistedGoldbachZeroTest/proof.pdf) · [中文 TeX](RationalTwistedGoldbachZeroTest/latex/main.tex) · [English PDF](RationalTwistedGoldbachZeroTest/proof.en.pdf) · [EN TeX](RationalTwistedGoldbachZeroTest/latex/main.en.tex)<br>
G016 · 独立稿获平台内核通过，平台采用先稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8e46e1a0f10359557de9f5d03ba4ace0472d89f1) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rational-twisted-goldbach-zero-test)

**[可变 Fourier 截点的哥德巴赫例外集界](RedMovingCutoffGoldbachExceptions/)**<br>
[Lean](RedMovingCutoffGoldbachExceptions/lean/Conjectures/Goldbach/RedMovingCutoffGoldbachExceptions.lean) · [中文 PDF](RedMovingCutoffGoldbachExceptions/proof.pdf) · [中文 TeX](RedMovingCutoffGoldbachExceptions/latex/main.tex) · [English PDF](RedMovingCutoffGoldbachExceptions/proof.en.pdf) · [EN TeX](RedMovingCutoffGoldbachExceptions/latex/main.en.tex)<br>
G016 · 独立稿获平台内核通过，平台采用先稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d3580173718b10e561f79bbb9183403471a752c8) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-moving-cutoff-goldbach-exceptions)

**[相邻素数网格判据与最小中心](NeighborPrimeGridCriterion/)**<br>
[Lean](NeighborPrimeGridCriterion/lean/NeighborPrimeGridCriterion.lean) · [中文 PDF](NeighborPrimeGridCriterion/proof.pdf) · [中文 TeX](NeighborPrimeGridCriterion/latex/main.tex) · [English PDF](NeighborPrimeGridCriterion/proof.en.pdf) · [EN TeX](NeighborPrimeGridCriterion/latex/main.en.tex)<br>
G018 · 独立稿获平台内核通过，平台采用先稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fbc0edec7ecfe3ab66b1373e17553ffd3939a185) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-neighbor-prime-grid-criterion)

**[整数成本递推的最终周期与精确起点](IntegerCostEventualPeriod/)**<br>
[Lean](IntegerCostEventualPeriod/lean/IntegerCostEventualPeriod.lean) · [中文 PDF](IntegerCostEventualPeriod/proof.pdf) · [中文 TeX](IntegerCostEventualPeriod/latex/main.tex) · [English PDF](IntegerCostEventualPeriod/proof.en.pdf) · [EN TeX](IntegerCostEventualPeriod/latex/main.en.tex)<br>
G018 · 独立稿获平台内核通过，平台采用先稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/72e32a81c6b08d5482ee2d009d1107fe2d9c6a0f) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-integer-cost-eventual-period)

**[三条整数约束下的最优射线统一起点](OptimalRayThreshold/)**<br>
[Lean](OptimalRayThreshold/lean/OptimalRayThreshold.lean) · [中文 PDF](OptimalRayThreshold/proof.pdf) · [中文 TeX](OptimalRayThreshold/latex/main.tex) · [English PDF](OptimalRayThreshold/proof.en.pdf) · [EN TeX](OptimalRayThreshold/latex/main.en.tex)<br>
G018 · 独立稿获平台内核通过，平台采用先稿 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/aef499ecf9079832d091fe15584d05b70e86322b) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-optimal-ray-threshold)

</details>

<details>
<summary>本地完整证明 (7)</summary>

**[稀疏十一坐标二进制网格](SparseElevenBinaryGrid/)**<br>
[Lean](SparseElevenBinaryGrid/lean/Conjectures/LonelyRunner/SparseElevenBinaryGrid.lean) · [中文 PDF](SparseElevenBinaryGrid/proof.pdf) · [中文 TeX](SparseElevenBinaryGrid/latex/main.tex) · [English PDF](SparseElevenBinaryGrid/proof.en.pdf) · [EN TeX](SparseElevenBinaryGrid/latex/main.en.tex)<br>
G009 · 本地完整证明 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/55f50b18638231ac30751967727f703d6e03c08f) · [题面](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-sparse-eleven-binary-grid)

**[连续三项乘积的有限重叠罚项](SmoothTriplesOverlapPenalty/)**<br>
[Lean](SmoothTriplesOverlapPenalty/lean/Conjectures/Erdos/SmoothTriplesOverlapPenalty.lean) · [中文 PDF](SmoothTriplesOverlapPenalty/proof.pdf) · [中文 TeX](SmoothTriplesOverlapPenalty/latex/main.tex) · [English PDF](SmoothTriplesOverlapPenalty/proof.en.pdf) · [EN TeX](SmoothTriplesOverlapPenalty/latex/main.en.tex)<br>
G011 · 本地完整证明 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/9e6c312e04fa71a3c3f5d574261da58a3de08b42) · [题面](https://www.goldbach.tech/api/v1/tasks/L-erdos-smooth-triples-overlap-penalty)

**[对数长度移位的私有素数支撑](LinnikLogarithmicPrivateSupport/)**<br>
[Lean](LinnikLogarithmicPrivateSupport/lean/Conjectures/Goldbach/LinnikLogarithmicPrivateSupport.lean) · [中文 PDF](LinnikLogarithmicPrivateSupport/proof.pdf) · [中文 TeX](LinnikLogarithmicPrivateSupport/latex/main.tex) · [English PDF](LinnikLogarithmicPrivateSupport/proof.en.pdf) · [EN TeX](LinnikLogarithmicPrivateSupport/latex/main.en.tex)<br>
G012 · 本地完整证明 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/be91ac27d7a8efb00c056698a7a4a8b70402e5d1) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-linnik-logarithmic-private-support)

**[自适应模数下的 Sidon 余类能量](SidonAdaptiveModuliResidueEnergy/)**<br>
[Lean](SidonAdaptiveModuliResidueEnergy/lean/Conjectures/Erdos/SidonAdaptiveModuliResidueEnergy.lean) · [中文 PDF](SidonAdaptiveModuliResidueEnergy/proof.pdf) · [中文 TeX](SidonAdaptiveModuliResidueEnergy/latex/main.tex) · [English PDF](SidonAdaptiveModuliResidueEnergy/proof.en.pdf) · [EN TeX](SidonAdaptiveModuliResidueEnergy/latex/main.en.tex)<br>
G013 · 本地完整证明 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8575b510081328607a408839ea9f426eca8bf5fe) · [题面](https://www.goldbach.tech/api/v1/tasks/L-erdos-sidon-adaptive-moduli-residue-energy)

**[两个相邻漂移的共同安全种子](ConsecutiveDriftsAdmitASafeSeed/)**<br>
[Lean](ConsecutiveDriftsAdmitASafeSeed/lean/Conjectures/LonelyRunner/ConsecutiveDriftsAdmitASafeSeed.lean) · [中文 PDF](ConsecutiveDriftsAdmitASafeSeed/proof.pdf) · [中文 TeX](ConsecutiveDriftsAdmitASafeSeed/latex/main.tex) · [English PDF](ConsecutiveDriftsAdmitASafeSeed/proof.en.pdf) · [EN TeX](ConsecutiveDriftsAdmitASafeSeed/latex/main.en.tex)<br>
G013 · 本地完整证明 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/be5228433eb5deab531f09f164711524ce2903de) · [题面](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-consecutive-drifts-admit-a-safe-seed)

**[模 443 的五行前缀覆盖上界](FivePrefixBoundForDistinctUndoubledStrips/)**<br>
[Lean](FivePrefixBoundForDistinctUndoubledStrips/lean/Conjectures/LonelyRunner/FivePrefixBoundForDistinctUndoubledStrips.lean) · [中文 PDF](FivePrefixBoundForDistinctUndoubledStrips/proof.pdf) · [中文 TeX](FivePrefixBoundForDistinctUndoubledStrips/latex/main.tex) · [English PDF](FivePrefixBoundForDistinctUndoubledStrips/proof.en.pdf) · [EN TeX](FivePrefixBoundForDistinctUndoubledStrips/latex/main.en.tex)<br>
G014 · 本地完整证明 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a8a8db0d87de2f782c08e732ac3fbfd6c42e85d8) · [题面](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-five-prefix-bound-for-distinct-undoubled-strips)

**[从 7 出发的轨道与强哥德巴赫猜想](LiJiaminSevenOrbitIff/)**<br>
[Lean](LiJiaminSevenOrbitIff/lean/Conjectures/Goldbach/LiJiaminSevenOrbitIff.lean) · [中文 PDF](LiJiaminSevenOrbitIff/proof.pdf) · [中文 TeX](LiJiaminSevenOrbitIff/latex/main.tex) · [English PDF](LiJiaminSevenOrbitIff/proof.en.pdf) · [EN TeX](LiJiaminSevenOrbitIff/latex/main.en.tex)<br>
G018 · 本地完整证明 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b87249f48a48846813581f81290b34f189615af1) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-jiamin-seven-orbit-iff)

</details>

<details>
<summary>提案命题的完整本地证明 (11)</summary>

**[复双线性量的四相位提取](LiLiuSampleFourPhaseExtraction/)**<br>
[Lean](LiLiuSampleFourPhaseExtraction/lean/Conjectures/Goldbach/LiLiuSampleFourPhaseExtraction.lean) · [中文 PDF](LiLiuSampleFourPhaseExtraction/proof.pdf) · [中文 TeX](LiLiuSampleFourPhaseExtraction/latex/main.tex) · [English PDF](LiLiuSampleFourPhaseExtraction/proof.en.pdf) · [EN TeX](LiLiuSampleFourPhaseExtraction/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明

**[像向量能量控制 Hilbert 谱尾](LiLiuCImageEnergyTailBridge/)**<br>
[Lean](LiLiuCImageEnergyTailBridge/lean/Conjectures/Goldbach/LiLiuCImageEnergyTailBridge.lean) · [中文 PDF](LiLiuCImageEnergyTailBridge/proof.pdf) · [中文 TeX](LiLiuCImageEnergyTailBridge/latex/main.tex) · [English PDF](LiLiuCImageEnergyTailBridge/proof.en.pdf) · [EN TeX](LiLiuCImageEnergyTailBridge/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明

**[有理法方程的窗口残差恒等式](LiLiuWindowRationalNormalResidual/)**<br>
[Lean](LiLiuWindowRationalNormalResidual/lean/Conjectures/Goldbach/LiLiuWindowRationalNormalResidual.lean) · [中文 PDF](LiLiuWindowRationalNormalResidual/proof.pdf) · [中文 TeX](LiLiuWindowRationalNormalResidual/latex/main.tex) · [English PDF](LiLiuWindowRationalNormalResidual/proof.en.pdf) · [EN TeX](LiLiuWindowRationalNormalResidual/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明

**[切比雪夫函数差的精确极值与 Pan 修正](FrontierPanPrimePowerCorrectionOneLog/)**<br>
[Lean](FrontierPanPrimePowerCorrectionOneLog/lean/FrontierPanPrimePowerCorrectionOneLog.lean) · [中文 PDF](FrontierPanPrimePowerCorrectionOneLog/proof.pdf) · [中文 TeX](FrontierPanPrimePowerCorrectionOneLog/latex/main.tex) · [English PDF](FrontierPanPrimePowerCorrectionOneLog/proof.en.pdf) · [EN TeX](FrontierPanPrimePowerCorrectionOneLog/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-prime-power-correction-one-log)

**[Pan 奇数部分的素数反射公式](FrontierPanOddPrimeReflections/)**<br>
[Lean](FrontierPanOddPrimeReflections/lean/FrontierPanOddPrimeReflections.lean) · [中文 PDF](FrontierPanOddPrimeReflections/proof.pdf) · [中文 TeX](FrontierPanOddPrimeReflections/latex/main.tex) · [English PDF](FrontierPanOddPrimeReflections/proof.en.pdf) · [EN TeX](FrontierPanOddPrimeReflections/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-odd-prime-reflections)

**[正参数 Pan 尾和的带符号等价式](FrontierPanPositiveSignedTails/)**<br>
[Lean](FrontierPanPositiveSignedTails/lean/FrontierPanPositiveSignedTails.lean) · [中文 PDF](FrontierPanPositiveSignedTails/proof.pdf) · [中文 TeX](FrontierPanPositiveSignedTails/latex/main.tex) · [English PDF](FrontierPanPositiveSignedTails/proof.en.pdf) · [EN TeX](FrontierPanPositiveSignedTails/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-positive-signed-tails)

**[GN45 梯形板递推的三次下界](Gn45LadderCubicBound/)**<br>
[Lean](Gn45LadderCubicBound/lean/Gn45LadderCubicBound.lean) · [中文 PDF](Gn45LadderCubicBound/proof.pdf) · [中文 TeX](Gn45LadderCubicBound/latex/main.tex) · [English PDF](Gn45LadderCubicBound/proof.en.pdf) · [EN TeX](Gn45LadderCubicBound/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-cubic-bound)

**[GN45 倍区间均方到梯形板失败数](Gn45LadderMeanSquareTransfer/)**<br>
[Lean](Gn45LadderMeanSquareTransfer/lean/Gn45LadderMeanSquareTransfer.lean) · [中文 PDF](Gn45LadderMeanSquareTransfer/proof.pdf) · [中文 TeX](Gn45LadderMeanSquareTransfer/latex/main.tex) · [English PDF](Gn45LadderMeanSquareTransfer/proof.en.pdf) · [EN TeX](Gn45LadderMeanSquareTransfer/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-mean-square-transfer)

**[由素数个数控制 GN45 成功中心数](Gn45LadderPrimeCount/)**<br>
[Lean](Gn45LadderPrimeCount/lean/Gn45LadderPrimeCount.lean) · [中文 PDF](Gn45LadderPrimeCount/proof.pdf) · [中文 TeX](Gn45LadderPrimeCount/latex/main.tex) · [English PDF](Gn45LadderPrimeCount/proof.en.pdf) · [EN TeX](Gn45LadderPrimeCount/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-prime-count)

**[GN45 窗口奇异级数乘积](Gn45LadderSingularProduct/)**<br>
[Lean](Gn45LadderSingularProduct/lean/Gn45LadderSingularProduct.lean) · [中文 PDF](Gn45LadderSingularProduct/proof.pdf) · [中文 TeX](Gn45LadderSingularProduct/latex/main.tex) · [English PDF](Gn45LadderSingularProduct/proof.en.pdf) · [EN TeX](Gn45LadderSingularProduct/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-singular-product)

**[已有素数和附近的 GN45 成功中心](Gn45NearbyPrimeSum/)**<br>
[Lean](Gn45NearbyPrimeSum/lean/Gn45NearbyPrimeSum.lean) · [中文 PDF](Gn45NearbyPrimeSum/proof.pdf) · [中文 TeX](Gn45NearbyPrimeSum/latex/main.tex) · [English PDF](Gn45NearbyPrimeSum/proof.en.pdf) · [EN TeX](Gn45NearbyPrimeSum/latex/main.en.tex)<br>
G018 · 提案命题的完整本地证明 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-nearby-prime-sum)

</details>

<details>
<summary>已核验的阶段成果 (10)</summary>

**[李氏 S2 原筛集下界与高模数缺口](WeakChenLi2026S2SieveLower/)**<br>
[Lean](WeakChenLi2026S2SieveLower/lean/LiS2Direct.lean) · [中文 PDF](WeakChenLi2026S2SieveLower/proof.pdf) · [中文 TeX](WeakChenLi2026S2SieveLower/latex/main.tex) · [English PDF](WeakChenLi2026S2SieveLower/proof.en.pdf) · [EN TeX](WeakChenLi2026S2SieveLower/latex/main.en.tex)<br>
G010 · 已核验的阶段成果 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c932d6433d35d09441b31cff61dcb953a4fe1dc5) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-weak-chen-li2026-s2-sieve-lower)

**[十八态机候选的分支与不可达性核查](Tm18BranchAudit/)**<br>
[Lean](Tm18BranchAudit/lean/Tm18BranchAudit.lean) · [中文 PDF](Tm18BranchAudit/proof.pdf) · [中文 TeX](Tm18BranchAudit/latex/main.tex) · [English PDF](Tm18BranchAudit/proof.en.pdf) · [EN TeX](Tm18BranchAudit/latex/main.en.tex)<br>
G015 · 已核验的阶段成果 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge)

**[仿射左混合项的换截点归约](SurplusAffineMixedLeft/)**<br>
[Lean](SurplusAffineMixedLeft/lean/Conjectures/Goldbach/SurplusAffineMixedLeft.lean) · [中文 PDF](SurplusAffineMixedLeft/proof.pdf) · [中文 TeX](SurplusAffineMixedLeft/latex/main.tex) · [English PDF](SurplusAffineMixedLeft/proof.en.pdf) · [EN TeX](SurplusAffineMixedLeft/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b0a930c2d93536305cfa1b40c4a899ac57e4dc81) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-surplus-affine-mixed-left)

**[DSW 短频率乘积核的边界归约](DswStepCuspShortBlock/)**<br>
[Lean](DswStepCuspShortBlock/lean/ProductBoundary.lean) · [中文 PDF](DswStepCuspShortBlock/proof.pdf) · [中文 TeX](DswStepCuspShortBlock/latex/main.tex) · [English PDF](DswStepCuspShortBlock/proof.en.pdf) · [EN TeX](DswStepCuspShortBlock/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e5bf4bd78b824f3233f7a38684cce56a3e9006b5) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-dsw-step-cusp-short-block)

**[BMOR 小模数误差的严格有限段及闭合入口](BmorPsiPerQSmall/)**<br>
[Lean](BmorPsiPerQSmall/lean/Conjectures/Goldbach/BmorPsiPerQSmall.lean) · [中文 PDF](BmorPsiPerQSmall/proof.pdf) · [中文 TeX](BmorPsiPerQSmall/latex/main.tex) · [English PDF](BmorPsiPerQSmall/proof.en.pdf) · [EN TeX](BmorPsiPerQSmall/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/66b452fa369adb4c245e5b6e2fad784b04d027cf) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bmor-psi-per-q-small)

**[BKLNW 表 8 的零点圆盘证书与后四十九行](BklnwTable8RowBounds/)**<br>
[Lean](BklnwTable8RowBounds/lean/Delivery.lean) · [中文 PDF](BklnwTable8RowBounds/proof.pdf) · [中文 TeX](BklnwTable8RowBounds/latex/main.tex) · [English PDF](BklnwTable8RowBounds/proof.en.pdf) · [EN TeX](BklnwTable8RowBounds/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bklnw-table8-row-bounds)

**[六项深弧相关的共同例外集](SixPairCorrelationExceptionalSet/)**<br>
[Lean](SixPairCorrelationExceptionalSet/lean/SixPairs.lean) · [中文 PDF](SixPairCorrelationExceptionalSet/proof.pdf) · [中文 TeX](SixPairCorrelationExceptionalSet/latex/main.tex) · [English PDF](SixPairCorrelationExceptionalSet/proof.en.pdf) · [EN TeX](SixPairCorrelationExceptionalSet/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-type2-b1-b1)

**[TH-8002 精确矩配权及无条件例外集](HeckeMomentShadow/)**<br>
[Lean](HeckeMomentShadow/lean/WeightDelta.lean) · [中文 PDF](HeckeMomentShadow/proof.pdf) · [中文 TeX](HeckeMomentShadow/latex/main.tex) · [English PDF](HeckeMomentShadow/proof.en.pdf) · [EN TeX](HeckeMomentShadow/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-team-a-hecke-moment-shadow)

**[十七态空带两步循环与哥德巴赫反例](TmGoldbach17BlankSearch/)**<br>
[Lean](TmGoldbach17BlankSearch/lean/Cycle17.lean) · [中文 PDF](TmGoldbach17BlankSearch/proof.pdf) · [中文 TeX](TmGoldbach17BlankSearch/latex/main.tex) · [English PDF](TmGoldbach17BlankSearch/proof.en.pdf) · [EN TeX](TmGoldbach17BlankSearch/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach17-blank-search)

**[13 至 16 态空带机的参考轨迹上限](TmGoldbachReferenceTraceLimits/)**<br>
[Lean](TmGoldbachReferenceTraceLimits/lean/TraceFinal.lean) · [中文 PDF](TmGoldbachReferenceTraceLimits/proof.pdf) · [中文 TeX](TmGoldbachReferenceTraceLimits/latex/main.tex) · [English PDF](TmGoldbachReferenceTraceLimits/proof.en.pdf) · [EN TeX](TmGoldbachReferenceTraceLimits/latex/main.en.tex)<br>
G018 · 已核验的阶段成果 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach16-blank-search)

</details>

<details>
<summary>有限区间成果，附计算及形式化核验 (4)</summary>

**[Büthe 表 1 的跳点归约与前十七行](ButheTable1RowBounds/)**<br>
[Lean](ButheTable1RowBounds/lean/TableReduction.lean) · [中文 PDF](ButheTable1RowBounds/proof.pdf) · [中文 TeX](ButheTable1RowBounds/latex/main.tex) · [English PDF](ButheTable1RowBounds/proof.en.pdf) · [EN TeX](ButheTable1RowBounds/latex/main.en.tex)<br>
G018 · 有限区间成果，附计算及形式化核验 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-buthe-table1-row-bounds)

**[算术级数切比雪夫误差的最优平方根常数](BmorThm19PsiSqrt/)**<br>
[Lean](BmorThm19PsiSqrt/lean/Conjectures/Goldbach/BmorSqrtInitialMillion.lean) · [中文 PDF](BmorThm19PsiSqrt/proof.pdf) · [中文 TeX](BmorThm19PsiSqrt/latex/main.tex) · [English PDF](BmorThm19PsiSqrt/proof.en.pdf) · [EN TeX](BmorThm19PsiSqrt/latex/main.en.tex)<br>
G018 · 有限区间成果，附计算及形式化核验 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bmor-thm1-9-psi-sqrt)

**[GN45 三题在首 1015746 个偶数上的内核证明](Gn45CertifiedFiniteInterval/)**<br>
[Lean](Gn45CertifiedFiniteInterval/lean/Attach3.lean) · [中文 PDF](Gn45CertifiedFiniteInterval/proof.pdf) · [中文 TeX](Gn45CertifiedFiniteInterval/latex/main.tex) · [English PDF](Gn45CertifiedFiniteInterval/proof.en.pdf) · [EN TeX](Gn45CertifiedFiniteInterval/latex/main.en.tex)<br>
G018 · 有限区间成果，附计算及形式化核验 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-even-set-disc)

**[商值递推独立核验素数计数和切比雪夫函数](WeightedLegendrePrimeCounts/)**<br>
[Lean](WeightedLegendrePrimeCounts/lean/WeightedLegendre.lean) · [中文 PDF](WeightedLegendrePrimeCounts/proof.pdf) · [中文 TeX](WeightedLegendrePrimeCounts/latex/main.tex) · [English PDF](WeightedLegendrePrimeCounts/proof.en.pdf) · [EN TeX](WeightedLegendrePrimeCounts/latex/main.en.tex)<br>
G018 · 有限区间成果，附计算及形式化核验

</details>

<details>
<summary>带显式前提的形式化归约 (16)</summary>

**[两个中心化扭曲损失的传递](LiLiuSplitCenteredTwoLossTransfer/)**<br>
[Lean](LiLiuSplitCenteredTwoLossTransfer/lean/Conjectures/Goldbach/LiLiuSplitCenteredTwoLossTransfer.lean) · [中文 PDF](LiLiuSplitCenteredTwoLossTransfer/proof.pdf) · [中文 TeX](LiLiuSplitCenteredTwoLossTransfer/latex/main.tex) · [English PDF](LiLiuSplitCenteredTwoLossTransfer/proof.en.pdf) · [EN TeX](LiLiuSplitCenteredTwoLossTransfer/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约

**[Buchstab 双标记 B 项的十五分量归约](BuchstabPairBReduction/)**<br>
[Lean](BuchstabPairBReduction/lean/BuchstabPairBReduction.lean) · [中文 PDF](BuchstabPairBReduction/proof.pdf) · [中文 TeX](BuchstabPairBReduction/latex/main.tex) · [English PDF](BuchstabPairBReduction/proof.en.pdf) · [EN TeX](BuchstabPairBReduction/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-buchstab-d1a-wu-pair-b-term-bounds)

**[粗因子层共同例外项与六输入净下界](RoughSixCommonBudget/)**<br>
[Lean](RoughSixCommonBudget/lean/RoughSix.lean) · [中文 PDF](RoughSixCommonBudget/proof.pdf) · [中文 TeX](RoughSixCommonBudget/latex/main.tex) · [English PDF](RoughSixCommonBudget/proof.en.pdf) · [EN TeX](RoughSixCommonBudget/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约

**[粗合数平移的两段构造与例外集条件](RoughShiftExceptionalSet/)**<br>
[Lean](RoughShiftExceptionalSet/lean/ExplicitBands.lean) · [中文 PDF](RoughShiftExceptionalSet/proof.pdf) · [中文 TeX](RoughShiftExceptionalSet/latex/main.tex) · [English PDF](RoughShiftExceptionalSet/proof.en.pdf) · [EN TeX](RoughShiftExceptionalSet/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0fd0ff43d196dd206383b047a65c724150fe468d) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-shift-exceptional-set)

**[BMOR 覆盖界的解析尾段与中模数拼接](BmorThm11PsiBlanket/)**<br>
[Lean](BmorThm11PsiBlanket/lean/CombinedEstimate.lean) · [中文 PDF](BmorThm11PsiBlanket/proof.pdf) · [中文 TeX](BmorThm11PsiBlanket/latex/main.tex) · [English PDF](BmorThm11PsiBlanket/proof.en.pdf) · [EN TeX](BmorThm11PsiBlanket/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bmor-thm1-1-psi-blanket)

**[可变平滑宽度的算术级数误差界](BmorVariableWidthSmoothing/)**<br>
[Lean](BmorVariableWidthSmoothing/lean/TwoResults.lean) · [中文 PDF](BmorVariableWidthSmoothing/proof.pdf) · [中文 TeX](BmorVariableWidthSmoothing/latex/main.tex) · [English PDF](BmorVariableWidthSmoothing/proof.en.pdf) · [EN TeX](BmorVariableWidthSmoothing/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约

**[李–刘短除数斜坡的主项下界](LiLiuRampFloor/)**<br>
[Lean](LiLiuRampFloor/lean/RampApplied.lean) · [中文 PDF](LiLiuRampFloor/proof.pdf) · [中文 TeX](LiLiuRampFloor/latex/main.tex) · [English PDF](LiLiuRampFloor/proof.en.pdf) · [EN TeX](LiLiuRampFloor/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b7456ec48edea00921c59fa82074b4f02a97aba2) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-liu-ramp-floor)

**[B12 宽弧修正的离散矩阵估计](B12FrozenWideLambdaCorrection/)**<br>
[Lean](B12FrozenWideLambdaCorrection/lean/Energy.lean) · [中文 PDF](B12FrozenWideLambdaCorrection/proof.pdf) · [中文 TeX](B12FrozenWideLambdaCorrection/latex/main.tex) · [English PDF](B12FrozenWideLambdaCorrection/proof.en.pdf) · [EN TeX](B12FrozenWideLambdaCorrection/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/13de6120b06aefde56db14db14403cce263c4a52) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-b12-frozen-wide-lambda-correction)

**[B12 双侧中心化边界残项的例外集界](B12CenteredBoundaryBilateralResidual/)**<br>
[Lean](B12CenteredBoundaryBilateralResidual/lean/FrozenInputs.lean) · [中文 PDF](B12CenteredBoundaryBilateralResidual/proof.pdf) · [中文 TeX](B12CenteredBoundaryBilateralResidual/latex/main.tex) · [English PDF](B12CenteredBoundaryBilateralResidual/proof.en.pdf) · [EN TeX](B12CenteredBoundaryBilateralResidual/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-b12-centered-boundary-bilateral-residual)

**[Pan W1 的半截断等价及共同例外集](FrontierPanW1PointwiseOneSided/)**<br>
[Lean](FrontierPanW1PointwiseOneSided/lean/PanRare.lean) · [中文 PDF](FrontierPanW1PointwiseOneSided/proof.pdf) · [中文 TeX](FrontierPanW1PointwiseOneSided/latex/main.tex) · [English PDF](FrontierPanW1PointwiseOneSided/proof.en.pdf) · [EN TeX](FrontierPanW1PointwiseOneSided/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-w1-pointwise-one-sided)

**[哥德巴赫表示的均方误差与完整欧拉乘积](GoldbachWeightedMeanSquare/)**<br>
[Lean](GoldbachWeightedMeanSquare/lean/GoldbachMean.lean) · [中文 PDF](GoldbachWeightedMeanSquare/proof.pdf) · [中文 TeX](GoldbachWeightedMeanSquare/latex/main.tex) · [English PDF](GoldbachWeightedMeanSquare/proof.en.pdf) · [EN TeX](GoldbachWeightedMeanSquare/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约

**[GN45 复圆盘的有限系数判据与 Pan 接口](Gn45EvenSetDisc/)**<br>
[Lean](Gn45EvenSetDisc/lean/DiscReduction.lean) · [中文 PDF](Gn45EvenSetDisc/proof.pdf) · [中文 TeX](Gn45EvenSetDisc/latex/main.tex) · [English PDF](Gn45EvenSetDisc/proof.en.pdf) · [EN TeX](Gn45EvenSetDisc/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-even-set-disc)

**[GN45 彩色梯形板的成功计数与失败集合](Gn45ColoredLadderFreeEnergy/)**<br>
[Lean](Gn45ColoredLadderFreeEnergy/lean/LadderExplicitCount.lean) · [中文 PDF](Gn45ColoredLadderFreeEnergy/proof.pdf) · [中文 TeX](Gn45ColoredLadderFreeEnergy/latex/main.tex) · [English PDF](Gn45ColoredLadderFreeEnergy/proof.en.pdf) · [EN TeX](Gn45ColoredLadderFreeEnergy/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-colored-ladder-free-energy)

**[GN45 阻尼多项式的负实根判据](Gn45DampedRealRootedWindow/)**<br>
[Lean](Gn45DampedRealRootedWindow/lean/DampedCriterion.lean) · [中文 PDF](Gn45DampedRealRootedWindow/proof.pdf) · [中文 TeX](Gn45DampedRealRootedWindow/latex/main.tex) · [English PDF](Gn45DampedRealRootedWindow/proof.en.pdf) · [EN TeX](Gn45DampedRealRootedWindow/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-damped-real-rooted-window)

**[TH-8003 五个固定次数的双侧符号归约](HeckeSignedResidual/)**<br>
[Lean](HeckeSignedResidual/lean/FiberFinal.lean) · [中文 PDF](HeckeSignedResidual/proof.pdf) · [中文 TeX](HeckeSignedResidual/latex/main.tex) · [English PDF](HeckeSignedResidual/proof.en.pdf) · [EN TeX](HeckeSignedResidual/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-team-b-hecke-signed-residual)

**[Hecke 小模数符号前缀到三条结论的归约](HeckeSmallModulusPrefixReduction/)**<br>
[Lean](HeckeSmallModulusPrefixReduction/lean/FiberChain.lean) · [中文 PDF](HeckeSmallModulusPrefixReduction/proof.pdf) · [中文 TeX](HeckeSmallModulusPrefixReduction/latex/main.tex) · [English PDF](HeckeSmallModulusPrefixReduction/proof.en.pdf) · [EN TeX](HeckeSmallModulusPrefixReduction/latex/main.en.tex)<br>
G018 · 带显式前提的形式化归约 · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-blue-hecke-small-modulus-sign-prefixes)

</details>

<details>
<summary>送验被拒，已在本地修订导入 (2)</summary>

**[仿射剩余的六项恒等式](SurplusAffineIdentity/)**<br>
[Lean](SurplusAffineIdentity/lean/Conjectures/Goldbach/SurplusAffineIdentity.lean) · [中文 PDF](SurplusAffineIdentity/proof.pdf) · [中文 TeX](SurplusAffineIdentity/latex/main.tex) · [English PDF](SurplusAffineIdentity/proof.en.pdf) · [EN TeX](SurplusAffineIdentity/latex/main.en.tex)<br>
G018 · 送验被拒，已在本地修订导入 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d705401d90b3ad0222a507a2c4e34b684b2034f3) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-surplus-affine-identity)

**[仿射恒等式到剩余界的单侧传递](SurplusAffineTransfer/)**<br>
[Lean](SurplusAffineTransfer/lean/Conjectures/Goldbach/SurplusAffineTransfer.lean) · [中文 PDF](SurplusAffineTransfer/proof.pdf) · [中文 TeX](SurplusAffineTransfer/latex/main.tex) · [English PDF](SurplusAffineTransfer/proof.en.pdf) · [EN TeX](SurplusAffineTransfer/latex/main.en.tex)<br>
G018 · 送验被拒，已在本地修订导入 · [上游发布](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5da8a7f86e1342bdd968bee3596dfc6c68481de6) · [题面](https://www.goldbach.tech/api/v1/tasks/L-goldbach-surplus-affine-transfer)

</details>

## 来源记录

主声明、来源提交和 Lean 源文件的 SHA-256 见 [proofs.json](proofs.json)。上游发布链接指向平台采用的版本。各目录的 Lean 链接指向本归档保存的版本。

固定底数原根结论的归约已按精确类型在本地核验，完整入口调用上游已验收的三底数并集下界。

## 复编 Lean

锁定环境为 Lean 4.36.0 与 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。需要 Git、Python 3.10 或更新版本，以及可从命令行调用的 `lake`。复编脚本从固定的上游 Git 提交读取所需的公共 Lean 模块，再编译命题目录中的源码并输出公理清单。临时编译目录会自动清理。

```sh
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git ../goldbach-upstream
git -C ../goldbach-upstream checkout --detach 71f60b2c55155fe9162057ff40e0cc131f87a3f3
(cd ../goldbach-upstream/lean && lake exe cache get)
python3 check-lean.py LocalValuationCompression --upstream ../goldbach-upstream
```

已准备好的上游检出也可复用，只需包含上述提交及锁定的 Mathlib 缓存。将命令里的 `LocalValuationCompression` 换成对应命题目录名即可复编该结果。首次复编引用大型上游模块的命题会耗费较长时间。

增补条目的 `upstream_revision` 记录各自的上游提交。`archive_replay` 为 `true` 的入口可使用上面的脚本。其余条目的专用源码布局、版本和验证范围见清单与证明说明。

## 复编 PDF

在任意命题的 `latex/` 目录运行下列命令，PDF 输出到该命题目录。中文版使用 XeLaTeX、CTeX 和 Fandol 字体。英文版使用 pdfLaTeX 和 Latin Modern 字体。

```sh
latexmk -xelatex -jobname=proof -outdir=.. main.tex
latexmk -pdf -jobname=proof.en -outdir=.. main.en.tex
```

## 来源与署名

源码保留归档时的作者注明、模块和内容。上游源码及其改编部分沿用 Apache 2.0 许可。指定边界证明中的大周期辅助引理改编自 yuukiyuri-code 的上游贡献，短关系密度证明中的闭坏弧包夹模块改编自 quietsmile 的上游贡献。[上游仓库](https://github.com/CGandGameEngineLearner/goldbach-proofs) · [源码许可](LICENSE)

中英文说明由 Codex 根据 Lean 源码整理，具体依赖和出处见各篇参考文献。
