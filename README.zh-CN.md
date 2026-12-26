# Lean 证明与双语笔记

[English](README.md) · **简体中文** · [证明清单](proofs.json) · [复编 Lean](#复编-lean)

本归档依据 2026 年 12 月 12 日 23:35（北京时间）的工作台记录，收录 30 项 Lean 结果，涵盖哥德巴赫相关数论引理、孤独跑者和 Erdős #1191。其中 4 项由 EthyleneC2H4 获平台发布。每个目录以归档命题命名，内含 Lean 源码、AMS `amsart` 格式的中英文说明及对应 PDF。

## 按核验状态阅读

每一项都保留原有核验记录。先读对应的 PDF，再打开 Lean 文件与来源记录核对命题。

**示例**　[局部素数赋值压缩](LocalValuationCompression/) · [Lean](LocalValuationCompression/lean/Conjectures/LonelyRunner/LocalValuationCompression.lean) · [English PDF](LocalValuationCompression/proof.pdf) · [中文 PDF](LocalValuationCompression/proof.en.pdf)

<details>
<summary>本人获平台发布 (4)</summary>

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

## 复编 PDF

在任意命题的 `latex/` 目录运行下列命令，PDF 输出到该命题目录。中文版使用 XeLaTeX、CTeX 和 Fandol 字体。英文版使用 pdfLaTeX 和 Latin Modern 字体。

```sh
latexmk -xelatex -jobname=proof -outdir=.. main.tex
latexmk -pdf -jobname=proof.en -outdir=.. main.en.tex
```

## 来源与署名

源码保留归档时的作者注明、模块和内容。上游源码及其改编部分沿用 Apache 2.0 许可。指定边界证明中的大周期辅助引理改编自 yuukiyuri-code 的上游贡献，短关系密度证明中的闭坏弧包夹模块改编自 quietsmile 的上游贡献。[上游仓库](https://github.com/CGandGameEngineLearner/goldbach-proofs) · [源码许可](LICENSE)

中英文说明由 Codex 根据 Lean 源码整理，具体依赖和出处见各篇参考文献。
