# Lean proofs and bilingual notes

**English** · [简体中文](README.zh-CN.md) · [Manifest](proofs.json) · [Latest update](#latest-progress) · [Research progress](#new-local-proofs-and-research-progress) · [Recheck a proof](#recheck-a-lean-proof)

The archive contains 91 entries, including 9 results published by the platform under EthyleneC2H4. Each entry has Lean source and AMS proof notes in Chinese and English. The notes distinguish platform verification, public adoption, local replay, and external computation.

## Latest progress

The workspace checkpoint is December 30, 2026, at 00:57 China Standard Time. This update adds three kernel-accepted alternative proofs and one sharp reference-trace result for 13 to 16 states. Each directory includes detailed notes and replay inputs. [Neighbor prime grid](NeighborPrimeGridCriterion/) · [Eventual integer costs](IntegerCostEventualPeriod/) · [Sharp optimal-ray onset](OptimalRayThreshold/) · [Reference-trace limits](TmGoldbachReferenceTraceLimits/)

- The last 49 rows of BKLNW Table 8 and the upper part of its first row are linked to upstream Main. The remaining interval reduces to 224,000,001 integer endpoint tests. [Table 8 progress](BklnwTable8RowBounds/) · [Main reconstruction package](BklnwTable8RowBounds/checkpoints/main-link/)
- The linked BMOR blanket tail starts at $6.4\cdot10^{11}$, with a tighter constant from $1.7\cdot10^{12}$. The small-modulus and variable-width tails use the same reconstructed dependency. The linked Li–Liu short-divisor bound starts at $10^{30}$. [Blanket tail](BmorThm11PsiBlanket/) · [Small moduli](BmorPsiPerQSmall/) · [Variable width](BmorVariableWidthSmoothing/) · [Short divisors](LiLiuRampFloor/)
- External computation covers 17 rows of Büthe Table 1 through $8\cdot10^{14}$. The quotient-sieve check records 32 checkpoints and 34 extremal witnesses. The first-million square-root bound has a merged upstream split proposal. [Büthe Table 1](ButheTable1RowBounds/) · [Independent quotient checks](WeightedLegendrePrimeCounts/) · [Initial-million certificate](BmorThm19PsiSqrt/)
- The two-step cycle entry now links the platform's separately adopted 17-state halting machine and the follow-up reference-trace result. [Two-step cycle](TmGoldbach17BlankSearch/)

## Browse by verification status

Each entry retains the recorded verification status. Use the PDFs to read the argument, then compare the statement with its Lean source and provenance.

**Worked entry**　[Local Valuation Compression](LocalValuationCompression/) · [Lean](LocalValuationCompression/lean/Conjectures/LonelyRunner/LocalValuationCompression.lean) · [English PDF](LocalValuationCompression/proof.en.pdf) · [中文 PDF](LocalValuationCompression/proof.pdf)

<details>
<summary>Published by the platform under EthyleneC2H4 (9)</summary>

**[Local Valuation Compression](LocalValuationCompression/)**  
[Lean](LocalValuationCompression/lean/Conjectures/LonelyRunner/LocalValuationCompression.lean) · [English PDF](LocalValuationCompression/proof.en.pdf) · [EN TeX](LocalValuationCompression/latex/main.en.tex) · [中文 PDF](LocalValuationCompression/proof.pdf) · [中文 TeX](LocalValuationCompression/latex/main.tex)  
Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/42278d7b1679a331086400009b6b7d0f39e29c1c)

**[A Branch Certificate for a Pinned Face](PinnedFaceBranchCertificate/)**  
[Lean](PinnedFaceBranchCertificate/lean/Conjectures/LonelyRunner/PinnedFaceBranchCertificate.lean) · [English PDF](PinnedFaceBranchCertificate/proof.en.pdf) · [EN TeX](PinnedFaceBranchCertificate/latex/main.en.tex) · [中文 PDF](PinnedFaceBranchCertificate/proof.pdf) · [中文 TeX](PinnedFaceBranchCertificate/latex/main.tex)  
Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/86432d5b7057ce23683fa112d8c9314f71b8c4e9)

**[Finite Reduction of Homogeneous Divisibility Systems](HomogeneousDivisibilityReduction/)**  
[Lean](HomogeneousDivisibilityReduction/lean/Conjectures/LonelyRunner/HomogeneousDivisibilityReduction.lean) · [English PDF](HomogeneousDivisibilityReduction/proof.en.pdf) · [EN TeX](HomogeneousDivisibilityReduction/latex/main.en.tex) · [中文 PDF](HomogeneousDivisibilityReduction/proof.pdf) · [中文 TeX](HomogeneousDivisibilityReduction/latex/main.tex)  
Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/40abcdf02a79903f0c8803cbcb67f08438d2bec5)

**[A Weighted Short-Difference Certificate for Erdős #1191](E1191WeightedShortLagPrefixCertificate/)**  
[Lean](E1191WeightedShortLagPrefixCertificate/lean/Conjectures/Erdos/E1191WeightedShortLagPrefixCertificate.lean) · [English PDF](E1191WeightedShortLagPrefixCertificate/proof.en.pdf) · [EN TeX](E1191WeightedShortLagPrefixCertificate/latex/main.en.tex) · [中文 PDF](E1191WeightedShortLagPrefixCertificate/proof.pdf) · [中文 TeX](E1191WeightedShortLagPrefixCertificate/latex/main.tex)  
Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/3f5a99b61b559e661d4aadf54bf96bbf4de151e9)

**[Real-Cutoff Row Defects and Triple Smoothness Density](SmoothTriplesRealRowsToTripleLimit/)**<br>
[Lean](SmoothTriplesRealRowsToTripleLimit/lean/Conjectures/Erdos/SmoothTriplesRealRowsToTripleLimit.lean) · [English PDF](SmoothTriplesRealRowsToTripleLimit/proof.en.pdf) · [EN TeX](SmoothTriplesRealRowsToTripleLimit/latex/main.en.tex) · [中文 PDF](SmoothTriplesRealRowsToTripleLimit/proof.pdf) · [中文 TeX](SmoothTriplesRealRowsToTripleLimit/latex/main.tex)<br>
G012 · Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e28ee451393065708c4ae5ab505a65887f5d7831) · [Task](https://www.goldbach.tech/api/v1/tasks/L-erdos-smooth-triples-real-rows-to-triple-limit)

**[Excess Measure for Three Harmonic Groups](ThreeHarmonicGroupsExcessMeasure/)**<br>
[Lean](ThreeHarmonicGroupsExcessMeasure/lean/Conjectures/LonelyRunner/ThreeHarmonicGroupsExcessMeasure.lean) · [English PDF](ThreeHarmonicGroupsExcessMeasure/proof.en.pdf) · [EN TeX](ThreeHarmonicGroupsExcessMeasure/latex/main.en.tex) · [中文 PDF](ThreeHarmonicGroupsExcessMeasure/proof.pdf) · [中文 TeX](ThreeHarmonicGroupsExcessMeasure/latex/main.tex)<br>
G013 · Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ad67c684023d28c5cbad458cf72634bf70b8348c) · [Task](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-three-harmonic-groups-excess-measure)

**[Prime Support of Products of Positive Powers](BealRadSupport/)**<br>
[Lean](BealRadSupport/lean/Conjectures/Goldbach/BealRadSupport.lean) · [English PDF](BealRadSupport/proof.en.pdf) · [EN TeX](BealRadSupport/latex/main.en.tex) · [中文 PDF](BealRadSupport/proof.pdf) · [中文 TeX](BealRadSupport/latex/main.tex)<br>
G015 · Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c575aa86bf97d4183a2f59c5c695de4b0a4f4bbd) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-beal-rad-support)

**[A Semiprime Quadratic Criterion for Goldbach Representations](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/)**<br>
[Lean](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/lean/Conjectures/Goldbach/AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv.lean) · [English PDF](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/proof.en.pdf) · [EN TeX](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/latex/main.en.tex) · [中文 PDF](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/proof.pdf) · [中文 TeX](AgfPolySemiprimeQuadraticReducibilityGoldbachEquiv/latex/main.tex)<br>
G017 · Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cedfa86efc157e8822a849d9c644c49088dcf535) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-agf-poly-semiprime-quadratic-reducibility-goldbach-equiv)

**[Eventual Goldbach and an Orbit from Some Positive Start](LiJiaminEventualOrbitIff/)**<br>
[Lean](LiJiaminEventualOrbitIff/lean/Conjectures/Goldbach/LiJiaminEventualOrbitIff.lean) · [English PDF](LiJiaminEventualOrbitIff/proof.en.pdf) · [EN TeX](LiJiaminEventualOrbitIff/latex/main.en.tex) · [中文 PDF](LiJiaminEventualOrbitIff/proof.pdf) · [中文 TeX](LiJiaminEventualOrbitIff/latex/main.tex)<br>
G018 · Published by the platform under EthyleneC2H4 · [Platform publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d0bf7565cf58b4903b9c1cb99f1e6b23141fd743) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-jiamin-eventual-orbit-iff)

</details>

<details>
<summary>Locally verified intermediate result (11)</summary>

**[An Upper Bound for the Number of Ordered Prime Triples](OrderedFactorTriplesMassBound/)**  
[Lean](OrderedFactorTriplesMassBound/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/OrderedTripleMass.lean) · [English PDF](OrderedFactorTriplesMassBound/proof.en.pdf) · [EN TeX](OrderedFactorTriplesMassBound/latex/main.en.tex) · [中文 PDF](OrderedFactorTriplesMassBound/proof.pdf) · [中文 TeX](OrderedFactorTriplesMassBound/latex/main.tex)  
Locally verified intermediate result

**[A Pan Remainder Bound for the Switched Prime-Triple Count](SwitchedTriplePanEstimate/)**  
[Lean](SwitchedTriplePanEstimate/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/TriplePanEstimate.lean) · [English PDF](SwitchedTriplePanEstimate/proof.en.pdf) · [EN TeX](SwitchedTriplePanEstimate/latex/main.en.tex) · [中文 PDF](SwitchedTriplePanEstimate/proof.pdf) · [中文 TeX](SwitchedTriplePanEstimate/latex/main.tex)  
Locally verified intermediate result

**[A Weighted Pan Remainder Bound with a Common Main Term](WeightedAbsPanCommonPool/)**  
[Lean](WeightedAbsPanCommonPool/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/CommonMassPan.lean) · [English PDF](WeightedAbsPanCommonPool/proof.en.pdf) · [EN TeX](WeightedAbsPanCommonPool/latex/main.en.tex) · [中文 PDF](WeightedAbsPanCommonPool/proof.pdf) · [中文 TeX](WeightedAbsPanCommonPool/latex/main.tex)  
Locally verified intermediate result

**[A Rough-Sieve Lower Bound from a Signed Rosser Tail](RoughSieveLowerOfRosserTail/)**  
[Lean](RoughSieveLowerOfRosserTail/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup/LowerSieveWeights.lean) · [English PDF](RoughSieveLowerOfRosserTail/proof.en.pdf) · [EN TeX](RoughSieveLowerOfRosserTail/latex/main.en.tex) · [中文 PDF](RoughSieveLowerOfRosserTail/proof.pdf) · [中文 TeX](RoughSieveLowerOfRosserTail/latex/main.tex)  
Locally verified intermediate result

**[Chen Witness Counting with Eight-Band Weights](EightBandWitnessCount/)**  
[Lean](EightBandWitnessCount/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/EightBandWeight.lean) · [English PDF](EightBandWitnessCount/proof.en.pdf) · [EN TeX](EightBandWitnessCount/latex/main.en.tex) · [中文 PDF](EightBandWitnessCount/proof.pdf) · [中文 TeX](EightBandWitnessCount/latex/main.tex)  
Locally verified intermediate result

**[A Shifted-Prime Remainder Below the Half Level](SubhalfShiftedPrimeRemainder/)**  
[Lean](SubhalfShiftedPrimeRemainder/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/SubhalfRemainder.lean) · [English PDF](SubhalfShiftedPrimeRemainder/proof.en.pdf) · [EN TeX](SubhalfShiftedPrimeRemainder/latex/main.en.tex) · [中文 PDF](SubhalfShiftedPrimeRemainder/proof.pdf) · [中文 TeX](SubhalfShiftedPrimeRemainder/latex/main.tex)  
Locally verified intermediate result

**[Remainders and Main-Term Replacement in Chen's First Marked Band](FirstMarkedBandRemainder/)**  
[Lean](FirstMarkedBandRemainder/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/FirstMarkedBand.lean) · [English PDF](FirstMarkedBandRemainder/proof.en.pdf) · [EN TeX](FirstMarkedBandRemainder/latex/main.en.tex) · [中文 PDF](FirstMarkedBandRemainder/proof.pdf) · [中文 TeX](FirstMarkedBandRemainder/latex/main.tex)  
Locally verified intermediate result

**[The Arithmetic Main Term for Chen's First Singleton Band](FirstSingletonArithmeticMain/)**  
[Lean](FirstSingletonArithmeticMain/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/FirstSingleQuadrature.lean) · [English PDF](FirstSingletonArithmeticMain/proof.en.pdf) · [EN TeX](FirstSingletonArithmeticMain/latex/main.en.tex) · [中文 PDF](FirstSingletonArithmeticMain/proof.pdf) · [中文 TeX](FirstSingletonArithmeticMain/latex/main.tex)  
Locally verified intermediate result

**[A Counting Bound for Chen's First Singleton Debit](FirstSingletonDebitBound/)**  
[Lean](FirstSingletonDebitBound/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/FirstSingleCount.lean) · [English PDF](FirstSingletonDebitBound/proof.en.pdf) · [EN TeX](FirstSingletonDebitBound/latex/main.en.tex) · [中文 PDF](FirstSingletonDebitBound/proof.pdf) · [中文 TeX](FirstSingletonDebitBound/latex/main.tex)  
Locally verified intermediate result

**[The Arithmetic Main Term for Chen's Second Singleton Band](SecondSingletonArithmeticMain/)**  
[Lean](SecondSingletonArithmeticMain/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/SecondSingleQuadrature.lean) · [English PDF](SecondSingletonArithmeticMain/proof.en.pdf) · [EN TeX](SecondSingletonArithmeticMain/latex/main.en.tex) · [中文 PDF](SecondSingletonArithmeticMain/proof.pdf) · [中文 TeX](SecondSingletonArithmeticMain/latex/main.tex)  
Locally verified intermediate result

**[A Rosser Upper-Sieve Bound with a Signed Remainder](SecondSingletonSignedSieve/)**  
[Lean](SecondSingletonSignedSieve/lean/Conjectures/Goldbach/WeakChenUnrestrictedComplementMass/SecondSingleSigned.lean) · [English PDF](SecondSingletonSignedSieve/proof.en.pdf) · [EN TeX](SecondSingletonSignedSieve/latex/main.en.tex) · [中文 PDF](SecondSingletonSignedSieve/proof.pdf) · [中文 TeX](SecondSingletonSignedSieve/latex/main.tex)  
Locally verified intermediate result

</details>

<details>
<summary>Locally verified (8)</summary>

**[Factorial Multiplicity in Five-Band Squarefree Factorizations](PortWangSquarefreeOccupationFactorialCount/)**  
[Lean](PortWangSquarefreeOccupationFactorialCount/lean/Conjectures/Goldbach/PortWangSquarefreeOccupationFactorialCount.lean) · [English PDF](PortWangSquarefreeOccupationFactorialCount/proof.en.pdf) · [EN TeX](PortWangSquarefreeOccupationFactorialCount/latex/main.en.tex) · [中文 PDF](PortWangSquarefreeOccupationFactorialCount/proof.pdf) · [中文 TeX](PortWangSquarefreeOccupationFactorialCount/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/4b7de3ff8dbd615354201602ce8081ca49448d3d)

**[The Radical Under Common Scaling](AlpogeProbeMarkedPrimitiveLoss/)**  
[Lean](AlpogeProbeMarkedPrimitiveLoss/lean/Conjectures/Goldbach/AlpogeProbeMarkedPrimitiveLoss.lean) · [English PDF](AlpogeProbeMarkedPrimitiveLoss/proof.en.pdf) · [EN TeX](AlpogeProbeMarkedPrimitiveLoss/latex/main.en.tex) · [中文 PDF](AlpogeProbeMarkedPrimitiveLoss/proof.pdf) · [中文 TeX](AlpogeProbeMarkedPrimitiveLoss/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1c313f480de12e5debc62475632c43618df487ae)

**[A Tail Bound for Large Square Divisors](AlpogeProbeMarkedAbundantTail/)**  
[Lean](AlpogeProbeMarkedAbundantTail/lean/Conjectures/Goldbach/AlpogeProbeMarkedAbundantTail.lean) · [English PDF](AlpogeProbeMarkedAbundantTail/proof.en.pdf) · [EN TeX](AlpogeProbeMarkedAbundantTail/latex/main.en.tex) · [中文 PDF](AlpogeProbeMarkedAbundantTail/proof.pdf) · [中文 TeX](AlpogeProbeMarkedAbundantTail/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/40b6a89573d41b67534e7191275a2471fd980b97)

**[Lifting a Singular Quadratic Root](AlpogeProbeLiftSingularFan/)**  
[Lean](AlpogeProbeLiftSingularFan/lean/Conjectures/Goldbach/AlpogeProbeLiftSingularFan.lean) · [English PDF](AlpogeProbeLiftSingularFan/proof.en.pdf) · [EN TeX](AlpogeProbeLiftSingularFan/latex/main.en.tex) · [中文 PDF](AlpogeProbeLiftSingularFan/proof.pdf) · [中文 TeX](AlpogeProbeLiftSingularFan/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c5bf68d44acf9224162f8c28c2e36f3760828fd3)

**[Counting Roots of a Quadratic Congruence Modulo Prime Powers](AlpogeProbeLiftRootCensus/)**  
[Lean](AlpogeProbeLiftRootCensus/lean/Conjectures/Goldbach/AlpogeProbeLiftRootCensus.lean) · [English PDF](AlpogeProbeLiftRootCensus/proof.en.pdf) · [EN TeX](AlpogeProbeLiftRootCensus/latex/main.en.tex) · [中文 PDF](AlpogeProbeLiftRootCensus/proof.pdf) · [中文 TeX](AlpogeProbeLiftRootCensus/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e3c5d747998752e0caaae92168da771931d541f7)

**[An Additive Energy Bound for Goldbach Prime Pairs](AlpogeProbePairAdditiveEnergy/)**  
[Lean](AlpogeProbePairAdditiveEnergy/lean/Conjectures/Goldbach/AlpogeProbePairAdditiveEnergy.lean) · [English PDF](AlpogeProbePairAdditiveEnergy/proof.en.pdf) · [EN TeX](AlpogeProbePairAdditiveEnergy/latex/main.en.tex) · [中文 PDF](AlpogeProbePairAdditiveEnergy/proof.pdf) · [中文 TeX](AlpogeProbePairAdditiveEnergy/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8c9eb62ef7117768b51178c93cf458edf041b69d)

**[Lower Density of Good Times Under Short Relations](ShortRelationsLowerDensity/)**  
[Lean](ShortRelationsLowerDensity/lean/Conjectures/LonelyRunner/ShortRelationsLowerDensity.lean) · [English PDF](ShortRelationsLowerDensity/proof.en.pdf) · [EN TeX](ShortRelationsLowerDensity/latex/main.en.tex) · [中文 PDF](ShortRelationsLowerDensity/proof.pdf) · [中文 TeX](ShortRelationsLowerDensity/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/470a2fcb12e2ecd2e4488a8a02c028150010d683)

**[A Common-Unit Coefficient Bound from Short Relations](ShortRelationCommonUnitCoefficientBound/)**  
[Lean](ShortRelationCommonUnitCoefficientBound/lean/Conjectures/LonelyRunner/ShortRelationCommonUnitCoefficientBound.lean) · [English PDF](ShortRelationCommonUnitCoefficientBound/proof.en.pdf) · [EN TeX](ShortRelationCommonUnitCoefficientBound/latex/main.en.tex) · [中文 PDF](ShortRelationCommonUnitCoefficientBound/proof.pdf) · [中文 TeX](ShortRelationCommonUnitCoefficientBound/latex/main.tex)  
Locally verified · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/14d9b259cd94796f988f76bd0b770635741524b2)

</details>

<details>
<summary>Locally verified strengthening (4)</summary>

**[A Sharper Dimension Bound for Homogeneous Divisibility Reduction](TighterHomogeneousDivisibilityReduction/)**  
[Lean](TighterHomogeneousDivisibilityReduction/lean/Tighter.lean) · [English PDF](TighterHomogeneousDivisibilityReduction/proof.en.pdf) · [EN TeX](TighterHomogeneousDivisibilityReduction/latex/main.en.tex) · [中文 PDF](TighterHomogeneousDivisibilityReduction/proof.pdf) · [中文 TeX](TighterHomogeneousDivisibilityReduction/latex/main.tex)  
Locally verified strengthening

**[Stronger Lower Bounds for the Density of Good Times](StrongerShortRelationsLowerDensity/)**  
[Lean](StrongerShortRelationsLowerDensity/lean/Stronger.lean) · [English PDF](StrongerShortRelationsLowerDensity/proof.en.pdf) · [EN TeX](StrongerShortRelationsLowerDensity/latex/main.en.tex) · [中文 PDF](StrongerShortRelationsLowerDensity/proof.pdf) · [中文 TeX](StrongerShortRelationsLowerDensity/latex/main.tex)  
Locally verified strengthening

**[An Additive Energy Bound Without a Parity Restriction](PairEnergyAllN/)**  
[Lean](PairEnergyAllN/lean/AllN.lean) · [English PDF](PairEnergyAllN/proof.en.pdf) · [EN TeX](PairEnergyAllN/latex/main.en.tex) · [中文 PDF](PairEnergyAllN/proof.pdf) · [中文 TeX](PairEnergyAllN/latex/main.tex)  
Locally verified strengthening

**[The Common-Unit Coefficient Bound for Every Prime Modulus](ShortRelationCommonUnitCoefficientBoundAllPrimes/)**  
[Lean](ShortRelationCommonUnitCoefficientBoundAllPrimes/lean/AllPrimes.lean) · [English PDF](ShortRelationCommonUnitCoefficientBoundAllPrimes/proof.en.pdf) · [EN TeX](ShortRelationCommonUnitCoefficientBoundAllPrimes/latex/main.en.tex) · [中文 PDF](ShortRelationCommonUnitCoefficientBoundAllPrimes/proof.pdf) · [中文 TeX](ShortRelationCommonUnitCoefficientBoundAllPrimes/latex/main.tex)  
Locally verified strengthening

</details>

<details>
<summary>Independent proof, platform kernel checked (2)</summary>

**[A Lower Bound for Granville's Prime-Band Distance](GranvillePrimeBandDistance/)**  
[Lean](GranvillePrimeBandDistance/lean/Conjectures/Goldbach/GranvillePrimeBandDistance.lean) · [English PDF](GranvillePrimeBandDistance/proof.en.pdf) · [EN TeX](GranvillePrimeBandDistance/latex/main.en.tex) · [中文 PDF](GranvillePrimeBandDistance/proof.pdf) · [中文 TeX](GranvillePrimeBandDistance/latex/main.tex)  
Independent proof, platform kernel checked · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ca391aafa825a7481d3cd4527373032bc8fd8f36)

**[Counting Closed Bad-Arc Hits on a Face Subgrid](FaceSubgridClosedBadCount/)**  
[Lean](FaceSubgridClosedBadCount/lean/Conjectures/LonelyRunner/FaceSubgridClosedBadCount.lean) · [English PDF](FaceSubgridClosedBadCount/proof.en.pdf) · [EN TeX](FaceSubgridClosedBadCount/latex/main.en.tex) · [中文 PDF](FaceSubgridClosedBadCount/proof.pdf) · [中文 TeX](FaceSubgridClosedBadCount/latex/main.tex)  
Independent proof, platform kernel checked · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/7dc0e934a2d5a950478b9438e82ea8af04ed2811)

</details>

<details>
<summary>Local reduction with a verified upstream input (1)</summary>

**[A Fixed Base in the Three-Base Primitive Root Bound](HeathBrownArtinFixedBaseLimsup/)**  
[Lean](HeathBrownArtinFixedBaseLimsup/lean/Conjectures/Goldbach/HeathBrownArtinFixedBaseLimsup.lean) · [English PDF](HeathBrownArtinFixedBaseLimsup/proof.en.pdf) · [EN TeX](HeathBrownArtinFixedBaseLimsup/latex/main.en.tex) · [中文 PDF](HeathBrownArtinFixedBaseLimsup/proof.pdf) · [中文 TeX](HeathBrownArtinFixedBaseLimsup/latex/main.tex)  
Local reduction with a verified upstream input · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9)

</details>

## New local proofs and research progress

Successive versions for the same target share a directory. Each note records its verified range, external computations or hypotheses, and submission outcome where applicable.

<details>
<summary>Independent proof with platform acceptance, superseded (6)</summary>

**[A Common-Divisor Bound for Squarefree Kloosterman Sums](SquarefreeKloostermanCommonDivisor/)**<br>
[Lean](SquarefreeKloostermanCommonDivisor/lean/Conjectures/Goldbach/SquarefreeKloostermanCommonDivisor.lean) · [English PDF](SquarefreeKloostermanCommonDivisor/proof.en.pdf) · [EN TeX](SquarefreeKloostermanCommonDivisor/latex/main.en.tex) · [中文 PDF](SquarefreeKloostermanCommonDivisor/proof.pdf) · [中文 TeX](SquarefreeKloostermanCommonDivisor/latex/main.tex)<br>
G015 · Independent proof with platform acceptance, superseded · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/59a5eb447b8d79e8ee46e54b35d171a7cc349209) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-squarefree-kloosterman-common-divisor)

**[A Zero Criterion for Rationally Twisted Goldbach Sums](RationalTwistedGoldbachZeroTest/)**<br>
[Lean](RationalTwistedGoldbachZeroTest/lean/Conjectures/Goldbach/RationalTwistedGoldbachZeroTest.lean) · [English PDF](RationalTwistedGoldbachZeroTest/proof.en.pdf) · [EN TeX](RationalTwistedGoldbachZeroTest/latex/main.en.tex) · [中文 PDF](RationalTwistedGoldbachZeroTest/proof.pdf) · [中文 TeX](RationalTwistedGoldbachZeroTest/latex/main.tex)<br>
G016 · Independent proof with platform acceptance, superseded · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8e46e1a0f10359557de9f5d03ba4ace0472d89f1) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rational-twisted-goldbach-zero-test)

**[Goldbach Exceptions for a Moving Fourier Cutoff](RedMovingCutoffGoldbachExceptions/)**<br>
[Lean](RedMovingCutoffGoldbachExceptions/lean/Conjectures/Goldbach/RedMovingCutoffGoldbachExceptions.lean) · [English PDF](RedMovingCutoffGoldbachExceptions/proof.en.pdf) · [EN TeX](RedMovingCutoffGoldbachExceptions/latex/main.en.tex) · [中文 PDF](RedMovingCutoffGoldbachExceptions/proof.pdf) · [中文 TeX](RedMovingCutoffGoldbachExceptions/latex/main.tex)<br>
G016 · Independent proof with platform acceptance, superseded · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d3580173718b10e561f79bbb9183403471a752c8) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-moving-cutoff-goldbach-exceptions)

**[The Neighbor Prime Grid Criterion and Sharp Centers](NeighborPrimeGridCriterion/)**<br>
[Lean](NeighborPrimeGridCriterion/lean/NeighborPrimeGridCriterion.lean) · [English PDF](NeighborPrimeGridCriterion/proof.en.pdf) · [EN TeX](NeighborPrimeGridCriterion/latex/main.en.tex) · [中文 PDF](NeighborPrimeGridCriterion/proof.pdf) · [中文 TeX](NeighborPrimeGridCriterion/latex/main.tex)<br>
G018 · Independent proof with platform acceptance, superseded · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fbc0edec7ecfe3ab66b1373e17553ffd3939a185) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-neighbor-prime-grid-criterion)

**[Eventual Periodicity of Integer Costs and Its Sharp Onset](IntegerCostEventualPeriod/)**<br>
[Lean](IntegerCostEventualPeriod/lean/IntegerCostEventualPeriod.lean) · [English PDF](IntegerCostEventualPeriod/proof.en.pdf) · [EN TeX](IntegerCostEventualPeriod/latex/main.en.tex) · [中文 PDF](IntegerCostEventualPeriod/proof.pdf) · [中文 TeX](IntegerCostEventualPeriod/latex/main.tex)<br>
G018 · Independent proof with platform acceptance, superseded · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/72e32a81c6b08d5482ee2d009d1107fe2d9c6a0f) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-integer-cost-eventual-period)

**[The Sharp Uniform Onset for Optimal Steps on a Three-Equation Ray](OptimalRayThreshold/)**<br>
[Lean](OptimalRayThreshold/lean/OptimalRayThreshold.lean) · [English PDF](OptimalRayThreshold/proof.en.pdf) · [EN TeX](OptimalRayThreshold/latex/main.en.tex) · [中文 PDF](OptimalRayThreshold/proof.pdf) · [中文 TeX](OptimalRayThreshold/latex/main.tex)<br>
G018 · Independent proof with platform acceptance, superseded · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/aef499ecf9079832d091fe15584d05b70e86322b) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-optimal-ray-threshold)

</details>

<details>
<summary>Complete local proof (7)</summary>

**[The Sparse Eleven-Coordinate Binary Grid](SparseElevenBinaryGrid/)**<br>
[Lean](SparseElevenBinaryGrid/lean/Conjectures/LonelyRunner/SparseElevenBinaryGrid.lean) · [English PDF](SparseElevenBinaryGrid/proof.en.pdf) · [EN TeX](SparseElevenBinaryGrid/latex/main.en.tex) · [中文 PDF](SparseElevenBinaryGrid/proof.pdf) · [中文 TeX](SparseElevenBinaryGrid/latex/main.tex)<br>
G009 · Complete local proof · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/55f50b18638231ac30751967727f703d6e03c08f) · [Task](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-sparse-eleven-binary-grid)

**[A Finite Overlap Penalty for Consecutive Triples](SmoothTriplesOverlapPenalty/)**<br>
[Lean](SmoothTriplesOverlapPenalty/lean/Conjectures/Erdos/SmoothTriplesOverlapPenalty.lean) · [English PDF](SmoothTriplesOverlapPenalty/proof.en.pdf) · [EN TeX](SmoothTriplesOverlapPenalty/latex/main.en.tex) · [中文 PDF](SmoothTriplesOverlapPenalty/proof.pdf) · [中文 TeX](SmoothTriplesOverlapPenalty/latex/main.tex)<br>
G011 · Complete local proof · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/9e6c312e04fa71a3c3f5d574261da58a3de08b42) · [Task](https://www.goldbach.tech/api/v1/tasks/L-erdos-smooth-triples-overlap-penalty)

**[Private Prime Support in Logarithmically Many Shifts](LinnikLogarithmicPrivateSupport/)**<br>
[Lean](LinnikLogarithmicPrivateSupport/lean/Conjectures/Goldbach/LinnikLogarithmicPrivateSupport.lean) · [English PDF](LinnikLogarithmicPrivateSupport/proof.en.pdf) · [EN TeX](LinnikLogarithmicPrivateSupport/latex/main.en.tex) · [中文 PDF](LinnikLogarithmicPrivateSupport/proof.pdf) · [中文 TeX](LinnikLogarithmicPrivateSupport/latex/main.tex)<br>
G012 · Complete local proof · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/be91ac27d7a8efb00c056698a7a4a8b70402e5d1) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-linnik-logarithmic-private-support)

**[Sidon Residue Energy with Adaptive Moduli](SidonAdaptiveModuliResidueEnergy/)**<br>
[Lean](SidonAdaptiveModuliResidueEnergy/lean/Conjectures/Erdos/SidonAdaptiveModuliResidueEnergy.lean) · [English PDF](SidonAdaptiveModuliResidueEnergy/proof.en.pdf) · [EN TeX](SidonAdaptiveModuliResidueEnergy/latex/main.en.tex) · [中文 PDF](SidonAdaptiveModuliResidueEnergy/proof.pdf) · [中文 TeX](SidonAdaptiveModuliResidueEnergy/latex/main.tex)<br>
G013 · Complete local proof · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8575b510081328607a408839ea9f426eca8bf5fe) · [Task](https://www.goldbach.tech/api/v1/tasks/L-erdos-sidon-adaptive-moduli-residue-energy)

**[A Common Safe Seed for Two Consecutive Drifts](ConsecutiveDriftsAdmitASafeSeed/)**<br>
[Lean](ConsecutiveDriftsAdmitASafeSeed/lean/Conjectures/LonelyRunner/ConsecutiveDriftsAdmitASafeSeed.lean) · [English PDF](ConsecutiveDriftsAdmitASafeSeed/proof.en.pdf) · [EN TeX](ConsecutiveDriftsAdmitASafeSeed/latex/main.en.tex) · [中文 PDF](ConsecutiveDriftsAdmitASafeSeed/proof.pdf) · [中文 TeX](ConsecutiveDriftsAdmitASafeSeed/latex/main.tex)<br>
G013 · Complete local proof · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/be5228433eb5deab531f09f164711524ce2903de) · [Task](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-consecutive-drifts-admit-a-safe-seed)

**[The Five-Strip Prefix Bound Modulo 443](FivePrefixBoundForDistinctUndoubledStrips/)**<br>
[Lean](FivePrefixBoundForDistinctUndoubledStrips/lean/Conjectures/LonelyRunner/FivePrefixBoundForDistinctUndoubledStrips.lean) · [English PDF](FivePrefixBoundForDistinctUndoubledStrips/proof.en.pdf) · [EN TeX](FivePrefixBoundForDistinctUndoubledStrips/latex/main.en.tex) · [中文 PDF](FivePrefixBoundForDistinctUndoubledStrips/proof.pdf) · [中文 TeX](FivePrefixBoundForDistinctUndoubledStrips/latex/main.tex)<br>
G014 · Complete local proof · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/a8a8db0d87de2f782c08e732ac3fbfd6c42e85d8) · [Task](https://www.goldbach.tech/api/v1/tasks/L-lonely-runner-five-prefix-bound-for-distinct-undoubled-strips)

**[The Orbit from Seven and Strong Goldbach](LiJiaminSevenOrbitIff/)**<br>
[Lean](LiJiaminSevenOrbitIff/lean/Conjectures/Goldbach/LiJiaminSevenOrbitIff.lean) · [English PDF](LiJiaminSevenOrbitIff/proof.en.pdf) · [EN TeX](LiJiaminSevenOrbitIff/latex/main.en.tex) · [中文 PDF](LiJiaminSevenOrbitIff/proof.pdf) · [中文 TeX](LiJiaminSevenOrbitIff/latex/main.tex)<br>
G018 · Complete local proof · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b87249f48a48846813581f81290b34f189615af1) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-jiamin-seven-orbit-iff)

</details>

<details>
<summary>Complete proof of a proposed statement, locally checked (11)</summary>

**[Four-Phase Extraction for a Complex Matrix](LiLiuSampleFourPhaseExtraction/)**<br>
[Lean](LiLiuSampleFourPhaseExtraction/lean/Conjectures/Goldbach/LiLiuSampleFourPhaseExtraction.lean) · [English PDF](LiLiuSampleFourPhaseExtraction/proof.en.pdf) · [EN TeX](LiLiuSampleFourPhaseExtraction/latex/main.en.tex) · [中文 PDF](LiLiuSampleFourPhaseExtraction/proof.pdf) · [中文 TeX](LiLiuSampleFourPhaseExtraction/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked

**[Image Energy Controls a Hilbert Spectral Tail](LiLiuCImageEnergyTailBridge/)**<br>
[Lean](LiLiuCImageEnergyTailBridge/lean/Conjectures/Goldbach/LiLiuCImageEnergyTailBridge.lean) · [English PDF](LiLiuCImageEnergyTailBridge/proof.en.pdf) · [EN TeX](LiLiuCImageEnergyTailBridge/latex/main.en.tex) · [中文 PDF](LiLiuCImageEnergyTailBridge/proof.pdf) · [中文 TeX](LiLiuCImageEnergyTailBridge/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked

**[The Rational Normal-Equation Residual](LiLiuWindowRationalNormalResidual/)**<br>
[Lean](LiLiuWindowRationalNormalResidual/lean/Conjectures/Goldbach/LiLiuWindowRationalNormalResidual.lean) · [English PDF](LiLiuWindowRationalNormalResidual/proof.en.pdf) · [EN TeX](LiLiuWindowRationalNormalResidual/latex/main.en.tex) · [中文 PDF](LiLiuWindowRationalNormalResidual/proof.pdf) · [中文 TeX](LiLiuWindowRationalNormalResidual/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked

**[The Exact Chebyshev Gap Maximum and the Pan Prime-Power Correction](FrontierPanPrimePowerCorrectionOneLog/)**<br>
[Lean](FrontierPanPrimePowerCorrectionOneLog/lean/FrontierPanPrimePowerCorrectionOneLog.lean) · [English PDF](FrontierPanPrimePowerCorrectionOneLog/proof.en.pdf) · [EN TeX](FrontierPanPrimePowerCorrectionOneLog/latex/main.en.tex) · [中文 PDF](FrontierPanPrimePowerCorrectionOneLog/proof.pdf) · [中文 TeX](FrontierPanPrimePowerCorrectionOneLog/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-prime-power-correction-one-log)

**[Odd-Part Prime Reflection in the Pan Sum](FrontierPanOddPrimeReflections/)**<br>
[Lean](FrontierPanOddPrimeReflections/lean/FrontierPanOddPrimeReflections.lean) · [English PDF](FrontierPanOddPrimeReflections/proof.en.pdf) · [EN TeX](FrontierPanOddPrimeReflections/latex/main.en.tex) · [中文 PDF](FrontierPanOddPrimeReflections/proof.pdf) · [中文 TeX](FrontierPanOddPrimeReflections/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-odd-prime-reflections)

**[Signed Pan Tails at Positive Parameters](FrontierPanPositiveSignedTails/)**<br>
[Lean](FrontierPanPositiveSignedTails/lean/FrontierPanPositiveSignedTails.lean) · [English PDF](FrontierPanPositiveSignedTails/proof.en.pdf) · [EN TeX](FrontierPanPositiveSignedTails/latex/main.en.tex) · [中文 PDF](FrontierPanPositiveSignedTails/proof.pdf) · [中文 TeX](FrontierPanPositiveSignedTails/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-positive-signed-tails)

**[A Cubic Lower Bound for the GN45 Ladder Recurrence](Gn45LadderCubicBound/)**<br>
[Lean](Gn45LadderCubicBound/lean/Gn45LadderCubicBound.lean) · [English PDF](Gn45LadderCubicBound/proof.en.pdf) · [EN TeX](Gn45LadderCubicBound/latex/main.en.tex) · [中文 PDF](Gn45LadderCubicBound/proof.pdf) · [中文 TeX](Gn45LadderCubicBound/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-cubic-bound)

**[Transferring a Dyadic Mean Square to GN45 Failure Counts](Gn45LadderMeanSquareTransfer/)**<br>
[Lean](Gn45LadderMeanSquareTransfer/lean/Gn45LadderMeanSquareTransfer.lean) · [English PDF](Gn45LadderMeanSquareTransfer/proof.en.pdf) · [EN TeX](Gn45LadderMeanSquareTransfer/latex/main.en.tex) · [中文 PDF](Gn45LadderMeanSquareTransfer/proof.pdf) · [中文 TeX](Gn45LadderMeanSquareTransfer/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-mean-square-transfer)

**[Counting Successful GN45 Centers from Prime Counts](Gn45LadderPrimeCount/)**<br>
[Lean](Gn45LadderPrimeCount/lean/Gn45LadderPrimeCount.lean) · [English PDF](Gn45LadderPrimeCount/proof.en.pdf) · [EN TeX](Gn45LadderPrimeCount/latex/main.en.tex) · [中文 PDF](Gn45LadderPrimeCount/proof.pdf) · [中文 TeX](Gn45LadderPrimeCount/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-prime-count)

**[The Singular-Series Product in a GN45 Window](Gn45LadderSingularProduct/)**<br>
[Lean](Gn45LadderSingularProduct/lean/Gn45LadderSingularProduct.lean) · [English PDF](Gn45LadderSingularProduct/proof.en.pdf) · [EN TeX](Gn45LadderSingularProduct/latex/main.en.tex) · [中文 PDF](Gn45LadderSingularProduct/proof.pdf) · [中文 TeX](Gn45LadderSingularProduct/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-ladder-singular-product)

**[A Successful GN45 Center Near a Prime Sum](Gn45NearbyPrimeSum/)**<br>
[Lean](Gn45NearbyPrimeSum/lean/Gn45NearbyPrimeSum.lean) · [English PDF](Gn45NearbyPrimeSum/proof.en.pdf) · [EN TeX](Gn45NearbyPrimeSum/latex/main.en.tex) · [中文 PDF](Gn45NearbyPrimeSum/proof.pdf) · [中文 TeX](Gn45NearbyPrimeSum/latex/main.tex)<br>
G018 · Complete proof of a proposed statement, locally checked · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-nearby-prime-sum)

</details>

<details>
<summary>Verified partial result (10)</summary>

**[Li's S2 Lower Bound and the High-Modulus Input](WeakChenLi2026S2SieveLower/)**<br>
[Lean](WeakChenLi2026S2SieveLower/lean/LiS2Direct.lean) · [English PDF](WeakChenLi2026S2SieveLower/proof.en.pdf) · [EN TeX](WeakChenLi2026S2SieveLower/latex/main.en.tex) · [中文 PDF](WeakChenLi2026S2SieveLower/proof.pdf) · [中文 TeX](WeakChenLi2026S2SieveLower/latex/main.tex)<br>
G010 · Verified partial result · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c932d6433d35d09441b31cff61dcb953a4fe1dc5) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-weak-chen-li2026-s2-sieve-lower)

**[Branch and Reachability Checks for an 18-State Candidate](Tm18BranchAudit/)**<br>
[Lean](Tm18BranchAudit/lean/Tm18BranchAudit.lean) · [English PDF](Tm18BranchAudit/proof.en.pdf) · [EN TeX](Tm18BranchAudit/latex/main.en.tex) · [中文 PDF](Tm18BranchAudit/proof.pdf) · [中文 TeX](Tm18BranchAudit/latex/main.tex)<br>
G015 · Verified partial result · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach18-behavior-challenge)

**[Cutoff Replacement in the Left Affine Mixed Term](SurplusAffineMixedLeft/)**<br>
[Lean](SurplusAffineMixedLeft/lean/Conjectures/Goldbach/SurplusAffineMixedLeft.lean) · [English PDF](SurplusAffineMixedLeft/proof.en.pdf) · [EN TeX](SurplusAffineMixedLeft/latex/main.en.tex) · [中文 PDF](SurplusAffineMixedLeft/proof.pdf) · [中文 TeX](SurplusAffineMixedLeft/latex/main.tex)<br>
G018 · Verified partial result · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b0a930c2d93536305cfa1b40c4a899ac57e4dc81) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-surplus-affine-mixed-left)

**[Boundary Reduction for the DSW Short-Frequency Kernel](DswStepCuspShortBlock/)**<br>
[Lean](DswStepCuspShortBlock/lean/ProductBoundary.lean) · [English PDF](DswStepCuspShortBlock/proof.en.pdf) · [EN TeX](DswStepCuspShortBlock/latex/main.en.tex) · [中文 PDF](DswStepCuspShortBlock/proof.pdf) · [中文 TeX](DswStepCuspShortBlock/latex/main.tex)<br>
G018 · Verified partial result · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e5bf4bd78b824f3233f7a38684cce56a3e9006b5) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-dsw-step-cusp-short-block)

**[The BMOR Small-Modulus Bound: Certified Ranges and the Full Entry](BmorPsiPerQSmall/)**<br>
[Lean](BmorPsiPerQSmall/lean/Conjectures/Goldbach/BmorPsiPerQSmall.lean) · [English PDF](BmorPsiPerQSmall/proof.en.pdf) · [EN TeX](BmorPsiPerQSmall/latex/main.en.tex) · [中文 PDF](BmorPsiPerQSmall/proof.pdf) · [中文 TeX](BmorPsiPerQSmall/latex/main.tex)<br>
G018 · Verified partial result · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/66b452fa369adb4c245e5b6e2fad784b04d027cf) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bmor-psi-per-q-small)

**[BKLNW Table 8: Zero Disks and the Last Forty-Nine Rows](BklnwTable8RowBounds/)**<br>
[Lean](BklnwTable8RowBounds/lean/Delivery.lean) · [English PDF](BklnwTable8RowBounds/proof.en.pdf) · [EN TeX](BklnwTable8RowBounds/latex/main.en.tex) · [中文 PDF](BklnwTable8RowBounds/proof.pdf) · [中文 TeX](BklnwTable8RowBounds/latex/main.tex)<br>
G018 · Verified partial result · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bklnw-table8-row-bounds)

**[A Common Exceptional Set for Six Deep-Arc Correlations](SixPairCorrelationExceptionalSet/)**<br>
[Lean](SixPairCorrelationExceptionalSet/lean/SixPairs.lean) · [English PDF](SixPairCorrelationExceptionalSet/proof.en.pdf) · [EN TeX](SixPairCorrelationExceptionalSet/latex/main.en.tex) · [中文 PDF](SixPairCorrelationExceptionalSet/proof.pdf) · [中文 TeX](SixPairCorrelationExceptionalSet/latex/main.tex)<br>
G018 · Verified partial result · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-type2-b1-b1)

**[TH-8002 Exact Moment Weights and Unconditional Exception Bounds](HeckeMomentShadow/)**<br>
[Lean](HeckeMomentShadow/lean/WeightDelta.lean) · [English PDF](HeckeMomentShadow/proof.en.pdf) · [EN TeX](HeckeMomentShadow/latex/main.en.tex) · [中文 PDF](HeckeMomentShadow/proof.pdf) · [中文 TeX](HeckeMomentShadow/latex/main.tex)<br>
G018 · Verified partial result · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-team-a-hecke-moment-shadow)

**[Two-Step Cycles of a 17-State Blank-Tape Machine](TmGoldbach17BlankSearch/)**<br>
[Lean](TmGoldbach17BlankSearch/lean/Cycle17.lean) · [English PDF](TmGoldbach17BlankSearch/proof.en.pdf) · [EN TeX](TmGoldbach17BlankSearch/latex/main.en.tex) · [中文 PDF](TmGoldbach17BlankSearch/proof.pdf) · [中文 TeX](TmGoldbach17BlankSearch/latex/main.tex)<br>
G018 · Verified partial result · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach17-blank-search)

**[Sharp Reference-Trace Limits for 13 to 16 States](TmGoldbachReferenceTraceLimits/)**<br>
[Lean](TmGoldbachReferenceTraceLimits/lean/TraceFinal.lean) · [English PDF](TmGoldbachReferenceTraceLimits/proof.en.pdf) · [EN TeX](TmGoldbachReferenceTraceLimits/latex/main.en.tex) · [中文 PDF](TmGoldbachReferenceTraceLimits/proof.pdf) · [中文 TeX](TmGoldbachReferenceTraceLimits/latex/main.tex)<br>
G018 · Verified partial result · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-tm-goldbach16-blank-search)

</details>

<details>
<summary>Finite range with recorded computation and formal checks (4)</summary>

**[Büthe Table 1: Jump-Point Reduction and the First Seventeen Rows](ButheTable1RowBounds/)**<br>
[Lean](ButheTable1RowBounds/lean/TableReduction.lean) · [English PDF](ButheTable1RowBounds/proof.en.pdf) · [EN TeX](ButheTable1RowBounds/latex/main.en.tex) · [中文 PDF](ButheTable1RowBounds/proof.pdf) · [中文 TeX](ButheTable1RowBounds/latex/main.tex)<br>
G018 · Finite range with recorded computation and formal checks · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-buthe-table1-row-bounds)

**[The Sharp Square-Root Constant for Chebyshev Errors in Progressions](BmorThm19PsiSqrt/)**<br>
[Lean](BmorThm19PsiSqrt/lean/Conjectures/Goldbach/BmorSqrtInitialMillion.lean) · [English PDF](BmorThm19PsiSqrt/proof.en.pdf) · [EN TeX](BmorThm19PsiSqrt/latex/main.en.tex) · [中文 PDF](BmorThm19PsiSqrt/proof.pdf) · [中文 TeX](BmorThm19PsiSqrt/latex/main.tex)<br>
G018 · Finite range with recorded computation and formal checks · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bmor-thm1-9-psi-sqrt)

**[Kernel Certificates for the First 1,015,746 GN45 Centers](Gn45CertifiedFiniteInterval/)**<br>
[Lean](Gn45CertifiedFiniteInterval/lean/Attach3.lean) · [English PDF](Gn45CertifiedFiniteInterval/proof.en.pdf) · [EN TeX](Gn45CertifiedFiniteInterval/latex/main.en.tex) · [中文 PDF](Gn45CertifiedFiniteInterval/proof.pdf) · [中文 TeX](Gn45CertifiedFiniteInterval/latex/main.tex)<br>
G018 · Finite range with recorded computation and formal checks · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-even-set-disc)

**[An Independent Quotient Recurrence for Prime Counts and Chebyshev Functions](WeightedLegendrePrimeCounts/)**<br>
[Lean](WeightedLegendrePrimeCounts/lean/WeightedLegendre.lean) · [English PDF](WeightedLegendrePrimeCounts/proof.en.pdf) · [EN TeX](WeightedLegendrePrimeCounts/latex/main.en.tex) · [中文 PDF](WeightedLegendrePrimeCounts/proof.pdf) · [中文 TeX](WeightedLegendrePrimeCounts/latex/main.tex)<br>
G018 · Finite range with recorded computation and formal checks

</details>

<details>
<summary>Formal reduction with explicit inputs (16)</summary>

**[Transfer of Two Centered Twist Losses](LiLiuSplitCenteredTwoLossTransfer/)**<br>
[Lean](LiLiuSplitCenteredTwoLossTransfer/lean/Conjectures/Goldbach/LiLiuSplitCenteredTwoLossTransfer.lean) · [English PDF](LiLiuSplitCenteredTwoLossTransfer/proof.en.pdf) · [EN TeX](LiLiuSplitCenteredTwoLossTransfer/latex/main.en.tex) · [中文 PDF](LiLiuSplitCenteredTwoLossTransfer/proof.pdf) · [中文 TeX](LiLiuSplitCenteredTwoLossTransfer/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs

**[The Fifteen-Component Buchstab Pair-B Reduction](BuchstabPairBReduction/)**<br>
[Lean](BuchstabPairBReduction/lean/BuchstabPairBReduction.lean) · [English PDF](BuchstabPairBReduction/proof.en.pdf) · [EN TeX](BuchstabPairBReduction/latex/main.en.tex) · [中文 PDF](BuchstabPairBReduction/proof.pdf) · [中文 TeX](BuchstabPairBReduction/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-buchstab-d1a-wu-pair-b-term-bounds)

**[A Common Rough-Factor Error Budget and a Six-Input Lower Bound](RoughSixCommonBudget/)**<br>
[Lean](RoughSixCommonBudget/lean/RoughSix.lean) · [English PDF](RoughSixCommonBudget/proof.en.pdf) · [EN TeX](RoughSixCommonBudget/latex/main.en.tex) · [中文 PDF](RoughSixCommonBudget/proof.pdf) · [中文 TeX](RoughSixCommonBudget/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs

**[Two-Block Rough Shifts and the Exceptional-Set Input](RoughShiftExceptionalSet/)**<br>
[Lean](RoughShiftExceptionalSet/lean/ExplicitBands.lean) · [English PDF](RoughShiftExceptionalSet/proof.en.pdf) · [EN TeX](RoughShiftExceptionalSet/latex/main.en.tex) · [中文 PDF](RoughShiftExceptionalSet/proof.pdf) · [中文 TeX](RoughShiftExceptionalSet/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0fd0ff43d196dd206383b047a65c724150fe468d) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-rough-shift-exceptional-set)

**[The BMOR Blanket Bound and Its Finite-to-Analytic Joins](BmorThm11PsiBlanket/)**<br>
[Lean](BmorThm11PsiBlanket/lean/CombinedEstimate.lean) · [English PDF](BmorThm11PsiBlanket/proof.en.pdf) · [EN TeX](BmorThm11PsiBlanket/latex/main.en.tex) · [中文 PDF](BmorThm11PsiBlanket/proof.pdf) · [中文 TeX](BmorThm11PsiBlanket/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-bmor-thm1-1-psi-blanket)

**[A Progression Error Bound with Variable Smoothing Width](BmorVariableWidthSmoothing/)**<br>
[Lean](BmorVariableWidthSmoothing/lean/TwoResults.lean) · [English PDF](BmorVariableWidthSmoothing/proof.en.pdf) · [EN TeX](BmorVariableWidthSmoothing/latex/main.en.tex) · [中文 PDF](BmorVariableWidthSmoothing/proof.pdf) · [中文 TeX](BmorVariableWidthSmoothing/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs

**[The Main Term in the Li–Liu Short-Divisor Ramp](LiLiuRampFloor/)**<br>
[Lean](LiLiuRampFloor/lean/RampApplied.lean) · [English PDF](LiLiuRampFloor/proof.en.pdf) · [EN TeX](LiLiuRampFloor/latex/main.en.tex) · [中文 PDF](LiLiuRampFloor/proof.pdf) · [中文 TeX](LiLiuRampFloor/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b7456ec48edea00921c59fa82074b4f02a97aba2) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-li-liu-ramp-floor)

**[Discrete Matrix Estimates for the B12 Wide-Arc Correction](B12FrozenWideLambdaCorrection/)**<br>
[Lean](B12FrozenWideLambdaCorrection/lean/Energy.lean) · [English PDF](B12FrozenWideLambdaCorrection/proof.en.pdf) · [EN TeX](B12FrozenWideLambdaCorrection/latex/main.en.tex) · [中文 PDF](B12FrozenWideLambdaCorrection/proof.pdf) · [中文 TeX](B12FrozenWideLambdaCorrection/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/13de6120b06aefde56db14db14403cce263c4a52) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-b12-frozen-wide-lambda-correction)

**[An Exceptional-Set Bound for the B12 Bilateral Residual](B12CenteredBoundaryBilateralResidual/)**<br>
[Lean](B12CenteredBoundaryBilateralResidual/lean/FrozenInputs.lean) · [English PDF](B12CenteredBoundaryBilateralResidual/proof.en.pdf) · [EN TeX](B12CenteredBoundaryBilateralResidual/latex/main.en.tex) · [中文 PDF](B12CenteredBoundaryBilateralResidual/proof.pdf) · [中文 TeX](B12CenteredBoundaryBilateralResidual/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-b12-centered-boundary-bilateral-residual)

**[The Pan W1 Half-Cutoff Equivalence and a Common Exceptional Set](FrontierPanW1PointwiseOneSided/)**<br>
[Lean](FrontierPanW1PointwiseOneSided/lean/PanRare.lean) · [English PDF](FrontierPanW1PointwiseOneSided/proof.en.pdf) · [EN TeX](FrontierPanW1PointwiseOneSided/latex/main.en.tex) · [中文 PDF](FrontierPanW1PointwiseOneSided/proof.pdf) · [中文 TeX](FrontierPanW1PointwiseOneSided/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-frontier-pan-w1-pointwise-one-sided)

**[A Mean-Square Goldbach Estimate and the Full Euler Product](GoldbachWeightedMeanSquare/)**<br>
[Lean](GoldbachWeightedMeanSquare/lean/GoldbachMean.lean) · [English PDF](GoldbachWeightedMeanSquare/proof.en.pdf) · [EN TeX](GoldbachWeightedMeanSquare/latex/main.en.tex) · [中文 PDF](GoldbachWeightedMeanSquare/proof.pdf) · [中文 TeX](GoldbachWeightedMeanSquare/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs

**[The GN45 Disk: A Finite Coefficient Test and the Pan Interface](Gn45EvenSetDisc/)**<br>
[Lean](Gn45EvenSetDisc/lean/DiscReduction.lean) · [English PDF](Gn45EvenSetDisc/proof.en.pdf) · [EN TeX](Gn45EvenSetDisc/latex/main.en.tex) · [中文 PDF](Gn45EvenSetDisc/proof.pdf) · [中文 TeX](Gn45EvenSetDisc/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-even-set-disc)

**[Success Counts and a Failure Set for the GN45 Colored Ladder](Gn45ColoredLadderFreeEnergy/)**<br>
[Lean](Gn45ColoredLadderFreeEnergy/lean/LadderExplicitCount.lean) · [English PDF](Gn45ColoredLadderFreeEnergy/proof.en.pdf) · [EN TeX](Gn45ColoredLadderFreeEnergy/latex/main.en.tex) · [中文 PDF](Gn45ColoredLadderFreeEnergy/proof.pdf) · [中文 TeX](Gn45ColoredLadderFreeEnergy/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-colored-ladder-free-energy)

**[Negative Real Roots for the GN45 Damped Window](Gn45DampedRealRootedWindow/)**<br>
[Lean](Gn45DampedRealRootedWindow/lean/DampedCriterion.lean) · [English PDF](Gn45DampedRealRootedWindow/proof.en.pdf) · [EN TeX](Gn45DampedRealRootedWindow/latex/main.en.tex) · [中文 PDF](Gn45DampedRealRootedWindow/proof.pdf) · [中文 TeX](Gn45DampedRealRootedWindow/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-gn45-damped-real-rooted-window)

**[TH-8003 Signed Residuals with Five Fixed Symmetric Powers](HeckeSignedResidual/)**<br>
[Lean](HeckeSignedResidual/lean/FiberFinal.lean) · [English PDF](HeckeSignedResidual/proof.en.pdf) · [EN TeX](HeckeSignedResidual/latex/main.en.tex) · [中文 PDF](HeckeSignedResidual/proof.pdf) · [中文 TeX](HeckeSignedResidual/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-red-team-b-hecke-signed-residual)

**[Three Consequences of the Hecke Small-Modulus Sign Prefix](HeckeSmallModulusPrefixReduction/)**<br>
[Lean](HeckeSmallModulusPrefixReduction/lean/FiberChain.lean) · [English PDF](HeckeSmallModulusPrefixReduction/proof.en.pdf) · [EN TeX](HeckeSmallModulusPrefixReduction/latex/main.en.tex) · [中文 PDF](HeckeSmallModulusPrefixReduction/proof.pdf) · [中文 TeX](HeckeSmallModulusPrefixReduction/latex/main.tex)<br>
G018 · Formal reduction with explicit inputs · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-blue-hecke-small-modulus-sign-prefixes)

</details>

<details>
<summary>Rejected submission with a local import repair (2)</summary>

**[The Six-Term Affine Surplus Identity](SurplusAffineIdentity/)**<br>
[Lean](SurplusAffineIdentity/lean/Conjectures/Goldbach/SurplusAffineIdentity.lean) · [English PDF](SurplusAffineIdentity/proof.en.pdf) · [EN TeX](SurplusAffineIdentity/latex/main.en.tex) · [中文 PDF](SurplusAffineIdentity/proof.pdf) · [中文 TeX](SurplusAffineIdentity/latex/main.tex)<br>
G018 · Rejected submission with a local import repair · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/d705401d90b3ad0222a507a2c4e34b684b2034f3) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-surplus-affine-identity)

**[From the Affine Identity to a One-Sided Surplus Bound](SurplusAffineTransfer/)**<br>
[Lean](SurplusAffineTransfer/lean/Conjectures/Goldbach/SurplusAffineTransfer.lean) · [English PDF](SurplusAffineTransfer/proof.en.pdf) · [EN TeX](SurplusAffineTransfer/latex/main.en.tex) · [中文 PDF](SurplusAffineTransfer/proof.pdf) · [中文 TeX](SurplusAffineTransfer/latex/main.tex)<br>
G018 · Rejected submission with a local import repair · [Upstream publication](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5da8a7f86e1342bdd968bee3596dfc6c68481de6) · [Task](https://www.goldbach.tech/api/v1/tasks/L-goldbach-surplus-affine-transfer)

</details>

## Reading the provenance

[proofs.json](proofs.json) records the main Lean declarations, originating commits, and SHA-256 hashes of the Lean files. Publication links point to the published upstream versions. The Lean column links to the archived source.

The fixed-base primitive-root reduction was checked locally against the exact statement. The complete entry imports the upstream, platform-verified lower bound for the union over three bases.

## Recheck a Lean proof

The archive pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The check requires Git, Python 3.10 or later, and `lake` on your PATH. It reads the needed public source modules from the pinned upstream Git revision, recompiles the archived Lean files, and reports the axioms used. Its temporary build directory is removed automatically.

```sh
git clone https://github.com/CGandGameEngineLearner/goldbach-proofs.git ../goldbach-upstream
git -C ../goldbach-upstream checkout --detach 71f60b2c55155fe9162057ff40e0cc131f87a3f3
(cd ../goldbach-upstream/lean && lake exe cache get)
python3 check-lean.py LocalValuationCompression --upstream ../goldbach-upstream
```

An existing upstream checkout works if it contains the pinned revision and has the matching Mathlib cache. Replace `LocalValuationCompression` with the result's directory name. The first build of a result that imports substantial upstream modules may take longer.

New entries record their own `upstream_revision`. The archive runner covers entries marked `archive_replay: true`. The manifest and notes record the source layout, version and scope of verification for the other entries.

## Build the PDFs

Run the commands from the result's `latex/` directory. Both PDFs are written to the result directory. The English notes use pdfLaTeX and Latin Modern. The Chinese notes use XeLaTeX, CTeX, and Fandol.

```sh
latexmk -pdf -jobname=proof.en -outdir=.. main.en.tex
latexmk -xelatex -jobname=proof -outdir=.. main.tex
```

## Sources and attribution

The Lean files retain their original attributions, modules, and contents. Upstream sources and their adaptations retain the Apache 2.0 license. The large-period lemmas in the pinned-face proof adapt work by yuukiyuri-code. The closed-arc trigonometric bounds in the short-relations density proof adapt work by quietsmile. [Upstream repository](https://github.com/CGandGameEngineLearner/goldbach-proofs) · [Source license](LICENSE)

Codex prepared the proof notes from the archived Lean sources. The notes cite their mathematical and formalization sources.
