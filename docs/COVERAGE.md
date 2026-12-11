# Manuscript-to-Lean crosswalk

Page numbers refer to the [pinned manuscript](../paper/Barron_PDO.pdf). Each of its 45 numbered items has a corresponding Lean declaration or group of declarations. The table records correspondence, not a separate author seal for every item.

| Manuscript item | Lean declaration(s) |
| --- | --- |
| Theorem 1.1 (p. 2) | `Barron.Operator.fourierRadonSymbol_mapping` ([`Barron/Source/Section3.lean`](../Barron/Source/Section3.lean)) |
| Theorem 1.2 (p. 2) | `Barron.Source.theorem_1_2_and_4_1` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Corollary 1.3 (p. 2) | `Barron.Source.corollary_1_3_and_4_5_fourierRadon`, `Barron.Source.corollary_1_3_and_4_5_spectralBarron` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Remark 1.4 (p. 3) | `Barron.Source.remark_1_4` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Definition 2.1 (p. 5) | `Barron.FourierRadon`, `existsUnique_fourierMeasure`, `fourierMeasure`, `fourierMeasure_spec`, `fourierMeasure_eq_of_spec`, `norm_eq_integral_weight` ([`Barron/Frozen/FourierRadon/*.lean`](../Barron/Frozen/FourierRadon/)) |
| Proposition 2.2 (p. 5) | `Barron.FourierRadon.isometric_fourier_identification` ([`Barron/Frozen/FourierRadon/IsometricIdentification.lean`](../Barron/Frozen/FourierRadon/IsometricIdentification.lean)) |
| Proposition 2.3 (p. 5) | `Barron.HasFourierDensity`, `spectralBarronSubmodule`, `SpectralBarron`, `SpectralBarron.absolutely_continuous_identification`, `strict_absolutely_continuous_identification_euclidean` ([`Barron/Frozen/Spectral/*.lean`](../Barron/Frozen/Spectral/)) |
| Proposition 2.4 (p. 6) | `Barron.FourierRadon.order_embedding` ([`Barron/Frozen/FourierRadon/OrderEmbedding.lean`](../Barron/Frozen/FourierRadon/OrderEmbedding.lean)) |
| Proposition 2.5 (p. 6) | `Barron.FourierRadon.differentiation` ([`Barron/Frozen/FourierRadon/Differentiation.lean`](../Barron/Frozen/FourierRadon/Differentiation.lean)) |
| Proposition 2.6 (p. 6) | `Barron.FourierRadon.bounded_continuous_embedding` ([`Barron/Frozen/FourierRadon/BoundedEmbedding.lean`](../Barron/Frozen/FourierRadon/BoundedEmbedding.lean)) |
| Proposition 2.7 (p. 6) | `Barron.FourierRadon.complete_unital_pointwise_algebra` ([`Barron/Frozen/FourierRadon/PointwiseAlgebra.lean`](../Barron/Frozen/FourierRadon/PointwiseAlgebra.lean)) |
| Definition 2.8 (p. 7) | `Barron.Differential.coordinatePartial`, `multiindexPartial`, `Barron.Symbol.mixedPartial`, `IsClassicalSymbol`, `IsFourierRadonSymbol` ([`Barron/Frozen/Differential/*.lean`](../Barron/Frozen/Differential/), [`Barron/Frozen/Symbol/*.lean`](../Barron/Frozen/Symbol/)) |
| Proposition 2.9 (p. 7) | `Barron.Symbol.IsFourierRadonSymbol.calculus` ([`Barron/Frozen/Symbol/Calculus.lean`](../Barron/Frozen/Symbol/Calculus.lean)) |
| Proposition 2.10 (p. 8) | `Barron.Symbol.coefficientPolynomial_mem_fourierRadonSymbol` ([`Barron/Frozen/Symbol/Polynomial.lean`](../Barron/Frozen/Symbol/Polynomial.lean)) |
| Definition 2.11 (p. 8) | `Barron.Symbol.IsGloballyElliptic`, `HasUniformInverseAt`, `HasUniformInverse`, `HasUniformInverse.isGloballyElliptic` ([`Barron/Symbol/UniformInverse.lean`](../Barron/Symbol/UniformInverse.lean)) |
| Lemma 2.12 (p. 8) | `Barron.Symbol.inverseCutoff_mem_fourierRadonSymbol`, `exists_radial_inverseCutoff` ([`Barron/Symbol/UniformInverse.lean`](../Barron/Symbol/UniformInverse.lean)) |
| Proposition 3.1 (p. 9) | `Barron.Operator.classicalQuantization_and_transpose` ([`Barron/Frozen/Operator/ClassicalQuantization.lean`](../Barron/Frozen/Operator/ClassicalQuantization.lean)) |
| Theorem 3.2 (p. 10) | `Barron.Operator.classicalQuantization_fourierRadon_mapping` ([`Barron/Frozen/Operator/RadonMapping.lean`](../Barron/Frozen/Operator/RadonMapping.lean)) |
| Remark 3.3 (p. 11) | `Barron.Operator.classicalTransposeSchwartzCLM_congr`, `classicalQuantizationDistributionCLM_congr`, `classicalSymbol_eq_of_quantization_eq`, `fourierRadon_restrictions_agree` ([`Barron/Source/Section3.lean`](../Barron/Source/Section3.lean)) |
| Lemma 3.4 (p. 11) | `Barron.norm_full_multiindex_taylorRemainder_le` ([`Barron/Frozen/Analysis/TaylorRemainder.lean`](../Barron/Frozen/Analysis/TaylorRemainder.lean)) |
| Theorem 3.5 (p. 12) | `Barron.Operator.classicalCompositionSymbol_characterization`, `composition_fourierRadon`, `compositionRemainder_fourierRadon` ([`Barron/Source/Section3.lean`](../Barron/Source/Section3.lean)) |
| Proposition 3.6 (p. 15) | `Barron.Parametrix.firstOrder_errors` ([`Barron/Source/Section3.lean`](../Barron/Source/Section3.lean)) |
| Theorem 3.7 (p. 15) | `Barron.Parametrix.finite_parametrix` ([`Barron/Source/Section3.lean`](../Barron/Source/Section3.lean)) |
| Theorem 4.1 (p. 16) | `Barron.Source.theorem_1_2_and_4_1` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Corollary 4.2 (p. 17) | `Barron.Source.corollary_4_2` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Corollary 4.3 (p. 17) | `Barron.Source.corollary_4_3_fourierRadon`, `corollary_4_3_spectralBarron` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Lemma 4.4 (p. 17) | `Barron.Source.lemma_4_4`, `lemma_4_4_directSum_unique` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Corollary 4.5 (p. 17) | `Barron.Source.corollary_1_3_and_4_5_fourierRadon`, `corollary_1_3_and_4_5_spectralBarron` ([`Barron/Source/Section4.lean`](../Barron/Source/Section4.lean)) |
| Lemma A.1 (p. 19) | `Barron.Source.lemma_A_1` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Definition A.2 (p. 19) | `Barron.Source.definition_A_2_properties` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Lemma A.3 (p. 19) | `Barron.Source.lemma_A_3` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Definition A.4 (p. 20) | `Barron.Source.definition_A_4_cutoff_equiv` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Proposition A.5 (p. 20) | `Barron.Source.proposition_A_5` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Proposition A.6 (p. 20) | `Barron.Source.proposition_A_6` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Proposition A.7 (p. 21) | `Barron.Source.proposition_A_7` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Remark A.8 (p. 21) | `Barron.Source.remark_A_8_measures_and_dirac`, `remark_A_8_coordinate` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Lemma A.9 (p. 21) | `Barron.Source.lemma_A_9` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Lemma A.10 (p. 21) | `Barron.Source.lemma_A_10` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Theorem A.11 (p. 22) | `Barron.Source.theorem_A_11` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Definition A.12 (p. 22) | `Barron.Microlocal.IsMicrolocallyElliptic`, `characteristicSet`, `ProperPDO.characteristicSet`, `notMem_characteristicSet_iff` ([`Barron/Microlocal/Parametrix.lean`](../Barron/Microlocal/Parametrix.lean)) |
| Lemma A.13 (p. 23) | `Barron.Source.lemma_A_13`, `lemma_A_13_finite_seminorm` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Theorem A.14 (p. 23) | `Barron.Source.theorem_A_14`, `theorem_A_14_smoothKernel_finite_seminorm`, `properPDO_local_rep_smoothKernel`, `properPDO_off_diag_smoothKernel` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Theorem A.15 (p. 24) | `Barron.Source.theorem_A_15` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Corollary A.16 (p. 24) | `Barron.Source.corollary_A_16` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |
| Remark A.17 (p. 25) | `Barron.Source.remark_A_17` ([`Barron/Source/AppendixA.lean`](../Barron/Source/AppendixA.lean)) |

## Source conventions

- The strict inclusion in Proposition 2.3, the direct-sum uniqueness clause of Lemma 4.4, and the coordinate-function example in Remark A.8 use positive dimension where required.
- Remark 1.4 uses real-valued solutions and real ReLU parameters. The underlying analytic results allow complex scalars.
- Corollaries 1.3 and 4.5 use the absolute value of the complex principal symbol. The Appendix A subcone condition keeps the closure in compact containment.
- The introductory citation to the Wiener–Pitt nonconverse is not formalized. The positive inversion results used in the paper are formalized.
