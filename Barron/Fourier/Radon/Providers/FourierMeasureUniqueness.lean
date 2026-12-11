module

public import Barron.Frozen.FourierRadon.FourierMeasureSpec

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- Any measure satisfying the actual Fourier identity is the selected measure. -/
theorem Provider.fourierMeasure_eq_of_spec (u : FourierRadon s E) (μ : WeightedMeasure s E)
    (hμ : Fourier.angularFourierDistribution E u.toDistribution =
      WeightedMeasure.toTemperedDistribution μ) : fourierMeasure u = μ := by
  apply WeightedMeasure.toTemperedDistribution_injective
  exact (fourierMeasure_spec u).symm.trans hμ

end FourierRadon

end Barron

end
