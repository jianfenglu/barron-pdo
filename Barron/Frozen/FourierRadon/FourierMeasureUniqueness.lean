-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Frozen.FourierRadon.FourierMeasureSpec
import Barron.Fourier.Radon.Providers.FourierMeasureUniqueness

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- Any measure satisfying the actual Fourier identity is the selected measure. -/
theorem fourierMeasure_eq_of_spec (u : FourierRadon s E) (μ : WeightedMeasure s E)
    (hμ : Fourier.angularFourierDistribution E u.toDistribution =
      WeightedMeasure.toTemperedDistribution μ) : fourierMeasure u = μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.fourierMeasure_eq_of_spec u μ hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end FourierRadon

end Barron

end
-- FROZEN_ANCHOR_SUFFIX_END
