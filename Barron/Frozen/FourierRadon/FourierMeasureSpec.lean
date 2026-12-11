-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Frozen.FourierRadon.FourierMeasure
import Barron.Fourier.Radon.Providers.FourierMeasureSpec

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The selected measure satisfies precisely the source Fourier identity. -/
theorem fourierMeasure_spec (u : FourierRadon s E) :
    Fourier.angularFourierDistribution E u.toDistribution =
      WeightedMeasure.toTemperedDistribution (fourierMeasure u) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.fourierMeasure_spec u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end FourierRadon

end Barron

end
-- FROZEN_ANCHOR_SUFFIX_END
