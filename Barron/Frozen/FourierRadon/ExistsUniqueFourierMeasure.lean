-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Frozen.FourierRadon.Carrier
import Barron.Fourier.Radon.Providers.ExistsUniqueFourierMeasure

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- Existence and uniqueness are proved before choosing the Fourier measure. -/
theorem existsUnique_fourierMeasure (u : FourierRadon s E) :
    ∃! μ : WeightedMeasure s E,
      Fourier.angularFourierDistribution E u.toDistribution =
        WeightedMeasure.toTemperedDistribution μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.existsUnique_fourierMeasure u
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end FourierRadon

end Barron

end
-- FROZEN_ANCHOR_SUFFIX_END
