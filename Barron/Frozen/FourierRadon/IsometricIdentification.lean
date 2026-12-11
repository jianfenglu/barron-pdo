-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Fourier.Radon.Normed
import Barron.Fourier.Radon.Providers.IsometricIdentification

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- The exact isometric Fourier identification and its Banach-space consequence. -/
theorem isometric_fourier_identification (s : ℝ) :
    (∃ e : FourierRadon s E ≃ₗᵢ[ℂ] WeightedMeasure s E,
      ∀ u : FourierRadon s E, WeightedMeasure.toTemperedDistribution (e u) =
        Fourier.angularFourierDistribution E u.toDistribution) ∧
      CompleteSpace (FourierRadon s E) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.FourierRadon.Provider.isometric_fourier_identification s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end FourierRadon

end Barron

end
-- FROZEN_ANCHOR_SUFFIX_END
