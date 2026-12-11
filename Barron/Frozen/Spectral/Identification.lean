module

public import Barron.Fourier.Spectral.Basic
import Barron.Fourier.Spectral.Providers.Identification

/-!
# Approved source theorem

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.SpectralBarron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {s : ℝ}

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- The isometric inclusion has exactly the source's absolutely continuous range. -/
theorem absolutely_continuous_identification (s : ℝ) :
    ∃ ι : SpectralBarron s E →ₗᵢ[ℂ] FourierRadon s E,
      (∀ u, (ι u).toDistribution = u.toDistribution) ∧
      Set.range ι =
        {u : FourierRadon s E | (FourierRadon.fourierMeasure u).1.variation ≪ volume} :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.SpectralBarron.Provider.absolutely_continuous_identification s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Barron.SpectralBarron

end
-- FROZEN_ANCHOR_SUFFIX_END
