module

public import Barron.Fourier.Spectral.Basic

/-!
# Completed provider for an approved source theorem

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

/-- The isometric inclusion has exactly the source's absolutely continuous range. -/
theorem Provider.absolutely_continuous_identification (s : ℝ) :
    ∃ ι : SpectralBarron s E →ₗᵢ[ℂ] FourierRadon s E,
      (∀ u, (ι u).toDistribution = u.toDistribution) ∧
      Set.range ι =
        {u : FourierRadon s E | (FourierRadon.fourierMeasure u).1.variation ≪ volume} :=
  ⟨inclusion s, inclusion_toDistribution, range_inclusion s⟩

end Barron.SpectralBarron

end
