module

public import Barron.Fourier.Spectral.Strict

/-!
# Completed provider for an approved source theorem

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

variable {d : ℕ}

attribute [local instance] Barron.instMeasurableSpaceEuclideanSpaceRealFin_barron
attribute [local instance] Barron.instBorelSpaceEuclideanSpaceRealFin_barron

/-- Proposition 2.3 on `ℝᵈ`, with the author's positive-dimension ruling for strictness. -/
theorem SpectralBarron.Provider.strict_absolutely_continuous_identification_euclidean
    (hd : 0 < d) (s : ℝ) :
    ∃ ι : SpectralBarron s (EuclideanSpace ℝ (Fin d)) →ₗᵢ[ℂ]
        FourierRadon s (EuclideanSpace ℝ (Fin d)),
      (∀ u, (ι u).toDistribution = u.toDistribution) ∧
      Set.range ι =
        {u | (FourierRadon.fourierMeasure u).1.variation ≪ volume} ∧
      ¬ Function.Surjective ι := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact SpectralBarron.strict_absolutely_continuous_identification s

end Barron

end
