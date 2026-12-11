module

public import Barron.Operator.RadonMapping

/-!
# Theorem 3.2 and equation (3.5)

Complete source assembly from the separately checked mathematical producers.
Statement review, mechanical freezing and source-proof sealing are recorded separately.
-/

@[expose] public noncomputable section

open scoped SchwartzMap CompactlySupported

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {r m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual distributional PDO has the unique continuous Fourier–Radon
restriction, exact normalized supremum bound, and compact-test Fourier measure. -/
theorem Provider.classicalQuantization_fourierRadon_mapping
    (ha : IsClassicalSymbol m a) (hρ : 0 ≤ ρ) (hr : |r| ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrep : ∀ x η, FourierRadon.toBoundedContinuous hρ (A η) x = a x η)
    (hbound : BddAbove (Set.range fun η => weight (-m) η * ‖A η‖)) :
    ∃! Q : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon r (EuclideanSpace ℝ (Fin d)),
      (∀ u, (Q u).toDistribution = classicalQuantizationDistributionCLM ha u.toDistribution) ∧
      ‖Q‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| *
        sSup (Set.range fun η => weight (-m) η * ‖A η‖) ∧
      (∀ u, ‖Q u‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| *
        sSup (Set.range fun η => weight (-m) η * ‖A η‖) * ‖u‖) ∧
      ∀ (u : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)))
        (φ : EuclideanSpace ℝ (Fin d) →C_c ℂ),
        LocalComplexMeasure.compactIntegral (FourierRadon.fourierMeasure (Q u)).1 φ =
          ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
            WeightedMeasure.integral (FourierRadon.fourierMeasure u)
              (fun η => LocalComplexMeasure.compactIntegral
                (FourierRadon.fourierMeasure (A η)).1
                (LocalComplexMeasure.translateCompactTest φ η)) := by
  obtain ⟨Q, hQ, hnorm, hmeasure⟩ :=
    exists_continuous_classicalQuantization_fourierRadon_of_bddAbove
      ha hρ hr A hA hrep hbound
  refine ⟨Q, ⟨hQ, hnorm, ?_, hmeasure⟩, ?_⟩
  · intro u
    exact (Q.le_opNorm u).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u))
  · intro P hP
    apply ContinuousLinearMap.ext
    intro u
    exact FourierRadon.ext ((hP.1 u).trans (hQ u).symm)

end Barron.Operator

end
