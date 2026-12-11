module

public import Barron.Fourier.TaylorFiniteExpansion
public import Barron.Operator.ShiftedClassicalAction

/-!
# The finite Taylor expansion of actual shifted classical action

The whole weak-kernel expansion is identified with the existing classical
PDO on every input at the original Fourier moment. Each polynomial term
uses the original input's actual normalized spatial derivative and the
remainder is the already constructed literal Taylor weak output.

The plane-wave corollary identifies the true composition on those inputs.
The full classical symbol membership of the candidate product and its
remainder remains an analytic obligation; it is not assumed or claimed here.
-/

@[expose] public noncomputable section

open scoped ContDiff NNReal

namespace Barron.Operator

open Fourier FourierRadon Symbol

variable {d N : ℕ} {m n ρ : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The exact full finite Taylor identity for the actual translated classical
PDO on every original Fourier–Radon input. Finite `C^N` family regularity is
sufficient, and the output loses precisely the printed moment exponent. -/
theorem classicalFrequencyTranslate_eq_taylorDistribution
    (ha : IsClassicalSymbol m a)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ContDiff ℝ N A)
    (hbound : ∀ α : Fin d → ℕ, Differential.multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖Differential.multiindexPartial α A ξ‖ ≤
          C * weight (m - Differential.multiindexOrder α) ξ)
    (hρ : taylorMomentExponent N m ≤ ρ)
    (hrep : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (A ξ) x = a x ξ)
    (C : ℝ≥0) (hC : ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    classicalQuantizationDistributionCLM (ha.frequency_translate ξ) u.toDistribution =
      (taylorDifferentialPolynomial A hρ ξ u).toDistribution +
        (taylorWeakOutputCLM A hA hbound hρ ξ u).toDistribution := by
  have h := congrArg toDistribution
    (shiftedWeakOutputCLM_eq_taylorDifferentialPolynomial_add_remainder
      A hA hbound hρ C hC ξ u)
  rw [inclusion_toDistribution, toDistribution_add,
    shiftedWeakOutputCLM_toDistribution_eq_classical ha
      ((abs_le_taylorMomentExponent N m).trans hρ) A hA.continuous hrep C hC ξ u] at h
  exact h

/-- The same full finite expansion is the literal demodulated action of
the original classical operator, with the paper's angular convention. -/
theorem classicalConjugation_eq_taylorDistribution
    (ha : IsClassicalSymbol m a)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ContDiff ℝ N A)
    (hbound : ∀ α : Fin d → ℕ, Differential.multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖Differential.multiindexPartial α A ξ‖ ≤
          C * weight (m - Differential.multiindexOrder α) ξ)
    (hρ : taylorMomentExponent N m ≤ ρ)
    (hrep : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (A ξ) x = a x ξ)
    (C : ℝ≥0) (hC : ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    modulationDistributionCLM (-ξ)
        (classicalQuantizationDistributionCLM ha (modulationDistributionCLM ξ u.toDistribution)) =
      (taylorDifferentialPolynomial A hρ ξ u).toDistribution +
        (taylorWeakOutputCLM A hA hbound hρ ξ u).toDistribution := by
  have h := classicalFrequencyTranslate_eq_taylorDistribution ha A hA hbound hρ hrep C hC ξ u
  rw [classicalQuantizationDistributionCLM_frequency_translate ha ξ] at h
  exact h

/-- Actual composition on plane waves has the full differential-symbol
polynomial and literal remainder. This is an identity for the existing
operators, without a classical-symbol-membership claim for the candidate. -/
theorem classicalComposition_planeWave_eq_taylorDistribution
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ContDiff ℝ N A)
    (hbound : ∀ α : Fin d → ℕ, Differential.multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖Differential.multiindexPartial α A ξ‖ ≤
          C * weight (m - Differential.multiindexOrder α) ξ)
    (hρ : taylorMomentExponent N m ≤ ρ)
    (hrepA : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (A ξ) x = a x ξ)
    (hrepB : ∀ x ξ, toBoundedContinuous
      ((taylorMomentExponent_nonneg N m).trans hρ) (B ξ) x = b x ξ)
    (C : ℝ≥0) (hC : ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationDistributionCLM ha
        (classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ)) =
      modulationDistributionCLM ξ
        ((taylorDifferentialPolynomial A hρ ξ (B ξ)).toDistribution +
          (taylorWeakOutputCLM A hA hbound hρ ξ (B ξ)).toDistribution) := by
  rw [← shiftedWeakOutputCLM_composition_planeWave ha hb
    ((abs_le_taylorMomentExponent N m).trans hρ) A B hA.continuous hrepA hrepB C hC ξ,
    shiftedWeakOutputCLM_toDistribution_eq_classical ha
      ((abs_le_taylorMomentExponent N m).trans hρ) A hA.continuous hrepA C hC ξ (B ξ),
    classicalFrequencyTranslate_eq_taylorDistribution ha A hA hbound hρ hrepA C hC ξ (B ξ)]

end Barron.Operator

end
