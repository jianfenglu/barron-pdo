module

public import Barron.Operator.RadonMapping
import Mathlib.Tactic.NormNum

/-!
# Mapping bounds for actual Fourier–Radon symbols

The full symbol condition supplies the weaker continuous family used by the
mapping theorem. One actual represented family works for every admissible
output order. The resulting operator is the restriction of the classical
distributional quantization and retains the literal normalized supremum and
angular factor. This is the specialization underlying Theorem 1.1.
-/

public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential Operator

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The explicit mapping constant is positive for every real output order. -/
theorem quantization_mapping_constant_pos (d : ℕ) (r : ℝ) :
    0 < ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| := by
  exact mul_pos (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) d))
    (Real.rpow_pos_of_pos (Real.sqrt_pos.2 (by norm_num)) _)

/-- A single symbol family yields the actual bounded distributional PDO at
every admissible order, with the exact supremum estimate of Theorem 1.1. -/
theorem IsFourierRadonSymbol.exists_continuous_quantization
    (ha : IsFourierRadonSymbol m ρ a) :
    ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ A ∧
      (∀ x ξ, FourierRadon.toBoundedContinuous ha.nonneg (A ξ) x = a x ξ) ∧
      BddAbove (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖) ∧
      ∀ r : ℝ, |r| ≤ ρ →
        ∃ Q : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
            FourierRadon r (EuclideanSpace ℝ (Fin d)),
          (∀ u, (Q u).toDistribution =
            classicalQuantizationDistributionCLM ha.isClassicalSymbol u.toDistribution) ∧
          ‖Q‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| *
            sSup (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖) ∧
          ∀ u, ‖Q u‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r| *
            sSup (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖) * ‖u‖ := by
  obtain ⟨_, hρ, A, hA, hrep, hbound⟩ :=
    (isFourierRadonSymbol_iff_normalized_bounds m ρ a).mp ha
  have hzero : BddAbove (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖) := by
    simpa using hbound (fun _ => 0)
  refine ⟨A, hA, hrep, hzero, fun r hr => ?_⟩
  obtain ⟨Q, hQ, hQnorm, _⟩ :=
    exists_continuous_classicalQuantization_fourierRadon_of_bddAbove
      ha.isClassicalSymbol hρ hr A hA.continuous hrep hzero
  exact ⟨Q, hQ, hQnorm, fun u =>
    (Q.le_opNorm u).trans (mul_le_mul_of_nonneg_right hQnorm (norm_nonneg u))⟩

end Barron.Symbol

end
