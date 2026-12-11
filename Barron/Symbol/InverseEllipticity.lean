module

public import Barron.Symbol.InverseNormalization
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uniform inverse condition implies global ellipticity

This is the introductory assertion following Definition 2.11 on manuscript
page 8. The actual Fourier–Radon embedding coefficient is retained, and no
pointwise lower bound is assumed.
-/

@[expose] public noncomputable section

namespace Barron.Symbol

open FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} {m ρ : ℝ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- A uniform algebra-inverse norm bound for the normalized representative
implies a positive scalar ellipticity constant for the original symbol. -/
theorem exists_ellipticity_constant_of_uniform_inverse
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hρ : 0 ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous hρ (A ξ) x = a x ξ)
    (R : ℝ)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ ((weight (-m) ξ : ℂ) • A ξ))
    (M : ℝ)
    (hM : ∀ ξ, R ≤ ‖ξ‖ → ‖algebraInverse hρ ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ξ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖a x ξ‖ := by
  let K : ℝ := ((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹
  have hK : 0 < K := by dsimp only [K]; positivity
  let B : ℝ := K * max M 1
  have hB : 0 < B := mul_pos hK (zero_lt_one.trans_le (le_max_right M 1))
  refine ⟨1 / B, div_pos zero_lt_one hB, fun x ξ hξ => ?_⟩
  let P := (weight (-m) ξ : ℂ) • A ξ
  let Q := algebraInverse hρ P
  have hPrep : toBoundedContinuous hρ P x = (weight (-m) ξ : ℂ) * a x ξ := by
    change (toBoundedContinuousCLM hρ ((weight (-m) ξ : ℂ) • A ξ)) x = _
    rw [map_smul]
    change (weight (-m) ξ : ℂ) * toBoundedContinuous hρ (A ξ) x = _
    rw [hrep]
  have hQB : ‖toBoundedContinuous hρ Q x‖ ≤ B := by
    calc
      ‖toBoundedContinuous hρ Q x‖ ≤ ‖toBoundedContinuous hρ Q‖ :=
        (toBoundedContinuous hρ Q).norm_coe_le_norm x
      _ ≤ K * ‖Q‖ := norm_toBoundedContinuous_le hρ Q
      _ ≤ K * M := mul_le_mul_of_nonneg_left (hM ξ hξ) hK.le
      _ ≤ B := mul_le_mul_of_nonneg_left (le_max_left M 1) hK.le
  have hprod : ((weight (-m) ξ : ℂ) * a x ξ) * toBoundedContinuous hρ Q x = 1 := by
    have h := toBoundedContinuous_mul_algebraInverse hρ (hunit ξ hξ) x
    change toBoundedContinuous hρ P x * toBoundedContinuous hρ Q x = 1 at h
    rw [hPrep] at h
    exact h
  have hnorm : (weight (-m) ξ * ‖a x ξ‖) * ‖toBoundedContinuous hρ Q x‖ = 1 := by
    have h := congrArg norm hprod
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _),
      norm_one] using h
  have hnormB : 1 ≤ (weight (-m) ξ * ‖a x ξ‖) * B := by
    rw [← hnorm]
    exact mul_le_mul_of_nonneg_left hQB (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
  have hnormalized : 1 / B ≤ weight (-m) ξ * ‖a x ξ‖ :=
    (div_le_iff₀ hB).2 hnormB
  have h := mul_le_mul_of_nonneg_right hnormalized (weight_nonneg m ξ)
  calc
    (1 / B) * weight m ξ ≤ (weight (-m) ξ * ‖a x ξ‖) * weight m ξ := h
    _ = ‖a x ξ‖ := by
      rw [mul_right_comm, mul_comm (weight (-m) ξ) (weight m ξ), weight_mul_neg, one_mul]

end Barron.Symbol

end
