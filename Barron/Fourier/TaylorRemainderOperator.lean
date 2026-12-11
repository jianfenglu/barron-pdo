module

public import Barron.Fourier.TaylorDecomposition
public import Barron.Fourier.KernelPairing
import Mathlib.Tactic.Linarith

/-!
# The actual bounded operator of the full Taylor remainder family

The genuine remainder family is applied a second time through the normalized
weak Fourier kernel. Its input order is t+q+n-N and its output order is t,
with precisely |t|≤ρ−π_N(q). The original local Fourier measure is preserved
when a higher-order input is included. No classical remainder membership is
assumed. Identification with the difference of actual composed PDOs is separate.
-/

@[expose] public noncomputable section

open scoped ContDiff NNReal SchwartzMap

namespace Barron.FourierRadon

open Differential

variable {d N : ℕ} {ρ q n t : ℝ}

variable (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
  (hA : ContDiff ℝ N A)
  (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ)
  (hρ : taylorMomentExponent N q ≤ ρ)
  (B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
  (hBbound : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ, ‖B ξ‖ ≤ D * weight n ξ)

/-- A true uniform remainder-family growth constant, derived from the source
jet bounds and the original input family's growth. -/
def taylorProductRemainderBound : ℝ≥0 :=
  ⟨(exists_norm_taylorWeakProductFamily_bound A hA hbound hρ B hBbound).choose,
    (exists_norm_taylorWeakProductFamily_bound A hA hbound hρ B hBbound).choose_spec.1⟩

theorem taylorProductRemainderBound_spec (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖taylorWeakOutputCLM A hA hbound hρ ξ (B ξ)‖ ≤
      (taylorProductRemainderBound A hA hbound hρ B hBbound : ℝ) *
        weight (q + n - N) ξ :=
  (exists_norm_taylorWeakProductFamily_bound A hA hbound hρ B hBbound).choose_spec.2 ξ

/-- The actual bounded operator of the complete remainder, with the full
N-order improvement in its input weight and the printed moment loss. -/
def taylorRemainderOperatorCLM (hB : Continuous B)
    (ht : |t| ≤ ρ - taylorMomentExponent N q) :
    FourierRadon (t + (q + n - N)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon t (EuclideanSpace ℝ (Fin d)) :=
  weakOutputCLM t (q + n - N) ht
    (fun ξ => taylorWeakOutputCLM A hA hbound hρ ξ (B ξ))
    (continuous_taylorWeakProductFamily A hA hbound hρ B hB)
    (taylorProductRemainderBound A hA hbound hρ B hBbound)
    (taylorProductRemainderBound_spec A hA hbound hρ B hBbound)

/-- The norm bound includes the outer angular Fourier normalization and
uses the original real input and output orders. -/
theorem norm_taylorRemainderOperatorCLM_le (hB : Continuous B)
    (ht : |t| ≤ ρ - taylorMomentExponent N q) :
    ‖taylorRemainderOperatorCLM A hA hbound hρ B hBbound hB ht‖ ≤
      ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |t| *
        (taylorProductRemainderBound A hA hbound hρ B hBbound : ℝ) := by
  unfold taylorRemainderOperatorCLM
  simpa only [finrank_euclideanSpace_fin] using
    norm_weakOutputCLM_le t (q + n - N) ht
      (fun ξ => taylorWeakOutputCLM A hA hbound hρ ξ (B ξ))
      (continuous_taylorWeakProductFamily A hA hbound hρ B hB)
      (taylorProductRemainderBound A hA hbound hρ B hBbound)
      (taylorProductRemainderBound_spec A hA hbound hρ B hBbound)

/-- The literal outer pairing keeps the original input's locally finite
Fourier measure even when the remainder admits a lower input order. -/
theorem taylorRemainderOperatorCLM_toDistribution_inclusion_apply
    (hB : Continuous B) (ht : |t| ≤ ρ - taylorMomentExponent N q)
    {s : ℝ} (hi : t + (q + n - N) ≤ s)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (taylorRemainderOperatorCLM A hA hbound hρ B hBbound hB ht
      (inclusion hi u)).toDistribution φ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u) (fun ξ =>
          WeightedMeasure.integral
            (fourierMeasure (taylorWeakOutputCLM A hA hbound hρ ξ (B ξ)))
            (fun θ => (Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm φ
              (ξ + θ)))) := by
  unfold taylorRemainderOperatorCLM
  rw [weakOutputCLM_toDistribution_apply, finrank_euclideanSpace_fin]
  apply congrArg (fun z : ℂ => (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * z))
  exact WeightedMeasure.integral_order_independent
    (fourierMeasure (inclusion hi u)) (fourierMeasure u)
    (fourierMeasure_inclusion_val hi u) _

end Barron.FourierRadon

end
