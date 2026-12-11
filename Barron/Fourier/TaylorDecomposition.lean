module

public import Barron.Analysis.TaylorContinuity
public import Barron.Fourier.KernelParameter
public import Barron.Fourier.RadonOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak Fourier kernel of the actual Taylor remainder

The full finite `C^N` Taylor theorem supplies the growth estimate used in
this kernel construction. Its output uses the original locally finite
Fourier measures and the exact loss `π_N(q) = max {N,q,N-q}`. Norm
continuity and the weak compact-test formula are proved for the constructed
output, including zero Taylor order and zero dimension.

The classical composition identity and identification of the finite weak
Taylor polynomial with the differential-symbol sum are separate obligations.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal CompactlySupported Topology ContDiff

namespace Barron.FourierRadon

open Differential

variable {d N : ℕ} {ρ q n : ℝ}

/-- The exact Taylor moment loss leaves an admissible nonnegative output order. -/
theorem taylorOutputOrderAdmissible (hρ : taylorMomentExponent N q ≤ ρ) :
    |ρ - taylorMomentExponent N q| ≤ ρ := by
  rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
  exact sub_le_self _ (taylorMomentExponent_nonneg N q)

variable (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
  (hA : ContDiff ℝ N A)
  (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ)

/-- A nonnegative growth constant supplied by the complete finite Taylor theorem.
Its numerical value has no effect on the weak output measure. -/
def taylorKernelBound : ℝ≥0 :=
  ⟨(exists_taylorRemainder_bound N hA hbound).choose,
    (exists_taylorRemainder_bound N hA hbound).choose_spec.1⟩

/-- The chosen constant has the actual Taylor estimate, uniformly in both variables. -/
theorem taylorKernelBound_spec (ξ θ : EuclideanSpace ℝ (Fin d)) :
    ‖taylorRemainder N A ξ θ‖ ≤
      (taylorKernelBound A hA hbound : ℝ) * weight (q - N) ξ *
        weight (taylorMomentExponent N q) θ :=
  (exists_taylorRemainder_bound N hA hbound).choose_spec.2 ξ θ

/-- The Taylor growth constant at one external frequency, with exact order q-N. -/
def taylorKernelFrequencyBound (ξ : EuclideanSpace ℝ (Fin d)) : ℝ≥0 :=
  ⟨(taylorKernelBound A hA hbound : ℝ) * weight (q - N) ξ,
    mul_nonneg (taylorKernelBound A hA hbound).coe_nonneg (weight_nonneg _ _)⟩

/-- Apply the actual Taylor remainder family to an original order-`ρ` input
by the normalized weak Fourier kernel. Its required growth estimate is
proved from the source's finite derivative hypotheses. -/
def taylorWeakOutputCLM (hρ : taylorMomentExponent N q ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    FourierRadon ρ (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon (ρ - taylorMomentExponent N q) (EuclideanSpace ℝ (Fin d)) :=
  (weakOutputCLM (ρ - taylorMomentExponent N q) (taylorMomentExponent N q)
    (taylorOutputOrderAdmissible hρ) (fun θ => taylorRemainder N A ξ θ)
    (continuous_taylorRemainder_displacement N hA.continuous ξ)
    (taylorKernelFrequencyBound A hA hbound ξ) (taylorKernelBound_spec A hA hbound ξ)).comp
    (inclusionCLM (show ρ - taylorMomentExponent N q + taylorMomentExponent N q ≤ ρ
      by linarith))

private theorem norm_taylorWeakOutputCLM_bound
    (hρ : taylorMomentExponent N q ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    ‖taylorWeakOutputCLM A hA hbound hρ ξ u‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
        Real.sqrt 2 ^ (ρ - taylorMomentExponent N q) *
        (taylorKernelBound A hA hbound : ℝ)) * weight (q - N) ξ * ‖u‖ := by
  have hinput : ρ - taylorMomentExponent N q + taylorMomentExponent N q ≤ ρ := by
    linarith
  calc
    ‖taylorWeakOutputCLM A hA hbound hρ ξ u‖ ≤
        (((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
          Real.sqrt 2 ^ |ρ - taylorMomentExponent N q| *
          (taylorKernelFrequencyBound A hA hbound ξ : ℝ)) * ‖inclusion hinput u‖ :=
      norm_weakOutputCLM_apply_le _ _ (taylorOutputOrderAdmissible hρ)
        (fun θ => taylorRemainder N A ξ θ)
        (continuous_taylorRemainder_displacement N hA.continuous ξ)
        (taylorKernelFrequencyBound A hA hbound ξ) (taylorKernelBound_spec A hA hbound ξ) _
    _ ≤ (((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
          Real.sqrt 2 ^ (ρ - taylorMomentExponent N q) *
          (taylorKernelFrequencyBound A hA hbound ξ : ℝ)) * ‖u‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
      exact mul_le_mul_of_nonneg_left (norm_inclusion_le hinput u) (by positivity)
    _ = _ := by
      change (_ * _ * ((taylorKernelBound A hA hbound : ℝ) * weight (q - N) ξ)) * ‖u‖ = _
      ring

/-- One constant controls every external frequency and every original input.
Its frequency order is exactly `q-N`. -/
theorem exists_norm_taylorWeakOutputCLM_bound
    (hρ : taylorMomentExponent N q ≤ ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ u,
      ‖taylorWeakOutputCLM A hA hbound hρ ξ u‖ ≤
        K * weight (q - N) ξ * ‖u‖ := by
  refine ⟨((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ *
    Real.sqrt 2 ^ (ρ - taylorMomentExponent N q) *
      (taylorKernelBound A hA hbound : ℝ), by positivity, ?_⟩
  exact norm_taylorWeakOutputCLM_bound A hA hbound hρ

include hA hbound in
/-- Scalar tests of the weak remainder kernel are genuinely integrable
against the original input's locally finite total variation. -/
theorem integrable_taylorWeakOutputTest
    (hρ : taylorMomentExponent N q ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (φ : (EuclideanSpace ℝ (Fin d)) →C_c ℂ) :
    Integrable (fun θ => LocalComplexMeasure.compactIntegral
      (fourierMeasure (taylorRemainder N A ξ θ)).1
      (LocalComplexMeasure.translateCompactTest φ θ)) (fourierMeasure u).1.variation := by
  have hinput : ρ - taylorMomentExponent N q + taylorMomentExponent N q ≤ ρ := by
    linarith
  have h := integrable_weakOutputTest (ρ - taylorMomentExponent N q)
    (taylorMomentExponent N q) (taylorOutputOrderAdmissible hρ)
    (fun θ => taylorRemainder N A ξ θ)
    (continuous_taylorRemainder_displacement N hA.continuous ξ)
    (taylorKernelFrequencyBound A hA hbound ξ) (taylorKernelBound_spec A hA hbound ξ)
    (inclusion hinput u) φ
  simpa only [fourierMeasure_inclusion_val] using h

/-- The actual Fourier measure satisfies the normalized weak integral formula
with the literal full Taylor remainder, using the original input measure. -/
theorem compactIntegral_fourierMeasure_taylorWeakOutputCLM
    (hρ : taylorMomentExponent N q ≤ ρ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (φ : (EuclideanSpace ℝ (Fin d)) →C_c ℂ) :
    LocalComplexMeasure.compactIntegral
      (fourierMeasure (taylorWeakOutputCLM A hA hbound hρ ξ u)).1 φ =
        (((((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ : ℝ) : ℂ) *
          WeightedMeasure.integral (fourierMeasure u)
            (fun θ => LocalComplexMeasure.compactIntegral
              (fourierMeasure (taylorRemainder N A ξ θ)).1
              (LocalComplexMeasure.translateCompactTest φ θ))) := by
  have hinput : ρ - taylorMomentExponent N q + taylorMomentExponent N q ≤ ρ := by
    linarith
  have hformula := compactIntegral_fourierMeasure_weakOutputCLM
    (ρ - taylorMomentExponent N q) (taylorMomentExponent N q)
    (taylorOutputOrderAdmissible hρ) (fun θ => taylorRemainder N A ξ θ)
    (continuous_taylorRemainder_displacement N hA.continuous ξ)
    (taylorKernelFrequencyBound A hA hbound ξ) (taylorKernelBound_spec A hA hbound ξ)
    (inclusion hinput u) φ
  have hintegral := WeightedMeasure.integral_order_independent
    (fourierMeasure (inclusion hinput u)) (fourierMeasure u)
    (fourierMeasure_inclusion_val hinput u)
    (fun θ => LocalComplexMeasure.compactIntegral
      (fourierMeasure (taylorRemainder N A ξ θ)).1
      (LocalComplexMeasure.translateCompactTest φ θ))
  exact hformula.trans (congrArg
    (fun z : ℂ => (((((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹
      : ℝ) : ℂ) * z)) hintegral)

/-- At a fixed input the actual weak remainder output is norm-continuous in
the external frequency, under exactly finite `C^N` regularity. -/
theorem continuous_taylorWeakOutputCLM_apply
    (hρ : taylorMomentExponent N q ≤ ρ)
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    Continuous (fun ξ => taylorWeakOutputCLM A hA hbound hρ ξ u) := by
  have hinput : ρ - taylorMomentExponent N q + taylorMomentExponent N q ≤ ρ := by
    linarith
  exact continuous_weakOutputCLM_parameter (ρ - taylorMomentExponent N q)
    (taylorMomentExponent N q) (taylorOutputOrderAdmissible hρ)
    (fun ξ θ => taylorRemainder N A ξ θ)
    (continuous_taylorRemainder_displacement N hA.continuous)
    (continuous_taylorRemainder_parameter hA)
    (taylorKernelFrequencyBound A hA hbound)
    (continuous_const.mul (continuous_weight (q - N)))
    (taylorKernelBound_spec A hA hbound) (inclusion hinput u)

/-- A norm-continuous input family gives a norm-continuous actual weak Taylor
remainder family at the exact remaining Fourier order. -/
theorem continuous_taylorWeakProductFamily
    (hρ : taylorMomentExponent N q ≤ ρ)
    (B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hB : Continuous B) :
    Continuous (fun ξ => taylorWeakOutputCLM A hA hbound hρ ξ (B ξ)) := by
  obtain ⟨K, _, hK⟩ := exists_norm_taylorWeakOutputCLM_bound A hA hbound hρ
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hmajorant : Continuous (fun ξ =>
      (K * weight (q - N) ξ) * ‖B ξ - B ξ₀‖) :=
    (continuous_const.mul (continuous_weight (q - N))).mul
      (hB.sub continuous_const).norm
  have hzero : Tendsto
      (fun ξ => taylorWeakOutputCLM A hA hbound hρ ξ (B ξ) -
        taylorWeakOutputCLM A hA hbound hρ ξ (B ξ₀)) (𝓝 ξ₀) (𝓝 0) := by
    apply squeeze_zero_norm (fun ξ => ?_)
      (by simpa only [sub_self, norm_zero, mul_zero] using hmajorant.tendsto ξ₀)
    rw [← map_sub]
    exact hK ξ (B ξ - B ξ₀)
  have hfixed := (continuous_taylorWeakOutputCLM_apply A hA hbound hρ (B ξ₀)).tendsto ξ₀
  simpa only [sub_add_cancel, zero_add] using hzero.add hfixed

/-- Applying the genuine Taylor kernel to a family of order `n` gives one
uniform bound of the exact order `q+n-N`, with no remainder estimate assumed. -/
theorem exists_norm_taylorWeakProductFamily_bound
    (hρ : taylorMomentExponent N q ≤ ρ)
    (B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hB : ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ, ‖B ξ‖ ≤ D * weight n ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ,
      ‖taylorWeakOutputCLM A hA hbound hρ ξ (B ξ)‖ ≤
        K * weight (q + n - N) ξ := by
  obtain ⟨C, hC, hAout⟩ := exists_norm_taylorWeakOutputCLM_bound A hA hbound hρ
  obtain ⟨D, hD, hBbound⟩ := hB
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro ξ
  calc
    ‖taylorWeakOutputCLM A hA hbound hρ ξ (B ξ)‖ ≤
        C * weight (q - N) ξ * ‖B ξ‖ := hAout ξ (B ξ)
    _ ≤ C * weight (q - N) ξ * (D * weight n ξ) :=
      mul_le_mul_of_nonneg_left (hBbound ξ) (mul_nonneg hC (weight_nonneg _ _))
    _ = (C * D) * weight (q + n - N) ξ := by
      rw [show q + n - (N : ℝ) = (q - N) + n by ring, weight_add]
      ring

end Barron.FourierRadon

end
