module

public import Barron.Fourier.RadonSpace
public import Barron.Measure.WeightedKernelCompact

/-!
# Normalized weak Fourier output from a norm-continuous family

An actual Fourier–Radon-valued family gives its genuine family of Fourier
measures. The weighted local kernel, multiplied by the angular inverse
factor `(2π)^(-d)`, defines a bounded map between the exact Fourier–Radon
norms. Its actual Fourier measure has the intrinsic compact-test formula.

This is measure and Fourier infrastructure for Theorem 3.2. It does not
define classical quantization or identify its output with the classical
distributional pseudodifferential operator.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped CompactlySupported NNReal

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Norm continuity of a Fourier–Radon family gives norm continuity of its actual Fourier measures. -/
theorem continuous_fourierMeasure_family {ρ : ℝ} {a : E → FourierRadon ρ E}
    (ha : Continuous a) : Continuous (fun η => fourierMeasure (a η)) :=
  (fourierLinearIsometryEquiv ρ).continuous.comp ha

/-- The literal source growth bound passes through the exact Fourier isometry. -/
theorem norm_fourierMeasure_family_le {ρ m : ℝ} {a : E → FourierRadon ρ E}
    {A : ℝ≥0} (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (η : E) :
    ‖fourierMeasure (a η)‖ ≤ A * weight m η := by
  rw [← norm_eq_fourierMeasure]
  exact hA η

/-- The actual weak Fourier output measure with the paper's angular normalization. -/
def weakOutputMeasure (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E) :
    WeightedMeasure r E :=
  (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
    WeightedMeasure.kernel r m hr (fun η => fourierMeasure (a η))
      (continuous_fourierMeasure_family ha) A (norm_fourierMeasure_family_le hA)
      (fourierMeasure u))

/-- The normalized weak Fourier construction as an actual bounded complex-linear map. -/
def weakOutputCLM (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) :
    FourierRadon (r + m) E →L[ℂ] FourierRadon r E :=
  (fourierLinearIsometryEquiv (E := E) r).symm.toLinearIsometry.toContinuousLinearMap.comp
    (((((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
      WeightedMeasure.kernelCLM r m hr (fun η => fourierMeasure (a η))
        (continuous_fourierMeasure_family ha) A (norm_fourierMeasure_family_le hA))).comp
      (fourierLinearIsometryEquiv (E := E) (r + m)).toLinearIsometry.toContinuousLinearMap)

/-- The output is the inverse Fourier construction of the actual normalized measure. -/
theorem weakOutputCLM_apply (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E) :
    weakOutputCLM r m hr a ha A hA u =
      ofWeightedMeasure (weakOutputMeasure r m hr a ha A hA u) := rfl

/-- The source Fourier measure is exactly the normalized weak construction. -/
theorem fourierMeasure_weakOutputCLM (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E) :
    fourierMeasure (weakOutputCLM r m hr a ha A hA u) =
      weakOutputMeasure r m hr a ha A hA u := by
  rw [weakOutputCLM_apply, fourierMeasure_ofWeightedMeasure]

/-- The actual native distribution has precisely the constructed measure as its angular transform. -/
theorem angularFourierDistribution_weakOutputCLM (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E) :
    Fourier.angularFourierDistribution E (weakOutputCLM r m hr a ha A hA u).toDistribution =
      WeightedMeasure.toTemperedDistribution (weakOutputMeasure r m hr a ha A hA u) := by
  rw [fourierMeasure_spec, fourierMeasure_weakOutputCLM]

/-- The output's underlying distribution is the genuine inverse angular Fourier transform. -/
theorem weakOutputCLM_toDistribution (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E) :
    (weakOutputCLM r m hr a ha A hA u).toDistribution =
      (Fourier.angularFourierDistribution E).symm
        (WeightedMeasure.toTemperedDistribution (weakOutputMeasure r m hr a ha A hA u)) := by
  rw [toDistribution_eq_inverseFourier, fourierMeasure_weakOutputCLM]

/-- The weak output measure obeys the exact normalized Peetre bound. -/
theorem norm_weakOutputMeasure_le (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E) :
    ‖weakOutputMeasure r m hr a ha A hA u‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ |r| * (A : ℝ)) * ‖u‖ := by
  have hc : 0 ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ := by positivity
  rw [weakOutputMeasure, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc
    _ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ *
        (Real.sqrt 2 ^ |r| * (A : ℝ) * ‖fourierMeasure u‖) :=
      mul_le_mul_of_nonneg_left
        (WeightedMeasure.norm_kernel_le r m hr (fun η => fourierMeasure (a η))
          (continuous_fourierMeasure_family ha) A (norm_fourierMeasure_family_le hA)
          (fourierMeasure u)) hc
    _ = _ := by rw [← norm_eq_fourierMeasure]; ring

/-- The original Fourier–Radon norm has the same normalized estimate, for all real input orders. -/
theorem norm_weakOutputCLM_apply_le (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E) :
    ‖weakOutputCLM r m hr a ha A hA u‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ |r| * (A : ℝ)) * ‖u‖ := by
  rw [norm_eq_fourierMeasure, fourierMeasure_weakOutputCLM]
  exact norm_weakOutputMeasure_le r m hr a ha A hA u

/-- One uniform operator bound is fixed before the variable input. -/
theorem norm_weakOutputCLM_le (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) :
    ‖weakOutputCLM r m hr a ha A hA‖ ≤
      ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ |r| * (A : ℝ) :=
  (weakOutputCLM r m hr a ha A hA).opNorm_le_bound (by positivity)
    (norm_weakOutputCLM_apply_le r m hr a ha A hA)

/-- The scalar outer integral in the weak Fourier formula is genuinely integrable. -/
theorem integrable_weakOutputTest (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (φ : C_c(E, ℂ)) :
    Integrable (fun η => LocalComplexMeasure.compactIntegral (fourierMeasure (a η)).1
      (LocalComplexMeasure.translateCompactTest φ η)) (fourierMeasure u).1.variation :=
  WeightedMeasure.integrable_compactKernelTest r m hr
    (continuous_fourierMeasure_family ha) (norm_fourierMeasure_family_le hA)
    (fourierMeasure u) φ

/-- The actual normalized measure satisfies the intrinsic compact-test Fourier formula. -/
theorem compactIntegral_weakOutputMeasure (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (φ : C_c(E, ℂ)) :
    LocalComplexMeasure.compactIntegral (weakOutputMeasure r m hr a ha A hA u).1 φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => LocalComplexMeasure.compactIntegral (fourierMeasure (a η)).1
            (LocalComplexMeasure.translateCompactTest φ η))) := by
  change LocalComplexMeasure.compactIntegral
    (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
      (WeightedMeasure.kernel r m hr (fun η => fourierMeasure (a η))
        (continuous_fourierMeasure_family ha) A (norm_fourierMeasure_family_le hA)
        (fourierMeasure u)).1) φ = _
  rw [LocalComplexMeasure.compactIntegral_smul_measure,
    WeightedMeasure.compactIntegral_kernel]
  rfl

/-- The Fourier measure of the actual output distribution has the same intrinsic formula. -/
theorem compactIntegral_fourierMeasure_weakOutputCLM (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (φ : C_c(E, ℂ)) :
    LocalComplexMeasure.compactIntegral (fourierMeasure (weakOutputCLM r m hr a ha A hA u)).1 φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => LocalComplexMeasure.compactIntegral (fourierMeasure (a η)).1
            (LocalComplexMeasure.translateCompactTest φ η))) := by
  rw [fourierMeasure_weakOutputCLM]
  exact compactIntegral_weakOutputMeasure r m hr a ha A hA u φ

/-- A different valid numerical growth bound does not change the actual output measure. -/
theorem weakOutputMeasure_bound_independent (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A B : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (hB : ∀ η, ‖a η‖ ≤ B * weight m η)
    (u : FourierRadon (r + m) E) :
    weakOutputMeasure r m hr a ha A hA u = weakOutputMeasure r m hr a ha B hB u := by
  unfold weakOutputMeasure
  rw [WeightedMeasure.kernel_bound_independent r m hr
    (fun η => fourierMeasure (a η)) (continuous_fourierMeasure_family ha) A B
    (norm_fourierMeasure_family_le hA) (norm_fourierMeasure_family_le hB)]

/-- The entire continuous linear output map is independent of the chosen growth bound. -/
theorem weakOutputCLM_bound_independent (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A B : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (hB : ∀ η, ‖a η‖ ≤ B * weight m η) :
    weakOutputCLM r m hr a ha A hA = weakOutputCLM r m hr a ha B hB := by
  apply ContinuousLinearMap.ext
  intro u
  rw [weakOutputCLM_apply, weakOutputCLM_apply,
    weakOutputMeasure_bound_independent r m hr a ha A B hA hB]

end Barron.FourierRadon

end
