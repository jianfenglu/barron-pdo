module

public import Barron.Fourier.Kernel
public import Barron.Measure.WeightedKernelSchwartz

/-!
# Schwartz pairings of the normalized weak Fourier output

The actual normalized weak output has a literal nested Schwartz-test
pairing, with the paper's factor (2π)^(-d). Both the inner translated test
and the outer scalar integrand are genuinely integrable against the
intrinsic local variations. Norm continuity of the original Fourier–Radon
family suffices, including for negative input orders and dimension zero.

These formulas describe the constructed weak output. Identification with
classical quantization and its bilinear transpose remains a separate proof.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap NNReal

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Each translated inner Schwartz test is integrable against the actual symbol Fourier variation. -/
theorem integrable_weakOutputInnerSchwartzTest {ρ : ℝ}
    (a : E → FourierRadon ρ E) (φ : 𝓢(E, ℂ)) (η : E) :
    Integrable (fun θ => φ (η + θ)) (fourierMeasure (a η)).1.variation :=
  WeightedMeasure.integrable_translatedSchwartzTest (fourierMeasure (a η)) φ η

/-- The nested outer Schwartz integrand is integrable for every real input order. -/
theorem integrable_weakOutputSchwartzTest (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (φ : 𝓢(E, ℂ)) :
    Integrable (fun η => WeightedMeasure.integral (fourierMeasure (a η))
      (fun θ => φ (η + θ))) (fourierMeasure u).1.variation :=
  WeightedMeasure.integrable_schwartzKernelTest r m hr
    (continuous_fourierMeasure_family ha) (norm_fourierMeasure_family_le hA)
    (fourierMeasure u) φ

/-- The normalized weak measure has the literal bilinear Schwartz-test pairing. -/
theorem toTemperedDistribution_weakOutputMeasure_apply (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (φ : 𝓢(E, ℂ)) :
    WeightedMeasure.toTemperedDistribution (weakOutputMeasure r m hr a ha A hA u) φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => WeightedMeasure.integral (fourierMeasure (a η))
            (fun θ => φ (η + θ)))) := by
  rw [weakOutputMeasure, WeightedMeasure.toTemperedDistribution_smul]
  change (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
    WeightedMeasure.toTemperedDistribution
      (WeightedMeasure.kernel r m hr (fun η => fourierMeasure (a η))
        (continuous_fourierMeasure_family ha) A (norm_fourierMeasure_family_le hA)
        (fourierMeasure u)) φ) = _
  rw [WeightedMeasure.toTemperedDistribution_kernel_apply]

/-- The actual angular Fourier transform of the weak output satisfies the normalized formula. -/
theorem angularFourierDistribution_weakOutputCLM_apply (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (φ : 𝓢(E, ℂ)) :
    Fourier.angularFourierDistribution E
        (weakOutputCLM r m hr a ha A hA u).toDistribution φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => WeightedMeasure.integral (fourierMeasure (a η))
            (fun θ => φ (η + θ)))) := by
  rw [angularFourierDistribution_weakOutputCLM,
    toTemperedDistribution_weakOutputMeasure_apply]

/-- The constructed output distribution itself pairs through the actual inverse angular Schwartz transform. -/
theorem weakOutputCLM_toDistribution_apply (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (φ : 𝓢(E, ℂ)) :
    (weakOutputCLM r m hr a ha A hA u).toDistribution φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => WeightedMeasure.integral (fourierMeasure (a η))
            (fun θ => (Fourier.angularFourier E).symm φ (η + θ)))) := by
  rw [weakOutputCLM_toDistribution, Fourier.angularFourierDistribution_symm_apply,
    toTemperedDistribution_weakOutputMeasure_apply]

end Barron.FourierRadon

end

