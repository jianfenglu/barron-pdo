module

public import Barron.Fourier.KernelOrder

/-!
# The actual weak output is unchanged by lowering the family's moment order

The original Fourier measure is preserved by order inclusion. The proof
uses the genuine Schwartz pairing and order-independent intrinsic integral.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal SchwartzMap

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ρ₀ ρ₁ r m : ℝ}

/-- Equal actual families give the same weak-output map, independently of
their continuity proofs and valid numerical growth constants. -/
theorem weakOutputCLM_congr_family {ρ : ℝ} (hr : |r| ≤ ρ)
    (a b : E → FourierRadon ρ E) (hab : a = b)
    (ha : Continuous a) (hb : Continuous b) (A B : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ (A : ℝ) * weight m η)
    (hB : ∀ η, ‖b η‖ ≤ (B : ℝ) * weight m η) :
    weakOutputCLM r m hr a ha A hA = weakOutputCLM r m hr b hb B hB := by
  subst b
  exact weakOutputCLM_bound_independent r m hr a ha A B hA hB

/-- Lowering a symbol family's admitted Fourier moment changes neither
its original measure nor its actual weak output. -/
theorem weakOutputCLM_inclusion_family (hρ : ρ₀ ≤ ρ₁) (hr : |r| ≤ ρ₀)
    (a : E → FourierRadon ρ₁ E) (ha : Continuous a) (C : ℝ≥0)
    (hC : ∀ η, ‖a η‖ ≤ (C : ℝ) * weight m η) :
    weakOutputCLM r m hr (fun η => inclusion hρ (a η))
        ((inclusionCLM hρ).continuous.comp ha) C
        (fun η => (norm_inclusion_le hρ (a η)).trans (hC η)) =
      weakOutputCLM r m (hr.trans hρ) a ha C hC := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext
  ext φ
  rw [weakOutputCLM_toDistribution_apply, weakOutputCLM_toDistribution_apply]
  apply congrArg (fun z : ℂ => (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) * z))
  apply congrArg (WeightedMeasure.integral (fourierMeasure u))
  funext η
  exact WeightedMeasure.integral_order_independent
    (fourierMeasure (inclusion hρ (a η))) (fourierMeasure (a η))
    (fourierMeasure_inclusion_val hρ (a η))
    (fun θ => (Fourier.angularFourier E).symm φ (η + θ))

end Barron.FourierRadon

end
