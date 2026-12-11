module

public import Barron.Fourier.KernelPairing
public import Barron.Fourier.Reflection

/-!
# Reflected Fourier pairing of the weak output

The Schwartz pairing of the actual weak output equals the nested reflected
forward Fourier integral with both factors of `(2π)^(-d)` visible. This is
the measure-side expression on manuscript page 11. Identification with
classical quantization still requires the classical transpose construction.
-/

@[expose] public noncomputable section

open scoped SchwartzMap NNReal

namespace Barron

namespace WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E]

/-- Scalar multiplication of a test commutes with the literal weighted complex integral. -/
theorem integral_const_mul {s : ℝ} (μ : WeightedMeasure s E) (c : ℂ) (f : E → ℂ) :
    integral μ (fun x => c * f x) = c * integral μ f := by
  rw [integral, integral]
  have h : (fun x => (weight (-s) x : ℂ) * (c * f x)) =
      fun x => c * ((weight (-s) x : ℂ) * f x) := by
    funext x
    ring
  rw [h, Barron.ComplexMeasure.integral_smul_test]

end WeightedMeasure

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The weak output has the literal double-normalized, bilinear Fourier pairing. -/
theorem weakOutputCLM_toDistribution_apply_reflectedFourier (r m : ℝ) {ρ : ℝ}
    (hr : |r| ≤ ρ) (a : E → FourierRadon ρ E) (ha : Continuous a) (A : ℝ≥0)
    (hA : ∀ η, ‖a η‖ ≤ A * weight m η) (u : FourierRadon (r + m) E)
    (ψ : 𝓢(E, ℂ)) :
    (weakOutputCLM r m hr a ha A hA u).toDistribution ψ =
      ((((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) ^ 2) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => WeightedMeasure.integral (fourierMeasure (a η))
            (fun θ => Fourier.angularFourier E ψ (-η - θ)))) := by
  rw [weakOutputCLM_toDistribution_apply]
  simp_rw [Fourier.angularFourier_symm_apply_eq_reflect,
    neg_add_rev, show ∀ η θ : E, -θ + -η = -η - θ by
      intro η θ
      rw [sub_eq_add_neg, add_comm], WeightedMeasure.integral_const_mul]
  ring

end FourierRadon

end Barron

end
