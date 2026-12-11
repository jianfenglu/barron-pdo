module

public import Barron.Operator.TransposeUniqueness

/-!
# Proposition 3.1 and equations (3.1)-(3.4)

Complete source assembly from the separately checked mathematical producers.
Statement review, mechanical freezing and source-proof sealing are recorded separately.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual classical quantization, unique bilinear Schwartz transpose,
and full distributional extension, with their literal source formulas. -/
theorem Provider.classicalQuantization_and_transpose (ha : IsClassicalSymbol m a) :
    (∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
      Integrable (fun η => Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η *
        angularFourier (EuclideanSpace ℝ (Fin d)) u η)) ∧
    (∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
      classicalQuantizationSchwartzCLM ha u x =
        ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
          ∫ η, Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η *
            angularFourier (EuclideanSpace ℝ (Fin d)) u η) ∧
    Continuous (classicalQuantizationSchwartzCLM ha) ∧
    Continuous (classicalTransposeSchwartzCLM ha) ∧
    (∀ u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∫ x, classicalQuantizationSchwartzCLM ha u x * φ x) =
        ∫ x, u x * classicalTransposeSchwartzCLM ha φ x) ∧
    (∀ T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →
        𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      (∀ u φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        (∫ x, classicalQuantizationSchwartzCLM ha u x * φ x) =
          ∫ x, u x * T φ x) →
      T = (classicalTransposeSchwartzCLM ha :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) ∧
    (∀ (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)),
      angularFourier (EuclideanSpace ℝ (Fin d)) (classicalTransposeSchwartzCLM ha φ) (-η) =
        ∫ x, Complex.exp (Complex.I * (inner ℝ x η : ℂ)) * a x η * φ x) ∧
    (∀ (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
        (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      classicalQuantizationDistributionCLM ha u φ = u (classicalTransposeSchwartzCLM ha φ)) ∧
    (∀ u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      classicalQuantizationDistributionCLM ha (u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) =
        (classicalQuantizationSchwartzCLM ha u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))) ∧
    (∀ η : EuclideanSpace ℝ (Fin d),
      classicalQuantizationDistributionCLM ha (planeWaveDistribution η) =
        Barron.BoundedContinuousFunction.toTemperedDistribution volume
          (classicalPlaneWaveOutput ha η)) ∧
    (∀ η x : EuclideanSpace ℝ (Fin d),
      classicalPlaneWaveOutput ha η x =
        a x η * Complex.exp (Complex.I * (inner ℝ x η : ℂ))) := by
  refine ⟨?_, ?_, (classicalQuantizationSchwartzCLM ha).continuous,
    (classicalTransposeSchwartzCLM ha).continuous, ?_, ?_, ?_,
    classicalQuantizationDistributionCLM_apply ha,
    classicalQuantizationDistributionCLM_coe ha,
    classicalQuantizationDistributionCLM_planeWave ha, ?_⟩
  · intro u x
    simpa only [planeWave] using integrable_classicalQuantization_integrand ha u x
  · intro u x
    rw [classicalQuantizationSchwartzCLM_apply]
    exact classicalQuantization_eq_integral ha u x
  · intro u φ
    simpa only [classicalQuantizationSchwartzCLM_apply] using
      integral_classicalQuantization_eq_transpose ha u φ
  · intro T hT
    funext φ
    exact classicalTranspose_eq_of_pairings ha φ (T φ) (fun u => by
      simpa only [classicalQuantizationSchwartzCLM_apply] using hT u φ)
  · intro φ η
    simpa only [transposeAmplitude, planeWave] using
      angularFourier_classicalTranspose_reflect ha φ η
  · intro η x
    rw [classicalPlaneWaveOutput_apply]
    exact mul_comm _ _

end Barron.Operator

end
