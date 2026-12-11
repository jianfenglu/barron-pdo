-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Barron.Operator.TransposeUniqueness
import Barron.Operator.Providers.ClassicalQuantization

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
theorem classicalQuantization_and_transpose (ha : IsClassicalSymbol m a) :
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
        a x η * Complex.exp (Complex.I * (inner ℝ x η : ℂ))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact Barron.Operator.Provider.classicalQuantization_and_transpose ha
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end Barron.Operator

end
-- FROZEN_ANCHOR_SUFFIX_END
