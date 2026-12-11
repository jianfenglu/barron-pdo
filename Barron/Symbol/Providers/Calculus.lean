module

public import Barron.Symbol.Product
public import Barron.Symbol.FrequencyDerivatives
public import Barron.Symbol.SpatialRadon

/-!
# Proposition 2.9 and equation (2.9)

Complete source assembly from the separately checked mathematical producers.
Statement review, mechanical freezing and source-proof sealing are recorded separately.
-/

@[expose] public noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Barron.Symbol

open Differential MeasureTheory

variable {d : ℕ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]
  {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The full product, frequency, and normalized spatial calculus, including the
all-multiindex estimate on one actual represented Fourier–Radon family. -/
theorem Provider.calculus (ha : IsFourierRadonSymbol m ρ a) :
    (∀ (n : ℝ)
        (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ),
      IsFourierRadonSymbol n ρ b →
        IsFourierRadonSymbol (m + n) ρ (fun x ξ => a x ξ * b x ξ)) ∧
    (∀ β : Fin d → ℕ,
      IsFourierRadonSymbol (m - (∑ j, β j : ℕ)) ρ
        (fun x ξ => multiindexPartial β (a x) ξ)) ∧
    (∀ α : Fin d → ℕ, (multiindexOrder α : ℝ) ≤ ρ →
      IsFourierRadonSymbol m (ρ - (multiindexOrder α : ℝ))
        (Barron.Symbol.normalizedSpatialPartial α a)) ∧
    ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      ContDiff ℝ ∞ A ∧
      (∀ x ξ, FourierRadon.toBoundedContinuous ha.nonneg (A ξ) x = a x ξ) ∧
      ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)),
          (FourierRadon.multiindexDerivativeSubCLM ρ α (multiindexPartial β A ξ)).toDistribution =
            Barron.BoundedContinuousFunction.toTemperedDistribution volume
              ((-Complex.I) ^ multiindexOrder α •
                (ha.isClassicalSymbol.multiindexPartial_frequency β).spatialPartialBCF α ξ) ∧
          (FourierRadon.fourierMeasure
              (FourierRadon.multiindexDerivativeSubCLM ρ α (multiindexPartial β A ξ))).1 =
            LocalComplexMeasure.density (FourierRadon.fourierMeasure (multiindexPartial β A ξ)).1
              (monomial α) (continuous_monomial α) ∧
          ‖FourierRadon.multiindexDerivativeSubCLM ρ α (multiindexPartial β A ξ)‖ ≤
            ‖multiindexPartial β A ξ‖ ∧
          ‖multiindexPartial β A ξ‖ ≤ C * weight (m - (∑ j, β j : ℕ)) ξ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n b hb
    exact ha.mul hb
  · intro β
    exact ha.multiindexPartial_frequency β
  · intro α hαρ
    exact ha.normalizedSpatialPartial α hαρ
  · obtain ⟨A, hA, hrep, hbound⟩ := ha.exists_spatialDerivative_estimates
    refine ⟨A, hA, hrep, fun β => ?_⟩
    obtain ⟨C, hC, hCbound⟩ := hbound β
    refine ⟨C, hC, fun α ξ => ?_⟩
    exact ⟨(hCbound α ξ).1,
      FourierRadon.fourierMeasure_multiindexDerivativeSubCLM_val ρ α _,
      (hCbound α ξ).2⟩

end Barron.Symbol

end
