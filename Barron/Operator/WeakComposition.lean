module

public import Barron.Operator.ShiftedClassicalAction
public import Barron.Fourier.ShiftedKernelContinuity

/-!
# Actual weak composition of classical PDOs

The continuous bounded operator of the concrete shifted product family agrees
with the actual composition on every stated Fourier–Radon input. Pairing the
scalar outer integral against genuine transposes keeps integration order fixed.
This proves the weak composition restriction, not classical S^(m+n) membership
or the classical finite remainder order.
-/

@[expose] public noncomputable section
open MeasureTheory
open scoped SchwartzMap NNReal

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weakOutputCLM_pairing_modulated_family
    (r m : ℝ) {ρ : ℝ} (hr : |r| ≤ ρ)
    (A : E → FourierRadon ρ E) (hA : Continuous A) (C : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ C * weight m η) (u : FourierRadon (r + m) E)
    (φ : 𝓢(E, ℂ)) :
    (weakOutputCLM r m hr A hA C hC u).toDistribution φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun ξ => Fourier.modulationDistributionCLM ξ (A ξ).toDistribution φ)) := by
  rw [weakOutputCLM_toDistribution_apply]
  simp_rw [modulationDistribution_apply_eq_integral]

end Barron.FourierRadon

namespace Barron.Operator

open Fourier FourierRadon Symbol

variable {d : ℕ} {m n ρ t : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

theorem classicalComposition_pairing_planeWaves {s : ℝ}
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    classicalQuantizationDistributionCLM ha
        (classicalQuantizationDistributionCLM hb u.toDistribution) φ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun ξ => classicalQuantizationDistributionCLM ha
            (classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ)) φ)) := by
  change u.toDistribution (classicalTransposeSchwartzCLM hb (classicalTransposeSchwartzCLM ha φ)) = _
  rw [toDistribution_pairing_planeWaves, finrank_euclideanSpace_fin]
  rfl

def weakProductGrowthBound (d : ℕ) (ρ : ℝ) (C D : ℝ≥0) : ℝ≥0 :=
  ⟨((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ ρ * (C : ℝ) * (D : ℝ), by positivity⟩

def weakCompositionCLM (hρ : |m| ≤ ρ) (ht : |t| ≤ ρ - |m|)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A) (hB : Continuous B) (C D : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ C * weight m η) (hD : ∀ η, ‖B η‖ ≤ D * weight n η) :
    FourierRadon (t + (m + n)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon t (EuclideanSpace ℝ (Fin d)) :=
  weakOutputCLM t (m + n) ht (fun ξ => shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ))
    (continuous_shiftedWeakProductFamily hρ A B hA hB C hC)
    (weakProductGrowthBound d ρ C D)
    (by intro ξ
        simpa only [weakProductGrowthBound, NNReal.coe_mk, finrank_euclideanSpace_fin] using
          norm_shiftedWeakProductFamily_le hρ A B hA C D hC hD ξ)

theorem weakCompositionCLM_toDistribution
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (hρ : |m| ≤ ρ) (ht : |t| ≤ ρ - |m|)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A) (hB : Continuous B)
    (hrepA : ∀ x η, toBoundedContinuous ((abs_nonneg m).trans hρ) (A η) x = a x η)
    (hrepB : ∀ x η, toBoundedContinuous ((abs_nonneg m).trans hρ) (B η) x = b x η)
    (C D : ℝ≥0) (hC : ∀ η, ‖A η‖ ≤ C * weight m η)
    (hD : ∀ η, ‖B η‖ ≤ D * weight n η)
    (u : FourierRadon (t + (m + n)) (EuclideanSpace ℝ (Fin d))) :
    (weakCompositionCLM hρ ht A B hA hB C D hC hD u).toDistribution =
      classicalQuantizationDistributionCLM ha
        (classicalQuantizationDistributionCLM hb u.toDistribution) := by
  ext φ
  unfold weakCompositionCLM
  rw [weakOutputCLM_pairing_modulated_family,
    classicalComposition_pairing_planeWaves, finrank_euclideanSpace_fin]
  congr 1
  congr 1
  funext ξ
  exact congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => T φ)
    (shiftedWeakOutputCLM_composition_planeWave ha hb hρ A B hA hrepA hrepB C hC ξ)

theorem norm_weakCompositionCLM_le
    (hρ : |m| ≤ ρ) (ht : |t| ≤ ρ - |m|)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A) (hB : Continuous B) (C D : ℝ≥0)
    (hC : ∀ η, ‖A η‖ ≤ C * weight m η) (hD : ∀ η, ‖B η‖ ≤ D * weight n η) :
    ‖weakCompositionCLM hρ ht A B hA hB C D hC hD‖ ≤
      ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |t| *
        (((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ ρ * (C : ℝ) * (D : ℝ)) := by
  unfold weakCompositionCLM
  simpa only [weakProductGrowthBound, NNReal.coe_mk, finrank_euclideanSpace_fin] using
    norm_weakOutputCLM_le t (m + n) ht
      (fun ξ => shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ))
      (continuous_shiftedWeakProductFamily hρ A B hA hB C hC)
      (weakProductGrowthBound d ρ C D)
      (by intro ξ
          simpa only [weakProductGrowthBound, NNReal.coe_mk, finrank_euclideanSpace_fin] using
            norm_shiftedWeakProductFamily_le hρ A B hA C D hC hD ξ)

end Barron.Operator

end
