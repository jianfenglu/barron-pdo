module

public import Barron.Operator.ClassicalModulation
public import Barron.Fourier.ShiftedKernel
public import Barron.Operator.RadonMapping
public import Barron.Operator.ClassicalPDOLinear

/-!
# Shifted weak kernels as actual classical action

The shifted weighted kernel agrees with the existing classical PDO on every
input at Fourier moment rho. The final plane-wave identity identifies the
concrete candidate product slice. Classical symbol membership and the full
composition/remainder theorem remain separate obligations.
-/

public noncomputable section
open MeasureTheory
open scoped SchwartzMap NNReal

namespace Barron.Operator

open Fourier FourierRadon Symbol

variable {d : ℕ} {m n ρ : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

theorem shiftedWeakOutputCLM_toDistribution_eq_classical
    (ha : IsClassicalSymbol m a) (hρ : |m| ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrep : ∀ x η, toBoundedContinuous ((abs_nonneg m).trans hρ) (A η) x = a x η)
    (C : ℝ≥0) (hC : ∀ η, ‖A η‖ ≤ C * weight m η)
    (ξ : EuclideanSpace ℝ (Fin d)) (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    (shiftedWeakOutputCLM hρ A hA C hC ξ u).toDistribution =
      classicalQuantizationDistributionCLM (ha.frequency_translate ξ) u.toDistribution := by
  have hr : abs (ρ - |m|) ≤ ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
    exact sub_le_self _ (abs_nonneg _)
  have hinput : ρ - |m| + |m| ≤ ρ := by linarith
  have h := weakOutputCLM_toDistribution_eq_classicalQuantization
    ((ha.frequency_translate ξ).mono (le_abs_self m))
    ((abs_nonneg m).trans hρ) hr (fun θ => A (ξ + θ))
    (hA.comp (continuous_const.add continuous_id)) (fun x θ => hrep x (ξ + θ))
    (shiftedGrowthBound m C ξ) (norm_shiftedFamily_le A C hC ξ) (inclusion hinput u)
  change (shiftedWeakOutputCLM hρ A hA C hC ξ u).toDistribution =
    classicalQuantizationDistributionCLM
      ((ha.frequency_translate ξ).mono (le_abs_self m)) (inclusion hinput u).toDistribution at h
  rw [inclusion_toDistribution,
    classicalQuantizationDistributionCLM_order_independent
      ((ha.frequency_translate ξ).mono (le_abs_self m)) (ha.frequency_translate ξ)] at h
  exact h

theorem shiftedWeakOutputCLM_toDistribution_eq_conjugation
    (ha : IsClassicalSymbol m a) (hρ : |m| ≤ ρ)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrep : ∀ x η, toBoundedContinuous ((abs_nonneg m).trans hρ) (A η) x = a x η)
    (C : ℝ≥0) (hC : ∀ η, ‖A η‖ ≤ C * weight m η)
    (ξ : EuclideanSpace ℝ (Fin d)) (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    (shiftedWeakOutputCLM hρ A hA C hC ξ u).toDistribution =
      modulationDistributionCLM (-ξ)
        (classicalQuantizationDistributionCLM ha
          (modulationDistributionCLM ξ u.toDistribution)) := by
  rw [shiftedWeakOutputCLM_toDistribution_eq_classical ha hρ A hA hrep C hC ξ u,
    classicalQuantizationDistributionCLM_frequency_translate ha ξ]
  rfl

theorem modulation_family_eq_classical_planeWave
    (hb : IsClassicalSymbol n b) (hρ : 0 ≤ ρ)
    (B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous hρ (B ξ) x = b x ξ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    modulationDistributionCLM ξ (B ξ).toDistribution =
      classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ) := by
  rw [classicalQuantizationDistributionCLM_planeWave]
  ext φ
  rw [modulationDistributionCLM_apply, ← toBoundedContinuous_represents hρ (B ξ),
    Barron.BoundedContinuousFunction.toTemperedDistribution_apply,
    Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [modulationSchwartzCLM_apply, hrep, classicalPlaneWaveOutput_apply]
  ring

theorem shiftedWeakOutputCLM_composition_planeWave
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) (hρ : |m| ≤ ρ)
    (A B : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : Continuous A)
    (hrepA : ∀ x η, toBoundedContinuous ((abs_nonneg m).trans hρ) (A η) x = a x η)
    (hrepB : ∀ x η, toBoundedContinuous ((abs_nonneg m).trans hρ) (B η) x = b x η)
    (C : ℝ≥0) (hC : ∀ η, ‖A η‖ ≤ C * weight m η)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    modulationDistributionCLM ξ
        (shiftedWeakOutputCLM hρ A hA C hC ξ (B ξ)).toDistribution =
      classicalQuantizationDistributionCLM ha
        (classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ)) := by
  rw [shiftedWeakOutputCLM_toDistribution_eq_classical ha hρ A hA hrepA C hC ξ (B ξ),
    ← classicalQuantizationDistributionCLM_modulation ha ξ (B ξ).toDistribution,
    modulation_family_eq_classical_planeWave hb ((abs_nonneg m).trans hρ) B hrepB ξ]

end Barron.Operator

end
