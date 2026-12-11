module

public import Barron.Operator.TransposePairing
public import Barron.Symbol.SpatialSchwartzSlices
import Mathlib.Tactic.Ring

/-!
# Actual rapid decay of the transpose amplitude

At each frequency the spatial amplitude is a genuine Schwartz multiplier.
The positive-phase integral is its angular Fourier transform evaluated at
the reflected frequency. Uniform spatial multiplier bounds carry precisely
the original real-order frequency weight. A higher Schwartz seminorm absorbs
that weight and gives every polynomial decay estimate with one continuous
input seminorm, chosen before both the input and the frequency.

This file concerns the value of the actual amplitude. Smoothness and all
frequency-derivative estimates are supplied separately.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal transpose amplitude is the reflected forward transform of its spatial slice. -/
theorem transposeAmplitude_eq_fourier_slice (ha : IsClassicalSymbol m a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude a φ η =
      angularFourier (EuclideanSpace ℝ (Fin d)) (classicalSpatialMultiplier ha η φ) (-η) := by
  rw [angularFourier_apply_eq_integral]
  unfold transposeAmplitude
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [classicalSpatialMultiplier_apply, inner_neg_right, Complex.ofReal_neg,
    neg_mul_neg, planeWave, mul_assoc]

private theorem continuous_schwartz_finsetSup (s : Finset (ℕ × ℕ)) :
    Continuous ((s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) :
      Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty, Seminorm.coe_bot] using
      (continuous_zero : Continuous (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → ℝ))
  | @insert i s _ ih =>
      simp only [Finset.sup_insert, Seminorm.coe_sup]
      exact ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).continuous_seminorm i).max ih

/-- Every polynomial frequency weight is controlled by one continuous input seminorm. -/
theorem exists_transposeAmplitude_decay_seminorm (ha : IsClassicalSymbol m a)
    (k : ℕ) :
    ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
      ∀ (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)),
        ‖η‖ ^ k * ‖transposeAmplitude a φ η‖ ≤ p φ := by
  classical
  obtain ⟨l, D, hD⟩ :=
    (hasTemperateGrowth_weight (E := EuclideanSpace ℝ (Fin d)) m).2 0
  have hw (η : EuclideanSpace ℝ (Fin d)) :
      weight m η ≤ D * (1 + ‖η‖) ^ l := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (weight_nonneg m η)]
      using hD η
  have hDnonneg : 0 ≤ D := by
    have h := hw 0
    simp only [weight_zero, norm_zero, add_zero, one_pow, mul_one] at h
    exact zero_le_one.trans h
  let F := angularFourier (EuclideanSpace ℝ (Fin d))
  let s : Finset (ℕ × ℕ) := Finset.Iic (l + k, 0)
  let P := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ
  let Cnn : NNReal := ⟨(2 : ℝ) ^ (l + k), by positivity⟩
  let q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    Cnn • ((s.sup P).comp F.toLinearMap)
  have hq : Continuous q := by
    change Continuous (fun φ => (2 : ℝ) ^ (l + k) * s.sup P (F φ))
    exact continuous_const.mul ((continuous_schwartz_finsetSup s).comp F.continuous)
  obtain ⟨p, hp, hbound⟩ := ha.spatialMultiplier_continuous_seminorm q hq
  let Dnn : NNReal := ⟨D, hDnonneg⟩
  refine ⟨Dnn • p, continuous_const.mul hp, fun φ η => ?_⟩
  change ‖η‖ ^ k * ‖transposeAmplitude a φ η‖ ≤ D * p φ
  have hpos : 0 < (1 + ‖η‖) ^ l := pow_pos (by positivity) _
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    (1 + ‖η‖) ^ l * (‖η‖ ^ k * ‖transposeAmplitude a φ η‖) ≤
        (1 + ‖η‖) ^ (l + k) * ‖transposeAmplitude a φ η‖ := by
      rw [pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg η)
            (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 from zero_le_one)) k)
          (norm_nonneg _)) hpos.le
    _ ≤ q (classicalSpatialMultiplier ha η φ) := by
      rw [transposeAmplitude_eq_fourier_slice ha]
      simpa only [q, Seminorm.smul_apply, Seminorm.comp_apply, norm_neg,
        norm_iteratedFDeriv_zero, F, s, P, Cnn] using
        (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
          (m := (l + k, 0)) le_rfl le_rfl (F (classicalSpatialMultiplier ha η φ)) (-η))
    _ ≤ weight m η * p φ := hbound η φ
    _ ≤ (D * (1 + ‖η‖) ^ l) * p φ :=
      mul_le_mul_of_nonneg_right (hw η) (apply_nonneg _ _)
    _ = (1 + ‖η‖) ^ l * (D * p φ) := by ring

end Barron.Operator

end
