module

public import Barron.Operator.Quantization
public import Barron.Symbol.SchwartzSlices

/-!
# Rapid decay of classical quantization with uniform input control

For a fixed position, the frequency amplitude is the actual Schwartz product
of the symbol slice and the angular Fourier transform of the input. Its
inverse angular transform, evaluated at that same position, is exactly (3.1).
Uniform multiplier estimates and the continuity of the inverse transform
therefore give every polynomial spatial weight, with an input seminorm chosen
before both the input and the position.

This module proves decay of the value. The estimates for all spatial
derivatives and the actual transpose are separate obligations.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal quantization is the inverse transform of its actual frequency
slice, evaluated on the spatial diagonal. -/
theorem classicalQuantization_eq_inverse_slice (ha : IsClassicalSymbol m a)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantization ha u x =
      (angularFourier (EuclideanSpace ℝ (Fin d))).symm
        (classicalFrequencyMultiplier ha x
          (angularFourier (EuclideanSpace ℝ (Fin d)) u)) x := by
  rw [angularFourier_symm_apply_eq_integral, finrank_euclideanSpace_fin]
  change ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
      (∫ ξ, planeWave ξ x * a x ξ * angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) =
    ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * _
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [classicalFrequencyMultiplier_apply]
  simp only [planeWave, real_inner_comm, mul_assoc]

/-- A continuous input seminorm uniformly controls every polynomial spatial
weight of the actual quantization value. -/
theorem exists_classicalQuantization_decay_seminorm (ha : IsClassicalSymbol m a)
    (k : ℕ) :
    ∃ p : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ), Continuous p ∧
      ∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ k * ‖classicalQuantization ha u x‖ ≤ p u := by
  let F := angularFourier (EuclideanSpace ℝ (Fin d))
  let q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (SchwartzMap.seminorm ℂ k 0).comp F.symm.toLinearMap
  have hq : Continuous q :=
    ((schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ).continuous_seminorm
      (k, 0)).comp F.symm.continuous
  obtain ⟨p, hp, hbound⟩ := ha.frequencyMultiplier_continuous_seminorm q hq
  refine ⟨p.comp F.toLinearMap, hp.comp F.continuous, fun u x => ?_⟩
  rw [classicalQuantization_eq_inverse_slice]
  exact (SchwartzMap.norm_pow_mul_le_seminorm ℂ _ k x).trans (hbound x (F u))

/-- The continuous control can be expressed using finitely many native Schwartz
seminorms, with the constant independent of the input and the position. -/
theorem exists_classicalQuantization_decay_bound (ha : IsClassicalSymbol m a)
    (k : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)),
        ‖x‖ ^ k * ‖classicalQuantization ha u x‖ ≤
          C * s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin d)) ℂ) u := by
  obtain ⟨p, hp, hbound⟩ := exists_classicalQuantization_decay_seminorm ha k
  obtain ⟨s, C, _, hC⟩ :=
    Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin d)) ℂ) p hp
  exact ⟨s, C, C.coe_nonneg, fun u x => (hbound u x).trans (hC u)⟩

end Barron.Operator

end
