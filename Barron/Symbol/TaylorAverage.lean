module

public import Barron.Analysis.CompactParameterIntegral
public import Barron.Analysis.MultiindexAffine
public import Barron.Analysis.TaylorDerivatives
public import Barron.Symbol.FrequencyDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Actual displacement derivatives of the source's Taylor average

The compact Taylor average is differentiated through the genuine Banach
integral. The scalar affine chain rule supplies the exact power of t,
including t=0 and derivative order zero. Classical symbol estimates and
Peetre's inequality then give one constant before all spatial and frequency
variables. These estimates are an ingredient in the full remainder's
displacement derivative bounds, not a composition theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal compact average of a highest derivative in Taylor's formula. -/
def taylorAverage (n : ℕ) (α : Fin d → ℕ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ θ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ t in (0 : ℝ)..1, (1 - t) ^ n • multiindexPartial α (a x) (ξ + t • θ)

private theorem contDiff_taylorAverage_integrand
    (ha : IsClassicalSymbol m a) (n : ℕ) (α : Fin d → ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      (1 - p.2) ^ n • multiindexPartial α (a x) (ξ + p.2 • p.1)) := by
  exact ((contDiff_const.sub contDiff_snd).pow n).smul
    ((contDiff_multiindexPartial α (ha.contDiff_frequency x)).comp
      (contDiff_const.add (contDiff_snd.smul contDiff_fst)))

/-- The average is genuinely smooth in the displacement. -/
theorem contDiff_taylorAverage
    (ha : IsClassicalSymbol m a) (n : ℕ) (α : Fin d → ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (taylorAverage n α a x ξ) :=
  ParameterIntegral.contDiff_unitIntervalIntegral
    (contDiff_taylorAverage_integrand ha n α x ξ)

/-- Every actual displacement derivative has the exact derivative under
the compact integral, with the scalar chain-rule factor t^|β|. -/
theorem multiindexPartial_taylorAverage
    (ha : IsClassicalSymbol m a) (n : ℕ) (α β : Fin d → ℕ)
    (x ξ θ : EuclideanSpace ℝ (Fin d)) :
    multiindexPartial β (taylorAverage n α a x ξ) θ =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ n * t ^ multiindexOrder β) •
        multiindexPartial (β + α) (a x) (ξ + t • θ) := by
  unfold taylorAverage
  rw [multiindexPartial_unitIntervalIntegral
    (contDiff_taylorAverage_integrand ha n α x ξ)]
  apply intervalIntegral.integral_congr
  intro t _
  have hα := contDiff_multiindexPartial α (ha.contDiff_frequency x)
  have hshift : ContDiff ℝ ∞ (fun y => multiindexPartial α (a x) (ξ + t • y)) :=
    hα.comp (contDiff_const.add (contDiff_id.const_smul t))
  dsimp only
  rw [multiindexPartial_const_smul β ((1 - t) ^ n) hshift,
    multiindexPartial_comp_affine_smul hα ξ t β,
    ← multiindexPartial_add β α (ha.contDiff_frequency x)]
  exact smul_smul _ _ _

private theorem weight_abs_segment_smul_le (q t : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (ht : t ∈ Icc (0 : ℝ) 1) :
    weight |q| (t • θ) ≤ weight |q| θ := by
  have hnorm : ‖t • θ‖ ≤ ‖θ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hbracket : bracket (t • θ) ≤ bracket θ := by
    apply Real.sqrt_le_sqrt
    nlinarith only [hnorm, norm_nonneg (t • θ), norm_nonneg θ]
  exact Real.rpow_le_rpow (bracket_nonneg _) hbracket (abs_nonneg _)

/-- The displacement derivative of the average has the exact original
frequency derivative order. Its Peetre exponent is explicit and its
constant is uniform in x, ξ, θ. -/
theorem IsClassicalSymbol.exists_multiindexPartial_taylorAverage_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) (α β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖multiindexPartial β (taylorAverage n α a x ξ) θ‖ ≤
        C * weight (m - multiindexOrder α - multiindexOrder β) ξ *
          weight |m - multiindexOrder α - multiindexOrder β| θ := by
  let q := m - (multiindexOrder α : ℝ) - (multiindexOrder β : ℝ)
  obtain ⟨C, hC, hjet⟩ := ha.2 (fun _ => 0) (β + α)
  have horder : m - (∑ j, (β + α) j : ℕ) = q := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    dsimp [q, multiindexOrder]
    ring
  have hpoint (x η : EuclideanSpace ℝ (Fin d)) :
      ‖multiindexPartial (β + α) (a x) η‖ ≤ C * weight q η := by
    simpa only [mixedPartial, multiindexPartial_zero, horder] using hjet x η
  let K := C * Real.sqrt 2 ^ |q|
  have hK : 0 ≤ K := mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  refine ⟨K, hK, fun x ξ θ => ?_⟩
  rw [multiindexPartial_taylorAverage ha]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => ((1 - t) ^ n * t ^ multiindexOrder β) •
      multiindexPartial (β + α) (a x) (ξ + t • θ))
    (C := K * weight q ξ * weight |q| θ) (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        have h : t ∈ Ioc (0 : ℝ) 1 := by
          simpa only [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht
        exact ⟨h.1.le, h.2⟩
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht'.2
      have h1le : 1 - t ≤ 1 := by linarith [ht'.1]
      have hp1 : (1 - t) ^ n ≤ 1 := pow_le_one₀ h1 h1le
      have hpt : t ^ multiindexOrder β ≤ 1 := pow_le_one₀ ht'.1 ht'.2
      have hscalar : ‖(1 - t) ^ n * t ^ multiindexOrder β‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h1 _) (pow_nonneg ht'.1 _))]
        exact (mul_le_mul hp1 hpt (pow_nonneg ht'.1 _) zero_le_one).trans_eq (one_mul 1)
      rw [norm_smul]
      calc
        _ ≤ 1 * ‖multiindexPartial (β + α) (a x) (ξ + t • θ)‖ :=
          mul_le_mul_of_nonneg_right hscalar (norm_nonneg _)
        _ ≤ C * weight q (ξ + t • θ) := by simpa only [one_mul] using hpoint x _
        _ ≤ C * (Real.sqrt 2 ^ |q| * weight q ξ * weight |q| (t • θ)) :=
          mul_le_mul_of_nonneg_left (weight_add_le q ξ (t • θ)) hC
        _ ≤ C * (Real.sqrt 2 ^ |q| * weight q ξ * weight |q| θ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (weight_abs_segment_smul_le q t θ ht')
              (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_nonneg _ _))) hC
        _ = K * weight q ξ * weight |q| θ := by dsimp [K]; ring)
  simpa only [sub_zero, abs_one, mul_one] using hnorm

end Barron.Symbol

end
