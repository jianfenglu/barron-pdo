module

public import Barron.Fourier.TaylorDecomposition
public import Barron.Fourier.TaylorMonomialKernel
public import Barron.Fourier.ShiftedKernel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The actual finite weak Taylor expansion

The shifted Fourier kernel is decomposed into the full differential-symbol
sum and the already constructed literal Taylor remainder kernel. Every
term is an actual Fourier–Radon product with `D^α` of the original input.

This is the weak-kernel finite expansion used in Theorem 3.5. Identification
of the shifted kernel with the classical oscillatory symbol product and
the classical symbol estimates remain distinct analytic obligations.
-/

@[expose] public noncomputable section

open scoped NNReal ContDiff

namespace Barron

open Differential

/-- The source Taylor exponent also dominates the zero-order Peetre loss. -/
theorem abs_le_taylorMomentExponent (N : ℕ) (q : ℝ) :
    |q| ≤ taylorMomentExponent N q := by
  apply abs_le.mpr
  constructor
  · have h := sub_le_taylorMomentExponent N q
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · exact le_taylorMomentExponent N q

/-- Every index in the full Taylor polynomial is admitted by its exact
common moment exponent, including the empty index type when `N=0`. -/
theorem taylorIndex_degree_le {d N : ℕ} (q : ℝ)
    (α : taylorIndexSet d N) :
    (multiindexOrder α.val : ℝ) ≤ taylorMomentExponent N q :=
  (Nat.cast_le.mpr ((mem_taylorIndexSet N α.val).mp α.property).le).trans
    (natCast_le_taylorMomentExponent N q)

namespace FourierRadon

variable {d N : ℕ} {ρ q : ℝ}

/-- The full finite differential-symbol polynomial in the source, at its
actual remaining Fourier moment. The finite subtype contains exactly
the indices `|α| < N`, and each input inclusion preserves its original measure. -/
def taylorDifferentialPolynomial
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hρ : taylorMomentExponent N q ≤ ρ) (ξ : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    FourierRadon (ρ - taylorMomentExponent N q) (EuclideanSpace ℝ (Fin d)) :=
  ∑ α : taylorIndexSet d N, taylorFactorialCoefficient α.val •
    product (sub_nonneg.mpr hρ)
      (inclusion (sub_le_self ρ (taylorMomentExponent_nonneg N q))
        (multiindexPartial α.val A ξ))
      (multiindexDerivative (ρ - taylorMomentExponent N q) α.val
        (inclusion (by have h := taylorIndex_degree_le q α; linarith) u))

/-- The shifted weak output is exactly the full differential-symbol
polynomial plus the genuine Taylor remainder output. Its finite sum, moment
loss, and normalized spatial derivatives are literal, including `N=0`. -/
theorem shiftedWeakOutputCLM_eq_taylorDifferentialPolynomial_add_remainder
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hA : ContDiff ℝ N A)
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ)
    (hρ : taylorMomentExponent N q ≤ ρ) (C₀ : ℝ≥0)
    (hC₀ : ∀ ξ, ‖A ξ‖ ≤ (C₀ : ℝ) * weight q ξ)
    (ξ : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d))) :
    inclusion (sub_le_sub_left (abs_le_taylorMomentExponent N q) ρ)
        (shiftedWeakOutputCLM ((abs_le_taylorMomentExponent N q).trans hρ)
          A hA.continuous C₀ hC₀ ξ u) =
      taylorDifferentialPolynomial A hρ ξ u +
        taylorWeakOutputCLM A hA hbound hρ ξ u := by
  classical
  let p := taylorMomentExponent N q
  let r := ρ - p
  let T := taylorIndexSet d N
  let a : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    fun η => A (ξ + η)
  let b : T → EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    fun α η => taylorMultiindexCoefficient α.val η • multiindexPartial α.val A ξ
  let R : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    fun η => taylorRemainder N A ξ η
  let B : T → ℝ≥0 := fun α => ⟨‖multiindexPartial α.val A ξ‖, norm_nonneg _⟩
  let C : ℝ≥0 := shiftedGrowthBound q C₀ ξ
  let K : ℝ≥0 := taylorKernelFrequencyBound A hA hbound ξ
  have hr : |r| ≤ ρ := taylorOutputOrderAdmissible hρ
  have hr₀ : |ρ - (|q|)| ≤ ρ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((abs_le_taylorMomentExponent N q).trans hρ))]
    exact sub_le_self _ (abs_nonneg _)
  have hi : r + p ≤ ρ := by dsimp [r]; linarith
  have hi₀ : ρ - |q| + |q| ≤ ρ := by linarith
  have ha : Continuous a := hA.continuous.comp (continuous_const.add continuous_id)
  have hb (α : T) : Continuous (b α) :=
    (continuous_taylorMultiindexCoefficient α.val).smul continuous_const
  have hR : Continuous R := continuous_taylorRemainder_displacement N hA.continuous ξ
  have hB (α : T) (η : EuclideanSpace ℝ (Fin d)) : ‖b α η‖ ≤ (B α : ℝ) * weight p η :=
    norm_taylorMonomial_smul_le_of_degree_le α.val (taylorIndex_degree_le q α)
      (multiindexPartial α.val A ξ) η
  have hC (η : EuclideanSpace ℝ (Fin d)) : ‖a η‖ ≤ (C : ℝ) * weight p η :=
    (norm_shiftedFamily_le A C₀ hC₀ ξ η).trans
      (mul_le_mul_of_nonneg_left (weight_mono (abs_le_taylorMomentExponent N q) η)
        C.coe_nonneg)
  have hK (η : EuclideanSpace ℝ (Fin d)) : ‖R η‖ ≤ (K : ℝ) * weight p η :=
    taylorKernelBound_spec A hA hbound ξ η
  have hfamily : a = fun η => R η + ∑ α : T, b α η := by
    funext η
    change A (ξ + η) = taylorRemainder N A ξ η +
      ∑ α : taylorIndexSet d N,
        taylorMultiindexCoefficient α.val η • multiindexPartial α.val A ξ
    rw [Finset.sum_coe_sort (taylorIndexSet d N)
      (fun α => taylorMultiindexCoefficient α η • multiindexPartial α A ξ),
      ← taylorPolynomial_eq_sum_taylorIndexSet,
      taylorRemainder]
    abel
  have hmap : weakOutputCLM r p hr a ha C hC =
      weakOutputCLM r p hr R hR K hK +
        ∑ α : T, weakOutputCLM r p hr (b α) (hb α) (B α) (hB α) := by
    have hpoly : Continuous (fun η => ∑ α : T, b α η) :=
      continuous_finset_sum _ fun α _ => hb α
    have hpolyBound (η : EuclideanSpace ℝ (Fin d)) :
        ‖∑ α : T, b α η‖ ≤ (∑ α : T, B α : ℝ≥0) * weight p η :=
      norm_sum_family_le Finset.univ b B hB η
    calc
      _ = weakOutputCLM r p hr (fun η => R η + ∑ α : T, b α η)
          (hR.add hpoly) (K + ∑ α : T, B α) (norm_add_family_le hK hpolyBound) :=
        weakOutputCLM_congr_family hr _ _ hfamily ha (hR.add hpoly) _ _ hC
          (norm_add_family_le hK hpolyBound)
      _ = _ := by
        rw [weakOutputCLM_add_family hr hR hpoly hK hpolyBound,
          weakOutputCLM_sum_family hr Finset.univ b hb B hB]
  have hshift :
      inclusion (sub_le_sub_left (abs_le_taylorMomentExponent N q) ρ)
          (shiftedWeakOutputCLM ((abs_le_taylorMomentExponent N q).trans hρ)
            A hA.continuous C₀ hC₀ ξ u) =
        weakOutputCLM r p hr a ha C hC (inclusion hi u) :=
    inclusion_weakOutputCLM_order hr hr₀
      (sub_le_sub_left (abs_le_taylorMomentExponent N q) ρ) a ha C C hC
      (norm_shiftedFamily_le A C₀ hC₀ ξ) hi hi₀ u
  rw [hshift, hmap, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply]
  have hterms :
      (∑ α : T, weakOutputCLM r p hr (b α) (hb α) (B α) (hB α) (inclusion hi u)) =
        taylorDifferentialPolynomial A hρ ξ u := by
    unfold taylorDifferentialPolynomial
    apply Finset.sum_congr rfl
    intro α _
    exact weakOutputCLM_taylorMonomial_eq_product (sub_nonneg.mpr hρ)
      (sub_le_self ρ (taylorMomentExponent_nonneg N q)) α.val
      (taylorIndex_degree_le q α) hi (multiindexPartial α.val A ξ) u
  rw [hterms]
  change taylorWeakOutputCLM A hA hbound hρ ξ u +
    taylorDifferentialPolynomial A hρ ξ u = _
  exact add_comm _ _

end FourierRadon

end Barron

end
