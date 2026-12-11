module

public import Barron.Analysis.TaylorIntegralRemainder

/-!
# Compatible names for the independently checked incoming integral proof

The incoming concurrent checkpoint proves the same finite C^N integral
identity with different public names. These ordinary compatibility theorems
preserve those APIs using the existing checked core. The incoming proof
source is preserved separately with its own local check receipt.
No author approval or source seal is represented by this module.
-/

@[expose] public noncomputable section

open scoped ContDiff
open MeasureTheory

namespace Barron

open Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

theorem taylorWithinEval_integral_remainder_of_contDiffOn {n : ℕ} {f : ℝ → F}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 1)) :
    f 1 - taylorWithinEval f n (Set.Icc 0 1) 0 1 =
      ∫ t in (0 : ℝ)..1, (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
        iteratedDerivWithin (n + 1) f (Set.Icc 0 1) t) :=
  taylorWithin_remainder_eq_integral hf

omit [CompleteSpace F] in
theorem intervalIntegrable_taylor_partial_integrand {N : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ N A)
    (α : Fin d → ℕ) (hα : multiindexOrder α ≤ N) (k : ℕ)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun t : ℝ =>
      (1 - t) ^ k • multiindexPartial α A (ξ + t • θ)) volume 0 1 :=
  (((continuous_const.sub continuous_id).pow k).smul
    ((continuous_multiindexPartial_of_le hA α hα).comp
      (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1

theorem taylorRemainder_succ_eq_directional_integral {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder (n + 1) A ξ θ =
      ∫ t in (0 : ℝ)..1, (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
        iteratedFDeriv ℝ (n + 1) A (ξ + t • θ) (fun _ : Fin (n + 1) => θ)) :=
  taylorRemainder_succ_eq_native_integral hA ξ θ

theorem taylorRemainder_succ_eq_multiindex_integral {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder (n + 1) A ξ θ =
      ((n + 1 : ℕ) : ℝ) • ∑ α ∈ Finset.piAntidiag Finset.univ (n + 1),
        taylorMultiindexCoefficient α θ •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ n • multiindexPartial α A (ξ + t • θ) :=
  taylorRemainder_succ_eq_integral hA ξ θ

theorem taylorRemainder_eq_multiindex_integral {N : ℕ} (hN : 1 ≤ N)
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ N A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder N A ξ θ =
      (N : ℝ) • ∑ α ∈ Finset.piAntidiag Finset.univ N,
        ((∏ j, θ j ^ α j) / ∏ j, ((α j).factorial : ℝ)) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (N - 1) • multiindexPartial α A (ξ + t • θ) := by
  simpa only [taylorMultiindexCoefficient] using taylorRemainder_eq_integral hN hA ξ θ

theorem full_multiindex_taylorRemainder_eq_integral {N : ℕ} (hN : 1 ≤ N)
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ N A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    A (ξ + θ) - ∑ α ∈ taylorIndexSet d N,
        ((∏ j, θ j ^ α j) / ∏ j, ((α j).factorial : ℝ)) • multiindexPartial α A ξ =
      (N : ℝ) • ∑ α ∈ Finset.piAntidiag Finset.univ N,
        ((∏ j, θ j ^ α j) / ∏ j, ((α j).factorial : ℝ)) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (N - 1) • multiindexPartial α A (ξ + t • θ) := by
  simpa only [taylorRemainder, taylorPolynomial_eq_sum_taylorIndexSet,
    taylorMultiindexCoefficient] using taylorRemainder_eq_integral hN hA ξ θ

end Barron

end
