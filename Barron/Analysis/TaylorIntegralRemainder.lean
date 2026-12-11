module

public import Barron.Analysis.TaylorContinuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# The printed finite-regularity Banach integral remainder

This records the integral identity used on page 11 of the pinned paper.
It uses precisely `C^N`, for positive `N`, and the literal full coordinate
sum with coefficient `N * θ^α / α!`. The zero-order remainder is already
`taylorRemainder_zero`; the integral identity is asserted only for `N ≥ 1`.

The fundamental theorem of calculus is applied to the native Taylor
polynomial as its base point moves along the closed unit interval. The
existing finite-regularity diagonal derivative expansion then gives every
multiindex of total order `N` with its exact factorial coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace Barron

open Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- Native Banach-valued integral Taylor remainder on the closed unit
interval, requiring only the finite derivative budget used by the formula. -/
theorem taylorWithin_remainder_eq_integral {n : ℕ} {f : ℝ → F}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Icc 0 1)) :
    f 1 - taylorWithinEval f n (Icc 0 1) 0 1 =
      ∫ t in (0 : ℝ)..1,
        (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
          iteratedDerivWithin (n + 1) f (Icc 0 1) t) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin n f (Icc 0 1))
      (Icc 0 1) :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast n.lt_succ_self) hu
  have hcont : ContinuousOn (fun t => taylorWithinEval f n (Icc 0 1) t 1)
      (Icc 0 1) := continuousOn_taylorWithinEval hu hf.of_succ
  have hint : IntervalIntegrable
      (fun t : ℝ => (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
        iteratedDerivWithin (n + 1) f (Icc 0 1) t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    exact (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow n)).smul
      (hf.continuousOn_iteratedDerivWithin le_rfl hu)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont
    (fun t ht => taylorWithinEval_hasDerivAt_Ioo 1 zero_lt_one ht hf.of_succ
      (hdiff.mono Ioo_subset_Icc_self)) hint
  simpa only [taylorWithinEval_self] using hFTC.symm

/-- The actual multivariate remainder equals the Banach integral of the
native highest derivative along the displacement, under exactly `C^(n+1)`. -/
theorem taylorRemainder_succ_eq_native_integral {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder (n + 1) A ξ θ =
      ∫ t in (0 : ℝ)..1, (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
        iteratedFDeriv ℝ (n + 1) A (ξ + t • θ) (fun _ : Fin (n + 1) => θ)) := by
  have hline : ContDiff ℝ (n + 1 : ℕ) (fun t : ℝ => A (ξ + t • θ)) :=
    hA.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  calc
    taylorRemainder (n + 1) A ξ θ =
        A (ξ + (1 : ℝ) • θ) -
          taylorWithinEval (fun t : ℝ => A (ξ + t • θ)) n (Icc 0 1) 0 1 := by
      rw [one_smul, taylorWithinEval_affineLine_eq_taylorPolynomial hA]
      rfl
    _ = ∫ t in (0 : ℝ)..1, (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
        iteratedDerivWithin (n + 1) (fun t : ℝ => A (ξ + t • θ)) (Icc 0 1) t) :=
      taylorWithin_remainder_eq_integral hline.contDiffOn
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [iteratedDerivWithin_affineLine_of_contDiff hA le_rfl ξ θ t ht]

omit [CompleteSpace F] in
/-- Each highest-order source coordinate term is genuinely Bochner
integrable on the closed unit interval, using its finite `C^N` continuity. -/
theorem intervalIntegrable_taylorIntegralTerm {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ)
    (hα : multiindexOrder α = n + 1) :
    IntervalIntegrable
      (fun t : ℝ => (1 - t) ^ n • multiindexPartial α A (ξ + t • θ)) volume 0 1 := by
  exact (((continuous_const.sub continuous_id).pow n).smul
    ((continuous_multiindexPartial_of_le hA α hα.le).comp
      (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1

/-- The printed Banach-valued integral remainder, including every
multiindex of total order `n+1` with the exact coefficient `(n+1) θ^α / α!`. -/
theorem taylorRemainder_succ_eq_integral {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder (n + 1) A ξ θ =
      ((n + 1 : ℕ) : ℝ) •
        ∑ α ∈ Finset.piAntidiag Finset.univ (n + 1),
          taylorMultiindexCoefficient α θ •
            ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
              multiindexPartial α A (ξ + t • θ) := by
  have hfactor : (n.factorial : ℝ)⁻¹ =
      ((n + 1 : ℕ) : ℝ) * (((n + 1).factorial : ℝ)⁻¹) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  have hint (α : Fin d → ℕ) (hα : α ∈ Finset.piAntidiag Finset.univ (n + 1)) :
      IntervalIntegrable (fun t : ℝ => taylorMultiindexCoefficient α θ •
        ((1 - t) ^ n • multiindexPartial α A (ξ + t • θ))) volume 0 1 :=
    (intervalIntegrable_taylorIntegralTerm hA ξ θ α
      ((mem_taylorPolynomial_degree α (n + 1)).mp hα)).smul _
  rw [taylorRemainder_succ_eq_native_integral hA]
  calc
    (∫ t in (0 : ℝ)..1, (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
        iteratedFDeriv ℝ (n + 1) A (ξ + t • θ) (fun _ : Fin (n + 1) => θ))) =
        ∫ t in (0 : ℝ)..1, ((n + 1 : ℕ) : ℝ) •
          ∑ α ∈ Finset.piAntidiag Finset.univ (n + 1),
            taylorMultiindexCoefficient α θ •
              ((1 - t) ^ n • multiindexPartial α A (ξ + t • θ)) := by
      apply intervalIntegral.integral_congr
      intro t _
      calc
        (((n.factorial : ℝ)⁻¹ * (1 - t) ^ n) •
            iteratedFDeriv ℝ (n + 1) A (ξ + t • θ) (fun _ : Fin (n + 1) => θ)) =
            ((n + 1 : ℕ) : ℝ) • ((1 - t) ^ n •
              ((((n + 1).factorial : ℝ)⁻¹) •
                iteratedFDeriv ℝ (n + 1) A (ξ + t • θ)
                  (fun _ : Fin (n + 1) => θ))) := by
          rw [smul_smul, smul_smul, hfactor]
          congr 1
          ring
        _ = _ := by
          rw [inv_factorial_smul_iteratedFDeriv_diagonal hA]
          congr 1
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro α _
          exact smul_comm _ _ _
    _ = _ := by
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_finset_sum hint]
      congr 1
      apply Finset.sum_congr rfl
      intro α _
      exact intervalIntegral.integral_smul _ _

/-- Page 11's exact integral formula for every positive `N`, with the
paper's `N-1` power and no regularity assumption beyond `C^N`. -/
theorem taylorRemainder_eq_integral {N : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hN : 1 ≤ N) (hA : ContDiff ℝ N A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorRemainder N A ξ θ =
      (N : ℝ) • ∑ α ∈ Finset.piAntidiag Finset.univ N,
        taylorMultiindexCoefficient α θ •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (N - 1) •
            multiindexPartial α A (ξ + t • θ) := by
  cases N with
  | zero => omega
  | succ n => simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
      taylorRemainder_succ_eq_integral hA ξ θ

end Barron

end
