module

public import Barron.Analysis.TaylorRemainder

/-!
# Lemma 3.4: the full Banach-valued Taylor remainder

One joint source declaration with the literal full finite sum and exact order loss.
The existing checked remainder estimate supplies the complete proof.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron

open Differential

/-- The same source estimate displayed as its complete multiindex sum and
literal maximum, for direct source review. -/
theorem Analysis.Provider.norm_full_multiindex_taylorRemainder_le
    {d N : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {q : ℝ} {A : EuclideanSpace ℝ (Fin d) → X}
    (hA : ContDiff ℝ N A)
    (hbound : ∀ γ : Fin d → ℕ, multiindexOrder γ ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial γ A ξ‖ ≤ C * weight (q - multiindexOrder γ) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ θ,
      ‖A (ξ + θ) - ∑ α ∈ taylorIndexSet d N,
        ((∏ j : Fin d, θ j ^ α j) / ∏ j : Fin d, ((α j).factorial : ℝ)) •
          multiindexPartial α A ξ‖ ≤
        C * weight (q - N) ξ *
          weight (max (max (N : ℝ) q) ((N : ℝ) - q)) θ := by
  obtain ⟨C, hC, hR⟩ := exists_taylorRemainder_bound N hA hbound
  refine ⟨C, hC, fun ξ θ => ?_⟩
  simpa only [taylorRemainder, taylorPolynomial_eq_sum_taylorIndexSet,
    taylorMultiindexCoefficient, taylorMomentExponent] using hR ξ θ

end Barron

end
