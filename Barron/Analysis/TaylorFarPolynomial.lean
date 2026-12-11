module

public import Barron.Analysis.TaylorSourceBounds
import Mathlib.Tactic.Choose

/-!
# The full sharp far-region polynomial estimate

The recovered finite-jet constant and literal coefficient estimates are
consumed in the complete finite Taylor polynomial, retaining displacement
order N before relaxation to the full remainder moment exponent. The sum
contains every multiindex of degree below N, including the empty N=0 case.
-/

@[expose] public noncomputable section

namespace Barron

open Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The whole lower Taylor polynomial obeys the sharper far-region
displacement order N, with one constant chosen before both variables. -/
theorem exists_far_taylorPolynomial_degree_bound (N : ℕ)
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ θ : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * bracket ξ < ‖θ‖ →
      ‖taylorPolynomial N A ξ θ‖ ≤ C * weight (q - N) ξ * weight (N : ℝ) θ := by
  classical
  obtain ⟨C₀, hC₀, hjet⟩ := exists_common_finite_taylor_jet_bound N hgrowth
  have hterm (α : taylorIndexSet d N) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ θ : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * bracket ξ < ‖θ‖ →
        ‖taylorMultiindexCoefficient α.val θ • multiindexPartial α.val A ξ‖ ≤
          C * weight (q - N) ξ * weight (N : ℝ) θ :=
    exists_far_taylor_coefficient_degree_bound N
      (fun γ hγ => ⟨C₀, hC₀, hjet γ hγ⟩) α.val
      ((mem_taylorIndexSet N α.val).mp α.property)
  choose C hC hbound using hterm
  refine ⟨∑ α : taylorIndexSet d N, C α, Finset.sum_nonneg (fun α _ => hC α),
    fun ξ θ hfar => ?_⟩
  rw [taylorPolynomial_eq_sum_taylorIndexSet,
    ← Finset.sum_coe_sort (taylorIndexSet d N)
      (fun α => taylorMultiindexCoefficient α θ • multiindexPartial α A ξ)]
  calc
    _ ≤ ∑ α : taylorIndexSet d N,
        ‖taylorMultiindexCoefficient α.val θ • multiindexPartial α.val A ξ‖ := norm_sum_le _ _
    _ ≤ ∑ α : taylorIndexSet d N, C α * weight (q - N) ξ * weight (N : ℝ) θ :=
      Finset.sum_le_sum fun α _ => hbound α ξ θ hfar
    _ = _ := by simp only [Finset.sum_mul]

end Barron

end
