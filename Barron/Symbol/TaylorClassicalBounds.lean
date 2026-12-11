module

public import Barron.Analysis.TaylorUniformRemainder
public import Barron.Symbol.FrequencyDerivatives
public import Barron.Symbol.SpatialDerivatives

/-!
# Uniform scalar Taylor bounds for actual classical symbol derivatives

Every spatial/frequency derivative of a classical symbol supplies the
parameter-uniform finite Taylor theorem's hypotheses. The spatial point is
an arbitrary parameter, and the resulting constant precedes it as well as
the base and displacement frequencies. This is an analytic estimate for
the literal remainder family, not a classical composition theorem.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The complete finite Taylor remainder of a genuine classical symbol has
one constant uniform in its spatial point and both frequency variables. -/
theorem IsClassicalSymbol.exists_taylorRemainder_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖taylorRemainder N (a x) ξ θ‖ ≤
        C * weight (m - N) ξ * weight (taylorMomentExponent N m) θ := by
  apply Barron.exists_taylorRemainder_bound_uniform N
    (fun x => (ha.contDiff_frequency x).of_le
      (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤)))
  intro γ _
  obtain ⟨C, hC, hCbound⟩ := ha.2 (fun _ => 0) γ
  refine ⟨C, hC, fun x ξ => ?_⟩
  simpa only [mixedPartial, multiindexPartial_zero, multiindexOrder] using hCbound x ξ

/-- Applying the full Taylor bound to each actual mixed derivative retains
the exact frequency order `m-|β|-N` and loss `π_N(m-|β|)`, with one constant
before every spatial and frequency variable. -/
theorem IsClassicalSymbol.exists_mixed_taylorRemainder_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (α β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖taylorRemainder N (mixedPartial α β a x) ξ θ‖ ≤
        C * weight (m - multiindexOrder β - N) ξ *
          weight (taylorMomentExponent N (m - multiindexOrder β)) θ := by
  have hpartial : IsClassicalSymbol (m - multiindexOrder β) (mixedPartial α β a) :=
    (ha.multiindexPartial_frequency β).multiindexPartial_spatial α
  exact hpartial.exists_taylorRemainder_bound N

end Barron.Symbol

end
