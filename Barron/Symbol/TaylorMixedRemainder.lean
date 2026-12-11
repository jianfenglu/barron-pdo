module

public import Barron.Analysis.TaylorDerivatives
public import Barron.Symbol.TaylorClassicalBounds

/-!
# Classical mixed derivatives of the actual Taylor remainder

The actual mixed derivative of the literal remainder equals the literal
remainder of the actual mixed derivative. Combining this identity with
the parameter-uniform estimate gives the precise classical bound needed
by the oscillatory composition analysis. There is no assertion that all
these derivatives remain in one fixed Fourier–Radon moment space.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The native mixed derivative commutes with the full literal remainder
in its spatial parameter and frequency base. -/
theorem mixedPartial_taylorRemainder
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (N : ℕ) (α β : Fin d → ℕ) (x ξ θ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun y η => taylorRemainder N (a y) η θ) x ξ =
      taylorRemainder N (mixedPartial α β a x) ξ θ := by
  have hfreq (y : EuclideanSpace ℝ (Fin d)) :
      multiindexPartial β (fun η => taylorRemainder N (a y) η θ) =
        fun η => taylorRemainder N (multiindexPartial β (a y)) η θ :=
    multiindexPartial_taylorRemainder_base
      (ha.comp (contDiff_const.prodMk contDiff_id)) N β θ
  simp only [mixedPartial, hfreq]
  exact congrFun (multiindexPartial_taylorRemainder_parameter
    (contDiff_multiindexPartial_snd β ha) N α ξ θ) x

/-- Every actual mixed derivative of the literal remainder has one
uniform constant before x, ξ, θ and the exact printed frequency loss. -/
theorem IsClassicalSymbol.exists_mixedPartial_taylorRemainder_bound
    (ha : IsClassicalSymbol m a) (N : ℕ) (α β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ θ,
      ‖mixedPartial α β (fun y η => taylorRemainder N (a y) η θ) x ξ‖ ≤
        C * weight (m - multiindexOrder β - N) ξ *
          weight (taylorMomentExponent N (m - multiindexOrder β)) θ := by
  obtain ⟨C, hC, hbound⟩ := ha.exists_mixed_taylorRemainder_bound N α β
  refine ⟨C, hC, fun x ξ θ => ?_⟩
  rw [mixedPartial_taylorRemainder ha.1]
  exact hbound x ξ θ

end Barron.Symbol

end
