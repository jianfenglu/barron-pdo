module

public import Barron.Symbol.InverseBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual frequency derivatives of the reciprocal representative

Local norm derivatives are transported through
the genuine bounded-continuous evaluation map. The resulting reciprocal bounds
retain the original embedding coefficient and choose one constant before both
the spatial and frequency variables.
-/

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology BoundedContinuousFunction

namespace Barron.Differential

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : Set (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}

/-- Actual ordinary derivatives commute with a continuous linear map on an open
smoothness domain; the original function need not be globally smooth. -/
theorem multiindexPartial_clm_on (L : F →L[ℝ] G) (α : Fin d → ℕ)
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    multiindexPartial α (L ∘ f) x = L (multiindexPartial α f x) := by
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_global_eventuallyEq hU hf hx
  have hL : L ∘ g =ᶠ[𝓝 x] L ∘ f :=
    hgf.mono fun y hy => congrArg L hy
  calc
    multiindexPartial α (L ∘ f) x = multiindexPartial α (L ∘ g) x :=
      (multiindexPartial_eq_of_eventuallyEq hL α).symm
    _ = L (multiindexPartial α g x) :=
      congrFun (multiindexPartial_clm L α hg) x
    _ = L (multiindexPartial α f x) :=
      congrArg L (multiindexPartial_eq_of_eventuallyEq hgf α)

end Barron.Differential

namespace Barron.FourierRadon.InverseMechanism

open Differential

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : ℝ}
  {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E}
  {p : E → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Every actual norm derivative of the inverse family represents the ordinary
frequency derivative of the genuine pointwise reciprocal. -/
theorem multiindexPartial_reciprocal_representative (hρ : 0 ≤ ρ)
    (hP : ContDiff ℝ ∞ P)
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (β : Fin d → ℕ) (x : E) (ξ : EuclideanSpace ℝ (Fin d))
    (hunit : HasProductInverse hρ (P ξ)) :
    multiindexPartial β (fun η => (p x η)⁻¹) ξ =
      toBoundedContinuous hρ
        (multiindexPartial β (fun η => algebraInverse hρ (P η)) ξ) x := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {η | HasProductInverse hρ (P η)}
  let Q : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E :=
    fun η => algebraInverse hρ (P η)
  let L : FourierRadon ρ E →L[ℝ] ℂ :=
    ((_root_.BoundedContinuousFunction.evalCLM ℂ x).comp
      (toBoundedContinuousCLM hρ)).restrictScalars ℝ
  have hU : IsOpen U := isOpen_hasProductInverse_comp hρ P hP.continuous
  have hQ : ContDiffOn ℝ ∞ Q U :=
    contDiffOn_algebraInverse_comp hρ hP.contDiffOn (fun _ h => h)
  have heq : L ∘ Q =ᶠ[𝓝 ξ] fun η => (p x η)⁻¹ := by
    filter_upwards [hU.mem_nhds hunit] with η hη
    change toBoundedContinuous hρ (algebraInverse hρ (P η)) x = (p x η)⁻¹
    rw [toBoundedContinuous_algebraInverse hρ hη, hrep]
  calc
    multiindexPartial β (fun η => (p x η)⁻¹) ξ =
        multiindexPartial β (L ∘ Q) ξ :=
      (multiindexPartial_eq_of_eventuallyEq heq β).symm
    _ = L (multiindexPartial β Q ξ) := multiindexPartial_clm_on L β hU hQ hunit
    _ = _ := rfl

/-- The source inverse norm and input derivative estimates give a single
spatially uniform reciprocal bound with the exact negative frequency order.
The only coefficient in passing from the norm estimate is `(2π)^(-dim E)`. -/
theorem exists_multiindex_reciprocal_bound_on
    (hρ : 0 ≤ ρ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hP : ContDiff ℝ ∞ P)
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (hunit : ∀ ξ ∈ S, HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ ∈ S, ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hbound : ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
      ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ)
    (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
      ‖multiindexPartial β (fun η => (p x η)⁻¹) ξ‖ ≤
        C * weight (-(multiindexOrder β : ℝ)) ξ := by
  obtain ⟨C, hC, hCQ⟩ :=
    exists_multiindex_inverse_bound_on hρ S hP hunit M hM hbound β
  let K : ℝ := ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K * C, mul_nonneg hK hC, fun x ξ hξ => ?_⟩
  rw [multiindexPartial_reciprocal_representative hρ hP hrep β x ξ (hunit ξ hξ)]
  calc
    ‖toBoundedContinuous hρ
        (multiindexPartial β (fun η => algebraInverse hρ (P η)) ξ) x‖ ≤
        ‖toBoundedContinuous hρ
          (multiindexPartial β (fun η => algebraInverse hρ (P η)) ξ)‖ :=
      (toBoundedContinuous hρ _).norm_coe_le_norm x
    _ ≤ K * ‖multiindexPartial β (fun η => algebraInverse hρ (P η)) ξ‖ :=
      norm_toBoundedContinuous_le hρ _
    _ ≤ K * (C * weight (-(multiindexOrder β : ℝ)) ξ) :=
      mul_le_mul_of_nonneg_left (hCQ ξ hξ) hK
    _ = (K * C) * weight (-(multiindexOrder β : ℝ)) ξ := by ring

end Barron.FourierRadon.InverseMechanism

end
