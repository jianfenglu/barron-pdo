module

public import Barron.Analysis.MixedPartial
public import Barron.Analysis.MultiindexComposition
public import Barron.Symbol.Basic

/-!
# Classical spatial partials of symbols

The ordinary spatial multiindex partial of a classical symbol remains in the
same classical order. Cross-variable commutation first identifies its actual
mixed derivative, and the original defining estimate supplies exactly the
same finite uniform constant with the spatial indices added.

This is the classical component of the spatial-derivative assertion on
manuscript page 7, Proposition 2.9. It does not assert the Fourier–Radon
membership or its change of Fourier order. The differential operators here
are the approved ordinary partials; normalized spatial derivatives require
their separate scalar and represented-family identifications.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ}

/-- The mixed derivative of a spatial partial adds exactly the spatial multiindices. -/
theorem mixedPartial_multiindexPartial_spatial
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (α γ β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial γ β (fun y η => multiindexPartial α (fun z => a z η) y) x ξ =
      mixedPartial (γ + α) β a x ξ := by
  have hfrequency : ContDiff ℝ ∞ (fun y => multiindexPartial β (a y) ξ) :=
    (contDiff_multiindexPartial_snd β ha).comp (contDiff_id.prodMk contDiff_const)
  unfold mixedPartial
  calc
    _ = multiindexPartial γ
        (multiindexPartial α (fun y => multiindexPartial β (a y) ξ)) x := by
      apply congrArg (fun g => multiindexPartial γ g x)
      funext y
      exact (multiindexPartial_fst_snd_comm ha α β y ξ).symm
    _ = _ := congrFun (multiindexPartial_add γ α hfrequency).symm x

/-- Every actual ordinary spatial derivative retains the original classical symbol order. -/
theorem IsClassicalSymbol.multiindexPartial_spatial {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (α : Fin d → ℕ) :
    IsClassicalSymbol m (fun x ξ => multiindexPartial α (fun y => a y ξ) x) := by
  refine ⟨contDiff_multiindexPartial_fst α ha.1, fun γ β => ?_⟩
  obtain ⟨C, hCnonneg, hC⟩ := ha.2 (γ + α) β
  refine ⟨C, hCnonneg, fun x ξ => ?_⟩
  rw [mixedPartial_multiindexPartial_spatial ha.1 α γ β x ξ]
  exact hC x ξ

end Barron.Symbol

end
