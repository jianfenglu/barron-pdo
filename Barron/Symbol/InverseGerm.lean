module

public import Barron.Analysis.MultiindexPartial
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
Local equality transport for the actual ordinary derivatives.
No smoothness premise is needed: native total Fréchet differentiation already
respects equality on a neighborhood. These identities do not themselves supply
a local Leibniz theorem or global smoothness of a totalized inverse.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}

/-- Equality on a neighborhood is preserved by the actual coordinate derivative. -/
theorem coordinatePartial_eventuallyEq (h : f =ᶠ[𝓝 x] g) (j : Fin d) :
    coordinatePartial j f =ᶠ[𝓝 x] coordinatePartial j g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ heq => congrArg
    (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] F =>
      L (EuclideanSpace.basisFun (Fin d) ℝ j)) heq

/-- Every literal derivative word preserves equality on a neighborhood. -/
theorem coordinatePartial_word_eventuallyEq (h : f =ᶠ[𝓝 x] g) (l : List (Fin d)) :
    ((l.map (coordinatePartial (F := F))).prod) f =ᶠ[𝓝 x]
      ((l.map (coordinatePartial (F := F))).prod) g := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    simpa only [List.map_cons, List.prod_cons] using coordinatePartial_eventuallyEq ih j

/-- The existing ordinary multiindex derivative preserves equality of actual germs. -/
theorem multiindexPartial_eventuallyEq (h : f =ᶠ[𝓝 x] g) (α : Fin d → ℕ) :
    multiindexPartial α f =ᶠ[𝓝 x] multiindexPartial α g := by
  have hpow (j : Fin d) (n : ℕ) {f g : EuclideanSpace ℝ (Fin d) → F}
      (hfg : f =ᶠ[𝓝 x] g) :
      (coordinatePartial j ^ n) f =ᶠ[𝓝 x] (coordinatePartial j ^ n) g := by
    induction n with
    | zero => exact hfg
    | succ n ih =>
      simpa only [pow_succ'] using coordinatePartial_eventuallyEq ih j
  have hlist (l : List (Fin d)) :
      ((l.map (fun j => coordinatePartial (F := F) j ^ α j)).prod) f =ᶠ[𝓝 x]
        ((l.map (fun j => coordinatePartial (F := F) j ^ α j)).prod) g := by
    induction l with
    | nil => exact h
    | cons j l ih =>
      simpa only [List.map_cons, List.prod_cons] using hpow j (α j) ih
  exact hlist (List.finRange d)

/-- In particular all ordinary derivative values agree at the base point. -/
theorem multiindexPartial_eq_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) (α : Fin d → ℕ) :
    multiindexPartial α f x = multiindexPartial α g x :=
  (multiindexPartial_eventuallyEq h α).eq_of_nhds

end Barron.Differential

end
