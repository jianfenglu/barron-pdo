module

public import Barron.Analysis.MultiindexPartial

/-!
# Joint smoothness of ordinary partial derivatives with parameters

Differentiating a jointly smooth family in its Euclidean variable preserves
joint smoothness in the parameter and the evaluation point. The proof uses
Mathlib's native parametric Fréchet derivative and evaluation at the actual
coordinate vector. Iteration follows the approved ordered composition in
`multiindexPartial`.

The parameter and target are arbitrary normed real vector spaces. No norm
on a space of all functions is used, and no completeness hypothesis is
needed. Swapping the product factors gives the first-variable versions.
The multiindex statements include the zero multiindex and dimension zero.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {X F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coordinate partial in the second variable preserves joint smoothness. -/
theorem contDiff_coordinatePartial_snd (j : Fin d)
    {f : X → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : X × EuclideanSpace ℝ (Fin d) =>
      coordinatePartial j (f p.1) p.2) := by
  have hfamily : ContDiff ℝ ∞
      (Function.uncurry (fun p : X × EuclideanSpace ℝ (Fin d) => f p.1)) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hfamily.fderiv_apply contDiff_snd contDiff_const (by simp)

private theorem contDiff_coordinatePartial_pow_snd (j : Fin d) (n : ℕ)
    {f : X → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : X × EuclideanSpace ℝ (Fin d) =>
      (coordinatePartial j ^ n) (f p.1) p.2) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [pow_succ']
    exact contDiff_coordinatePartial_snd j
      (f := fun x => (coordinatePartial j ^ n) (f x)) ih

/-- Every ordinary multiindex partial in the second variable remains jointly smooth. -/
theorem contDiff_multiindexPartial_snd (β : Fin d → ℕ)
    {f : X → EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : X × EuclideanSpace ℝ (Fin d) =>
      multiindexPartial β (f p.1) p.2) := by
  have h (l : List (Fin d)) :
      ContDiff ℝ ∞ (fun p : X × EuclideanSpace ℝ (Fin d) =>
        ((l.map fun j => coordinatePartial (F := F) j ^ β j).prod) (f p.1) p.2) := by
    induction l with
    | nil => exact hf
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact contDiff_coordinatePartial_pow_snd j (β j)
        (f := fun x => ((l.map fun k => coordinatePartial (F := F) k ^ β k).prod) (f x)) ih
  exact h (List.finRange d)

/-- A coordinate partial in the first variable is jointly smooth with the second parameter. -/
theorem contDiff_coordinatePartial_fst (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → X → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × X =>
      coordinatePartial j (fun y => f y p.2) p.1) := by
  have hswap : ContDiff ℝ ∞
      (Function.uncurry (fun x : X => fun y : EuclideanSpace ℝ (Fin d) => f y x)) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  exact (contDiff_coordinatePartial_snd j hswap).comp (contDiff_snd.prodMk contDiff_fst)

/-- Every ordinary multiindex partial in the first variable preserves joint smoothness. -/
theorem contDiff_multiindexPartial_fst (α : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → X → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × X =>
      multiindexPartial α (fun y => f y p.2) p.1) := by
  have hswap : ContDiff ℝ ∞
      (Function.uncurry (fun x : X => fun y : EuclideanSpace ℝ (Fin d) => f y x)) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  exact (contDiff_multiindexPartial_snd α hswap).comp (contDiff_snd.prodMk contDiff_fst)

end Barron.Differential

end
