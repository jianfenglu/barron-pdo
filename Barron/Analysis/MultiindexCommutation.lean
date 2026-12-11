module

public import Barron.Analysis.MultiindexPartial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Reordering ordinary coordinate derivatives on smooth functions

The actual coordinate partials commute when applied to a smooth function.
The proof evaluates the genuine second Fréchet derivative and uses its
symmetry. Smoothness is retained explicitly; no commutation assertion is
made for the total derivative operators acting on arbitrary functions.

Every finite coordinate derivative word preserves smoothness. Induction on
a permutation of words then gives invariance under reordering, applying the
commutation theorem only to the smooth intermediate functions. Empty words
and dimension zero are included.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordinary coordinate derivatives commute on their actual smooth domain. -/
theorem coordinatePartial_comm (i j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    coordinatePartial i (coordinatePartial j f) =
      coordinatePartial j (coordinatePartial i f) := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)
  funext x
  calc
    coordinatePartial i (coordinatePartial j f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin d) ℝ i)
          (EuclideanSpace.basisFun (Fin d) ℝ j) :=
      congrFun (coordinatePartial_clm
        (ContinuousLinearMap.apply ℝ F (EuclideanSpace.basisFun (Fin d) ℝ j)) i hdf) x
    _ = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ i) :=
      (hf.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _
    _ = coordinatePartial j (coordinatePartial i f) x :=
      (congrFun (coordinatePartial_clm
        (ContinuousLinearMap.apply ℝ F (EuclideanSpace.basisFun (Fin d) ℝ i)) j hdf) x).symm

/-- Pointwise evaluation retains the same smooth-domain commutation identity. -/
theorem coordinatePartial_comm_apply (i j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordinatePartial i (coordinatePartial j f) x =
      coordinatePartial j (coordinatePartial i f) x :=
  congrFun (coordinatePartial_comm i j hf) x

/-- Every finite word of ordinary coordinate derivatives preserves smoothness. -/
theorem contDiff_coordinatePartial_word (l : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (((l.map (coordinatePartial (F := F))).prod) f) := by
  induction l with
  | nil => exact hf
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact contDiff_coordinatePartial j ih

/-- Permuting a finite derivative word does not change its action on a smooth function. -/
theorem coordinatePartial_word_perm {l₁ l₂ : List (Fin d)} (h : l₁.Perm l₂)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    ((l₁.map (coordinatePartial (F := F))).prod) f =
      ((l₂.map (coordinatePartial (F := F))).prod) f := by
  induction h with
  | nil => rfl
  | cons j _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact congrArg (coordinatePartial j) ih
  | swap i j l =>
    simp only [List.map_cons, List.prod_cons]
    exact coordinatePartial_comm j i (contDiff_coordinatePartial_word l hf)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Barron.Differential

end
