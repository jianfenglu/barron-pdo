module

public import Barron.Analysis.MultiindexFrechet

/-!
# Composition of ordinary multiindex derivatives on smooth functions

Concatenating two finite coordinate derivative words adds their literal
coordinate multiplicities. The checked word-to-multiindex identity then
gives the composition law for the approved ordinary partials on smooth
functions. Every reordering is justified on this smooth domain; no
commutation identity for the total operators on arbitrary functions is
asserted.

The target is any normed real vector space. The statements retain the zero
multiindex and dimension zero and use the native, unscaled coordinate
derivatives throughout.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem count_multiindex_word (α : Fin d → ℕ) (j : Fin d) :
    ((List.finRange d).flatMap (fun k => List.replicate (α k) k)).count j = α j := by
  rw [List.count_flatMap,
    List.sum_map_eq_nsmul_single j _ (fun k hk _ => by
      simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, hk, if_false])]
  simp only [Function.comp_apply, List.count_replicate_self, List.count_finRange, one_nsmul]

/-- Adding ordinary multiindices composes their actual derivatives on a smooth function. -/
theorem multiindexPartial_add (α β : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    multiindexPartial (α + β) f = multiindexPartial α (multiindexPartial β f) := by
  let lα := (List.finRange d).flatMap (fun j => List.replicate (α j) j)
  let lβ := (List.finRange d).flatMap (fun j => List.replicate (β j) j)
  have hα : (fun j => lα.count j) = α := by
    funext j
    exact count_multiindex_word α j
  have hβ : (fun j => lβ.count j) = β := by
    funext j
    exact count_multiindex_word β j
  have hsum : (fun j => (lα ++ lβ).count j) = α + β := by
    funext j
    change (lα ++ lβ).count j = α j + β j
    rw [List.count_append]
    exact congrArg₂ (· + ·) (congrFun hα j) (congrFun hβ j)
  calc
    multiindexPartial (α + β) f =
        (((lα ++ lβ).map (coordinatePartial (F := F))).prod) f := by
      rw [coordinatePartial_word_eq_multiindexPartial (lα ++ lβ) hf, hsum]
    _ = ((lα.map (coordinatePartial (F := F))).prod)
        (((lβ.map (coordinatePartial (F := F))).prod) f) := by
      simp only [List.map_append, List.prod_append]
      rfl
    _ = multiindexPartial α (multiindexPartial β f) := by
      rw [coordinatePartial_word_eq_multiindexPartial lβ hf, hβ,
        coordinatePartial_word_eq_multiindexPartial lα (contDiff_multiindexPartial β hf), hα]

/-- The actual ordinary multiindex derivatives commute on smooth functions. -/
theorem multiindexPartial_comm (α β : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    multiindexPartial α (multiindexPartial β f) =
      multiindexPartial β (multiindexPartial α f) := by
  rw [← multiindexPartial_add α β hf, add_comm α β, multiindexPartial_add β α hf]

/-- Adding a single-coordinate multiplicity gives the corresponding ordinary derivative power. -/
theorem multiindexPartial_add_single (α : Fin d → ℕ) (j : Fin d) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    multiindexPartial (α + Pi.single j n) f =
      (coordinatePartial j ^ n) (multiindexPartial α f) := by
  rw [add_comm α (Pi.single j n), multiindexPartial_add (Pi.single j n) α hf,
    multiindexPartial_single]

/-- A coordinate derivative commutes with an arbitrary ordinary multiindex on its smooth domain. -/
theorem coordinatePartial_multiindexPartial_comm (j : Fin d) (α : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    coordinatePartial j (multiindexPartial α f) =
      multiindexPartial α (coordinatePartial j f) := by
  simpa only [multiindexPartial_single, pow_one] using
    multiindexPartial_comm (Pi.single j 1) α hf

end Barron.Differential

end
