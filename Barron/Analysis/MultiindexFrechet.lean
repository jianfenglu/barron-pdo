module

public import Barron.Analysis.MultiindexCommutation
public import Barron.Analysis.CoordinateBounds

/-!
# Ordinary multiindex derivatives and native iterated Fréchet derivatives

Evaluation of the native iterated real Fréchet derivative on a tuple of
Euclidean coordinate vectors is the actual ordered word of coordinate
partials. The first tuple coordinate is the outermost derivative, as in
Mathlib's left successor formula. Smoothness justifies differentiating
evaluation of the preceding multilinear derivative.

On smooth functions, the word can then be reordered into the approved
`multiindexPartial`, with the multiplicity of each coordinate given by its
literal list count. Expanding a multilinear map in coordinates gives a
bound on the native derivative norm by these actual partial derivatives.
All statements include zero derivative order and dimension zero, and the
target may be any normed real vector space.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A coordinate tuple evaluates the native derivative as the same ordered ordinary word. -/
theorem iteratedFDeriv_basisFun_eq_coordinatePartial_word
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (p : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i)) =
      (((List.ofFn p).map (coordinatePartial (F := F))).prod) f x := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, List.ofFn_zero, List.map_nil, List.prod_nil]
    rfl
  | succ n ih =>
    have hdf : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
      hf.differentiable_iteratedFDeriv (mod_cast ENat.coe_lt_top n)
    have hword :
        (fun y => iteratedFDeriv ℝ n f y
          (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i.succ))) =
          (((List.ofFn (fun i => p i.succ)).map (coordinatePartial (F := F))).prod) f := by
      funext y
      exact ih (fun i => p i.succ) y
    rw [iteratedFDeriv_succ_apply_left]
    rw [← fderiv_continuousMultilinear_apply_const_apply (hdf x)]
    change fderiv ℝ (fun y => iteratedFDeriv ℝ n f y
      (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i.succ))) x
      (EuclideanSpace.basisFun (Fin d) ℝ (p 0)) = _
    rw [hword, List.ofFn_succ, List.map_cons, List.prod_cons]
    rfl

/-- Reordering a smooth derivative word collects each coordinate with its exact multiplicity. -/
theorem coordinatePartial_word_eq_multiindexPartial (l : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    ((l.map (coordinatePartial (F := F))).prod) f =
      multiindexPartial (fun j => l.count j) f := by
  have hcount (j : Fin d) :
      ((List.finRange d).flatMap (fun k => List.replicate (l.count k) k)).count j =
        l.count j := by
    rw [List.count_flatMap,
      List.sum_map_eq_nsmul_single j _ (fun k hk _ => by
        simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, hk, if_false])]
    simp only [Function.comp_apply, List.count_replicate_self, List.count_finRange, one_nsmul]
  have hperm : l.Perm
      ((List.finRange d).flatMap (fun j => List.replicate (l.count j) j)) :=
    List.perm_iff_count.mpr fun j => (hcount j).symm
  have hprod (k : List (Fin d)) :
      (((k.flatMap (fun j => List.replicate (l.count j) j)).map
        (coordinatePartial (F := F))).prod) =
      (k.map (fun j => coordinatePartial (F := F) j ^ l.count j)).prod := by
    induction k with
    | nil => rfl
    | cons j k ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  rw [coordinatePartial_word_perm hperm hf, hprod]
  rfl

/-- The coordinate counts of an `n`-tuple form a multiindex of total order exactly `n`. -/
theorem sum_count_coordinateTuple (p : Fin n → Fin d) :
    ∑ j : Fin d, (List.ofFn p).count j = n := by
  have h (l : List (Fin d)) : ∑ j : Fin d, l.count j = l.length := by
    induction l with
    | nil => simp only [List.count_nil, Finset.sum_const_zero, List.length_nil]
    | cons j l ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib,
        ih, Finset.sum_ite_eq, Finset.mem_univ, if_true, List.length_cons]
  simpa only [List.length_ofFn] using h (List.ofFn p)

/-- Native coordinate evaluation is the approved ordinary multiindex derivative of the counts. -/
theorem iteratedFDeriv_basisFun_eq_multiindexPartial
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (p : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i)) =
      multiindexPartial (fun j => (List.ofFn p).count j) f x := by
  rw [iteratedFDeriv_basisFun_eq_coordinatePartial_word hf p x,
    coordinatePartial_word_eq_multiindexPartial (List.ofFn p) hf]

/-- The native operator norm is bounded by the finite sum of ordinary derivative words. -/
theorem norm_iteratedFDeriv_le_sum_coordinatePartial_word
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ∑ p : Fin n → Fin d,
      ‖(((List.ofFn p).map (coordinatePartial (F := F))).prod) f x‖ := by
  simpa only [iteratedFDeriv_basisFun_eq_coordinatePartial_word hf] using
    norm_multilinear_le_sum_basisFun (iteratedFDeriv ℝ n f x)

/-- Native Fréchet norms are controlled by the actual multiindex partials of the same order. -/
theorem norm_iteratedFDeriv_le_sum_multiindexPartial
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ∑ p : Fin n → Fin d,
      ‖multiindexPartial (fun j => (List.ofFn p).count j) f x‖ := by
  simpa only [iteratedFDeriv_basisFun_eq_multiindexPartial hf] using
    norm_multilinear_le_sum_basisFun (iteratedFDeriv ℝ n f x)

end Barron.Differential

end
