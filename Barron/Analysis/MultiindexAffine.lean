module

public import Barron.Analysis.MultiindexCommutation
public import Barron.Fourier.Multiindex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Actual native derivatives along scalar affine arguments

The scalar factor is retained for every coordinate word and multiindex,
including the zero factor and zero derivative order. This is the affine
chain rule needed inside the compact Taylor integral.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem coordinatePartial_comp_affine_smul
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin d) :
    coordinatePartial j (fun x => f (ξ + t • x)) =
      fun x => t • coordinatePartial j f (ξ + t • x) := by
  funext x
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  have hL : HasFDerivAt (fun y => ξ + t • y) L x := L.hasFDerivAt.const_add ξ
  have h := ((hf.differentiable (by simp)) (ξ + t • x)).hasFDerivAt.comp x hL
  change HasFDerivAt (fun y => f (ξ + t • y)) _ x at h
  change fderiv ℝ (fun y => f (ξ + t • y)) x _ = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, map_smul]
  rfl

theorem coordinateWord_comp_affine_smul
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (l : List (Fin d)) :
    ((l.map (coordinatePartial (F := F))).prod) (fun x => f (ξ + t • x)) =
      fun x => t ^ l.length •
        ((l.map (coordinatePartial (F := F))).prod) f (ξ + t • x) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_smul]
    rfl
  | cons j l ih =>
    have hw := contDiff_coordinatePartial_word l hf
    have haffine : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin d) => ξ + t • x) :=
      contDiff_const.add (contDiff_id.const_smul t)
    have hs : ContDiff ℝ ∞ (fun x =>
        ((l.map (coordinatePartial (F := F))).prod) f (ξ + t • x)) :=
      hw.comp haffine
    have hc := coordinatePartial_clm
      ((t ^ l.length) • ContinuousLinearMap.id ℝ F) j
      (hs.differentiable (by simp))
    change coordinatePartial j (fun x => t ^ l.length •
        ((l.map (coordinatePartial (F := F))).prod) f (ξ + t • x)) =
      fun x => t ^ l.length • coordinatePartial j
        (fun y => ((l.map (coordinatePartial (F := F))).prod) f (ξ + t • y)) x at hc
    simp only [List.map_cons, List.prod_cons]
    change coordinatePartial j
      (((l.map (coordinatePartial (F := F))).prod) (fun x => f (ξ + t • x))) = _
    rw [ih, hc, coordinatePartial_comp_affine_smul hw ξ t j]
    funext x
    simp only [List.length_cons, pow_succ, smul_smul]
    rfl

theorem multiindexPartial_comp_affine_smul
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (α : Fin d → ℕ) :
    multiindexPartial α (fun x => f (ξ + t • x)) =
      fun x => t ^ multiindexOrder α • multiindexPartial α f (ξ + t • x) := by
  let l := (List.finRange d).flatMap (fun j => List.replicate (α j) j)
  have hlength : l.length = multiindexOrder α := by
    simp only [l, List.length_flatMap, List.length_replicate,
      ← Fin.sum_univ_def, multiindexOrder]
  have hprod (k : List (Fin d)) :
      (((k.flatMap (fun j => List.replicate (α j) j)).map
        (coordinatePartial (F := F))).prod) =
      (k.map (fun j => coordinatePartial (F := F) j ^ α j)).prod := by
    induction k with
    | nil => rfl
    | cons j k ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  have h := coordinateWord_comp_affine_smul hf ξ t l
  rw [hlength] at h
  simpa only [l, hprod, multiindexPartial] using h

end Barron.Differential

end
