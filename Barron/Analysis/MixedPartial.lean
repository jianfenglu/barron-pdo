module

public import Barron.Analysis.PartialParameters
public import Barron.Analysis.MultiindexFrechet
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Ordinary derivatives in separate parameter variables commute

The native derivative of a slice is the derivative of the jointly defined
function evaluated on the corresponding product-space direction. Symmetry
of the second real Fréchet derivative then gives commutation across the two
variables on the actual smooth domain. Finite coordinate-word induction
retains joint smoothness at every step, and the actual canonical words give
commutation for every pair of ordinary multiindices.

The two Euclidean dimensions are independent and may be zero. No norm on a
space of arbitrary functions or completeness premise is used.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {X Y F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A first-variable slice uses the actual first product-space direction. -/
theorem fderiv_slice_fst_apply {f : X × Y → F} (hf : Differentiable ℝ f)
    (x : X) (y : Y) (v : X) :
    fderiv ℝ (fun z => f (z, y)) x v = fderiv ℝ f (x, y) (v, 0) := by
  change fderiv ℝ (f ∘ (fun z : X => (z, y))) x v = _
  rw [((hf (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv]
  rfl

/-- A second-variable slice uses the actual second product-space direction. -/
theorem fderiv_slice_snd_apply {f : X × Y → F} (hf : Differentiable ℝ f)
    (x : X) (y : Y) (w : Y) :
    fderiv ℝ (fun z => f (x, z)) y w = fderiv ℝ f (x, y) (0, w) := by
  change fderiv ℝ (f ∘ Prod.mk x) y w = _
  rw [((hf (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).fderiv]
  rfl

private theorem fderiv_eval_clm_const {g : X → Y →L[ℝ] F}
    (hg : Differentiable ℝ g) (x v : X) (w : Y) :
    fderiv ℝ (fun z => g z w) x v = fderiv ℝ g x v w := by
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ F w) ∘ g) x v = _
  rw [((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv]
  rfl

/-- Real Fréchet derivatives in the two variables commute on a jointly smooth function. -/
theorem fderiv_fst_snd_comm {f : X × Y → F} (hf : ContDiff ℝ ∞ f)
    (x : X) (y : Y) (v : X) (w : Y) :
    fderiv ℝ (fun η => fderiv ℝ (fun z => f (z, η)) x v) y w =
      fderiv ℝ (fun z => fderiv ℝ (fun η => f (z, η)) y w) x v := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hD : Differentiable ℝ (fderiv ℝ f) :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)
  have hDy : Differentiable ℝ (fun η => fderiv ℝ f (x, η)) :=
    hD.comp ((differentiable_const x).prodMk differentiable_id)
  have hDx : Differentiable ℝ (fun z => fderiv ℝ f (z, y)) :=
    hD.comp (differentiable_id.prodMk (differentiable_const y))
  simp_rw [fderiv_slice_fst_apply hdf, fderiv_slice_snd_apply hdf]
  rw [fderiv_eval_clm_const hDy, fderiv_eval_clm_const hDx,
    fderiv_slice_snd_apply hD, fderiv_slice_fst_apply hD]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _

/-- The approved ordinary coordinate derivatives commute across the two Euclidean variables. -/
theorem coordinatePartial_fst_snd_comm {d e : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (i : Fin d) (j : Fin e)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin e)) :
    coordinatePartial j (fun η => coordinatePartial i (fun z => f z η) x) y =
      coordinatePartial i (fun z => coordinatePartial j (f z) y) x :=
  fderiv_fst_snd_comm hf x y (EuclideanSpace.basisFun (Fin d) ℝ i)
    (EuclideanSpace.basisFun (Fin e) ℝ j)

variable {d e : ℕ}

private theorem contDiff_coordinatePartial_word_snd (l : List (Fin e))
    {f : X → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : X × EuclideanSpace ℝ (Fin e) =>
      ((l.map (coordinatePartial (F := F))).prod) (f p.1) p.2) := by
  induction l with
  | nil => exact hf
  | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact contDiff_coordinatePartial_snd j
        (f := fun x => ((l.map (coordinatePartial (F := F))).prod) (f x)) ih

private theorem contDiff_coordinatePartial_word_fst (l : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → Y → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × Y =>
      ((l.map (coordinatePartial (F := F))).prod) (fun x => f x p.2) p.1) := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact contDiff_coordinatePartial_fst i
        (f := fun x y => ((l.map (coordinatePartial (F := F))).prod) (fun z => f z y) x) ih

private theorem coordinatePartial_fst_word_snd_comm (l : List (Fin e))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin e)) :
    coordinatePartial i (fun z => ((l.map (coordinatePartial (F := F))).prod) (f z) y) x =
      ((l.map (coordinatePartial (F := F))).prod)
        (fun η => coordinatePartial i (fun z => f z η) x) y := by
  induction l generalizing y with
  | nil => rfl
  | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      change coordinatePartial i
          (fun z => coordinatePartial j (((l.map (coordinatePartial (F := F))).prod) (f z)) y) x =
        coordinatePartial j (((l.map (coordinatePartial (F := F))).prod)
          (fun η => coordinatePartial i (fun z => f z η) x)) y
      calc
        _ = coordinatePartial j
            (fun η => coordinatePartial i
              (fun z => ((l.map (coordinatePartial (F := F))).prod) (f z) η) x) y :=
          (coordinatePartial_fst_snd_comm
            (contDiff_coordinatePartial_word_snd l hf) i j x y).symm
        _ = _ := congrArg (fun g => coordinatePartial j g y) (funext ih)

private theorem count_multiindex_word (β : Fin e → ℕ) (j : Fin e) :
    ((List.finRange e).flatMap (fun k => List.replicate (β k) k)).count j = β j := by
  rw [List.count_flatMap,
    List.sum_map_eq_nsmul_single j _ (fun k hk _ => by
      simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, hk, if_false])]
  simp only [Function.comp_apply, List.count_replicate_self, List.count_finRange, one_nsmul]

/-- A first-variable coordinate partial commutes with an arbitrary second-variable multiindex. -/
theorem coordinatePartial_fst_multiindex_snd_comm
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (i : Fin d) (β : Fin e → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin e)) :
    coordinatePartial i (fun z => multiindexPartial β (f z) y) x =
      multiindexPartial β (fun η => coordinatePartial i (fun z => f z η) x) y := by
  let l := (List.finRange e).flatMap (fun j => List.replicate (β j) j)
  have hcount : (fun j => l.count j) = β := by
    funext j
    exact count_multiindex_word β j
  have hword (z : EuclideanSpace ℝ (Fin d)) :
      ((l.map (coordinatePartial (F := F))).prod) (f z) = multiindexPartial β (f z) := by
    have hz : ContDiff ℝ ∞ (f z) :=
      hf.comp (contDiff_const.prodMk contDiff_id)
    rw [coordinatePartial_word_eq_multiindexPartial l hz, hcount]
  have hfirst : ContDiff ℝ ∞
      (fun η => coordinatePartial i (fun z => f z η) x) :=
    (contDiff_coordinatePartial_fst i hf).comp (contDiff_const.prodMk contDiff_id)
  calc
    _ = coordinatePartial i (fun z => ((l.map (coordinatePartial (F := F))).prod) (f z) y) x := by
      simp only [hword]
    _ = ((l.map (coordinatePartial (F := F))).prod)
        (fun η => coordinatePartial i (fun z => f z η) x) y :=
      coordinatePartial_fst_word_snd_comm l hf i x y
    _ = _ := by rw [coordinatePartial_word_eq_multiindexPartial l hfirst, hcount]

private theorem word_fst_multiindex_snd_comm (l : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (β : Fin e → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin e)) :
    ((l.map (coordinatePartial (F := F))).prod) (fun z => multiindexPartial β (f z) y) x =
      multiindexPartial β
        (fun η => ((l.map (coordinatePartial (F := F))).prod) (fun z => f z η) x) y := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      change coordinatePartial i (((l.map (coordinatePartial (F := F))).prod)
          (fun z => multiindexPartial β (f z) y)) x =
        multiindexPartial β (fun η => coordinatePartial i
          (((l.map (coordinatePartial (F := F))).prod) (fun z => f z η)) x) y
      calc
        _ = coordinatePartial i
            (fun z => multiindexPartial β
              (fun η => ((l.map (coordinatePartial (F := F))).prod) (fun u => f u η) z) y) x :=
          congrArg (fun g => coordinatePartial i g x) (funext ih)
        _ = _ := coordinatePartial_fst_multiindex_snd_comm
          (contDiff_coordinatePartial_word_fst l hf) i β x y

/-- Every ordinary multiindex in one variable commutes with every multiindex in the other. -/
theorem multiindexPartial_fst_snd_comm
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (α : Fin d → ℕ) (β : Fin e → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin e)) :
    multiindexPartial α (fun z => multiindexPartial β (f z) y) x =
      multiindexPartial β (fun η => multiindexPartial α (fun z => f z η) x) y := by
  let l := (List.finRange d).flatMap (fun j => List.replicate (α j) j)
  have hcount : (fun j => l.count j) = α := by
    funext j
    exact count_multiindex_word α j
  have hword (η : EuclideanSpace ℝ (Fin e)) :
      ((l.map (coordinatePartial (F := F))).prod) (fun z => f z η) =
        multiindexPartial α (fun z => f z η) := by
    have hη : ContDiff ℝ ∞ (fun z => f z η) :=
      hf.comp (contDiff_id.prodMk contDiff_const)
    rw [coordinatePartial_word_eq_multiindexPartial l hη, hcount]
  have hsecond : ContDiff ℝ ∞ (fun z => multiindexPartial β (f z) y) :=
    (contDiff_multiindexPartial_snd β hf).comp (contDiff_id.prodMk contDiff_const)
  calc
    _ = ((l.map (coordinatePartial (F := F))).prod)
        (fun z => multiindexPartial β (f z) y) x := by
      rw [coordinatePartial_word_eq_multiindexPartial l hsecond, hcount]
    _ = multiindexPartial β
        (fun η => ((l.map (coordinatePartial (F := F))).prod) (fun z => f z η) x) y :=
      word_fst_multiindex_snd_comm l hf β x y
    _ = _ := by simp only [hword]

end Barron.Differential

end
