module

public import Barron.Frozen.Differential.MultiindexPartial
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.FinRange

/-!
# Ordinary coordinate multiindex derivatives

These operators iterate actual real Fréchet derivatives in the Euclidean
coordinate directions. They are the unscaled partial derivatives `∂`, for
normed real target spaces as well as complex target spaces. In particular,
they do not include the factor `-i` of the manuscript's spatial operator `D`.
The coordinates are composed in increasing order, with coordinate zero
outermost. Smoothness of every intermediate derivative is proved below.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

@[simp]
theorem coordinatePartial_apply (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordinatePartial j f x = fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) := rfl

/-- On its genuine differentiability domain, the coordinate partial is the native line derivative. -/
theorem coordinatePartial_eq_lineDeriv (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    coordinatePartial j f x = lineDeriv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) :=
  hf.lineDeriv_eq_fderiv.symm

@[simp]
theorem coordinatePartial_zero (j : Fin d) :
    coordinatePartial j (0 : EuclideanSpace ℝ (Fin d) → F) = 0 := by
  funext x
  simp [coordinatePartial]

@[simp]
theorem multiindexPartial_zero (f : EuclideanSpace ℝ (Fin d) → F) :
    multiindexPartial (fun _ : Fin d => 0) f = f := by
  simp [multiindexPartial]
  rfl

@[simp]
theorem multiindexPartial_fin_zero (α : Fin 0 → ℕ)
    (f : EuclideanSpace ℝ (Fin 0) → F) : multiindexPartial α f = f := rfl

/-- A multiindex concentrated at one coordinate gives precisely the corresponding iterate. -/
theorem multiindexPartial_single (j : Fin d) (n : ℕ) :
    multiindexPartial (F := F) (Pi.single j n) = coordinatePartial j ^ n := by
  classical
  unfold multiindexPartial
  rw [List.prod_map_eq_pow_single j _ (fun k hk _ => by simp [hk])]
  simp

/-- In particular, first frequency derivatives have no normalization factor. -/
theorem multiindexPartial_single_one (j : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    multiindexPartial (Pi.single j 1) f x =
      fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  rw [multiindexPartial_single, pow_one]
  rfl

/-- Every coordinate derivative of a smooth function is smooth in the actual norm topology. -/
theorem contDiff_coordinatePartial (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordinatePartial j f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

private theorem contDiff_coordinatePartial_pow (j : Fin d) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ ((coordinatePartial j ^ n) f) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [pow_succ']
    exact contDiff_coordinatePartial j ih

/-- Every intermediate ordinary multiindex derivative of a smooth function remains smooth. -/
theorem contDiff_multiindexPartial (α : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (multiindexPartial α f) := by
  have h (l : List (Fin d)) :
      ContDiff ℝ ∞ (((l.map fun j => coordinatePartial (F := F) j ^ α j).prod) f) := by
    induction l with
    | nil => exact hf
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact contDiff_coordinatePartial_pow j (α j) ih
  exact h (List.finRange d)

/-- A continuous real-linear map commutes with an ordinary coordinate derivative. -/
theorem coordinatePartial_clm (L : F →L[ℝ] G) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : Differentiable ℝ f) :
    coordinatePartial j (L ∘ f) = L ∘ coordinatePartial j f := by
  funext x
  change fderiv ℝ (L ∘ f) x _ = L (fderiv ℝ f x _)
  rw [(L.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv]
  rfl

/-- The genuine multiindex derivative commutes with continuous linear postcomposition. -/
theorem multiindexPartial_clm (L : F →L[ℝ] G) (α : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    multiindexPartial α (L ∘ f) = L ∘ multiindexPartial α f := by
  have hp (j : Fin d) (n : ℕ) {g : EuclideanSpace ℝ (Fin d) → F}
      (hg : ContDiff ℝ ∞ g) :
      (coordinatePartial j ^ n) (L ∘ g) = L ∘ (coordinatePartial j ^ n) g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ']
      change coordinatePartial j ((coordinatePartial j ^ n) (L ∘ g)) = _
      rw [ih]
      exact coordinatePartial_clm L j
        ((contDiff_coordinatePartial_pow j n hg).differentiable (by simp))
  have h (l : List (Fin d)) :
      ((l.map fun j => coordinatePartial (F := G) j ^ α j).prod) (L ∘ f) =
        L ∘ ((l.map fun j => coordinatePartial (F := F) j ^ α j).prod) f ∧
      ContDiff ℝ ∞ (((l.map fun j => coordinatePartial (F := F) j ^ α j).prod) f) := by
    induction l with
    | nil => exact ⟨rfl, hf⟩
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      constructor
      · change (coordinatePartial j ^ α j)
          (((l.map fun j => coordinatePartial (F := G) j ^ α j).prod) (L ∘ f)) = _
        rw [ih.1]
        exact hp j (α j) ih.2
      · exact contDiff_coordinatePartial_pow j (α j) ih.2
  exact (h (List.finRange d)).1

@[simp]
theorem multiindexPartial_zero_function (α : Fin d → ℕ) :
    multiindexPartial α (0 : EuclideanSpace ℝ (Fin d) → F) = 0 := by
  have hp (j : Fin d) (n : ℕ) :
      (coordinatePartial j ^ n) (0 : EuclideanSpace ℝ (Fin d) → F) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change coordinatePartial j ((coordinatePartial j ^ n) 0) = 0
      rw [ih, coordinatePartial_zero]
  have h (l : List (Fin d)) :
      ((l.map fun j => coordinatePartial (F := F) j ^ α j).prod)
        (0 : EuclideanSpace ℝ (Fin d) → F) = 0 := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons]
      change (coordinatePartial j ^ α j)
        (((l.map fun j => coordinatePartial (F := F) j ^ α j).prod) 0) = 0
      rw [ih, hp]
  exact h (List.finRange d)

end Barron.Differential

end
