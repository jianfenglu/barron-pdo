module

public import Barron.Analysis.CompactParameterIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Lean.Elab.Tactic.Omega

/-!
Native partial derivative towers on the product space are restrictions of
actual joint derivatives. The product injections have operator norm at most
one, so no artificial growth exponent is introduced when restricting a
joint symbol derivative to its parameter and frequency variables.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open scoped ContDiff

namespace Barron.Differential

variable {X Y F : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

@[expose] local instance nestedDerivativeNormedAddCommGroup (n : ℕ) : NormedAddCommGroup
    (X →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => X) F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The native norm of an iterated derivative tower is the norm of the
single higher derivative, through the genuine curry isometries. -/
theorem norm_iteratedFDeriv_iteratedFDeriv (f : X → F) (n k : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ n f) x‖ =
      ‖iteratedFDeriv ℝ (n + k) f x‖ := by
  induction n generalizing k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, Nat.zero_add]
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    have hc := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left
      (𝕜 := ℝ) (E := X)
      (F := X →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => X) F)
      (G := ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => X) F)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) F).symm
      (fderiv ℝ (iteratedFDeriv ℝ n f)) x k
    rw [norm_iteratedFDeriv_fderiv, ih] at hc
    exact hc.trans (congrArg (fun j : ℕ => ‖iteratedFDeriv ℝ j f x‖)
      (show n + (k + 1) = n + 1 + k by omega))

/-- Restriction to the first variable inserts the actual first product
injection into every argument of the joint derivative. -/
theorem iteratedFDeriv_slice_fst {f : X × Y → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) (y : Y) :
    iteratedFDeriv ℝ n (fun z => f (z, y)) x =
      (iteratedFDeriv ℝ n f (x, y)).compContinuousLinearMap
        (fun _ : Fin n => ContinuousLinearMap.inl ℝ X Y) := by
  let g : X × Y → F := fun z => f (z + (0, y))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have h := (ContinuousLinearMap.inl ℝ X Y).iteratedFDeriv_comp_right hg x
    (i := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  dsimp only [g] at h
  rw [iteratedFDeriv_comp_add_right] at h
  simpa only [Function.comp_def, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
    zero_add, add_zero] using h

/-- Restriction to the second variable inserts the actual second product
injection into every argument of the joint derivative. -/
theorem iteratedFDeriv_slice_snd {f : X × Y → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) (y : Y) :
    iteratedFDeriv ℝ n (fun z => f (x, z)) y =
      (iteratedFDeriv ℝ n f (x, y)).compContinuousLinearMap
        (fun _ : Fin n => ContinuousLinearMap.inr ℝ X Y) := by
  let g : X × Y → F := fun z => f (z + (x, 0))
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have h := (ContinuousLinearMap.inr ℝ X Y).iteratedFDeriv_comp_right hg y
    (i := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  dsimp only [g] at h
  rw [iteratedFDeriv_comp_add_right] at h
  simpa only [Function.comp_def, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    zero_add, add_zero] using h

/-- Restricting to a product slice cannot increase the native derivative norm. -/
theorem norm_iteratedFDeriv_slice_snd_le {f : X × Y → F}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) (y : Y) :
    ‖iteratedFDeriv ℝ n (fun z => f (x, z)) y‖ ≤
      ‖iteratedFDeriv ℝ n f (x, y)‖ := by
  rw [iteratedFDeriv_slice_snd hf]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ X Y)

/-- Every mixed native partial tower is bounded by the actual joint jet of
the total order. This is an analytic estimate, not an additional hypothesis. -/
theorem norm_iteratedFDeriv_snd_fst_le {f : X × Y → F}
    (hf : ContDiff ℝ ∞ f) (n k : ℕ) (x : X) (y : Y) :
    ‖iteratedFDeriv ℝ k (fun η => iteratedFDeriv ℝ n (fun z => f (z, η)) x) y‖ ≤
      ‖iteratedFDeriv ℝ (n + k) f (x, y)‖ := by
  let R := ContinuousMultilinearMap.compContinuousLinearMapL
    (G := F) (fun _ : Fin n => ContinuousLinearMap.inl ℝ X Y)
  have hR : ‖R‖ ≤ 1 :=
    (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le F _).trans
      (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ X Y))
  have hjet : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right
    (by exact_mod_cast (le_top : (⊤ : ℕ∞) + n ≤ ⊤))
  have hs : ContDiff ℝ ∞ (fun η => iteratedFDeriv ℝ n f (x, η)) :=
    hjet.comp (contDiff_const.prodMk contDiff_id)
  have heq : (fun η => iteratedFDeriv ℝ n (fun z => f (z, η)) x) =
      R ∘ (fun η => iteratedFDeriv ℝ n f (x, η)) := by
    funext η
    exact iteratedFDeriv_slice_fst hf n x η
  rw [heq]
  calc
    _ ≤ ‖R‖ * ‖iteratedFDeriv ℝ k (fun η => iteratedFDeriv ℝ n f (x, η)) y‖ :=
      R.norm_iteratedFDeriv_comp_left hs.contDiffAt
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    _ ≤ ‖iteratedFDeriv ℝ k (fun η => iteratedFDeriv ℝ n f (x, η)) y‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hR
    _ ≤ ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ n f) (x, y)‖ :=
      norm_iteratedFDeriv_slice_snd_le hjet k x y
    _ = _ := norm_iteratedFDeriv_iteratedFDeriv f n k (x, y)

end Barron.Differential

end
