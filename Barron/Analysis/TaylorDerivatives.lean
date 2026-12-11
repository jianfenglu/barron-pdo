module

public import Barron.Analysis.TaylorRemainder
public import Barron.Analysis.MultiindexComposition
public import Barron.Analysis.MultiindexFiniteSum
public import Barron.Analysis.MultiindexTranslation
public import Barron.Analysis.MixedPartial

/-!
# Actual derivatives of the literal Taylor remainder

On a smooth symbol, the native multiindex derivatives in the base point
and in an auxiliary Euclidean parameter commute with the complete finite
Taylor remainder. Every term of the finite sum is retained. These smooth
commutation identities serve the classical symbol estimates; the original
finite C^N estimate and integral identity keep their weaker hypotheses.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Scalar postcomposition is the genuine continuous linear action. -/
theorem multiindexPartial_const_smul (α : Fin d → ℕ) (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    multiindexPartial α (fun x => c • f x) =
      fun x => c • multiindexPartial α f x :=
  multiindexPartial_clm (c • ContinuousLinearMap.id ℝ F) α hf

/-- Subtraction commutes with the actual derivatives on the smooth domain. -/
theorem multiindexPartial_sub_functions (α : Fin d → ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    multiindexPartial α (fun x => f x - g x) =
      fun x => multiindexPartial α f x - multiindexPartial α g x := by
  have hp := hf.prodMk hg
  have hfst := multiindexPartial_clm (ContinuousLinearMap.fst ℝ F F) α hp
  have hsnd := multiindexPartial_clm (ContinuousLinearMap.snd ℝ F F) α hp
  have h := multiindexPartial_clm
    (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F) α hp
  change multiindexPartial α f =
    fun x => (multiindexPartial α (fun y => (f y, g y)) x).1 at hfst
  change multiindexPartial α g =
    fun x => (multiindexPartial α (fun y => (f y, g y)) x).2 at hsnd
  change multiindexPartial α (fun x => f x - g x) =
    fun x => (multiindexPartial α (fun y => (f y, g y)) x).1 -
      (multiindexPartial α (fun y => (f y, g y)) x).2 at h
  exact h.trans (funext fun x => congrArg₂ (· - ·)
    (congrFun hfst x).symm (congrFun hsnd x).symm)

end Barron.Differential

namespace Barron

open Differential

variable {d e N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- With displacement fixed, the full finite polynomial is smooth in its
base point whenever the original function is smooth. -/
theorem contDiff_taylorPolynomial_base
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ ∞ A)
    (N : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun ξ => taylorPolynomial N A ξ θ) := by
  simp_rw [taylorPolynomial_eq_sum_taylorIndexSet]
  exact ContDiff.sum fun α _ =>
    contDiff_const.smul (contDiff_multiindexPartial α hA)

/-- Every native base derivative commutes with the complete finite
polynomial, with the same coefficients and all the original indices. -/
theorem multiindexPartial_taylorPolynomial_base
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ ∞ A)
    (N : ℕ) (β : Fin d → ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    multiindexPartial β (fun ξ => taylorPolynomial N A ξ θ) =
      fun ξ => taylorPolynomial N (multiindexPartial β A) ξ θ := by
  simp_rw [taylorPolynomial_eq_sum_taylorIndexSet]
  rw [multiindexPartial_finset_sum (taylorIndexSet d N)
    (fun α ξ => taylorMultiindexCoefficient α θ • multiindexPartial α A ξ)
    (fun α _ => contDiff_const.smul (contDiff_multiindexPartial α hA)) β]
  funext ξ
  apply Finset.sum_congr rfl
  intro α _
  rw [multiindexPartial_const_smul β _ (contDiff_multiindexPartial α hA),
    multiindexPartial_comm β α hA]

/-- Base differentiation of the actual remainder is exactly the actual
remainder of the derivative; no remainder estimate is an input. -/
theorem multiindexPartial_taylorRemainder_base
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ ∞ A)
    (N : ℕ) (β : Fin d → ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    multiindexPartial β (fun ξ => taylorRemainder N A ξ θ) =
      fun ξ => taylorRemainder N (multiindexPartial β A) ξ θ := by
  have hshift : ContDiff ℝ ∞ (fun ξ => A (ξ + θ)) :=
    hA.comp (contDiff_id.add contDiff_const)
  unfold taylorRemainder
  rw [multiindexPartial_sub_functions β hshift (contDiff_taylorPolynomial_base hA N θ),
    multiindexPartial_comp_add_right,
    multiindexPartial_taylorPolynomial_base hA N β θ]

/-- Differentiating an auxiliary Euclidean parameter commutes with the
full polynomial, by actual cross-variable derivative commutation. -/
theorem multiindexPartial_taylorPolynomial_parameter
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (N : ℕ) (α : Fin d → ℕ) (ξ θ : EuclideanSpace ℝ (Fin e)) :
    multiindexPartial α (fun x => taylorPolynomial N (a x) ξ θ) =
      fun x => taylorPolynomial N
        (fun η => multiindexPartial α (fun y => a y η) x) ξ θ := by
  simp_rw [taylorPolynomial_eq_sum_taylorIndexSet]
  have hs (γ : Fin e → ℕ) :
      ContDiff ℝ ∞ (fun x => multiindexPartial γ (a x) ξ) :=
    (contDiff_multiindexPartial_snd γ ha).comp (contDiff_id.prodMk contDiff_const)
  rw [multiindexPartial_finset_sum (taylorIndexSet e N)
    (fun γ x => taylorMultiindexCoefficient γ θ • multiindexPartial γ (a x) ξ)
    (fun γ _ => contDiff_const.smul (hs γ)) α]
  funext x
  apply Finset.sum_congr rfl
  intro γ _
  rw [multiindexPartial_const_smul α _ (hs γ)]
  exact congrArg (fun v : F => taylorMultiindexCoefficient γ θ • v)
    (multiindexPartial_fst_snd_comm ha α γ x ξ)

/-- The actual full remainder also commutes with parameter derivatives.
The two Euclidean dimensions are independent and may be zero. -/
theorem multiindexPartial_taylorRemainder_parameter
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (N : ℕ) (α : Fin d → ℕ) (ξ θ : EuclideanSpace ℝ (Fin e)) :
    multiindexPartial α (fun x => taylorRemainder N (a x) ξ θ) =
      fun x => taylorRemainder N
        (fun η => multiindexPartial α (fun y => a y η) x) ξ θ := by
  have hpoly : ContDiff ℝ ∞ (fun x => taylorPolynomial N (a x) ξ θ) := by
    simp_rw [taylorPolynomial_eq_sum_taylorIndexSet]
    exact ContDiff.sum fun γ _ => contDiff_const.smul
      ((contDiff_multiindexPartial_snd γ ha).comp (contDiff_id.prodMk contDiff_const))
  have hslice : ContDiff ℝ ∞ (fun x => a x (ξ + θ)) :=
    ha.comp (contDiff_id.prodMk contDiff_const)
  unfold taylorRemainder
  rw [multiindexPartial_sub_functions α hslice hpoly,
    multiindexPartial_taylorPolynomial_parameter ha N α ξ θ]

end Barron

end
