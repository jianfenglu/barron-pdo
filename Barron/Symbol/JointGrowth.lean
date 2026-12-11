module

public import Barron.Analysis.MixedPartial
public import Barron.Symbol.SpatialDerivatives
public import Barron.Symbol.FrequencyDerivatives
public import Barron.Symbol.Elementary
import Mathlib.Tactic.Linarith

/-!
Actual product-coordinate expansion controls the joint native Fréchet jets
of a classical symbol. The proof keeps the product norm already used by
Mathlib and differentiates literal coordinate words. It does not assume a
bound on the joint native derivative as an extra symbol condition.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d e n : ℕ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coordinate vectors for the actual product normed space. -/
def productCoordinateBasis : Fin d ⊕ Fin e →
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)
  | .inl j => (EuclideanSpace.basisFun (Fin d) ℝ j, 0)
  | .inr j => (0, EuclideanSpace.basisFun (Fin e) ℝ j)

/-- The corresponding real coordinate functional. -/
def productCoordinate (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) :
    Fin d ⊕ Fin e → ℝ := Sum.elim (fun j => v.1 j) (fun j => v.2 j)

theorem sum_productCoordinate (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) :
    (∑ j : Fin d ⊕ Fin e, productCoordinate v j • productCoordinateBasis j) = v := by
  apply Prod.ext
  · simpa [productCoordinate, productCoordinateBasis, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v.1
  · simpa [productCoordinate, productCoordinateBasis, Fintype.sum_sum_type, Prod.fst_sum, Prod.snd_sum] using
      (EuclideanSpace.basisFun (Fin e) ℝ).sum_repr v.2

theorem norm_productCoordinate_le (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e))
    (j : Fin d ⊕ Fin e) : ‖productCoordinate v j‖ ≤ ‖v‖ := by
  cases j with
  | inl j => exact (PiLp.norm_apply_le v.1 j).trans (norm_fst_le v)
  | inr j => exact (PiLp.norm_apply_le v.2 j).trans (norm_snd_le v)

/-- Actual multilinear operator norms are controlled by finitely many
product-coordinate evaluations, including empty dimensions and zero order. -/
theorem norm_multilinear_le_sum_productCoordinateBasis
    (L : ContinuousMultilinearMap ℝ
      (fun _ : Fin n => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin e)) F) :
    ‖L‖ ≤ ∑ p : Fin n → Fin d ⊕ Fin e, ‖L (fun i => productCoordinateBasis (p i))‖ := by
  classical
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hv : L v = ∑ p : Fin n → Fin d ⊕ Fin e,
      (∏ i, productCoordinate (v i) (p i)) • L (fun i => productCoordinateBasis (p i)) := by
    calc
      L v = L (fun i => ∑ j : Fin d ⊕ Fin e,
          productCoordinate (v i) j • productCoordinateBasis j) := by
        congr 1
        funext i
        exact (sum_productCoordinate (v i)).symm
      _ = ∑ p : Fin n → Fin d ⊕ Fin e,
          L (fun i => productCoordinate (v i) (p i) • productCoordinateBasis (p i)) :=
        L.map_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        exact L.map_smul_univ (fun i => productCoordinate (v i) (p i))
          (fun i => productCoordinateBasis (p i))
  calc
    ‖L v‖ = ‖∑ p : Fin n → Fin d ⊕ Fin e,
        (∏ i, productCoordinate (v i) (p i)) • L (fun i => productCoordinateBasis (p i))‖ :=
      congrArg norm hv
    _ ≤ ∑ p : Fin n → Fin d ⊕ Fin e,
        ‖(∏ i, productCoordinate (v i) (p i)) • L (fun i => productCoordinateBasis (p i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p : Fin n → Fin d ⊕ Fin e,
        ‖L (fun i => productCoordinateBasis (p i))‖ * ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_smul, norm_prod, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => norm_productCoordinate_le (v i) (p i))) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- Literal coordinate differentiation in either product factor. -/
def productCoordinatePartial : Fin d ⊕ Fin e → Function.End
    (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F)
  | .inl j => fun f x y => coordinatePartial j (fun z => f z y) x
  | .inr j => fun f x y => coordinatePartial j (f x) y

theorem contDiff_productCoordinatePartial
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (j : Fin d ⊕ Fin e) :
    ContDiff ℝ ∞ (Function.uncurry (productCoordinatePartial j f)) := by
  cases j with
  | inl j => exact contDiff_coordinatePartial_fst j hf
  | inr j => exact contDiff_coordinatePartial_snd j hf

theorem productCoordinatePartial_eq_fderiv
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : Differentiable ℝ (Function.uncurry f)) (j : Fin d ⊕ Fin e)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin e)) :
    productCoordinatePartial j f x y =
      fderiv ℝ (Function.uncurry f) (x, y) (productCoordinateBasis j) := by
  cases j with
  | inl j => exact fderiv_slice_fst_apply hf x y _
  | inr j => exact fderiv_slice_snd_apply hf x y _

theorem contDiff_productCoordinatePartial_word (l : List (Fin d ⊕ Fin e))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (Function.uncurry (((l.map (productCoordinatePartial (F := F))).prod) f)) := by
  induction l with
  | nil => exact hf
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact contDiff_productCoordinatePartial ih j

/-- Native joint derivatives on actual coordinate vectors are the literal
ordered product-coordinate derivative word. -/
theorem iteratedFDeriv_productCoordinateBasis_eq_word
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin e) → F}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (p : Fin n → Fin d ⊕ Fin e)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin e)) :
    iteratedFDeriv ℝ n (Function.uncurry f) (x, y)
        (fun i => productCoordinateBasis (p i)) =
      (((List.ofFn p).map (productCoordinatePartial (F := F))).prod) f x y := by
  induction n generalizing x y with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, List.ofFn_zero, List.map_nil, List.prod_nil]
    rfl
  | succ n ih =>
    have hdf : Differentiable ℝ (iteratedFDeriv ℝ n (Function.uncurry f)) :=
      hf.differentiable_iteratedFDeriv (mod_cast ENat.coe_lt_top n)
    let l := List.ofFn (fun i => p i.succ)
    have hword : (fun z => iteratedFDeriv ℝ n (Function.uncurry f) z
        (fun i => productCoordinateBasis (p i.succ))) =
      Function.uncurry (((l.map (productCoordinatePartial (F := F))).prod) f) := by
      funext z
      exact ih (fun i => p i.succ) z.1 z.2
    rw [iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply (hdf (x, y))]
    change fderiv ℝ (fun z => iteratedFDeriv ℝ n (Function.uncurry f) z
      (fun i => productCoordinateBasis (p i.succ))) (x, y) (productCoordinateBasis (p 0)) = _
    rw [hword, List.ofFn_succ, List.map_cons, List.prod_cons]
    exact (productCoordinatePartial_eq_fderiv
      ((contDiff_productCoordinatePartial_word l hf).differentiable (by simp)) (p 0) x y).symm

end Barron.Differential

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- For joint-growth bounds, dropping extra frequency decay retains the
original classical order after either actual coordinate derivative. -/
theorem IsClassicalSymbol.productCoordinatePartial
    (ha : IsClassicalSymbol m a) (j : Fin d ⊕ Fin d) :
    IsClassicalSymbol m (Differential.productCoordinatePartial j a) := by
  cases j with
  | inl j =>
    simpa only [Differential.productCoordinatePartial, multiindexPartial_single_one] using
      ha.multiindexPartial_spatial (Pi.single j 1)
  | inr j =>
    have h := ha.multiindexPartial_frequency (Pi.single j 1)
    apply (show IsClassicalSymbol (m - 1) (Differential.productCoordinatePartial (.inr j) a) from ?_).mono
      (by linarith)
    simpa [Differential.productCoordinatePartial, multiindexPartial_single_one] using h

/-- Every finite native coordinate word is still an actual classical symbol
at the original order, with its derivative estimates proved by source closure. -/
theorem IsClassicalSymbol.productCoordinatePartial_word
    (ha : IsClassicalSymbol m a) (l : List (Fin d ⊕ Fin d)) :
    IsClassicalSymbol m (((l.map (Differential.productCoordinatePartial (F := ℂ))).prod) a) := by
  induction l with
  | nil => exact ha
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ih.productCoordinatePartial j

/-- Actual joint native Fréchet derivatives have an order-m estimate uniform
in both variables. No joint derivative estimate is added as a hypothesis. -/
theorem IsClassicalSymbol.exists_iteratedFDeriv_joint_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖iteratedFDeriv ℝ n (Function.uncurry a) (x, ξ)‖ ≤ C * weight m ξ := by
  classical
  have hb (p : Fin n → Fin d ⊕ Fin d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖(((List.ofFn p).map (Differential.productCoordinatePartial (F := ℂ))).prod) a x ξ‖ ≤
        C * weight m ξ := (ha.productCoordinatePartial_word (List.ofFn p)).exists_bound
  choose C hC hbound using hb
  refine ⟨∑ p : Fin n → Fin d ⊕ Fin d, C p,
    Finset.sum_nonneg (fun p _ => hC p), fun x ξ => ?_⟩
  calc
    _ ≤ ∑ p : Fin n → Fin d ⊕ Fin d,
        ‖iteratedFDeriv ℝ n (Function.uncurry a) (x, ξ)
          (fun i => productCoordinateBasis (p i))‖ :=
      norm_multilinear_le_sum_productCoordinateBasis _
    _ = ∑ p : Fin n → Fin d ⊕ Fin d,
        ‖(((List.ofFn p).map (Differential.productCoordinatePartial (F := ℂ))).prod) a x ξ‖ := by
      simp only [iteratedFDeriv_productCoordinateBasis_eq_word ha.1]
    _ ≤ ∑ p : Fin n → Fin d ⊕ Fin d, C p * weight m ξ :=
      Finset.sum_le_sum fun p _ => hbound p x ξ
    _ = _ := by rw [Finset.sum_mul]

end Barron.Symbol

end
