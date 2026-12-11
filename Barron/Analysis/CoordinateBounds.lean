module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Operator norms from Euclidean coordinate values

Expanding every argument in the actual Euclidean orthonormal basis bounds
the operator norm of a real continuous linear or multilinear map by the
finite sum of the norms of its coordinate values. The target may be any
normed real vector space. No estimate is assumed as a premise.

The linear bound includes dimension zero. The multilinear bound also
includes zero arguments: the index set of coordinate choices then has one
element, so the estimate retains the actual constant value of a zero-linear
map. These bounds provide the finite-dimensional norm comparison needed to
pass from coordinate derivative estimates to native Fréchet derivative norms.
-/

@[expose] public noncomputable section

namespace Barron.Differential

variable {d n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual operator norm is at most the sum of its values on coordinate unit vectors. -/
theorem norm_clm_le_sum_basisFun (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) :
    ‖L‖ ≤ ∑ j : Fin d, ‖L (EuclideanSpace.basisFun (Fin d) ℝ j)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro x
  have hx : L x = ∑ j : Fin d, x j • L (EuclideanSpace.basisFun (Fin d) ℝ j) := by
    calc
      L x = L (∑ j : Fin d, x j • EuclideanSpace.basisFun (Fin d) ℝ j) := by
        apply congrArg L
        simpa only [EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖L x‖ = ‖∑ j : Fin d, x j • L (EuclideanSpace.basisFun (Fin d) ℝ j)‖ :=
      congrArg norm hx
    _ ≤ ∑ j : Fin d, ‖x j • L (EuclideanSpace.basisFun (Fin d) ℝ j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : Fin d, ‖L (EuclideanSpace.basisFun (Fin d) ℝ j)‖ * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖L (EuclideanSpace.basisFun (Fin d) ℝ j)‖) * ‖x‖ := by
      rw [Finset.sum_mul]

/-- Expanding all arguments gives the coordinate bound, including zero arguments and dimension zero. -/
theorem norm_multilinear_le_sum_basisFun
    (L : ContinuousMultilinearMap ℝ
      (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) F) :
    ‖L‖ ≤ ∑ p : Fin n → Fin d, ‖L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i))‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hv : L v = ∑ p : Fin n → Fin d,
      (∏ i, v i (p i)) • L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i)) := by
    calc
      L v = L (fun i => ∑ j : Fin d, v i j • EuclideanSpace.basisFun (Fin d) ℝ j) := by
        apply congrArg L
        funext i
        simpa only [EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v i)).symm
      _ = ∑ p : Fin n → Fin d,
          L (fun i => v i (p i) • EuclideanSpace.basisFun (Fin d) ℝ (p i)) :=
        L.map_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        exact L.map_smul_univ (fun i => v i (p i))
          (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i))
  calc
    ‖L v‖ = ‖∑ p : Fin n → Fin d,
        (∏ i, v i (p i)) • L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i))‖ :=
      congrArg norm hv
    _ ≤ ∑ p : Fin n → Fin d,
        ‖(∏ i, v i (p i)) • L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ p : Fin n → Fin d,
        ‖L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i))‖ * (∏ i, ‖v i‖) := by
      apply Finset.sum_le_sum
      intro p _
      rw [norm_smul, norm_prod, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun i _ => PiLp.norm_apply_le (v i) (p i)))
        (norm_nonneg _)
    _ = (∑ p : Fin n → Fin d,
        ‖L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i))‖) * (∏ i, ‖v i‖) := by
      rw [Finset.sum_mul]

end Barron.Differential

end
