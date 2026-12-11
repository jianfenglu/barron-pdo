module

public import Barron.Analysis.TaylorRemainder

/-!
# Continuity of the finite Taylor polynomial and remainder

The literal coordinate derivatives consume their exact finite regularity
budget. The full Taylor polynomial and remainder are jointly continuous
under the same C^N hypothesis as the remainder estimate.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def taylorCoordinateWord (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun j => List.replicate (α j) j)

private theorem length_taylorCoordinateWord (α : Fin d → ℕ) :
    (taylorCoordinateWord α).length = multiindexOrder α := by
  simp only [taylorCoordinateWord, List.length_flatMap, List.length_replicate,
    ← Fin.sum_univ_def, multiindexOrder]

private theorem taylorCoordinateWord_apply (α : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    (((taylorCoordinateWord α).map (coordinatePartial (F := F))).prod) f =
      multiindexPartial α f := by
  have hprod (l : List (Fin d)) :
      (((l.flatMap (fun j => List.replicate (α j) j)).map
        (coordinatePartial (F := F))).prod) =
      (l.map (fun j => coordinatePartial (F := F) j ^ α j)).prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  unfold taylorCoordinateWord multiindexPartial
  rw [hprod]

/-- Taking the literal multiindex partial consumes exactly its total order. -/
theorem contDiff_multiindexPartial_of_order_add (α : Fin d → ℕ) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ (multiindexOrder α + n : ℕ) f) :
    ContDiff ℝ n (multiindexPartial α f) := by
  have hword : ContDiff ℝ ((taylorCoordinateWord α).length + n : ℕ) f := by
    simpa only [length_taylorCoordinateWord] using hf
  simpa only [taylorCoordinateWord_apply] using
    contDiff_coordinatePartial_word_of_add (taylorCoordinateWord α) n hword

/-- Every partial through the finite regularity budget is continuous. -/
theorem continuous_multiindexPartial_of_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ N f)
    (α : Fin d → ℕ) (hα : multiindexOrder α ≤ N) :
    Continuous (multiindexPartial α f) := by
  have hregular : ContDiff ℝ (multiindexOrder α : ℕ) f :=
    hf.of_le (by exact_mod_cast hα)
  have hzero : ContDiff ℝ (0 : ℕ) (multiindexPartial α f) :=
    contDiff_multiindexPartial_of_order_add α 0
      (by simpa only [Nat.add_zero] using hregular)
  exact hzero.continuous

end Barron.Differential

namespace Barron

open Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual factorial-scaled monomial coefficient is continuous. -/
theorem continuous_taylorMultiindexCoefficient (α : Fin d → ℕ) :
    Continuous (taylorMultiindexCoefficient α) := by
  have hcoordinate (j : Fin d) :
      Continuous (fun θ : EuclideanSpace ℝ (Fin d) => θ j) := by
    have hinner : Continuous (fun θ : EuclideanSpace ℝ (Fin d) =>
        inner ℝ θ (EuclideanSpace.basisFun (Fin d) ℝ j)) :=
      continuous_inner.comp (continuous_id.prodMk continuous_const)
    simpa only [EuclideanSpace.inner_basisFun_real] using hinner
  unfold taylorMultiindexCoefficient
  exact (continuous_finset_prod _ fun j _ => (hcoordinate j).pow (α j)).div_const _

/-- The full finite Taylor polynomial is jointly continuous under the source budget. -/
theorem continuous_taylorPolynomial_joint {N : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ N A) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      taylorPolynomial N A z.1 z.2) := by
  unfold taylorPolynomial
  apply continuous_finset_sum
  intro n hn
  apply continuous_finset_sum
  intro α hα
  have horder : multiindexOrder α ≤ N :=
    ((mem_taylorPolynomial_degree α n).mp hα).le.trans
      (Nat.le_of_lt (Finset.mem_range.mp hn))
  exact ((continuous_taylorMultiindexCoefficient α).comp continuous_snd).smul
    ((continuous_multiindexPartial_of_le hA α horder).comp continuous_fst)

/-- The genuine finite Taylor remainder is jointly continuous. -/
theorem continuous_taylorRemainder_joint {N : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ N A) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      taylorRemainder N A z.1 z.2) := by
  exact (hA.continuous.comp (continuous_fst.add continuous_snd)).sub
    (continuous_taylorPolynomial_joint hA)

/-- Parameter continuity at a fixed displacement retains exactly finite C^N. -/
theorem continuous_taylorRemainder_parameter {N : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ N A)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun ξ => taylorRemainder N A ξ θ) := by
  exact (continuous_taylorRemainder_joint hA).comp
    (continuous_id.prodMk continuous_const)

/-- At a fixed base point, displacement continuity requires only continuity of A. -/
theorem continuous_taylorRemainder_displacement (N : ℕ)
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : Continuous A)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun θ => taylorRemainder N A ξ θ) := by
  have hpoly : Continuous (fun θ => taylorPolynomial N A ξ θ) := by
    unfold taylorPolynomial
    exact continuous_finset_sum _ fun n _ =>
      continuous_finset_sum _ fun α _ =>
        (continuous_taylorMultiindexCoefficient α).smul continuous_const
  exact (hA.comp (continuous_const.add continuous_id)).sub hpoly

end Barron

end
