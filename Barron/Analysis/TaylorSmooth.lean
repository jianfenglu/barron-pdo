module

public import Barron.Analysis.TaylorDerivatives

/-!
# Joint smoothness of the literal full Taylor remainder

These lemmas serve the classical oscillatory amplitudes, where the original
function is genuinely smooth. The remainder depends smoothly on its auxiliary
parameter, base point, and displacement together. This does not strengthen
the independent finite C^N hypotheses of Lemma 3.4, and does not claim norm
smoothness after integration at one fixed remaining Fourier moment.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron

open Differential

variable {d e : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual real coefficient θ^α/α! is smooth at every displacement,
including zero, for every multiindex and dimension. -/
theorem contDiff_taylorMultiindexCoefficient (α : Fin d → ℕ) :
    ContDiff ℝ ∞ (taylorMultiindexCoefficient α) := by
  have hcoordinate (j : Fin d) :
      ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin d) => θ j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
  unfold taylorMultiindexCoefficient
  exact (contDiff_prod fun j _ => (hcoordinate j).pow (α j)).div_const _

/-- The complete polynomial is jointly smooth in both base and displacement. -/
theorem contDiff_taylorPolynomial_joint
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ ∞ A) (N : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      taylorPolynomial N A p.1 p.2) := by
  simp_rw [taylorPolynomial_eq_sum_taylorIndexSet]
  exact ContDiff.sum fun α _ =>
    ((contDiff_taylorMultiindexCoefficient α).comp contDiff_snd).smul
      ((contDiff_multiindexPartial α hA).comp contDiff_fst)

/-- The literal remainder is jointly smooth when the original function is. -/
theorem contDiff_taylorRemainder_joint
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ ∞ A) (N : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      taylorRemainder N A p.1 p.2) :=
  (hA.comp (contDiff_fst.add contDiff_snd)).sub (contDiff_taylorPolynomial_joint hA N)

/-- With an auxiliary parameter, all three genuine variables are jointly
smooth. The parameter and frequency dimensions are independent. -/
theorem contDiff_taylorPolynomial_joint_parameter
    {a : EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin d) → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (N : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin e) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      taylorPolynomial N (a p.1) p.2.1 p.2.2) := by
  simp_rw [taylorPolynomial_eq_sum_taylorIndexSet]
  exact ContDiff.sum fun α _ =>
    ((contDiff_taylorMultiindexCoefficient α).comp contDiff_snd.snd).smul
      ((contDiff_multiindexPartial_snd α ha).comp
        (contDiff_fst.prodMk contDiff_snd.fst))

/-- The actual parameter-dependent remainder, with no frozen-variable
smoothness substituted for joint smoothness. -/
theorem contDiff_taylorRemainder_joint_parameter
    {a : EuclideanSpace ℝ (Fin e) → EuclideanSpace ℝ (Fin d) → F}
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) (N : ℕ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin e) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =>
      taylorRemainder N (a p.1) p.2.1 p.2.2) :=
  (ha.comp (contDiff_fst.prodMk (contDiff_snd.fst.add contDiff_snd.snd))).sub
    (contDiff_taylorPolynomial_joint_parameter ha N)

end Barron

end
