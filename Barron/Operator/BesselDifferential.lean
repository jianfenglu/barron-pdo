module

public import Barron.Operator.ClassicalFrequencyComposition
public import Barron.Symbol.BesselPolynomial
public import Barron.Analysis.BoundedContinuousDerivative

/-!
# Even integer Bessel operators on actual bounded smooth inputs

The genuine full-distribution Bessel PDO is identified with the finite sum
of normalized derivatives of its literal polynomial. Bounded continuous
ordinary derivative representatives then give an actual bounded continuous
output, with a finite derivative seminorm bound. There is no extra premise
that a Bessel transform is already a bounded function.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction ContDiff

namespace Barron.Operator

open Differential Symbol

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

private theorem sum_list_get {I A : Type*} [AddCommMonoid A]
    (l : List I) (f : I → A) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← Fin.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- `J^(2K)` is the actual finite differential polynomial on the full `S′`
carrier. Multiplicities in the list are the exact polynomial coefficients. -/
theorem classicalQuantizationDistributionCLM_weight_even (K : ℕ) :
    classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (2 * (K : ℝ))) =
      ((besselDerivativeIndices d K).map multiindexDerivCLM).sum := by
  classical
  let l := besselDerivativeIndices d K
  let a (i : Fin l.length) (_ : EuclideanSpace ℝ (Fin d))
      (ξ : EuclideanSpace ℝ (Fin d)) := monomial (l.get i) ξ
  let orders (i : Fin l.length) : ℝ := multiindexOrder (l.get i)
  have ha (i : Fin l.length) : IsClassicalSymbol (orders i) (a i) :=
    (isFourierRadonSymbol_frequency_monomial (ρ := 0) (by rfl) (l.get i)).1
  have ho (i : Fin l.length) : orders i ≤ 2 * (K : ℝ) := by
    have h := besselDerivativeIndices_order K (l.get i) (List.get_mem l i)
    change (multiindexOrder (l.get i) : ℝ) ≤ 2 * (K : ℝ)
    exact_mod_cast h
  let hsum := IsClassicalSymbol.sum_mono Finset.univ orders a
    (fun i _ => ha i) (fun i _ => ho i)
  have heq : (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => (weight (2 * (K : ℝ)) ξ : ℂ)) =
      (fun x ξ => ∑ i ∈ Finset.univ, a i x ξ) := by
    funext x ξ
    change (weight (2 * (K : ℝ)) ξ : ℂ) = ∑ i : Fin l.length, monomial (l.get i) ξ
    rw [sum_list_get l (fun α => monomial α ξ)]
    exact weight_even_eq_sum_monomial K ξ
  calc
    classicalQuantizationDistributionCLM (isClassicalSymbol_weight (2 * (K : ℝ))) =
        classicalQuantizationDistributionCLM hsum :=
      classicalQuantizationDistributionCLM_congr_symbol _ _ heq
    _ = ∑ i ∈ Finset.univ, classicalQuantizationDistributionCLM (ha i) :=
      classicalQuantizationDistributionCLM_sum_mono Finset.univ orders a ha ho
    _ = ((besselDerivativeIndices d K).map multiindexDerivCLM).sum := by
      change (∑ i : Fin l.length,
        classicalQuantizationDistributionCLM
          (isFourierRadonSymbol_frequency_monomial (ρ := 0) (by rfl) (l.get i)).1) = _
      simp only [classicalQuantizationDistributionCLM_frequency_monomial]
      exact sum_list_get l multiindexDerivCLM

end Barron.Operator

namespace Barron.BoundedContinuousFunction

open Differential

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

theorem toTemperedDistribution_zero :
    toTemperedDistribution volume (0 : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) = 0 := by
  ext1 φ
  rw [toTemperedDistribution_apply]
  change (∫ x : EuclideanSpace ℝ (Fin d), φ x * 0) = 0
  simp only [mul_zero, integral_zero]

theorem toTemperedDistribution_add (f g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    toTemperedDistribution volume (f + g) =
      toTemperedDistribution volume f + toTemperedDistribution volume g := by
  ext1 φ
  simp only [toTemperedDistribution_apply, _root_.BoundedContinuousFunction.add_apply,
    mul_add, UniformConvergenceCLM.add_apply]
  exact integral_add (integrable_schwartz_mul volume f φ)
    (integrable_schwartz_mul volume g φ)

/-- The actual finite ordinary-derivative formula, including all signs and
multiplicities, as a bounded continuous function. -/
def besselDifferentialBCF (K : ℕ)
    (F : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  ((besselDerivativeIndices d K).map
    (fun α => (-Complex.I) ^ multiindexOrder α • F α)).sum

omit [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] in
/-- Its norm is bounded by a finite sum of actual ordinary derivative norms;
every index in this sum has order at most `2K`. -/
theorem norm_besselDifferentialBCF_le (K : ℕ)
    (F : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    ‖besselDifferentialBCF K F‖ ≤
      ((besselDerivativeIndices d K).map (fun α => ‖F α‖)).sum := by
  have h : ∀ l : List (Fin d → ℕ),
      ‖(l.map (fun α => (-Complex.I) ^ multiindexOrder α • F α)).sum‖ ≤
        (l.map (fun α => ‖F α‖)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons α l ih =>
      simp only [List.map_cons, List.sum_cons]
      apply (norm_add_le _ _).trans
      apply add_le_add _ ih
      simp only [norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, le_refl]
  exact h (besselDerivativeIndices d K)

/-- A smooth function whose ordinary derivatives have actual bounded
representatives has exactly this bounded representative of its Bessel PDO.
No Fourier-transform convention or complex conjugation is changed. -/
theorem besselDifferentialBCF_toTemperedDistribution
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f)
    (F : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) →ᵇ ℂ)
    (hF : ∀ α, (F α : EuclideanSpace ℝ (Fin d) → ℂ) = multiindexPartial α f)
    (K : ℕ) :
    toTemperedDistribution volume (besselDifferentialBCF K F) =
      Operator.classicalQuantizationDistributionCLM
        (Symbol.isClassicalSymbol_weight (2 * (K : ℝ)))
        (toTemperedDistribution volume (F 0)) := by
  rw [Operator.classicalQuantizationDistributionCLM_weight_even]
  have h : ∀ l : List (Fin d → ℕ),
      toTemperedDistribution volume
          ((l.map (fun α => (-Complex.I) ^ multiindexOrder α • F α)).sum) =
        (l.map multiindexDerivCLM).sum (toTemperedDistribution volume (F 0)) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, toTemperedDistribution_zero,
        ContinuousLinearMap.zero_apply]
    | cons α l ih =>
      simp only [List.map_cons, List.sum_cons, toTemperedDistribution_add,
        toTemperedDistribution_smul, ContinuousLinearMap.add_apply, ih,
        multiindexDerivCLM_toTemperedDistribution hf F hF α]
  exact h (besselDerivativeIndices d K)

end Barron.BoundedContinuousFunction

end
