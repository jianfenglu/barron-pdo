module

public import Barron.Operator.BesselMapping
public import Barron.Operator.ClassicalIdentity

/-!+# Literal full-distribution Bessel normalization

The actual classical Bessel PDOs compose by addition of their real orders
and have the printed negative-order inverses. The normalized source symbol
therefore satisfies both identities P=LΛ^{-m} and L=PΛ^m on the full native
distribution carrier, before any Fourier–Radon restriction is imposed.
-/

@[expose] public noncomputable section

open scoped SchwartzMap

namespace Barron.Operator

open Symbol

variable {d : ℕ}

/-- Real orders add in the genuine full-distribution Bessel calculus. -/
theorem classicalQuantizationDistributionCLM_weight_add (r t : ℝ) :
    classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (r + t)) =
      (classicalQuantizationDistributionCLM (isClassicalSymbol_weight r)).comp
        (classicalQuantizationDistributionCLM (isClassicalSymbol_weight t)) := by
  have hprod := (isClassicalSymbol_weight (d := d) r).mul (isClassicalSymbol_weight t)
  have heq := classicalQuantizationDistributionCLM_congr_symbol
    (isClassicalSymbol_weight (d := d) (r + t)) hprod
    (by funext x ξ; simp only [weight_add, Complex.ofReal_mul])
  exact heq.trans (classicalQuantizationDistributionCLM_frequency_right_comp
    (isClassicalSymbol_weight r) (isClassicalSymbol_weight t) hprod)

@[simp]
theorem classicalQuantizationDistributionCLM_weight_zero :
    classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) 0) =
      ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := by
  exact (classicalQuantizationDistributionCLM_congr_symbol
    (isClassicalSymbol_weight (d := d) 0) (isClassicalSymbol_constant 1)
    (by funext x ξ; simp only [weight_zero_order, Complex.ofReal_one])).trans
      classicalQuantizationDistributionCLM_one

/-- The true inverse acts on every tempered distribution, with no Fourier
measure hypothesis on the input. -/
theorem classicalQuantizationDistributionCLM_weight_neg_comp (m : ℝ) :
    (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) (-m))).comp
        (classicalQuantizationDistributionCLM (isClassicalSymbol_weight m)) =
      ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := by
  rw [← classicalQuantizationDistributionCLM_weight_add, neg_add_cancel,
    classicalQuantizationDistributionCLM_weight_zero]

theorem classicalQuantizationDistributionCLM_weight_comp_neg (m : ℝ) :
    (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) m)).comp
        (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (-m))) =
      ContinuousLinearMap.id ℂ 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) := by
  rw [← classicalQuantizationDistributionCLM_weight_add, add_neg_cancel,
    classicalQuantizationDistributionCLM_weight_zero]

variable {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual source normalization is right composition with Λ^{-m}. -/
theorem classicalQuantizationDistributionCLM_normalize
    (ha : IsFourierRadonSymbol m ρ a) :
    classicalQuantizationDistributionCLM ha.normalize.1 =
      (classicalQuantizationDistributionCLM ha.1).comp
        (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (-m))) := by
  have hp := ha.1.mul (isClassicalSymbol_weight (-m))
  exact (classicalQuantizationDistributionCLM_congr_symbol ha.normalize.1 hp
    (by funext x ξ; exact mul_comm _ _)).trans
      (classicalQuantizationDistributionCLM_frequency_right_comp ha.1
        (isClassicalSymbol_weight (-m)) hp)

/-- The second literal identity in (3.13), valid globally on S′. -/
theorem classicalQuantizationDistributionCLM_normalization_factorization
    (ha : IsFourierRadonSymbol m ρ a) :
    classicalQuantizationDistributionCLM ha.1 =
      (classicalQuantizationDistributionCLM ha.normalize.1).comp
        (classicalQuantizationDistributionCLM (isClassicalSymbol_weight m)) := by
  symm
  rw [classicalQuantizationDistributionCLM_normalize ha,
    ContinuousLinearMap.comp_assoc, classicalQuantizationDistributionCLM_weight_neg_comp]
  exact ContinuousLinearMap.comp_id _

end Barron.Operator

end
