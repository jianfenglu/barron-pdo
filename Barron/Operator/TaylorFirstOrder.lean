module

public import Barron.Symbol.TaylorFirstOrder
public import Barron.Operator.ClassicalPolynomial
public import Barron.Operator.TaylorComposition

/-!
# The actual first composition defect

The exact N=1 scalar polynomial is the pointwise product. The existing full
Taylor identity therefore gives a continuous one-order gain for the actual
composition defect on its complete native Fourier–Radon input domain.
This is an analytic dependency of the parametrix, not a completed parametrix.
-/

@[expose] public noncomputable section

namespace Barron.Operator

open Symbol FourierRadon

variable {d : ℕ} {m n ρ t : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Actual full-distribution quantization of the N=1 polynomial. -/
@[simp]
theorem classicalQuantizationDistributionCLM_taylorPolynomial_one
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) :
    classicalQuantizationDistributionCLM (ha.taylorSymbolPolynomial hb 1) =
      classicalQuantizationDistributionCLM (ha.mul hb) :=
  classicalQuantizationDistributionCLM_congr_symbol _ _ (taylorSymbolPolynomial_one a b)

/-- The genuine first-order composition defect is bounded from the improved
input order, with the printed closed moment window and no assumed remainder. -/
theorem exists_classicalComposition_firstOrderDefect
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (hρ : taylorMomentExponent 1 m ≤ ρ)
    (ht : |t| ≤ ρ - taylorMomentExponent 1 m) :
    ∃ R : FourierRadon (t + (m + n - 1)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
        FourierRadon t (EuclideanSpace ℝ (Fin d)),
      ∀ u, classicalQuantizationDistributionCLM ha.1
          (classicalQuantizationDistributionCLM hb.1 u.toDistribution) -
        classicalQuantizationDistributionCLM (ha.1.mul hb.1) u.toDistribution =
          (R u).toDistribution := by
  have h := exists_classicalComposition_taylorRemainderOperator ha hb 1 hρ t ht
  have horder : t + (m + n - (1 : ℕ)) = t + (m + n - 1) := by norm_num
  rw [horder] at h
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun u => ?_⟩
  rw [hR, classicalQuantizationDistributionCLM_taylorPolynomial_one ha.1 hb.1]
  exact add_sub_cancel_left _ _

end Barron.Operator

end
