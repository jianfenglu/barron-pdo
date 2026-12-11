module

public import Barron.Symbol.TaylorProduct

/-!
# The exact first Taylor symbol polynomial

The full source multiindex set at N = 1 consists of the zero index. The
coordinate factorial, ordinary frequency derivative and normalized spatial
derivative then give the literal pointwise product, in every dimension.
-/

@[expose] public noncomputable section

namespace Barron

@[simp]
theorem taylorIndexSet_one (d : ℕ) : taylorIndexSet d 1 = {0} := by
  simp only [taylorIndexSet, Finset.range_one, Finset.singleton_biUnion,
    Finset.piAntidiag_zero]

namespace Symbol

open Differential

/-- The N=1 polynomial in the actual composition expansion is exactly `a b`;
no constant, omitted factorial, or normalized derivative factor remains. -/
@[simp]
theorem taylorSymbolPolynomial_one {d : ℕ}
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    taylorSymbolPolynomial 1 a b = fun x ξ => a x ξ * b x ξ := by
  funext x ξ
  rw [taylorSymbolPolynomial, Finset.sum_coe_sort (taylorIndexSet d 1)
    (fun α => taylorFactorialCoefficient α *
      (multiindexPartial α (a x) ξ * normalizedSpatialPartial α b x ξ))]
  simp only [taylorIndexSet_one, Finset.sum_singleton,
    taylorFactorialCoefficient, Nat.factorial_zero, Nat.cast_one,
    Finset.prod_const_one, inv_one, Complex.ofReal_one, one_mul,
    normalizedSpatialPartial, multiindexOrder, Finset.sum_const_zero,
    pow_zero, Pi.zero_def, multiindexPartial_zero]

end Symbol
end Barron

end
