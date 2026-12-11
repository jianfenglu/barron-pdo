module

public import Barron.Operator.RegularizedTaylorIdentity
public import Barron.Symbol.TaylorFirstOrder

/-!
The full finite classical composition remainder has order m+n-N, with
every mixed derivative estimated at its exact frequency order. It is the
literal difference between the fixed genuine composition symbol and the
full scalar Taylor polynomial, not a chosen abstract correction.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m n : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal full scalar finite remainder for the actual composition. -/
def classicalCompositionRemainder (N : ℕ) (m : ℝ)
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  classicalCompositionSymbol m a b x ξ - taylorSymbolPolynomial N a b x ξ

/-- Every adequate finite regularization computes the same literal remainder. -/
theorem classicalCompositionRemainder_eq_regularized
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (N K : ℕ) (hK : |m| + (N : ℝ) - 2 * (K : ℝ) < -(d : ℝ)) :
    classicalCompositionRemainder N m a b =
      regularizedTaylorAction a (Symbol.besselSpatialSymbol K b) N (2 * (K : ℝ)) :=
  (regularizedTaylorBesselAction_eq_remainder ha hb N K hK).symm

/-- Full source classical remainder order: m+n-N, with exact all-multiindex
frequency decay, arbitrary real orders and every N including zero. -/
theorem isClassicalSymbol_classicalCompositionRemainder
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) (N : ℕ) :
    IsClassicalSymbol (m + n - N) (classicalCompositionRemainder N m a b) := by
  refine ⟨(isClassicalSymbol_classicalCompositionSymbol ha hb).1.sub
    (ha.taylorSymbolPolynomial hb N).1, fun α β => ?_⟩
  let K := classicalRegularizationIndex d m (multiindexOrder β + 2 * N + (d + 1))
  have hbudget : |m| + (multiindexOrder β : ℝ) + 2 * (N : ℝ) + (d + 1 : ℕ) -
      2 * (K : ℝ) < -(d : ℝ) := by
    simpa only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using
      classicalRegularizationIndex_bound d m (multiindexOrder β + 2 * N + (d + 1))
  have hbase := taylorRegularizationCondition_coarse N (multiindexOrder β) (d + 1) hbudget
  rw [classicalCompositionRemainder_eq_regularized ha hb N K hbase]
  exact exists_regularizedTaylorAction_mixed_bound ha (hb.besselSpatialSymbol K) N α β hbudget

/-- The complete finite Taylor identity is literal equality of scalar symbols. -/
theorem classicalCompositionSymbol_taylor_expansion (N : ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    classicalCompositionSymbol m a b x ξ =
      taylorSymbolPolynomial N a b x ξ + classicalCompositionRemainder N m a b x ξ := by
  unfold classicalCompositionRemainder
  ring

/-- The actual finite remainder PDO is the difference of the original full
PDO composition and the actual full Taylor polynomial PDO on all S′. -/
theorem classicalQuantizationDistributionCLM_classicalCompositionRemainder
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) (N : ℕ) :
    classicalQuantizationDistributionCLM
        (isClassicalSymbol_classicalCompositionRemainder ha hb N) =
      (classicalQuantizationDistributionCLM ha).comp (classicalQuantizationDistributionCLM hb) -
        classicalQuantizationDistributionCLM (ha.taylorSymbolPolynomial hb N) := by
  rw [classicalQuantizationDistributionCLM_sub_symbol
    (isClassicalSymbol_classicalCompositionSymbol ha hb) (ha.taylorSymbolPolynomial hb N)
    (isClassicalSymbol_classicalCompositionRemainder ha hb N),
    classicalQuantizationDistributionCLM_classicalCompositionSymbol ha hb]

/-- The actual first composition defect has one lower classical order.
This is the analytic input used by the finite parametrix construction. -/
theorem isClassicalSymbol_classicalComposition_sub_mul
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) :
    IsClassicalSymbol (m + n - 1)
      (fun x ξ => classicalCompositionSymbol m a b x ξ - a x ξ * b x ξ) := by
  have h := isClassicalSymbol_classicalCompositionRemainder ha hb 1
  change IsClassicalSymbol (m + n - (1 : ℕ))
    (fun x ξ => classicalCompositionSymbol m a b x ξ - taylorSymbolPolynomial 1 a b x ξ) at h
  rw [taylorSymbolPolynomial_one] at h
  simpa only [Nat.cast_one] using h

end Barron.Operator

end
