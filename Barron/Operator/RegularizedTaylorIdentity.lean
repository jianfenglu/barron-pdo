module

public import Barron.Operator.ClassicalComposition
public import Barron.Operator.RegularizedTaylorAction
public import Barron.Operator.TaylorClassicalPolynomial

/-!
The actual Bessel-regularized Taylor remainder integral is precisely the
fixed classical composition symbol minus the entire scalar Taylor symbol
polynomial. Genuine negative-order classical kernels, the exact Bessel
factorization and the actual finite polynomial PDO identify the functions.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction SchwartzMap ContDiff

namespace Barron.Symbol

open Differential

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The original literal remainder is an actual classical symbol in its
displacement frequency at each base point. This coarse intermediate order
is used only to justify the genuine negative-order PDO kernel. -/
theorem IsClassicalSymbol.taylorRemainder_frequency
    (ha : IsClassicalSymbol m a) (N : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    IsClassicalSymbol (|m| + (N : ℝ)) (fun x η => taylorRemainder N (a x) ξ η) := by
  have hleft := (ha.frequency_translate ξ).mono
    (show m ≤ |m| + (N : ℝ) by linarith [le_abs_self m, Nat.cast_nonneg (α := ℝ) N])
  have hright := (ha.taylorPolynomial_frequency N ξ).mono
    (show (N : ℝ) ≤ |m| + (N : ℝ) by linarith [abs_nonneg m])
  simpa only [taylorRemainder, sub_eq_add_neg, neg_one_mul] using hleft.add (hright.smul (-1))

/-- Actual frequency regularization puts the literal remainder under the
negative-order classical kernel theorem's hypotheses. -/
theorem isClassicalSymbol_regularizedTaylorAmplitude
    (ha : IsClassicalSymbol m a) (N : ℕ) (s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    IsClassicalSymbol (|m| + N - s)
      (fun x η => Operator.regularizedTaylorAmplitude a N s (x, ξ) η) := by
  simpa only [sub_eq_add_neg, Operator.regularizedTaylorAmplitude] using
    (ha.taylorRemainder_frequency N ξ).mul (isClassicalSymbol_weight (-s))

end Barron.Symbol

namespace Barron.BoundedContinuousFunction

variable {d : ℕ}

/-- Actual bounded regular distributions preserve subtraction. -/
theorem toTemperedDistribution_sub
    (f g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    toTemperedDistribution volume (f - g) =
      toTemperedDistribution volume f - toTemperedDistribution volume g := by
  have heq : f - g = f + (-1 : ℂ) • g := by simp only [neg_one_smul, sub_eq_add_neg]
  rw [heq, toTemperedDistribution_add, toTemperedDistribution_smul]
  simp only [neg_one_smul, sub_eq_add_neg]

end Barron.BoundedContinuousFunction

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m n r : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The actual full-distribution PDO preserves subtraction, independently
of the valid real orders used for the two symbols and their difference. -/
theorem classicalQuantizationDistributionCLM_sub_symbol
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (hsub : IsClassicalSymbol r (fun x ξ => a x ξ - b x ξ)) :
    classicalQuantizationDistributionCLM hsub =
      classicalQuantizationDistributionCLM ha - classicalQuantizationDistributionCLM hb := by
  let ha' := ha.mono (le_max_left m n)
  let hb' := hb.mono (le_max_right m n)
  have hsum := ha'.add (hb'.smul (-1))
  have heq : (fun x ξ => a x ξ - b x ξ) =
      (fun x ξ => a x ξ + (-1 : ℂ) * b x ξ) := by
    funext x ξ
    ring
  rw [classicalQuantizationDistributionCLM_congr_symbol hsub hsum heq,
    classicalQuantizationDistributionCLM_add_symbol ha' (hb'.smul (-1)),
    classicalQuantizationDistributionCLM_smul_symbol hb' (-1),
    classicalQuantizationDistributionCLM_order_independent ha' ha,
    classicalQuantizationDistributionCLM_order_independent hb' hb]
  simp only [neg_one_smul, sub_eq_add_neg]

/-- The actual regularized remainder action on the finite Bessel input
represents the original unregularized fixed-frequency remainder PDO. -/
theorem regularizedTaylorBesselActionBCF_toDistribution
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (N K : ℕ) (hK : |m| + (N : ℝ) - 2 * (K : ℝ) < -(d : ℝ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    BoundedContinuousFunction.toTemperedDistribution volume
        (amplitudeActionBCF (hb.besselSpatialSymbol K) ξ
          (isClassicalSymbol_regularizedTaylorAmplitude ha N (2 * (K : ℝ)) ξ) hK) =
      classicalQuantizationDistributionCLM (ha.taylorRemainder_frequency N ξ)
        (BoundedContinuousFunction.toTemperedDistribution volume (hb.spatialPartialBCF 0 ξ)) := by
  rw [amplitudeActionBCF_toDistribution,
    hb.besselSpatialSymbol_toTemperedDistribution K ξ]
  have hop := classicalQuantizationDistributionCLM_congr_symbol
    (isClassicalSymbol_regularizedTaylorAmplitude ha N (2 * (K : ℝ)) ξ)
    ((ha.taylorRemainder_frequency N ξ).mul (isClassicalSymbol_weight (-(2 * (K : ℝ))))) rfl
  rw [hop, classicalQuantizationDistributionCLM_bessel_factorization
    (ha.taylorRemainder_frequency N ξ) (2 * (K : ℝ))]
  rfl

/-- Every adequate regularized remainder integral computes the same
literal c minus full Taylor polynomial. No formal symbol calculus identity
is assumed: the actual PDO kernels and bounded representatives prove it. -/
theorem regularizedTaylorBesselAction_eq_remainder
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (N K : ℕ) (hK : |m| + (N : ℝ) - 2 * (K : ℝ) < -(d : ℝ)) :
    regularizedTaylorAction a (Symbol.besselSpatialSymbol K b) N (2 * (K : ℝ)) =
      (fun x ξ => classicalCompositionSymbol m a b x ξ - taylorSymbolPolynomial N a b x ξ) := by
  funext x ξ
  have heq : amplitudeActionBCF (hb.besselSpatialSymbol K) ξ
        (isClassicalSymbol_regularizedTaylorAmplitude ha N (2 * (K : ℝ)) ξ) hK =
      (isClassicalSymbol_classicalCompositionSymbol ha hb).spatialPartialBCF 0 ξ -
        (ha.taylorSymbolPolynomial hb N).spatialPartialBCF 0 ξ := by
    apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
    rw [regularizedTaylorBesselActionBCF_toDistribution ha hb N K hK ξ,
      classicalQuantizationDistributionCLM_sub_symbol
        (ha.frequency_translate ξ) (ha.taylorPolynomial_frequency N ξ)
        (ha.taylorRemainder_frequency N ξ),
      ContinuousLinearMap.sub_apply,
      ← classicalCompositionSymbol_slice_toDistribution ha hb ξ,
      classicalTaylorPolynomial_toTemperedDistribution ha hb N ξ,
      BoundedContinuousFunction.toTemperedDistribution_sub]
  have h := congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ => f x) heq
  simpa only [amplitudeActionBCF_apply, _root_.BoundedContinuousFunction.sub_apply,
    IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero] using h

end Barron.Operator

end
