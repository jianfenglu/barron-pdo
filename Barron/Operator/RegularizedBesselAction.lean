module

public import Barron.Operator.RegularizedActionBCF
public import Barron.Operator.ClassicalFrequencyComposition
public import Barron.Symbol.BesselSpatial

/-!
Integer Bessel regularization gives actual bounded classical PDO outputs.
The existing full-distribution Bessel identity proves that every permitted
regularization index gives the same scalar function, before any assertion
about its final classical frequency order.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction

namespace Barron.Operator

open Symbol Differential

variable {d : ℕ} {m n : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The regularized physical integral, with the actual finite Bessel
spatial polynomial on the input, represents the original shifted PDO. -/
theorem regularizedBesselActionBCF_toDistribution
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (K : ℕ) (hK : |m| - 2 * (K : ℝ) < -(d : ℝ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    BoundedContinuousFunction.toTemperedDistribution volume
        (regularizedActionBCF ha (hb.besselSpatialSymbol K) hK ξ) =
      classicalQuantizationDistributionCLM (ha.frequency_translate ξ)
        (BoundedContinuousFunction.toTemperedDistribution volume (hb.spatialPartialBCF 0 ξ)) := by
  rw [regularizedActionBCF_toDistribution,
    hb.besselSpatialSymbol_toTemperedDistribution K ξ]
  have hop := classicalQuantizationDistributionCLM_congr_symbol
    (isClassicalSymbol_regularizedAmplitude ha (2 * (K : ℝ)) ξ)
    ((ha.frequency_translate ξ).mul (isClassicalSymbol_weight (-(2 * (K : ℝ))))) rfl
  rw [hop, classicalQuantizationDistributionCLM_bessel_factorization
    (ha.frequency_translate ξ) (2 * (K : ℝ))]
  rfl

/-- All valid integer regularizations give the very same scalar action.
This is deduced from equality of the actual tempered distributions and
injectivity of bounded continuous regular representatives. -/
theorem regularizedBesselAction_independent
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (K L : ℕ) (hK : |m| - 2 * (K : ℝ) < -(d : ℝ))
    (hL : |m| - 2 * (L : ℝ) < -(d : ℝ)) :
    regularizedAction a (Symbol.besselSpatialSymbol K b) (2 * (K : ℝ)) =
      regularizedAction a (Symbol.besselSpatialSymbol L b) (2 * (L : ℝ)) := by
  funext x ξ
  have h : regularizedActionBCF ha (hb.besselSpatialSymbol K) hK ξ =
      regularizedActionBCF ha (hb.besselSpatialSymbol L) hL ξ := by
    apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
    rw [regularizedBesselActionBCF_toDistribution ha hb K hK ξ,
      regularizedBesselActionBCF_toDistribution ha hb L hL ξ]
  simpa only [regularizedActionBCF_apply] using
    congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ => f x) h

/-- A finite integer budget exists for every requested finite frequency
order, including zero-dimensional frequency space. -/
def classicalRegularizationIndex (d : ℕ) (m : ℝ) (N : ℕ) : ℕ :=
  (exists_nat_gt (|m| + (N : ℝ) + (d : ℝ))).choose

theorem classicalRegularizationIndex_bound (d : ℕ) (m : ℝ) (N : ℕ) :
    |m| + (N : ℝ) - 2 * (classicalRegularizationIndex d m N : ℝ) < -(d : ℝ) := by
  have h := (exists_nat_gt (|m| + (N : ℝ) + (d : ℝ))).choose_spec
  change |m| + (N : ℝ) + (d : ℝ) < (classicalRegularizationIndex d m N : ℝ) at h
  have hnonneg := Nat.cast_nonneg (α := ℝ) (classicalRegularizationIndex d m N)
  linarith

/-- A concrete scalar composition candidate, defined by one genuine
absolutely convergent regularized physical-kernel integral. -/
def classicalCompositionSymbol (m : ℝ)
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
  regularizedAction a
    (Symbol.besselSpatialSymbol (classicalRegularizationIndex d m 0) b)
    (2 * (classicalRegularizationIndex d m 0 : ℝ))

/-- Any larger finite budget computes the original fixed scalar candidate.
Consequently later derivative estimates do not change its definition. -/
theorem classicalCompositionSymbol_eq_regularized
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (K : ℕ) (hK : |m| - 2 * (K : ℝ) < -(d : ℝ)) :
    classicalCompositionSymbol m a b =
      regularizedAction a (Symbol.besselSpatialSymbol K b) (2 * (K : ℝ)) :=
  regularizedBesselAction_independent ha hb (classicalRegularizationIndex d m 0) K
    (by simpa only [Nat.cast_zero, add_zero] using classicalRegularizationIndex_bound d m 0) hK

end Barron.Operator

end
