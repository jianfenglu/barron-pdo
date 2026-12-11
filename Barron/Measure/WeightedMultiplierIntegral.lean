module

public import Barron.Measure.WeightedMultiplier
public import Barron.Measure.WeightedKernelCompact
public import Barron.Measure.WeightedOrder
import Mathlib.Tactic.Ring

/-!
# Integrals of actual weighted multipliers

These identities transport tests through genuine continuous density
multiplication of the original locally finite measure. The algebraic
identities hold for the total integral convention; they do not assert
integrability without its separate hypotheses.
-/

@[expose] public noncomputable section

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E]

/-- The actual weighted multiplier transfers to multiplication of tests,
with no change to the original local measure or its admitted real orders. -/
theorem integral_multiplier (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (μ : WeightedMeasure (s + m) E)
    (f : E → ℂ) :
    integral (multiplier s m g hg C hbound μ) f =
      integral μ (fun x => g x * f x) := by
  rw [integral, toFinite_multiplier, Barron.ComplexMeasure.integral_density, integral]
  congr 1
  funext x
  simp only [normalizedMultiplier, neg_add, weight_add, Complex.ofReal_mul]
  ring

/-- At a nonnegative moment order, the intrinsic integral is the integral
against the actual finite reconstruction at order zero. -/
theorem integral_eq_integral_toFinite_zero {s : ℝ} (hs : 0 ≤ s)
    (μ : WeightedMeasure s E) (f : E → ℂ) :
    integral μ f = Barron.ComplexMeasure.integral (toFinite (inclusion hs μ)) f := by
  have h := integral_order_independent μ (inclusion hs μ)
    (inclusion_apply_val hs μ).symm f
  simpa only [integral, neg_zero, weight_zero_order, Complex.ofReal_one, one_mul] using h

end Barron.WeightedMeasure

end
