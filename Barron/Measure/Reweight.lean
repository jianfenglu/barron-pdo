module

public import Barron.Measure.Moment

/-!
# Invertible reweighting of positive measures

Multiplication by the strictly positive Japanese-bracket weight is invertible
even when the underlying measure has infinite total mass. Its total mass is
the original weighted moment. This is the positive-measure part of the
reweighting argument in Proposition 2.2; the complex total-variation and
Banach-space statements remain separate obligations.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Multiply a positive measure by the order-`s` weight. -/
def reweight (s : ℝ) (μ : Measure E) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (weight s x))

@[simp] theorem reweight_zero (μ : Measure E) : reweight 0 μ = μ := by
  simp only [reweight, weight_zero_order, ENNReal.ofReal_one]
  exact withDensity_one

variable [BorelSpace E]

/-- Reweighting composes by adding orders on the whole measure carrier. -/
theorem reweight_add (s t : ℝ) (μ : Measure E) :
    reweight s (reweight t μ) = reweight (s + t) μ := by
  unfold reweight
  rw [← withDensity_mul μ (measurable_ennreal_weight t)
    (measurable_ennreal_weight s)]
  congr 1
  funext x
  change ENNReal.ofReal (weight t x) * ENNReal.ofReal (weight s x) = _
  rw [← ENNReal.ofReal_mul (weight_nonneg t x), mul_comm, ← weight_add]

@[simp] theorem reweight_neg_reweight (s : ℝ) (μ : Measure E) :
    reweight (-s) (reweight s μ) = μ := by
  rw [reweight_add, neg_add_cancel, reweight_zero]

@[simp] theorem reweight_reweight_neg (s : ℝ) (μ : Measure E) :
    reweight s (reweight (-s) μ) = μ := by
  rw [reweight_add, add_neg_cancel, reweight_zero]

/-- A literal, choice-free equivalence on positive measures. -/
def reweightEquiv (s : ℝ) : Measure E ≃ Measure E where
  toFun := reweight s
  invFun := reweight (-s)
  left_inv := reweight_neg_reweight s
  right_inv := reweight_reweight_neg s

theorem reweight_injective (s : ℝ) : Function.Injective (reweight s : Measure E → Measure E) :=
  (reweightEquiv s).injective

theorem reweight_surjective (s : ℝ) : Function.Surjective (reweight s : Measure E → Measure E) :=
  (reweightEquiv s).surjective

theorem weightedMoment_reweight (s t : ℝ) (μ : Measure E) :
    weightedMoment s (reweight t μ) = weightedMoment (s + t) μ :=
  weightedMoment_withDensity s t μ

/-- The weighted moment is exactly the total mass after reweighting. -/
theorem reweight_univ (s : ℝ) (μ : Measure E) :
    reweight s μ Set.univ = weightedMoment s μ := by
  rw [← weightedMoment_zero, weightedMoment_reweight, zero_add]

/-- Weighted finiteness is equivalent to ordinary finiteness after reweighting. -/
theorem isFiniteMeasure_reweight_iff (s : ℝ) (μ : Measure E) :
    IsFiniteMeasure (reweight s μ) ↔ weightedMoment s μ < ∞ := by
  constructor
  · intro h
    letI := h
    rw [← reweight_univ]
    exact measure_lt_top _ _
  · intro h
    constructor
    rwa [reweight_univ]

end Barron
