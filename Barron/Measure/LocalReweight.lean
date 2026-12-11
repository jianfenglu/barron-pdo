module

public import Barron.Measure.LocalDensity
public import Barron.Measure.Reweight

/-!
# Invertible real-order reweighting of local complex measures

Multiplication by the strictly positive Japanese-bracket weight is an actual
complex-linear equivalence on intrinsic local complex measures. Its inverse
uses the negative order. The construction uses continuous multiplication on
bounded finite restrictions, and does not require finite global variation.

The variation is exactly the positive reweighting of the original variation.
Consequently every real weighted moment shifts by the multiplier's order,
and the total mass after reweighting is the original weighted moment.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.LocalComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The paper's real-order weight, viewed as a continuous complex multiplier. -/
theorem continuous_complex_weight (s : ℝ) :
    Continuous (fun x : E => (weight s x : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_weight s)

/-- Multiply an intrinsic local complex measure by the order-`s` weight. -/
def reweight (s : ℝ) (μ : LocalComplexMeasure E) : LocalComplexMeasure E :=
  density μ (fun x => (weight s x : ℂ)) (continuous_complex_weight s)

/-- Reweighting by order zero is the identity on the full local carrier. -/
@[simp]
theorem reweight_zero (μ : LocalComplexMeasure E) : reweight 0 μ = μ := by
  simp only [reweight, weight_zero_order, Complex.ofReal_one, density_one]

/-- Real-order reweighting composes by addition of orders. -/
theorem reweight_add (s t : ℝ) (μ : LocalComplexMeasure E) :
    reweight s (reweight t μ) = reweight (s + t) μ := by
  unfold reweight
  rw [density_density]
  congr 1
  funext x
  simp only [weight_add, Complex.ofReal_mul]

/-- Reweighting by the negative order is a left inverse. -/
@[simp]
theorem reweight_neg_reweight (s : ℝ) (μ : LocalComplexMeasure E) :
    reweight (-s) (reweight s μ) = μ := by
  rw [reweight_add, neg_add_cancel, reweight_zero]

/-- Reweighting by the negative order is a right inverse. -/
@[simp]
theorem reweight_reweight_neg (s : ℝ) (μ : LocalComplexMeasure E) :
    reweight s (reweight (-s) μ) = μ := by
  rw [reweight_add, add_neg_cancel, reweight_zero]

/-- Reweighting is linear for the actual pointwise complex measure operations. -/
def reweightLinearMap (s : ℝ) : LocalComplexMeasure E →ₗ[ℂ] LocalComplexMeasure E :=
  densityLinearMap (fun x => (weight s x : ℂ)) (continuous_complex_weight s)

@[simp]
theorem reweightLinearMap_apply (s : ℝ) (μ : LocalComplexMeasure E) :
    reweightLinearMap s μ = reweight s μ := rfl

@[simp]
theorem reweight_zero_measure (s : ℝ) : reweight s (0 : LocalComplexMeasure E) = 0 :=
  (reweightLinearMap s).map_zero

/-- Fixed-order reweighting respects addition of local measures. -/
theorem reweight_add_measure (s : ℝ) (μ ν : LocalComplexMeasure E) :
    reweight s (μ + ν) = reweight s μ + reweight s ν :=
  (reweightLinearMap s).map_add μ ν

/-- Fixed-order reweighting respects complex scalar multiplication. -/
theorem reweight_smul_measure (s : ℝ) (z : ℂ) (μ : LocalComplexMeasure E) :
    reweight s (z • μ) = z • reweight s μ :=
  (reweightLinearMap s).map_smul z μ

/-- The explicit reweighting and its negative-order inverse form a complex-linear
equivalence on the actual local complex-measure carrier. -/
def reweightLinearEquiv (s : ℝ) : LocalComplexMeasure E ≃ₗ[ℂ] LocalComplexMeasure E :=
  { reweightLinearMap s with
    invFun := reweight (-s)
    left_inv := reweight_neg_reweight s
    right_inv := reweight_reweight_neg s }

@[simp]
theorem reweightLinearEquiv_apply (s : ℝ) (μ : LocalComplexMeasure E) :
    reweightLinearEquiv s μ = reweight s μ := rfl

@[simp]
theorem reweightLinearEquiv_symm_apply (s : ℝ) (μ : LocalComplexMeasure E) :
    (reweightLinearEquiv s).symm μ = reweight (-s) μ := rfl

/-- The inverse linear equivalence is precisely reweighting by the negative order. -/
theorem reweightLinearEquiv_symm (s : ℝ) :
    (reweightLinearEquiv (E := E) s).symm = reweightLinearEquiv (-s) := by
  ext μ
  rfl

theorem reweight_injective (s : ℝ) :
    Function.Injective (reweight s : LocalComplexMeasure E → LocalComplexMeasure E) :=
  (reweightLinearEquiv s).injective

theorem reweight_surjective (s : ℝ) :
    Function.Surjective (reweight s : LocalComplexMeasure E → LocalComplexMeasure E) :=
  (reweightLinearEquiv s).surjective

/-- Global variation reweights by the same positive weight, exactly. -/
theorem variation_reweight (s : ℝ) (μ : LocalComplexMeasure E) :
    (reweight s μ).variation = Barron.reweight s μ.variation := by
  rw [reweight, variation_density]
  unfold Barron.reweight
  congr 1
  funext x
  rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg s x)]

/-- Weighted moments shift by the actual reweighting order, including all
negative orders and infinite values. -/
theorem weightedMoment_reweight (s t : ℝ) (μ : LocalComplexMeasure E) :
    weightedMoment s (reweight t μ).variation = weightedMoment (s + t) μ.variation := by
  rw [variation_reweight]
  exact Barron.weightedMoment_reweight s t μ.variation

/-- The total variation mass after reweighting is exactly the original moment. -/
theorem variation_reweight_univ (s : ℝ) (μ : LocalComplexMeasure E) :
    (reweight s μ).variation Set.univ = weightedMoment s μ.variation := by
  rw [variation_reweight]
  exact Barron.reweight_univ s μ.variation

end Barron.LocalComplexMeasure

end
