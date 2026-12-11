module

public import Barron.Measure.LocalCompactIntegral
public import Barron.Measure.WeightedTemperate

/-!
# Compact integrals in every real weighted representation

The intrinsic compact integral is defined without choosing a weight. For a
local measure admitting any real weighted order, its compact integral is
proved equal to the integral against the actual finite weighted image with
the reciprocal weight inserted in the test. This modified test is genuinely
continuous and compactly supported, hence bounded and integrable.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E]

/-- The literal reciprocal-weight compact test for a real admitted order. -/
def weightedCompactTest (s : ℝ) (φ : C_c(E, ℂ)) : C_c(E, ℂ) :=
  LocalComplexMeasure.mulCompactTest φ (fun x => (weight (-s) x : ℂ))
    (LocalComplexMeasure.continuous_complex_weight (-s))

@[simp]
theorem weightedCompactTest_apply (s : ℝ) (φ : C_c(E, ℂ)) (x : E) :
    weightedCompactTest s φ x = φ x * (weight (-s) x : ℂ) := rfl

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- The reciprocal-weight test is genuinely integrable against the finite weighted variation. -/
theorem integrable_weightedCompactTest {s : ℝ} (μ : WeightedMeasure s E) (φ : C_c(E, ℂ)) :
    Integrable (fun x => φ x * (weight (-s) x : ℂ)) (toFinite μ).variation :=
  Barron.ComplexMeasure.integrable_test_of_bounded _
    (weightedCompactTest s φ).continuous.stronglyMeasurable
    (weightedCompactTest s φ).toBoundedContinuousFunction.norm_coe_le_norm

/-- The intrinsic compact integral equals its actual finite weighted formula for every real order. -/
theorem compactIntegral_eq_integral_toFinite {s : ℝ} (μ : WeightedMeasure s E)
    (φ : C_c(E, ℂ)) :
    LocalComplexMeasure.compactIntegral μ.1 φ =
      Barron.ComplexMeasure.integral (toFinite μ)
        (fun x => φ x * (weight (-s) x : ℂ)) := by
  rw [LocalComplexMeasure.compactIntegral, finiteRestriction_eq_density_toFinite,
    Barron.ComplexMeasure.integral_density]
  exact Barron.ComplexMeasure.integral_restrict_eq_of_support_subset _ _
    (isClosed_tsupport _).measurableSet
    ((Function.support_mul_subset_left (φ : E → ℂ) _).trans subset_closure)

/-- Distinct admitted orders give the same compact integral of the same intrinsic local measure. -/
theorem compactIntegral_order_independent {s t : ℝ} (μ : WeightedMeasure s E)
    (ν : WeightedMeasure t E) (h : μ.1 = ν.1) (φ : C_c(E, ℂ)) :
    Barron.ComplexMeasure.integral (toFinite μ) (fun x => φ x * (weight (-s) x : ℂ)) =
      Barron.ComplexMeasure.integral (toFinite ν) (fun x => φ x * (weight (-t) x : ℂ)) := by
  rw [← compactIntegral_eq_integral_toFinite μ φ, ← compactIntegral_eq_integral_toFinite ν φ, h]

/-- Each fixed compact test is bounded for the actual source moment norm. -/
theorem norm_compactIntegral_le {s : ℝ} (μ : WeightedMeasure s E) (φ : C_c(E, ℂ)) :
    ‖LocalComplexMeasure.compactIntegral μ.1 φ‖ ≤
      ‖(weightedCompactTest s φ).toBoundedContinuousFunction‖ * ‖μ‖ := by
  rw [compactIntegral_eq_integral_toFinite]
  simpa only [norm_toFinite] using
    Barron.ComplexMeasure.norm_integral_le (toFinite μ)
      (weightedCompactTest s φ).toBoundedContinuousFunction.norm_coe_le_norm

/-- Intrinsic compact integration as an actual continuous complex-linear functional on each order. -/
def compactIntegralCLM (s : ℝ) (φ : C_c(E, ℂ)) : WeightedMeasure s E →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ((LocalComplexMeasure.compactIntegralMeasureLinearMap φ).comp
      (LocalComplexMeasure.weightedSubmodule (E := E) s).subtype)
    ‖(weightedCompactTest s φ).toBoundedContinuousFunction‖
    (fun μ => norm_compactIntegral_le μ φ)

@[simp]
theorem compactIntegralCLM_apply (s : ℝ) (φ : C_c(E, ℂ)) (μ : WeightedMeasure s E) :
    compactIntegralCLM s φ μ = LocalComplexMeasure.compactIntegral μ.1 φ := rfl

/-- The compact integral functional has the reciprocal-weight test's actual supremum norm bound. -/
theorem norm_compactIntegralCLM_le (s : ℝ) (φ : C_c(E, ℂ)) :
    ‖compactIntegralCLM (E := E) s φ‖ ≤ ‖(weightedCompactTest s φ).toBoundedContinuousFunction‖ :=
  (compactIntegralCLM s φ).opNorm_le_bound (norm_nonneg _) (fun μ => norm_compactIntegral_le μ φ)

end Barron.WeightedMeasure

end
