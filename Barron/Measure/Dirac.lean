module

public import Barron.Measure.WeightedTemperate

/-!
# Actual finite and weighted local Dirac measures

The native vector Dirac measure is identified with a constant density against
the positive Dirac measure. This proves its exact variation, norm, and integral
formula. Its distribution is the actual delta evaluation functional.

The same intrinsic local unit Dirac measure belongs to every real weighted
order, with norm equal to the weight at its atom. Its distribution is independent
of the order. Failure of absolute continuity is stated against an arbitrary
atomless reference; no positive-dimension assumption enters the construction.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace Barron

namespace ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The native vector Dirac measure is the actual constant density against positive Dirac. -/
theorem withDensity_dirac_const (x : X) (z : ℂ) :
    (Measure.dirac x).withDensityᵥ (fun _ => z) = VectorMeasure.dirac x z := by
  classical
  apply VectorMeasure.ext
  intro K hK
  rw [withDensityᵥ_apply (integrable_const z) hK,
    setIntegral_dirac' stronglyMeasurable_const x hK]
  by_cases hx : x ∈ K
  · rw [if_pos hx, VectorMeasure.dirac_apply_of_mem hK hx]
  · rw [if_neg hx, VectorMeasure.dirac_apply_of_notMem hx]

/-- Total variation of a complex atom is its modulus times positive Dirac. -/
theorem variation_dirac (x : X) (z : ℂ) :
    (VectorMeasure.dirac x z).variation = ENNReal.ofReal ‖z‖ • Measure.dirac x := by
  rw [← withDensity_dirac_const, variation_withDensity (integrable_const z), withDensity_const]

/-- The native total-variation norm of a complex atom is its modulus. -/
theorem norm_dirac (x : X) (z : ℂ) : ‖VectorMeasure.dirac x z‖ = ‖z‖ := by
  rw [← withDensity_dirac_const, norm_withDensity (integrable_const z)]
  exact integral_dirac' (fun _ => ‖z‖) x stronglyMeasurable_const

/-- A complex atom is the actual scalar multiple of the unit atom. -/
theorem dirac_eq_smul_unit (x : X) (z : ℂ) :
    VectorMeasure.dirac x z = z • VectorMeasure.dirac x (1 : ℂ) := by
  rw [← withDensity_dirac_const x z, ← withDensity_dirac_const x (1 : ℂ)]
  rw [← withDensityᵥ_smul]
  congr 1
  funext y
  change z = z * 1
  exact (mul_one z).symm

variable [MeasurableSingletonClass X]

/-- The canonical density of the unit atom equals one at its atom. -/
theorem rnDeriv_dirac_unit (x : X) :
    MeasureTheory.ComplexMeasure.rnDeriv (VectorMeasure.dirac x (1 : ℂ))
      (Measure.dirac x) x = 1 := by
  have h := setIntegral_rnDeriv_variation (VectorMeasure.dirac x (1 : ℂ)) MeasurableSet.univ
  simpa only [variation_dirac, norm_one, ENNReal.ofReal_one, one_smul,
    Measure.restrict_univ, integral_dirac,
    VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ x)] using h

/-- Integration against the actual unit complex atom is point evaluation. -/
theorem integral_dirac_unit (x : X) (f : X → ℂ) :
    integral (VectorMeasure.dirac x (1 : ℂ)) f = f x := by
  rw [integral, variation_dirac, norm_one, ENNReal.ofReal_one, one_smul,
    integral_dirac, rnDeriv_dirac_unit, mul_one]

/-- Integration against a complex atom includes its actual complex mass. -/
theorem integral_dirac (x : X) (z : ℂ) (f : X → ℂ) :
    integral (VectorMeasure.dirac x z) f = z * f x := by
  rw [dirac_eq_smul_unit, integral_smul_measure, integral_dirac_unit]

end ComplexMeasure

namespace ComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The finite complex atom induces precisely the scalar multiple of delta. -/
theorem toTemperedDistribution_dirac (x : E) (z : ℂ) :
    toTemperedDistribution (VectorMeasure.dirac x z) = z • TemperedDistribution.delta x := by
  ext φ
  change toTemperedDistribution (VectorMeasure.dirac x z) φ = z * φ x
  rw [toTemperedDistribution_apply_integral, integral_dirac]

end ComplexMeasure

namespace WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The actual intrinsic local unit Dirac measure, admitted at every real order. -/
def dirac (s : ℝ) (x : E) : WeightedMeasure s E := by
  refine ⟨LocalComplexMeasure.ofComplexMeasure (VectorMeasure.dirac x (1 : ℂ)), ?_⟩
  change weightedMoment s
    (LocalComplexMeasure.ofComplexMeasure (VectorMeasure.dirac x (1 : ℂ))).variation < ⊤
  rw [LocalComplexMeasure.variation_ofComplexMeasure, ComplexMeasure.variation_dirac]
  simp only [norm_one, ENNReal.ofReal_one, one_smul, weightedMoment, lintegral_dirac]
  exact ENNReal.ofReal_lt_top

/-- The intrinsic local Dirac measure itself does not depend on the admitted order. -/
@[simp]
theorem dirac_val (s : ℝ) (x : E) :
    (dirac s x).1 = LocalComplexMeasure.ofComplexMeasure (VectorMeasure.dirac x (1 : ℂ)) := rfl

/-- The global variation of the local unit atom is positive Dirac. -/
@[simp]
theorem variation_dirac (s : ℝ) (x : E) : (dirac s x).1.variation = Measure.dirac x := by
  rw [dirac_val, LocalComplexMeasure.variation_ofComplexMeasure, ComplexMeasure.variation_dirac,
    norm_one, ENNReal.ofReal_one, one_smul]

/-- The exact weighted moment of the atom, valid at all real orders. -/
theorem weightedMoment_dirac (s t : ℝ) (x : E) :
    weightedMoment t (dirac s x).1.variation = ENNReal.ofReal (weight t x) := by
  rw [variation_dirac, weightedMoment, lintegral_dirac]

/-- The source norm of the unit atom is exactly the weight at its location. -/
@[simp]
theorem norm_dirac (s : ℝ) (x : E) : ‖dirac s x‖ = weight s x := by
  rw [norm_eq_weightedMoment, weightedMoment_dirac, ENNReal.toReal_ofReal (weight_nonneg s x)]

/-- An actual unit atom is not absolutely continuous against any atomless reference. -/
theorem variation_dirac_not_absolutelyContinuous (s : ℝ) (x : E) (ρ : Measure E) [NoAtoms ρ] :
    ¬ (dirac s x).1.variation ≪ ρ := by
  intro h
  have hx := h (measure_singleton (μ := ρ) x)
  rw [variation_dirac, Measure.dirac_apply_of_mem (Set.mem_singleton x)] at hx
  exact one_ne_zero hx

variable [ProperSpace E]

/-- At order zero, actual finite reconstruction recovers the native unit atom. -/
@[simp]
theorem toFinite_dirac_zero (x : E) :
    toFinite (dirac 0 x) = VectorMeasure.dirac x (1 : ℂ) := by
  apply LocalComplexMeasure.ofComplexMeasure_injective
  rw [ofComplexMeasure_toFinite, dirac_val, LocalComplexMeasure.reweight_zero]

variable [InnerProductSpace ℝ E]

/-- Every admitted order represents the same actual delta evaluation distribution. -/
@[simp]
theorem toTemperedDistribution_dirac (s : ℝ) (x : E) :
    toTemperedDistribution (dirac s x) = TemperedDistribution.delta x := by
  calc
    toTemperedDistribution (dirac s x) = toTemperedDistribution (dirac 0 x) :=
      toTemperedDistribution_order_independent _ _ rfl
    _ = TemperedDistribution.delta x := by
      rw [toTemperedDistribution, neg_zero, weightDistributionEquiv_zero,
        ContinuousLinearEquiv.refl_apply, toFinite_dirac_zero,
        ComplexMeasure.toTemperedDistribution_dirac, one_smul]

end WeightedMeasure

end Barron

end
