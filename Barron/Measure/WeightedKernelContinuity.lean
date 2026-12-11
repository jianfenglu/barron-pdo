module

public import Barron.Measure.ComplexKernelContinuity
public import Barron.Measure.WeightedKernelCompact

/-!
# Continuity of intrinsic scalar compact-test kernels

The scalar map in the proof of Theorem 3.2 is continuous under the source's
norm-continuity hypothesis on its actual weighted measure family. For
nonnegative family order, the reciprocal weight is bounded by one. The
compact test therefore gives a bounded jointly continuous test against the
finite positively weighted images. No continuity or Bochner measurability
of translated Dirac measures is used.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped CompactlySupported NNReal

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E]

/-- At nonnegative order the reciprocal Japanese weight is globally bounded by one. -/
theorem weight_neg_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) : weight (-ρ) θ ≤ 1 := by
  simpa only [weight_zero_order] using weight_mono (neg_nonpos.mpr hρ) θ

/-- The compact translated test, with the actual reciprocal weight, has a uniform bound. -/
theorem norm_compactKernel_integrand_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (φ : C_c(E, ℂ)) (η θ : E) :
    ‖φ (η + θ) * (weight (-ρ) θ : ℂ)‖ ≤ ‖φ.toBoundedContinuousFunction‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg (-ρ) θ)]
  exact (mul_le_mul (φ.toBoundedContinuousFunction.norm_coe_le_norm (η + θ))
    (weight_neg_le_one hρ θ) (weight_nonneg (-ρ) θ) (norm_nonneg _)).trans_eq (mul_one _)

variable [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

/-- The source's norm-continuous family gives continuity of the actual scalar
compact-test kernel appearing in the weak output formula. -/
theorem continuous_compactKernelTest {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : E → WeightedMeasure ρ E} (ha : Continuous a) (φ : C_c(E, ℂ)) :
    Continuous (compactKernelTest a φ) := by
  have hb : Continuous (fun η => toFinite (a η)) :=
    (finiteLinearIsometryEquiv ρ).continuous.comp ha
  have hg : Continuous (fun z : E × E => φ (z.1 + z.2) * (weight (-ρ) z.2 : ℂ)) :=
    (φ.continuous.comp (continuous_fst.add continuous_snd)).mul
      ((LocalComplexMeasure.continuous_complex_weight (-ρ)).comp continuous_snd)
  have h := Barron.ComplexMeasure.continuous_integral_family_of_jointlyContinuous hb hg
    (C := ‖φ.toBoundedContinuousFunction‖₊)
    (fun z => norm_compactKernel_integrand_le hρ φ z.1 z.2)
  apply h.congr
  intro η
  exact (compactIntegral_eq_integral_toFinite (a η)
    (LocalComplexMeasure.translateCompactTest φ η)).symm

end Barron.WeightedMeasure

end
