module

public import Barron.Measure.Dirac
public import Barron.Measure.WeightedKernelCompact
public import Barron.Measure.WeightedOrder

/-!
# Translation of weighted locally finite complex measures

The actual weak kernel with a constant unit atom constructs translation by
`x ↦ a + x`. This uses the original locally finite carrier at every real
order. Its compact-test formula is the literal change of variables, and its
norm bound is the Peetre bound `sqrt(2)^|s| * weight |s| a`.

The atom is fixed while the input measure varies. No measurability of a
moving Dirac measure in total variation is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped NNReal CompactlySupported

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E]

/-- Actual translation of the intrinsic local measure, as a continuous linear
map on each real weighted order. -/
def translationCLM (s : ℝ) (a : E) : WeightedMeasure s E →L[ℂ] WeightedMeasure s E :=
  (kernelCLM s 0 (le_refl |s|) (fun _ => dirac |s| a) continuous_const
    ⟨weight |s| a, weight_nonneg _ _⟩
    (by intro x; simp only [norm_dirac, weight_zero_order, mul_one, NNReal.coe_mk, le_refl])).comp
    (inclusionCLM (show s + 0 ≤ s by simp only [add_zero, le_refl]))

/-- The translated measure remains on the full locally finite source carrier. -/
def translate {s : ℝ} (a : E) (μ : WeightedMeasure s E) : WeightedMeasure s E :=
  translationCLM s a μ

@[simp]
theorem translationCLM_apply {s : ℝ} (a : E) (μ : WeightedMeasure s E) :
    translationCLM s a μ = translate a μ := rfl

/-- Peetre's bound holds for negative as well as nonnegative weighted orders. -/
theorem norm_translate_le {s : ℝ} (a : E) (μ : WeightedMeasure s E) :
    ‖translate a μ‖ ≤ (Real.sqrt 2 ^ |s| * weight |s| a) * ‖μ‖ := by
  let hinput : s + 0 ≤ s := by simp only [add_zero, le_refl]
  have h := norm_kernel_le s 0 (le_refl |s|) (fun _ => dirac |s| a)
    continuous_const ⟨weight |s| a, weight_nonneg _ _⟩
    (by intro x; simp only [norm_dirac, weight_zero_order, mul_one, NNReal.coe_mk, le_refl])
    (inclusion hinput μ)
  change ‖translate a μ‖ ≤ (Real.sqrt 2 ^ |s| * weight |s| a) *
    ‖inclusion hinput μ‖ at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_inclusion_le hinput μ)
    (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_nonneg _ _)))

/-- The translation operator has an input-independent bound. -/
theorem norm_translationCLM_le (s : ℝ) (a : E) :
    ‖translationCLM s a‖ ≤ Real.sqrt 2 ^ |s| * weight |s| a :=
  (translationCLM s a).opNorm_le_bound
    (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_nonneg _ _))
    (norm_translate_le a)

@[simp]
theorem translate_add {s : ℝ} (a : E) (μ ν : WeightedMeasure s E) :
    translate a (μ + ν) = translate a μ + translate a ν :=
  (translationCLM s a).map_add μ ν

@[simp]
theorem translate_smul {s : ℝ} (a : E) (z : ℂ) (μ : WeightedMeasure s E) :
    translate a (z • μ) = z • translate a μ :=
  (translationCLM s a).map_smul z μ

omit [ProperSpace E] in
/-- The scalar compact test after translation is integrable against the
original, possibly infinite, unweighted variation. -/
theorem integrable_translateCompactTest {s : ℝ} (a : E)
    (μ : WeightedMeasure s E) (φ : C_c(E, ℂ)) :
    Integrable (fun x => φ (a + x)) μ.1.variation :=
  LocalComplexMeasure.integrable_compactTest μ.1
    (LocalComplexMeasure.translateCompactTest φ a)

/-- The exact weak translation formula, with no Fourier normalization factor. -/
theorem compactIntegral_translate {s : ℝ} (a : E)
    (μ : WeightedMeasure s E) (φ : C_c(E, ℂ)) :
    LocalComplexMeasure.compactIntegral (translate a μ).1 φ =
      LocalComplexMeasure.compactIntegral μ.1
        (LocalComplexMeasure.translateCompactTest φ a) := by
  let hinput : s + 0 ≤ s := by simp only [add_zero, le_refl]
  have h := compactIntegral_kernel s 0 (le_refl |s|) (fun _ => dirac |s| a)
    continuous_const ⟨weight |s| a, weight_nonneg _ _⟩
    (by intro x; simp only [norm_dirac, weight_zero_order, mul_one, NNReal.coe_mk, le_refl])
    (inclusion hinput μ) φ
  change LocalComplexMeasure.compactIntegral (translate a μ).1 φ =
    integral (inclusion hinput μ) (compactKernelTest (fun _ => dirac |s| a) φ) at h
  have htest : compactKernelTest (fun _ => dirac |s| a) φ =
      (LocalComplexMeasure.translateCompactTest φ a : E → ℂ) := by
    funext x
    simp only [compactKernelTest, dirac_val,
      LocalComplexMeasure.compactIntegral_ofComplexMeasure,
      Barron.ComplexMeasure.integral_dirac_unit,
      LocalComplexMeasure.translateCompactTest_apply]
    exact congrArg φ (add_comm x a)
  rw [htest, integral_order_independent (inclusion hinput μ) μ
    (inclusion_apply_val hinput μ), integral_compactTest] at h
  exact h

/-- The same weak identity written with the actual order-independent
complex integral on the input measure. -/
theorem compactIntegral_translate_eq_integral {s : ℝ} (a : E)
    (μ : WeightedMeasure s E) (φ : C_c(E, ℂ)) :
    LocalComplexMeasure.compactIntegral (translate a μ).1 φ =
      integral μ (fun x => φ (a + x)) := by
  rw [compactIntegral_translate]
  exact (integral_compactTest μ (LocalComplexMeasure.translateCompactTest φ a)).symm

end Barron.WeightedMeasure

end
