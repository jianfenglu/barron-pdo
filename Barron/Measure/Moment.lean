module

public import Barron.Analysis.Weight
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted moments of positive measures

`weightedMoment s μ` is the extended nonnegative integral of the paper's
Japanese-bracket weight. Applied to a total variation measure, it is the
quantity in the definition of `M_s`. It is deliberately defined for arbitrary
positive measures, so negative orders do not impose finite unweighted mass.

This file supplies measure-theoretic ingredients of Propositions 2.2, 2.4,
and 2.7. It does not identify complex Radon measures with distributions.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The moment of arbitrary real order, retaining `∞` when the integral diverges. -/
def weightedMoment (s : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (weight s x) ∂μ

/-- The pointwise monotonicity of weights integrates without a finite-mass assumption. -/
theorem weightedMoment_mono {s t : ℝ} (h : s ≤ t) (μ : Measure E) :
    weightedMoment s μ ≤ weightedMoment t μ := by
  exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (weight_mono h x))

theorem weightedMoment_mono_measure (s : ℝ) {μ ν : Measure E} (h : μ ≤ ν) :
    weightedMoment s μ ≤ weightedMoment s ν :=
  lintegral_mono' h (fun _ => le_rfl)

@[simp] theorem weightedMoment_zero (μ : Measure E) :
    weightedMoment 0 μ = μ Set.univ := by
  simp only [weightedMoment, weight_zero_order, ENNReal.ofReal_one, lintegral_const, one_mul]

@[simp] theorem weightedMoment_zero_measure (s : ℝ) :
    weightedMoment s (0 : Measure E) = 0 := by
  simp only [weightedMoment, lintegral_zero_measure]

theorem measure_univ_le_weightedMoment {s : ℝ} (hs : 0 ≤ s) (μ : Measure E) :
    μ Set.univ ≤ weightedMoment s μ := by
  rw [← weightedMoment_zero]
  exact weightedMoment_mono hs μ

theorem measure_univ_lt_top_of_weightedMoment_lt_top {s : ℝ} (hs : 0 ≤ s)
    {μ : Measure E} (hμ : weightedMoment s μ < ∞) : μ Set.univ < ∞ :=
  lt_of_le_of_lt (measure_univ_le_weightedMoment hs μ) hμ

variable [BorelSpace E]

theorem measurable_weight (s : ℝ) : Measurable (weight s : E → ℝ) :=
  (continuous_weight s).measurable

theorem measurable_ennreal_weight (s : ℝ) :
    Measurable (fun x : E => ENNReal.ofReal (weight s x)) :=
  (measurable_weight s).ennreal_ofReal

@[simp] theorem weightedMoment_dirac (s : ℝ) (x : E) :
    weightedMoment s (Measure.dirac x) = ENNReal.ofReal (weight s x) :=
  lintegral_dirac' x (measurable_ennreal_weight s)

/-- Reweighting adds real moment orders, including negative ones. -/
theorem weightedMoment_withDensity (s t : ℝ) (μ : Measure E) :
    weightedMoment s (μ.withDensity (fun x => ENNReal.ofReal (weight t x))) =
      weightedMoment (s + t) μ := by
  rw [weightedMoment, lintegral_withDensity_eq_lintegral_mul μ
    (measurable_ennreal_weight t) (measurable_ennreal_weight s)]
  apply lintegral_congr
  intro x
  change ENNReal.ofReal (weight t x) * ENNReal.ofReal (weight s x) = _
  rw [← ENNReal.ofReal_mul (weight_nonneg t x), mul_comm, ← weight_add]

variable [SecondCountableTopology E]

/-- The positive-measure convolution estimate underlying the Fourier algebra bound. -/
theorem weightedMoment_conv_le (s : ℝ) (μ ν : Measure E) [SFinite ν] :
    weightedMoment s (μ.conv ν) ≤ ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
      weightedMoment s μ * weightedMoment |s| ν := by
  rw [weightedMoment, Measure.lintegral_conv (measurable_ennreal_weight s)]
  calc
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal (weight s (x + y)) ∂ν ∂μ) ≤
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
          ENNReal.ofReal (weight s x) * ENNReal.ofReal (weight |s| y) ∂ν ∂μ := by
      apply lintegral_mono
      intro x
      apply lintegral_mono
      intro y
      have h := ENNReal.ofReal_le_ofReal (weight_add_le s x y)
      rwa [ENNReal.ofReal_mul (mul_nonneg
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (weight_nonneg _ _)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (Real.sqrt_nonneg _) _)] at h
    _ = ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
        weightedMoment s μ * weightedMoment |s| ν := by
      simp_rw [lintegral_const_mul _ (measurable_ennreal_weight |s|)]
      rw [lintegral_mul_const _ (measurable_const.mul (measurable_ennreal_weight s)),
        lintegral_const_mul _ (measurable_ennreal_weight s)]
      rfl

theorem weightedMoment_conv_le_of_nonneg {s : ℝ} (hs : 0 ≤ s)
    (μ ν : Measure E) [SFinite ν] :
    weightedMoment s (μ.conv ν) ≤ ENNReal.ofReal (Real.sqrt 2 ^ s) *
      weightedMoment s μ * weightedMoment s ν := by
  simpa only [abs_of_nonneg hs] using weightedMoment_conv_le s μ ν

theorem weightedMoment_conv_lt_top_of_nonneg {s : ℝ} (hs : 0 ≤ s)
    {μ ν : Measure E} [SFinite ν]
    (hμ : weightedMoment s μ < ∞) (hν : weightedMoment s ν < ∞) :
    weightedMoment s (μ.conv ν) < ∞ := by
  apply lt_of_le_of_lt (weightedMoment_conv_le_of_nonneg hs μ ν)
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ) hν

end Barron
