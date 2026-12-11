module

public import Barron.Measure.ComplexDuality
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Scalar continuity for norm-continuous complex-measure families

For a fixed measure, dominated convergence gives continuity of the integral
of a uniformly bounded test that is continuous in the parameter. A change
of measure is controlled by its actual total-variation norm. Combining
these two facts gives continuity of the scalar integral for a norm-continuous
family of finite complex measures, without integrating a translated
measure-valued family in a Bochner space.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace Barron.ComplexMeasure

variable {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  [MeasurableSpace Y]

/-- For a fixed finite measure, a uniformly bounded test continuous in its parameter
has a continuous scalar integral. All measurability and integrability domains are explicit. -/
theorem continuous_integral_parameter (c : MeasureTheory.ComplexMeasure Y)
    {g : X → Y → ℂ} (hgmeas : ∀ x, StronglyMeasurable (g x))
    (hgcont : ∀ y, Continuous (fun x => g x y))
    {C : ℝ≥0} (hbound : ∀ x y, ‖g x y‖ ≤ C) :
    Continuous (fun x => integral c (g x)) := by
  unfold integral
  apply continuous_of_dominated (bound := fun y => (C : ℝ) * ‖c.rnDeriv c.variation y‖)
  · intro x
    exact (integrable_mul_rnDeriv_variation c
      (integrable_test_of_bounded c (hgmeas x) (hbound x))).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound x y) (norm_nonneg _)
  · exact (c.integrable_rnDeriv c.variation).norm.const_mul (C : ℝ)
  · exact ae_of_all _ fun y => (hgcont y).mul continuous_const

/-- Norm continuity of the original finite measure family gives continuity of the
actual scalar parameter integral, using only a uniform bound on the test. -/
theorem continuous_integral_family {b : X → MeasureTheory.ComplexMeasure Y}
    (hb : Continuous b) {g : X → Y → ℂ}
    (hgmeas : ∀ x, StronglyMeasurable (g x))
    (hgcont : ∀ y, Continuous (fun x => g x y))
    {C : ℝ≥0} (hbound : ∀ x y, ‖g x y‖ ≤ C) :
    Continuous (fun x => integral (b x) (g x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hn : Continuous (fun x => (C : ℝ) * ‖b x - b x₀‖) :=
    continuous_const.mul ((hb.sub continuous_const).norm)
  have hd : Tendsto (fun x => integral (b x) (g x) - integral (b x₀) (g x))
      (𝓝 x₀) (𝓝 0) := by
    apply squeeze_zero_norm
      (fun x => norm_integral_sub_measure_le (b x) (b x₀) (hgmeas x) (hbound x))
    simpa only [sub_self, norm_zero, mul_zero] using hn.tendsto x₀
  have hf := (continuous_integral_parameter (b x₀) hgmeas hgcont hbound).tendsto x₀
  simpa only [sub_add_cancel, zero_add] using hd.add hf

variable [TopologicalSpace Y] [BorelSpace Y]

/-- A bounded jointly continuous test supplies all the scalar continuity hypotheses. -/
theorem continuous_integral_family_of_jointlyContinuous
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : Continuous b)
    {g : X × Y → ℂ} (hg : Continuous g) {C : ℝ≥0}
    (hbound : ∀ z, ‖g z‖ ≤ C) :
    Continuous (fun x => integral (b x) (fun y => g (x, y))) := by
  apply continuous_integral_family hb
  · intro x
    exact (hg.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
  · intro y
    exact hg.comp (continuous_id.prodMk continuous_const)
  · intro x y
    exact hbound (x, y)

end Barron.ComplexMeasure

end
