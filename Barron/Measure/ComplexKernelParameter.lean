module

public import Barron.Measure.ComplexKernel
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Parameter continuity of the actual finite complex kernel

The normalized family is allowed to have a different uniform bound at each
parameter. Continuity of those numerical bounds gives a locally common
integrable majorant. Dominated convergence and the already proved total
variation difference estimate then give norm continuity of the actual
kernel measure. Only the original family is strongly measurable; no
translated measure-valued map is used as a Bochner integrand.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace Barron.ComplexMeasure

variable {P X Y Z : Type*} [TopologicalSpace P] [FirstCountableTopology P]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Pointwise parameter continuity and a continuous local choice of uniform
family bound imply norm continuity of the genuine weak kernel. -/
theorem continuous_kernel_parameter (c : MeasureTheory.ComplexMeasure X)
    (b : P → X → MeasureTheory.ComplexMeasure Y)
    (hb : ∀ p, StronglyMeasurable (b p)) (A : P → ℝ≥0)
    (hA : ∀ p x, ‖b p x‖ ≤ (A p : ℝ))
    (hAcont : Continuous (fun p => (A p : ℝ)))
    (hbcont : ∀ x, Continuous (fun p => b p x))
    (H : X × Y → ℂ) (hH : StronglyMeasurable H)
    (C : ℝ≥0) (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    Continuous (fun p => kernel c (hb p) (hA p) H hH hHC hF) := by
  letI := isFiniteMeasure_variation c
  rw [continuous_iff_continuousAt]
  intro p₀
  have hnear : ∀ᶠ p in 𝓝 p₀, (A p : ℝ) ≤ (A p₀ : ℝ) + 1 :=
    (hAcont.tendsto p₀).eventually_le_const (lt_add_one _)
  have hnorm : ContinuousAt
      (fun p => ∫ x, ‖b p x - b p₀ x‖ ∂c.variation) p₀ := by
    apply continuousAt_of_dominated
      (bound := fun _ => ((A p₀ : ℝ) + 1) + (A p₀ : ℝ))
    · exact Eventually.of_forall fun p =>
        ((hb p).sub (hb p₀)).norm.aestronglyMeasurable
    · filter_upwards [hnear] with p hp
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add ((hA p x).trans hp) (hA p₀ x))
    · exact integrable_const _
    · exact ae_of_all _ fun x =>
        ((hbcont x).sub continuous_const).norm.continuousAt
  have hzero : Tendsto (fun p => ∫ x, ‖b p x - b p₀ x‖ ∂c.variation)
      (𝓝 p₀) (𝓝 0) := by
    simpa only [ContinuousAt, sub_self, norm_zero, integral_zero] using hnorm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun p => norm_nonneg _) (fun p =>
    norm_kernel_sub_le c (hb p) (hb p₀) (hA p) (hA p₀) H hH hHC hF)
  simpa only [mul_zero] using hzero.const_mul (C : ℝ)

end Barron.ComplexMeasure

end
