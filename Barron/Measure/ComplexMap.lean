module

public import Barron.Measure.ComplexIntegral
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pushforward of finite complex measures

Native pushforward contracts total variation. Its integral satisfies change
of variables for every bounded strongly measurable complex test. The latter
is proved first for indicator and simple tests and then by bounded simple
approximation and dominated convergence against the actual polar densities.

The spaces are arbitrary measurable spaces. No regularity, topology, or
additional finiteness assumption is imposed on the complex measures.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Barron.ComplexMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pushforward can cancel mass, and its variation is bounded by pushed
forward variation. -/
theorem variation_map_le (c : MeasureTheory.ComplexMeasure X) {f : X → Y}
    (hf : Measurable f) :
    (c.map f).variation ≤ c.variation.map f := by
  apply Barron.VectorMeasure.variation_le_of_enorm_le
  intro s hs
  rw [MeasureTheory.VectorMeasure.map_apply c hf hs, Measure.map_apply hf hs]
  exact Barron.VectorMeasure.enorm_apply_le_variation c (f ⁻¹' s)

/-- Native pushforward is a contraction in the exact total-variation norm. -/
theorem norm_map_le (c : MeasureTheory.ComplexMeasure X) (f : X → Y) :
    ‖c.map f‖ ≤ ‖c‖ := by
  by_cases hf : Measurable f
  · letI := isFiniteMeasure_variation c
    rw [norm_eq_variation, norm_eq_variation]
    apply ENNReal.toReal_mono (measure_ne_top c.variation Set.univ)
    simpa only [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ] using
      Measure.le_iff'.mp (variation_map_le c hf) Set.univ
  · rw [MeasureTheory.VectorMeasure.map_not_measurable c hf, norm_zero]
    exact norm_nonneg c

/-- Pushforward as a continuous complex-linear contraction. -/
def mapCLM (f : X → Y) :
    MeasureTheory.ComplexMeasure X →L[ℂ] MeasureTheory.ComplexMeasure Y :=
  (MeasureTheory.VectorMeasure.mapₗ f).mkContinuous 1 fun c => by
    simpa only [one_mul] using norm_map_le c f

@[simp]
theorem mapCLM_apply (f : X → Y) (c : MeasureTheory.ComplexMeasure X) :
    mapCLM f c = c.map f := rfl

/-- The pushforward operator has norm at most one. -/
theorem norm_mapCLM_le (f : X → Y) : ‖mapCLM f‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Indicator tests recover the actual complex measure of a measurable set. -/
theorem integral_indicator_const (c : MeasureTheory.ComplexMeasure X) (z : ℂ)
    {s : Set X} (hs : MeasurableSet s) :
    integral c (s.indicator (fun _ => z)) = z * c s := by
  unfold integral
  simp_rw [← Set.indicator_mul_left]
  rw [MeasureTheory.integral_indicator hs, integral_const_mul,
    setIntegral_rnDeriv_variation c hs]

private theorem integral_add_test (c : MeasureTheory.ComplexMeasure X)
    {f g : X → ℂ} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D) :
    integral c (fun x => f x + g x) = integral c f + integral c g := by
  simp only [integral, add_mul]
  exact MeasureTheory.integral_add (integrable_mul_rnDeriv c c.variation hf hC)
    (integrable_mul_rnDeriv c c.variation hg hD)

/-- Change of variables holds for every simple test. -/
theorem integral_map_simpleFunc (c : MeasureTheory.ComplexMeasure X) {f : X → Y}
    (hf : Measurable f) (g : SimpleFunc Y ℂ) :
    integral (c.map f) g = integral c (fun x => g (f x)) := by
  classical
  induction g using SimpleFunc.induction with
  | @const z s hs =>
    change integral (c.map f) (s.indicator (fun _ => z)) =
      integral c (fun x => s.indicator (fun _ => z) (f x))
    have hi : (fun x => s.indicator (fun _ => z) (f x)) =
        (f ⁻¹' s).indicator (fun _ => z) := by
      funext x
      simp only [Set.indicator, Set.mem_preimage]
    rw [hi, integral_indicator_const _ z hs,
      integral_indicator_const _ z (hf hs), MeasureTheory.VectorMeasure.map_apply c hf hs]
  | @add g h _ ihg ihh =>
    obtain ⟨C, hC⟩ := g.exists_forall_norm_le
    obtain ⟨D, hD⟩ := h.exists_forall_norm_le
    change integral (c.map f) (fun y => g y + h y) =
      integral c (fun x => g (f x) + h (f x))
    rw [integral_add_test _ g.stronglyMeasurable h.stronglyMeasurable hC hD, ihg, ihh]
    exact (integral_add_test c (g.stronglyMeasurable.comp_measurable hf)
      (h.stronglyMeasurable.comp_measurable hf) (fun x => hC (f x))
      (fun x => hD (f x))).symm

private theorem tendsto_integral_bounded (c : MeasureTheory.ComplexMeasure X)
    {g : ℕ → X → ℂ} {f : X → ℂ} {C : ℝ}
    (hg : ∀ n, StronglyMeasurable (g n)) (hC : ∀ n x, ‖g n x‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => integral c (g n)) atTop (𝓝 (integral c f)) := by
  apply tendsto_integral_of_dominated_convergence
    (fun x => C * ‖c.rnDeriv c.variation x‖)
  · exact fun n => (hg n).aestronglyMeasurable.mul
      (c.integrable_rnDeriv c.variation).aestronglyMeasurable
  · exact (c.integrable_rnDeriv c.variation).norm.const_mul C
  · exact fun n => ae_of_all _ fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC n x) (norm_nonneg _)
  · exact ae_of_all _ fun x => (hlim x).mul_const _

/-- Change of variables for bounded strongly measurable complex tests.
All integrability needed for passage to the limit is proved from the bound. -/
theorem integral_map (c : MeasureTheory.ComplexMeasure X) {f : X → Y}
    (hf : Measurable f) {g : Y → ℂ} (hg : StronglyMeasurable g)
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    integral (c.map f) g = integral c (fun x => g (f x)) := by
  let D := max C 0
  have hD : 0 ≤ D := le_max_right C 0
  have hb : ∀ y, ‖g y‖ ≤ D := fun y => (hC y).trans (le_max_left C 0)
  have hl : Tendsto (fun n => integral (c.map f) (hg.approxBounded D n)) atTop
      (𝓝 (integral (c.map f) g)) :=
    tendsto_integral_bounded _ (fun n => (hg.approxBounded D n).stronglyMeasurable)
      (hg.norm_approxBounded_le hD) (fun y => hg.tendsto_approxBounded_of_norm_le (hb y))
  have hr : Tendsto (fun n => integral c (fun x => hg.approxBounded D n (f x))) atTop
      (𝓝 (integral c (fun x => g (f x)))) :=
    tendsto_integral_bounded _
      (fun n => (hg.approxBounded D n).stronglyMeasurable.comp_measurable hf)
      (fun n x => hg.norm_approxBounded_le hD n (f x))
      (fun x => hg.tendsto_approxBounded_of_norm_le (hb (f x)))
  have heq : (fun n => integral (c.map f) (hg.approxBounded D n)) =
      (fun n => integral c (fun x => hg.approxBounded D n (f x))) := by
    funext n
    exact integral_map_simpleFunc c hf _
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

end Barron.ComplexMeasure

end
