module

public import Barron.Measure.ComplexNorm
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Variation of an integrable complex density

For an arbitrary positive measure and an integrable complex function, the
variation of the measure defined by set integrals is the positive measure
with density equal to the modulus of the function. The lower bound is
proved first on the finite fibers of a simple function, then by approximation
in `L¹`. No finiteness or sigma-finiteness assumption on the underlying
positive measure is needed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}

/-- Integrating a complex density gives a measure whose variation is bounded
by the integral of its modulus. -/
theorem variation_withDensity_le (hf : Integrable f μ) :
    (μ.withDensityᵥ f).variation ≤
      μ.withDensity (fun x => ENNReal.ofReal ‖f x‖) := by
  apply Barron.VectorMeasure.variation_le_of_enorm_le
  intro s hs
  rw [withDensityᵥ_apply hf hs, withDensity_apply _ hs]
  simpa only [ofReal_norm_eq_enorm] using
    enorm_integral_le_lintegral_enorm (μ := μ.restrict s) f

/-- For a simple density, summing its constant values on its measurable
fibers gives the reverse bound on every measurable set. -/
theorem integral_norm_simpleFunc_le_variation (g : SimpleFunc X ℂ) (hg : Integrable g μ)
    {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, ‖g x‖ ∂μ ≤
      ((μ.withDensityᵥ (g : X → ℂ)).variation s).toReal := by
  classical
  let ν : MeasureTheory.ComplexMeasure X := μ.withDensityᵥ (g : X → ℂ)
  letI := isFiniteMeasure_variation ν
  have hterm (z : ℂ) :
      (μ.restrict s).real (g ⁻¹' {z}) * ‖z‖ ≤
        (ν.variation.restrict s).real (g ⁻¹' {z}) := by
    have hsz : MeasurableSet (g ⁻¹' {z} ∩ s) :=
      (g.measurableSet_fiber z).inter hs
    have hval : ν (g ⁻¹' {z} ∩ s) = (μ.restrict s).real (g ⁻¹' {z}) • z := by
      change (μ.withDensityᵥ (g : X → ℂ)) (g ⁻¹' {z} ∩ s) = _
      rw [withDensityᵥ_apply hg hsz]
      calc
        ∫ x in g ⁻¹' {z} ∩ s, g x ∂μ = ∫ _ in g ⁻¹' {z} ∩ s, z ∂μ :=
          setIntegral_congr_fun hsz fun x hx => Set.mem_singleton_iff.mp hx.1
        _ = (μ.restrict s).real (g ⁻¹' {z}) • z := by
          rw [setIntegral_const, measureReal_restrict_apply (g.measurableSet_fiber z)]
    have h := ENNReal.toReal_mono (measure_ne_top ν.variation (g ⁻¹' {z} ∩ s))
      (Barron.VectorMeasure.enorm_apply_le_variation ν (g ⁻¹' {z} ∩ s))
    rw [toReal_enorm, hval, norm_smul,
      Real.norm_of_nonneg measureReal_nonneg] at h
    simpa only [measureReal_restrict_apply (g.measurableSet_fiber z),
      measureReal_def] using h
  calc
    ∫ x in s, ‖g x‖ ∂μ = (g.map norm).integral (μ.restrict s) :=
      (SimpleFunc.integral_eq_integral (g.map norm) hg.norm.restrict).symm
    _ = ∑ z ∈ g.range, (μ.restrict s).real (g ⁻¹' {z}) * ‖z‖ := by
      rw [g.map_integral norm hg.restrict norm_zero]
      rfl
    _ ≤ ∑ z ∈ g.range, (ν.variation.restrict s).real (g ⁻¹' {z}) :=
      Finset.sum_le_sum fun z _ => hterm z
    _ = (ν.variation s).toReal := by
      simp only [measureReal_def]
      rw [← ENNReal.toReal_sum (fun z _ => measure_ne_top _ _),
        g.sum_range_measure_preimage_singleton, Measure.restrict_apply_univ]

/-- The variation upper bound in real-valued form on a measurable set. -/
theorem variation_withDensity_apply_le_integral_norm (hf : Integrable f μ)
    {s : Set X} (hs : MeasurableSet s) :
    ((μ.withDensityᵥ f).variation s).toReal ≤ ∫ x in s, ‖f x‖ ∂μ := by
  have h := variation_withDensity_le hf s
  rw [withDensity_apply _ hs] at h
  simp only [ofReal_norm_eq_enorm] at h
  rw [integral_norm_eq_lintegral_enorm hf.restrict.aestronglyMeasurable]
  exact ENNReal.toReal_mono (hasFiniteIntegral_iff_enorm.mp hf.restrict.2).ne h

/-- Variation on a set is controlled by the variation of a second measure
and of their difference. -/
theorem variation_apply_le_add_sub (ν η : MeasureTheory.ComplexMeasure X) (s : Set X) :
    (η.variation s).toReal ≤ (ν.variation s).toReal + ((ν - η).variation s).toReal := by
  letI := isFiniteMeasure_variation ν
  letI := isFiniteMeasure_variation (ν - η)
  have h := variation_sub_le ν (ν - η) s
  rw [sub_sub_cancel, Measure.add_apply] at h
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h
  rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr

/-- Changing an integrable density changes its variation on a set by at
most the `L¹` distance of the two densities on that set. -/
theorem variation_withDensity_apply_le_add_integral_norm (hf : Integrable f μ)
    (hg : Integrable g μ) {s : Set X} (hs : MeasurableSet s) :
    ((μ.withDensityᵥ g).variation s).toReal ≤
      ((μ.withDensityᵥ f).variation s).toReal + ∫ x in s, ‖f x - g x‖ ∂μ := by
  have h := variation_apply_le_add_sub (μ.withDensityᵥ f) (μ.withDensityᵥ g) s
  rw [← withDensityᵥ_sub hf hg] at h
  have hd := variation_withDensity_apply_le_integral_norm (hf.sub hg) hs
  simp only [Pi.sub_apply] at hd
  exact le_trans h (add_le_add (le_refl _) hd)

/-- The reverse density-variation inequality follows by approximation in `L¹`. -/
theorem integral_norm_le_variation_withDensity (hf : Integrable f μ)
    {s : Set X} (hs : MeasurableSet s) :
    ∫ x in s, ‖f x‖ ∂μ ≤ ((μ.withDensityᵥ f).variation s).toReal := by
  apply _root_.le_of_forall_pos_le_add
  intro ε hε
  have hεhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨g, hdist, hg_mem⟩ := (memLp_one_iff_integrable.mpr hf).exists_simpleFunc_eLpNorm_sub_lt
    ENNReal.one_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hεhalf)
  have hg : Integrable g μ := memLp_one_iff_integrable.mp hg_mem
  have hdiff : Integrable (f - (g : X → ℂ)) μ := hf.sub hg
  have herr : ∫ x, ‖f x - g x‖ ∂μ < ε / 2 := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm hdiff] at hdist
    exact (ENNReal.ofReal_lt_ofReal_iff hεhalf).mp hdist
  have herr_s : ∫ x in s, ‖f x - g x‖ ∂μ ≤ ∫ x, ‖f x - g x‖ ∂μ :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => norm_nonneg _) hdiff.norm
  have hv := variation_withDensity_apply_le_add_integral_norm hf hg hs
  have hnorm : ∫ x in s, ‖f x‖ ∂μ ≤
      ∫ x in s, ‖g x‖ ∂μ + ∫ x in s, ‖f x - g x‖ ∂μ := by
    have ha := integral_add (hg.norm.restrict (s := s)) (hdiff.norm.restrict (s := s))
    simp only [Pi.sub_apply] at ha
    rw [← ha]
    apply integral_mono hf.norm.restrict (hg.norm.add hdiff.norm).restrict
    intro x
    exact norm_le_insert' _ _
  have hg_lower := integral_norm_simpleFunc_le_variation g hg hs
  linarith only [hnorm, hg_lower, hv, herr_s, herr]

/-- The total variation of the complex measure with an integrable density is
exactly the positive measure with density equal to its modulus. -/
theorem variation_withDensity (hf : Integrable f μ) :
    (μ.withDensityᵥ f).variation =
      μ.withDensity (fun x => ENNReal.ofReal ‖f x‖) := by
  apply Measure.ext
  intro s hs
  apply le_antisymm (variation_withDensity_le hf s)
  rw [withDensity_apply _ hs]
  simp only [ofReal_norm_eq_enorm]
  rw [← ofReal_integral_norm_eq_lintegral_enorm hf.restrict]
  exact (ENNReal.ofReal_le_ofReal (integral_norm_le_variation_withDensity hf hs)).trans
    ENNReal.ofReal_toReal_le

/-- The variation of an integrable complex density on a measurable set equals
the integral of its modulus on that set. -/
theorem variation_withDensity_apply_eq_integral_norm (hf : Integrable f μ)
    {s : Set X} (hs : MeasurableSet s) :
    ((μ.withDensityᵥ f).variation s).toReal = ∫ x in s, ‖f x‖ ∂μ :=
  le_antisymm (variation_withDensity_apply_le_integral_norm hf hs)
    (integral_norm_le_variation_withDensity hf hs)

/-- The actual total-variation norm of a density measure equals the `L¹` norm
of its density, with no finiteness assumption on the underlying measure. -/
theorem norm_withDensity (hf : Integrable f μ) :
    ‖μ.withDensityᵥ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [norm_eq_variation, variation_withDensity_apply_eq_integral_norm hf MeasurableSet.univ,
    Measure.restrict_univ]

end Barron.ComplexMeasure

end
