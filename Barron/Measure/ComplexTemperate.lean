module

public import Barron.Measure.ComplexIntegral
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Finite complex measures as tempered distributions

Every actual finite complex measure defines a tempered distribution through
its proved integrable Radon–Nikodym density against its variation. The
construction uses the native continuous embedding of `L¹` into tempered
distributions. Its evaluation is the bilinear integral against the complex
measure, with no conjugation of the Schwartz test.

In finite-dimensional real spaces the distribution determines the measure.
Dimension zero is allowed. The total-variation topology on the measure space
is kept separate from the topology inherited through its distribution image.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace Barron.ComplexMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The displayed pairing integrand is genuinely integrable for every Schwartz test. -/
theorem integrable_schwartz_mul_rnDeriv (c : MeasureTheory.ComplexMeasure E)
    (φ : 𝓢(E, ℂ)) :
    Integrable (fun x => φ x * c.rnDeriv c.variation x) c.variation :=
  (c.integrable_rnDeriv c.variation).bdd_mul φ.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (SchwartzMap.norm_le_seminorm ℂ φ))

/-- The actual tempered distribution of a finite complex measure. -/
def toTemperedDistribution (c : MeasureTheory.ComplexMeasure E) :
    TemperedDistribution E ℂ :=
  letI := isFiniteMeasure_variation c
  Lp.toTemperedDistribution
    ((memLp_one_iff_integrable.mpr (c.integrable_rnDeriv c.variation)).toLp
      (c.rnDeriv c.variation))

/-- Evaluation is integration against the proved density, with bilinear pairing. -/
@[simp]
theorem toTemperedDistribution_apply (c : MeasureTheory.ComplexMeasure E)
    (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution c φ =
      ∫ x, φ x * c.rnDeriv c.variation x ∂c.variation := by
  letI := isFiniteMeasure_variation c
  rw [toTemperedDistribution, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(memLp_one_iff_integrable.mpr
    (c.integrable_rnDeriv c.variation)).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

/-- Evaluation agrees with the integral against the actual complex measure. -/
theorem toTemperedDistribution_apply_integral (c : MeasureTheory.ComplexMeasure E)
    (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution c φ = integral c φ :=
  toTemperedDistribution_apply c φ

/-- The bilinear integral formula uniquely determines the constructed distribution. -/
theorem toTemperedDistribution_unique (c : MeasureTheory.ComplexMeasure E)
    (T : TemperedDistribution E ℂ)
    (hT : ∀ φ : 𝓢(E, ℂ),
      T φ = ∫ x, φ x * c.rnDeriv c.variation x ∂c.variation) :
    T = toTemperedDistribution c := by
  apply DFunLike.ext
  intro φ
  exact (hT φ).trans (toTemperedDistribution_apply c φ).symm

/-- The zero complex measure induces the zero tempered distribution. -/
@[simp]
theorem toTemperedDistribution_zero :
    toTemperedDistribution (0 : MeasureTheory.ComplexMeasure E) = 0 := by
  ext φ
  rw [toTemperedDistribution_apply, variation_zero, integral_zero_measure]
  rfl

/-- The distribution construction preserves addition of complex measures. -/
theorem toTemperedDistribution_add (c d : MeasureTheory.ComplexMeasure E) :
    toTemperedDistribution (c + d) = toTemperedDistribution c + toTemperedDistribution d := by
  apply DFunLike.ext
  intro φ
  change toTemperedDistribution (c + d) φ =
    toTemperedDistribution c φ + toTemperedDistribution d φ
  rw [toTemperedDistribution_apply_integral, toTemperedDistribution_apply_integral,
    toTemperedDistribution_apply_integral]
  exact integral_add_measure c d φ.continuous.measurable.stronglyMeasurable
    (SchwartzMap.norm_le_seminorm ℂ φ)

/-- The construction preserves the actual complex scalar multiplication. -/
theorem toTemperedDistribution_smul (z : ℂ) (c : MeasureTheory.ComplexMeasure E) :
    toTemperedDistribution (z • c) = z • toTemperedDistribution c := by
  apply DFunLike.ext
  intro φ
  change toTemperedDistribution (z • c) φ = z * toTemperedDistribution c φ
  rw [toTemperedDistribution_apply_integral, toTemperedDistribution_apply_integral]
  exact integral_smul_measure z c φ

/-- The canonical complex-linear map from finite complex measures to distributions. -/
def toTemperedDistributionLM :
    MeasureTheory.ComplexMeasure E →ₗ[ℂ] TemperedDistribution E ℂ where
  toFun := toTemperedDistribution
  map_add' := toTemperedDistribution_add
  map_smul' := toTemperedDistribution_smul

@[simp]
theorem toTemperedDistributionLM_apply (c : MeasureTheory.ComplexMeasure E) :
    toTemperedDistributionLM c = toTemperedDistribution c := rfl

/-- Subtraction is preserved on the actual complex-measure carrier. -/
theorem toTemperedDistribution_sub (c d : MeasureTheory.ComplexMeasure E) :
    toTemperedDistribution (c - d) = toTemperedDistribution c - toTemperedDistribution d :=
  toTemperedDistributionLM.map_sub c d

/-- The zeroth Schwartz seminorm bounds evaluation by the exact TV norm. -/
theorem norm_toTemperedDistribution_apply_le (c : MeasureTheory.ComplexMeasure E)
    (φ : 𝓢(E, ℂ)) :
    ‖toTemperedDistribution c φ‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ * ‖c‖ := by
  rw [toTemperedDistribution_apply_integral]
  exact norm_integral_le c (SchwartzMap.norm_le_seminorm ℂ φ)

/-- The distribution map is continuous from TV norm to the pointwise distribution topology. -/
def toTemperedDistributionCLM :
    MeasureTheory.ComplexMeasure E →L[ℂ] TemperedDistribution E ℂ where
  toLinearMap := toTemperedDistributionLM
  cont := by
    apply PointwiseConvergenceCLM.continuous_of_continuous_eval
    intro φ
    let L : MeasureTheory.ComplexMeasure E →ₗ[ℂ] ℂ :=
      (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).toLinearMap.comp
        toTemperedDistributionLM
    exact (L.mkContinuous (SchwartzMap.seminorm ℂ 0 0 φ)
      (fun c => norm_toTemperedDistribution_apply_le c φ)).continuous

@[simp]
theorem toTemperedDistributionCLM_apply (c : MeasureTheory.ComplexMeasure E) :
    toTemperedDistributionCLM c = toTemperedDistribution c := rfl

/-- TV convergence of finite complex measures gives convergence of their distributions. -/
theorem continuous_toTemperedDistribution :
    Continuous (toTemperedDistribution (E := E)) :=
  toTemperedDistributionCLM.continuous

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- A finite complex measure vanishes exactly when its distribution vanishes. -/
@[simp]
theorem toTemperedDistribution_eq_zero_iff (c : MeasureTheory.ComplexMeasure E) :
    toTemperedDistribution c = 0 ↔ c = 0 := by
  constructor
  · intro hc
    letI := isFiniteMeasure_variation c
    let hLp := memLp_one_iff_integrable.mpr (c.integrable_rnDeriv c.variation)
    let g : Lp ℂ 1 c.variation := hLp.toLp (c.rnDeriv c.variation)
    have hg : Lp.toTemperedDistributionCLM ℂ c.variation 1 g = 0 := hc
    have hker := Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := c.variation) (p := 1)
    rw [LinearMap.ker_eq_bot', ContinuousLinearMap.coe_coe] at hker
    have hgzero : g = 0 := hker g hg
    have hrnzero : c.rnDeriv c.variation =ᵐ[c.variation] 0 :=
      hLp.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hgzero)
    rw [← withDensity_rnDeriv_variation c, WithDensityᵥEq.congr_ae hrnzero,
      withDensityᵥ_zero]
  · rintro rfl
    exact toTemperedDistribution_zero

/-- The tempered distribution determines the finite complex measure uniquely. -/
theorem toTemperedDistribution_injective :
    Function.Injective (toTemperedDistribution (E := E)) := by
  intro c d h
  apply sub_eq_zero.mp
  apply (toTemperedDistribution_eq_zero_iff (c - d)).mp
  rw [toTemperedDistribution_sub, h, sub_self]

/-- Equality of the distributions is exactly equality of their finite complex measures. -/
@[simp]
theorem toTemperedDistribution_inj (c d : MeasureTheory.ComplexMeasure E) :
    toTemperedDistribution c = toTemperedDistribution d ↔ c = d :=
  toTemperedDistribution_injective.eq_iff

end FiniteDimensional

end Barron.ComplexMeasure

end
