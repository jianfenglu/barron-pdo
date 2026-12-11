module

public import Barron.Fourier.PlaneWave
public import Barron.Fourier.RadonOrder
public import Barron.Analysis.BoundedContinuousDistribution
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier–Stieltjes inversion and bounded continuous representatives

A native finite complex measure has an actual inverse Fourier–Stieltjes
function, with the angular inverse factor `(2π)⁻ᵈ`. Its continuity follows
from dominated convergence, and its uniform norm is bounded by that factor
times total variation. A product-integrability proof and Fubini identify the
regular distribution of this function with the actual inverse angular Fourier
transform of the measure distribution.

For a nonnegative order, lowering the intrinsic Fourier measure to order zero
gives an actual finite measure without changing it locally. Composition yields
an injective continuous linear map from Fourier–Radon space to bounded
continuous functions, with the exact source norm bound. Dimension zero and
arbitrary complex scalars are retained.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap BoundedContinuousFunction

namespace Barron

namespace Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angular plane wave is continuous in its frequency variable. -/
theorem continuous_planeWave_frequency (x : E) : Continuous (fun ξ => planeWave ξ x) := by
  unfold planeWave
  fun_prop

variable [MeasurableSpace E] [BorelSpace E]

/-- The actual inverse Fourier–Stieltjes integral of a native finite complex measure. -/
def inverseStieltjes (c : MeasureTheory.ComplexMeasure E) (x : E) : ℂ :=
  ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
    ComplexMeasure.integral c (fun ξ => planeWave ξ x)

/-- The RN form of each pointwise Fourier–Stieltjes integral is genuinely integrable. -/
theorem integrable_inverseStieltjes_pairing (c : MeasureTheory.ComplexMeasure E) (x : E) :
    Integrable (fun ξ => planeWave ξ x * c.rnDeriv c.variation ξ) c.variation :=
  ComplexMeasure.integrable_mul_rnDeriv c c.variation
    (continuous_planeWave_frequency x).measurable.stronglyMeasurable
    (fun ξ => (norm_planeWave ξ x).le)

/-- Dominated convergence proves continuity of the actual inverse integral. -/
theorem continuous_inverseStieltjes (c : MeasureTheory.ComplexMeasure E) :
    Continuous (inverseStieltjes c) := by
  unfold inverseStieltjes
  apply continuous_const.mul
  unfold ComplexMeasure.integral
  apply continuous_of_dominated (bound := fun ξ => ‖c.rnDeriv c.variation ξ‖)
  · intro x
    exact (integrable_inverseStieltjes_pairing c x).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun ξ => by rw [norm_mul, norm_planeWave, one_mul]
  · exact (c.integrable_rnDeriv c.variation).norm
  · exact ae_of_all _ fun ξ => (continuous_planeWave ξ).mul continuous_const

omit [BorelSpace E] in
/-- The pointwise norm is bounded by normalized total variation. -/
theorem norm_inverseStieltjes_le (c : MeasureTheory.ComplexMeasure E) (x : E) :
    ‖inverseStieltjes c x‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * ‖c‖ := by
  have ha : 0 ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ := by positivity
  rw [inverseStieltjes, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  simpa only [one_mul] using
    ComplexMeasure.norm_integral_le c (fun ξ => (norm_planeWave ξ x).le)

/-- The inverse integral, bundled with its proved continuity and uniform bound. -/
def inverseStieltjesBCF (c : MeasureTheory.ComplexMeasure E) : E →ᵇ ℂ :=
  _root_.BoundedContinuousFunction.ofNormedAddCommGroup (inverseStieltjes c)
    (continuous_inverseStieltjes c) (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * ‖c‖)
    (norm_inverseStieltjes_le c)

@[simp]
theorem inverseStieltjesBCF_apply (c : MeasureTheory.ComplexMeasure E) (x : E) :
    inverseStieltjesBCF c x = inverseStieltjes c x := rfl

/-- The actual supremum norm satisfies the same normalized total-variation bound. -/
theorem norm_inverseStieltjesBCF_le (c : MeasureTheory.ComplexMeasure E) :
    ‖inverseStieltjesBCF c‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * ‖c‖ :=
  (_root_.BoundedContinuousFunction.norm_le (by positivity)).mpr (norm_inverseStieltjes_le c)

/-- The bounded continuous inverse transform preserves addition of actual measures. -/
theorem inverseStieltjesBCF_add (c d : MeasureTheory.ComplexMeasure E) :
    inverseStieltjesBCF (c + d) = inverseStieltjesBCF c + inverseStieltjesBCF d := by
  ext x
  change _ * ComplexMeasure.integral (c + d) (fun ξ => planeWave ξ x) =
    _ * ComplexMeasure.integral c (fun ξ => planeWave ξ x) +
      _ * ComplexMeasure.integral d (fun ξ => planeWave ξ x)
  rw [ComplexMeasure.integral_add_measure c d
    (continuous_planeWave_frequency x).measurable.stronglyMeasurable
    (fun ξ => (norm_planeWave ξ x).le), mul_add]

/-- The inverse transform preserves complex scalar multiplication of actual measures. -/
theorem inverseStieltjesBCF_smul (z : ℂ) (c : MeasureTheory.ComplexMeasure E) :
    inverseStieltjesBCF (z • c) = z • inverseStieltjesBCF c := by
  ext x
  change _ * ComplexMeasure.integral (z • c) (fun ξ => planeWave ξ x) =
    z * (_ * ComplexMeasure.integral c (fun ξ => planeWave ξ x))
  rw [ComplexMeasure.integral_smul_measure]
  ring

/-- The inverse Fourier–Stieltjes transform is a bounded complex-linear map. -/
def inverseStieltjesCLM : MeasureTheory.ComplexMeasure E →L[ℂ] (E →ᵇ ℂ) :=
  ({ toFun := inverseStieltjesBCF
     map_add' := inverseStieltjesBCF_add
     map_smul' := inverseStieltjesBCF_smul } :
    MeasureTheory.ComplexMeasure E →ₗ[ℂ] (E →ᵇ ℂ)).mkContinuous
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹) norm_inverseStieltjesBCF_le

@[simp]
theorem inverseStieltjesCLM_apply (c : MeasureTheory.ComplexMeasure E) :
    inverseStieltjesCLM c = inverseStieltjesBCF c := rfl

/-- The inverse-transform operator norm retains the exact angular normalization. -/
theorem norm_inverseStieltjesCLM_le :
    ‖inverseStieltjesCLM (E := E)‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

variable [FiniteDimensional ℝ E]

/-- The full Schwartz/measure product kernel is integrable before invoking Fubini. -/
theorem integrable_inverseStieltjes_kernel (c : MeasureTheory.ComplexMeasure E)
    (φ : 𝓢(E, ℂ)) :
    Integrable (fun p : E × E => φ p.1 *
      (planeWave p.2 p.1 * c.rnDeriv c.variation p.2)) (volume.prod c.variation) := by
  have hp : Integrable (fun p : E × E => φ p.1 * c.rnDeriv c.variation p.2)
      (volume.prod c.variation) :=
    (φ.integrable (μ := volume)).mul_prod (c.integrable_rnDeriv c.variation)
  have hc : Continuous (fun p : E × E => planeWave p.2 p.1) := by
    unfold planeWave
    fun_prop
  have hi := hp.bdd_mul hc.aestronglyMeasurable
    (ae_of_all _ fun p => (norm_planeWave p.2 p.1).le)
  apply hi.congr
  filter_upwards [] with p
  ring

/-- Fubini identifies the unnormalized inverse integral against every Schwartz test. -/
theorem integral_schwartz_mul_complexIntegral (c : MeasureTheory.ComplexMeasure E)
    (φ : 𝓢(E, ℂ)) :
    (∫ x, φ x * ComplexMeasure.integral c (fun ξ => planeWave ξ x)) =
      ∫ ξ, (∫ x, planeWave ξ x * φ x) * c.rnDeriv c.variation ξ ∂c.variation := by
  letI := ComplexMeasure.isFiniteMeasure_variation c
  calc
    _ = ∫ x, ∫ ξ, φ x * (planeWave ξ x * c.rnDeriv c.variation ξ) ∂c.variation := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (integral_const_mul (φ x) _).symm
    _ = ∫ ξ, (∫ x, φ x * (planeWave ξ x * c.rnDeriv c.variation ξ)) ∂c.variation :=
      integral_integral_swap (integrable_inverseStieltjes_kernel c φ)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

/-- The normalized inverse pairing is exactly the existing inverse Schwartz transform pairing. -/
theorem integral_schwartz_mul_inverseStieltjes (c : MeasureTheory.ComplexMeasure E)
    (φ : 𝓢(E, ℂ)) :
    (∫ x, φ x * inverseStieltjes c x) =
      ComplexMeasure.toTemperedDistribution c ((angularFourier E).symm φ) := by
  let a : ℂ := ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ)
  calc
    _ = a * (∫ x, φ x * ComplexMeasure.integral c (fun ξ => planeWave ξ x)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      change φ x * (a * _) = a * (φ x * _)
      ring
    _ = a * ∫ ξ, (∫ x, planeWave ξ x * φ x) * c.rnDeriv c.variation ξ ∂c.variation := by
      rw [integral_schwartz_mul_complexIntegral]
    _ = _ := by
      rw [ComplexMeasure.toTemperedDistribution_apply, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [angularFourier_symm_apply_eq_integral, Complex.real_smul]
      change a * ((∫ x, planeWave ξ x * φ x) * c.rnDeriv c.variation ξ) =
        (a * (∫ x, planeWave ξ x * φ x)) * c.rnDeriv c.variation ξ
      ring

/-- The represented regular distribution is the actual inverse angular Fourier transform. -/
theorem toTemperedDistribution_inverseStieltjesBCF (c : MeasureTheory.ComplexMeasure E) :
    Barron.BoundedContinuousFunction.toTemperedDistribution volume (inverseStieltjesBCF c) =
      (angularFourierDistribution E).symm (ComplexMeasure.toTemperedDistribution c) := by
  ext φ
  rw [Barron.BoundedContinuousFunction.toTemperedDistribution_apply,
    angularFourierDistribution_symm_apply]
  exact integral_schwartz_mul_inverseStieltjes c φ

/-- Equality of the bounded continuous inverse transforms determines the actual finite measures. -/
theorem inverseStieltjesBCF_injective : Function.Injective (inverseStieltjesBCF (E := E)) := by
  intro c d h
  apply ComplexMeasure.toTemperedDistribution_injective
  apply (angularFourierDistribution E).symm.injective
  rw [← toTemperedDistribution_inverseStieltjesBCF c,
    ← toTemperedDistribution_inverseStieltjesBCF d, h]

end Fourier

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- At nonnegative order the actual Fourier measure admits native finite reconstruction. -/
def finiteFourierMeasure (hs : 0 ≤ s) (u : FourierRadon s E) : MeasureTheory.ComplexMeasure E :=
  WeightedMeasure.toFinite (WeightedMeasure.inclusion hs (fourierMeasure u))

/-- Finite reconstruction retains the exact intrinsic local Fourier measure. -/
theorem ofComplexMeasure_finiteFourierMeasure (hs : 0 ≤ s) (u : FourierRadon s E) :
    LocalComplexMeasure.ofComplexMeasure (finiteFourierMeasure hs u) = (fourierMeasure u).1 := by
  rw [finiteFourierMeasure, WeightedMeasure.ofComplexMeasure_toFinite,
    WeightedMeasure.inclusion_apply_val, LocalComplexMeasure.reweight_zero]

/-- Total variation of the finite Fourier measure is at most the source weighted norm. -/
theorem norm_finiteFourierMeasure_le (hs : 0 ≤ s) (u : FourierRadon s E) :
    ‖finiteFourierMeasure hs u‖ ≤ ‖u‖ := by
  rw [finiteFourierMeasure, WeightedMeasure.norm_toFinite, norm_eq_fourierMeasure]
  exact WeightedMeasure.norm_inclusion_le hs (fourierMeasure u)

/-- The bounded continuous representative is the actual inverse Fourier–Stieltjes function. -/
def toBoundedContinuous (hs : 0 ≤ s) (u : FourierRadon s E) : E →ᵇ ℂ :=
  Fourier.inverseStieltjesBCF (finiteFourierMeasure hs u)

/-- The representative retains the paper's literal normalized integral formula. -/
theorem toBoundedContinuous_apply (hs : 0 ≤ s) (u : FourierRadon s E) (x : E) :
    toBoundedContinuous hs u x =
      ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        ComplexMeasure.integral (finiteFourierMeasure hs u) (fun ξ => Fourier.planeWave ξ x) := rfl

/-- The literal supremum norm satisfies the exact bound in Proposition 2.6. -/
theorem norm_toBoundedContinuous_le (hs : 0 ≤ s) (u : FourierRadon s E) :
    ‖toBoundedContinuous hs u‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * ‖u‖ :=
  (Fourier.norm_inverseStieltjesBCF_le _).trans
    (mul_le_mul_of_nonneg_left (norm_finiteFourierMeasure_le hs u) (by positivity))

/-- The embedding into bounded continuous functions is complex linear and continuous. -/
def toBoundedContinuousCLM (hs : 0 ≤ s) : FourierRadon s E →L[ℂ] (E →ᵇ ℂ) :=
  Fourier.inverseStieltjesCLM.comp
    ((WeightedMeasure.finiteLinearIsometryEquiv 0).toLinearIsometry.toContinuousLinearMap.comp
      ((WeightedMeasure.inclusionCLM hs).comp
        (fourierLinearIsometryEquiv s).toLinearIsometry.toContinuousLinearMap))

@[simp]
theorem toBoundedContinuousCLM_apply (hs : 0 ≤ s) (u : FourierRadon s E) :
    toBoundedContinuousCLM hs u = toBoundedContinuous hs u := rfl

/-- The operator norm has exactly the same angular-normalization bound. -/
theorem norm_toBoundedContinuousCLM_le (hs : 0 ≤ s) :
    ‖toBoundedContinuousCLM (E := E) hs‖ ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ :=
  (toBoundedContinuousCLM hs).opNorm_le_bound (by positivity) (norm_toBoundedContinuous_le hs)

/-- The regular distribution of the constructed function is the original Fourier–Radon element. -/
theorem toBoundedContinuous_represents (hs : 0 ≤ s) (u : FourierRadon s E) :
    Barron.BoundedContinuousFunction.toTemperedDistribution volume (toBoundedContinuous hs u) =
      u.toDistribution := by
  have hmeasure : WeightedMeasure.toTemperedDistribution (fourierMeasure u) =
      ComplexMeasure.toTemperedDistribution (finiteFourierMeasure hs u) := by
    have horder := WeightedMeasure.toTemperedDistribution_order_independent
      (s := s) (t := 0) (fourierMeasure u)
      (WeightedMeasure.inclusion hs (fourierMeasure u)) rfl
    have hzero : WeightedMeasure.toTemperedDistribution
        (WeightedMeasure.inclusion hs (fourierMeasure u)) =
        ComplexMeasure.toTemperedDistribution (finiteFourierMeasure hs u) := by
      change weightDistributionEquiv (-(0 : ℝ))
        (ComplexMeasure.toTemperedDistribution (finiteFourierMeasure hs u)) = _
      rw [neg_zero, weightDistributionEquiv_zero, ContinuousLinearEquiv.refl_apply]
    exact horder.trans hzero
  rw [toBoundedContinuous, Fourier.toTemperedDistribution_inverseStieltjesBCF,
    toDistribution_eq_inverseFourier, hmeasure]

/-- The bounded continuous representative determines the original distribution uniquely. -/
theorem toBoundedContinuous_injective (hs : 0 ≤ s) :
    Function.Injective (toBoundedContinuous (E := E) hs) := by
  intro u v h
  apply toDistribution_injective
  rw [← toBoundedContinuous_represents hs u, ← toBoundedContinuous_represents hs v, h]

/-- The continuous linear inclusion is injective on the full Fourier–Radon carrier. -/
theorem toBoundedContinuousCLM_injective (hs : 0 ≤ s) :
    Function.Injective (toBoundedContinuousCLM (E := E) hs) :=
  toBoundedContinuous_injective hs

end FourierRadon

end Barron

end
