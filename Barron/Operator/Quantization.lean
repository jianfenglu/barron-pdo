module

public import Barron.Analysis.WeightSchwartz
public import Barron.Symbol.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The absolutely convergent classical quantization integral

Equation (3.1) on manuscript page 9 defines the classical quantization for
`a ∈ S^m_{1,0}` and native Schwartz input. This module first proves frequency
integrability from the actual classical symbol estimate and the Schwartz
integrability of every real-order weighted angular Fourier transform. It then
defines the literal integral, proves complex linearity, a uniform bound and
spatial continuity, and bundles the resulting bounded continuous function.
The resulting map is continuous from Schwartz space to the supremum-norm
topology, by domination with the native L¹ norm of the weighted transform.

The output is not yet asserted to be Schwartz. Schwartz preservation,
continuity from Schwartz space to itself, the formal transpose and the extension
to tempered distributions in Proposition 3.1 remain separate obligations.
No conjugation is introduced. All real symbol orders and dimension zero
are retained.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction Topology

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ}

/-- Every real-order weighted modulus of a Schwartz angular transform is integrable. -/
theorem integrable_weight_angularFourier (m : ℝ)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      weight m ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖) := by
  apply (weightSchwartzCLM m (angularFourier (EuclideanSpace ℝ (Fin d)) u)).integrable.norm.congr
  filter_upwards [] with ξ
  rw [weightSchwartzCLM_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (weight_nonneg m ξ)]

private theorem norm_quantization_integrand_le {m C : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hC : ∀ x ξ, ‖a x ξ‖ ≤ C * weight m ξ)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖planeWave ξ x * a x ξ * angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖ ≤
      C * (weight m ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖) := by
  rw [norm_mul, norm_mul, norm_planeWave, one_mul]
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right (hC x ξ)
      (norm_nonneg (angularFourier (EuclideanSpace ℝ (Fin d)) u ξ))

/-- The integral in (3.1) is genuinely absolutely convergent on its source domain. -/
theorem integrable_classicalQuantization_integrand {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ => planeWave ξ x * a x ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) := by
  obtain ⟨C, _, hC⟩ := ha.exists_bound
  have hcont : Continuous (fun ξ => planeWave ξ x * a x ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) :=
    ((continuous_planeWave_frequency x).mul (ha.contDiff_frequency x).continuous).mul
      (angularFourier (EuclideanSpace ℝ (Fin d)) u).continuous
  apply ((integrable_weight_angularFourier m u).const_mul C).mono' hcont.aestronglyMeasurable
  exact ae_of_all _ fun ξ => norm_quantization_integrand_le hC u x ξ

/-- The literal angular quantization (3.1), on the actual classical-symbol domain. -/
def classicalQuantization {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (_ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
    ∫ ξ, planeWave ξ x * a x ξ * angularFourier (EuclideanSpace ℝ (Fin d)) u ξ

/-- The exact source formula, with its positive phase and inverse angular normalization. -/
theorem classicalQuantization_eq_integral {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantization ha u x =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a x ξ *
          angularFourier (EuclideanSpace ℝ (Fin d)) u ξ := rfl

/-- The value is independent of which valid symbol order or membership proof is supplied. -/
theorem classicalQuantization_order_independent {m n : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (ha' : IsClassicalSymbol n a) :
    classicalQuantization ha = classicalQuantization ha' := rfl

/-- Quantization preserves addition of native Schwartz inputs. -/
theorem classicalQuantization_add {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u v : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantization ha (u + v) x =
      classicalQuantization ha u x + classicalQuantization ha v x := by
  simp only [classicalQuantization, map_add, SchwartzMap.add_apply, mul_add]
  rw [integral_add (integrable_classicalQuantization_integrand ha u x)
    (integrable_classicalQuantization_integrand ha v x), mul_add]

/-- Quantization is linear over the complex scalars, without conjugating the input. -/
theorem classicalQuantization_smul {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (z : ℂ) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantization ha (z • u) x = z * classicalQuantization ha u x := by
  simp only [classicalQuantization, map_smul, SchwartzMap.smul_apply, smul_eq_mul]
  calc
    _ = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, z * (planeWave ξ x * a x ξ *
          angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with ξ
      ring
    _ = _ := by rw [integral_const_mul]; ring

/-- Any classical growth constant gives the corresponding uniform pointwise integral bound. -/
theorem norm_classicalQuantization_le_of_bound {m C : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (hC : ∀ x ξ, ‖a x ξ‖ ≤ C * weight m ξ)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖classicalQuantization ha u x‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * C *
      ∫ ξ, weight m ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖ := by
  have hc : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := by positivity
  rw [classicalQuantization, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc
    _ ≤ ((2 * Real.pi) ^ d)⁻¹ *
        ∫ ξ, C * (weight m ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖) :=
      mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le ((integrable_weight_angularFourier m u).const_mul C)
          (ae_of_all _ fun ξ => norm_quantization_integrand_le hC u x ξ)) hc
    _ = _ := by rw [integral_const_mul, mul_assoc]

/-- The source symbol condition supplies one bound before the variable input and spatial point. -/
theorem exists_classicalQuantization_bound {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (x : EuclideanSpace ℝ (Fin d)),
      ‖classicalQuantization ha u x‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * C *
        ∫ ξ, weight m ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖ := by
  obtain ⟨C, hCnonneg, hC⟩ := ha.exists_bound
  exact ⟨C, hCnonneg, norm_classicalQuantization_le_of_bound ha hC⟩

/-- Genuine integrable domination proves spatial continuity of the quantization integral. -/
theorem continuous_classicalQuantization {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Continuous (classicalQuantization ha u) := by
  obtain ⟨C, _, hC⟩ := ha.exists_bound
  unfold classicalQuantization
  apply continuous_const.mul
  apply continuous_of_dominated
    (bound := fun ξ => C * (weight m ξ *
      ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖))
  · intro x
    exact (integrable_classicalQuantization_integrand ha u x).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun ξ => norm_quantization_integrand_le hC u x ξ
  · exact (integrable_weight_angularFourier m u).const_mul C
  · exact ae_of_all _ fun ξ =>
      ((continuous_planeWave ξ).mul (ha.contDiff_spatial ξ).continuous).mul continuous_const

/-- The actual quantization, bundled only with the continuity and boundedness proved above. -/
def classicalQuantizationBCF {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  _root_.BoundedContinuousFunction.ofNormedAddCommGroup (classicalQuantization ha u)
    (continuous_classicalQuantization ha u)
    (((2 * Real.pi) ^ d)⁻¹ * ha.exists_bound.choose *
      ∫ ξ, weight m ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖)
    (norm_classicalQuantization_le_of_bound ha ha.exists_bound.choose_spec.2 u)

@[simp]
theorem classicalQuantizationBCF_apply {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationBCF ha u x = classicalQuantization ha u x := rfl

/-- The same source-produced constant uniformly bounds the actual supremum norm. -/
theorem exists_classicalQuantizationBCF_bound {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ‖classicalQuantizationBCF ha u‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * C *
        ∫ ξ, weight m ξ * ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖ := by
  obtain ⟨C, hCnonneg, hC⟩ := ha.exists_bound
  refine ⟨C, hCnonneg, fun u => ?_⟩
  have hw : 0 ≤ ∫ ξ, weight m ξ *
      ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖ :=
    integral_nonneg fun ξ => mul_nonneg (weight_nonneg m ξ) (norm_nonneg _)
  apply (_root_.BoundedContinuousFunction.norm_le
    (mul_nonneg (mul_nonneg (by positivity) hCnonneg) hw)).mpr
  exact norm_classicalQuantization_le_of_bound ha hC u

/-- Changing the admissible symbol order does not change the bounded continuous output. -/
theorem classicalQuantizationBCF_order_independent {m n : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (ha' : IsClassicalSymbol n a)
    (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    classicalQuantizationBCF ha u = classicalQuantizationBCF ha' u := by
  ext x
  rfl

/-- The integral construction is a complex linear map into actual bounded continuous functions. -/
def classicalQuantizationLM {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] (EuclideanSpace ℝ (Fin d) →ᵇ ℂ) where
  toFun := classicalQuantizationBCF ha
  map_add' u v := by
    ext x
    exact classicalQuantization_add ha u v x
  map_smul' z u := by
    ext x
    exact classicalQuantization_smul ha z u x

@[simp]
theorem classicalQuantizationLM_apply {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationLM ha u x = classicalQuantization ha u x := rfl

/-- The native Schwartz topology controls the output supremum norm through a genuine L¹ map. -/
theorem continuous_classicalQuantizationLM {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) : Continuous (classicalQuantizationLM ha) := by
  letI : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  let T : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ]
      Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (SchwartzMap.toLpCLM ℂ ℂ 1 volume).comp
      ((weightSchwartzEquiv m).toContinuousLinearMap.comp
        (angularFourier (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap)
  have hTnorm (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      ‖T u‖ = ∫ ξ, weight m ξ *
        ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖ := by
    change ‖(weightSchwartzEquiv m
      (angularFourier (EuclideanSpace ℝ (Fin d)) u)).toLp 1 volume‖ = _
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(weightSchwartzEquiv m
      (angularFourier (EuclideanSpace ℝ (Fin d)) u)).coeFn_toLp 1 volume] with ξ hξ
    rw [hξ, weightSchwartzEquiv_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weight_nonneg m ξ)]
  obtain ⟨C, _, hC⟩ := exists_classicalQuantizationBCF_bound ha
  have hbound (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      ‖classicalQuantizationLM ha u‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * C * ‖T u‖ := by
    rw [hTnorm u]
    exact hC u
  apply continuous_of_continuousAt_zero (classicalQuantizationLM ha)
  change Filter.Tendsto (classicalQuantizationLM ha) (𝓝 0)
    (𝓝 (classicalQuantizationLM ha 0))
  rw [map_zero]
  apply squeeze_zero_norm hbound
  have hdom : Continuous (fun u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) =>
      ((2 * Real.pi) ^ d)⁻¹ * C * ‖T u‖) :=
    continuous_const.mul T.continuous.norm
  simpa only [map_zero, norm_zero, mul_zero] using
    hdom.tendsto (0 : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))

/-- Classical quantization as an actual continuous complex linear map to bounded continuous output. -/
def classicalQuantizationCLM {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] (EuclideanSpace ℝ (Fin d) →ᵇ ℂ) where
  toLinearMap := classicalQuantizationLM ha
  cont := continuous_classicalQuantizationLM ha

@[simp]
theorem classicalQuantizationCLM_apply {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationCLM ha u x = classicalQuantization ha u x := rfl

/-- The continuous linear operator depends on the symbol, not its chosen admissible order. -/
theorem classicalQuantizationCLM_order_independent {m n : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (ha' : IsClassicalSymbol n a) :
    classicalQuantizationCLM ha = classicalQuantizationCLM ha' := by
  ext u x
  rfl

end Barron.Operator

end
