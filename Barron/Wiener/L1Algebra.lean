module

public import Barron.Fourier.Stieltjes
public import Barron.Measure.ComplexDensityVariation
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The unitized `L¹` convolution Banach algebra

This module constructs the commutative unital complex Banach algebra
`UnitizedL1 E = ℂ × L¹(E, ℂ)` under the convolution product and the exact
norm `‖(c, f)‖ = ‖c‖ + ‖f‖_{L¹}`.

It provides:
* `L¹` convolution, its submultiplicative norm bound, commutativity, and
  associativity;
* `L¹` translation as a continuous family of linear isometries and the
  Bochner-integral representation of convolution;
* `NormedCommRing`, `NormOneClass`, `NormedAlgebra ℂ`, and `CompleteSpace`
  instances on `UnitizedL1 E`;
* the multiplicative Fourier evaluation functional and its Riemann–Lebesgue
  limit at infinity along `Filter.cocompact E`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction Pointwise

namespace Barron.Wiener

open Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Fourier evaluation on `L¹(E, ℂ)` and its injectivity -/

/-- The unnormalized inverse Fourier integral of an `L¹` function:
`fourierEvalL1 f x = ∫ ξ, e^{i x · ξ} f(ξ) dξ`. -/
def fourierEvalL1 (f : E →₁[volume] ℂ) (x : E) : ℂ :=
  ∫ ξ, planeWave ξ x * f ξ ∂(volume : Measure E)

theorem integrable_planeWave_mul_L1 (f : E →₁[volume] ℂ) (x : E) :
    Integrable (fun ξ => planeWave ξ x * f ξ) (volume : Measure E) := by
  refine (L1.integrable_coeFn f).norm.mono' ?_ ?_
  · exact (continuous_planeWave_frequency x).aestronglyMeasurable.mul
      (L1.integrable_coeFn f).aestronglyMeasurable
  · exact ae_of_all _ fun ξ => by
      rw [norm_mul, norm_planeWave, one_mul]

theorem norm_fourierEvalL1_le (f : E →₁[volume] ℂ) (x : E) :
    ‖fourierEvalL1 f x‖ ≤ ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  calc
    ‖∫ ξ, planeWave ξ x * f ξ ∂(volume : Measure E)‖
      ≤ ∫ ξ, ‖planeWave ξ x * f ξ‖ ∂(volume : Measure E) := norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖f ξ‖ ∂(volume : Measure E) := by
        simp_rw [norm_mul, norm_planeWave, one_mul]

theorem fourierEvalL1_zero (x : E) : fourierEvalL1 (0 : E →₁[volume] ℂ) x = 0 := by
  unfold fourierEvalL1
  have hz : (fun ξ => planeWave ξ x * (0 : E →₁[volume] ℂ) ξ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure E)] with ξ hξ
    simp only [hξ, Pi.zero_apply, mul_zero]
  exact (integral_congr_ae hz).trans (integral_zero E ℂ)

theorem fourierEvalL1_add (f g : E →₁[volume] ℂ) (x : E) :
    fourierEvalL1 (f + g) x = fourierEvalL1 f x + fourierEvalL1 g x := by
  unfold fourierEvalL1
  have hcongr : (fun ξ => planeWave ξ x * (f + g : E →₁[volume] ℂ) ξ) =ᵐ[volume]
      fun ξ => planeWave ξ x * f ξ + planeWave ξ x * g ξ := by
    filter_upwards [Lp.coeFn_add f g] with ξ hξ
    rw [hξ, Pi.add_apply, mul_add]
  exact (integral_congr_ae hcongr).trans
    (integral_add (integrable_planeWave_mul_L1 f x) (integrable_planeWave_mul_L1 g x))

theorem fourierEvalL1_smul (c : ℂ) (f : E →₁[volume] ℂ) (x : E) :
    fourierEvalL1 (c • f) x = c * fourierEvalL1 f x := by
  unfold fourierEvalL1
  have hcongr : (fun ξ => planeWave ξ x * (c • f : E →₁[volume] ℂ) ξ) =ᵐ[volume]
      fun ξ => c * (planeWave ξ x * f ξ) := by
    filter_upwards [Lp.coeFn_smul c f] with ξ hξ
    rw [hξ, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact (integral_congr_ae hcongr).trans (integral_const_mul c _)

/-- Pointwise Fourier evaluation at `x` as a continuous linear functional on `L¹(E, ℂ)`. -/
def fourierEvalL1CLM (x : E) : (E →₁[volume] ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => fourierEvalL1 f x
      map_add' := fun f g => fourierEvalL1_add f g x
      map_smul' := fun c f => fourierEvalL1_smul c f x }
    1
    (fun f => by simpa only [one_mul] using norm_fourierEvalL1_le f x)

@[simp]
theorem fourierEvalL1CLM_apply (x : E) (f : E →₁[volume] ℂ) :
    fourierEvalL1CLM x f = fourierEvalL1 f x := rfl

theorem inverseStieltjes_withDensityᵥ_L1 (f : E →₁[volume] ℂ) (x : E) :
    inverseStieltjes ((volume : Measure E).withDensityᵥ f) x =
      ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) * fourierEvalL1 f x := by
  have hf := L1.integrable_coeFn f
  let c : MeasureTheory.ComplexMeasure E := (volume : Measure E).withDensityᵥ f
  have hvar : c.variation ≪ volume := by
    rw [ComplexMeasure.variation_withDensity hf]
    exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hrn : c.rnDeriv volume =ᵐ[volume] f := by
    apply (c.integrable_rnDeriv volume).ae_eq_of_withDensityᵥ_eq hf
    exact ComplexMeasure.withDensity_rnDeriv_eq c volume
      (ComplexMeasure.absolutelyContinuous_of_variation_ac c hvar)
  unfold inverseStieltjes fourierEvalL1
  congr 1
  rw [ComplexMeasure.integral_eq_integral_rnDeriv c volume hvar]
  apply integral_congr_ae
  filter_upwards [hrn] with ξ hξ
  rw [hξ]

/-- Pointwise Fourier evaluation determines an `L¹` function uniquely. -/
theorem fourierEvalL1_injective :
    Function.Injective (fourierEvalL1 (E := E)) := by
  intro f g hfg
  have hst : inverseStieltjesBCF ((volume : Measure E).withDensityᵥ f) =
      inverseStieltjesBCF ((volume : Measure E).withDensityᵥ g) := by
    ext x
    simp only [inverseStieltjesBCF_apply, inverseStieltjes_withDensityᵥ_L1, congrFun hfg x]
  have hmeas : (volume : Measure E).withDensityᵥ f = (volume : Measure E).withDensityᵥ g :=
    inverseStieltjesBCF_injective hst
  exact Lp.ext ((L1.integrable_coeFn f).ae_eq_of_withDensityᵥ_eq (L1.integrable_coeFn g) hmeas)

theorem ext_of_fourierEvalL1 {f g : E →₁[volume] ℂ}
    (h : ∀ x : E, fourierEvalL1 f x = fourierEvalL1 g x) : f = g :=
  fourierEvalL1_injective (funext h)

/-- Riemann–Lebesgue lemma for `fourierEvalL1`: `fourierEvalL1 f x → 0` at infinity. -/
theorem tendsto_fourierEvalL1_cocompact (f : E →₁[volume] ℂ) :
    Tendsto (fourierEvalL1 f) (cocompact E) (𝓝 0) := by
  have hcne : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by
    simp only [ne_eq, neg_eq_zero, inv_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    exact Real.pi_ne_zero
  let scale : E ≃ₜ E := Homeomorph.smulOfNeZero (-(2 * Real.pi)⁻¹) hcne
  have hbase := tendsto_integral_exp_inner_smul_cocompact (f : E → ℂ)
  have hcomp : Tendsto (fun x : E => ∫ ξ : E, Real.fourierChar (-inner ℝ ξ (scale x)) • f ξ)
      (cocompact E) (𝓝 0) :=
    hbase.comp scale.toCocompactMap.cocompact_tendsto'
  refine hcomp.congr fun x => ?_
  unfold fourierEvalL1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 1
    unfold planeWave
    congr 1
    simp only [scale, Homeomorph.smulOfNeZero_apply, inner_smul_right, real_inner_comm ξ x]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    push_cast
    field_simp [hpi]

/-! ### `L¹` convolution -/

/-- Pointwise convolution of complex-valued functions on `E`. -/
def convFn (f g : E → ℂ) (ζ : E) : ℂ :=
  ∫ ξ, f ξ * g (ζ - ξ) ∂(volume : Measure E)

theorem convFn_eq_convolution (f g : E → ℂ) :
    convFn f g = MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℂ)
      (volume : Measure E) := rfl

theorem integrable_convFn {f g : E → ℂ} (hf : Integrable f (volume : Measure E))
    (hg : Integrable g (volume : Measure E)) :
    Integrable (convFn f g) (volume : Measure E) := by
  rw [convFn_eq_convolution]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg

theorem integral_norm_convFn_le {f g : E → ℂ} (hf : Integrable f (volume : Measure E))
    (hg : Integrable g (volume : Measure E)) :
    (∫ ζ, ‖convFn f g ζ‖ ∂(volume : Measure E)) ≤
      (∫ ξ, ‖f ξ‖ ∂(volume : Measure E)) * (∫ η, ‖g η‖ ∂(volume : Measure E)) := by
  have hprod : Integrable (fun p : E × E => ‖f p.2‖ * ‖g (p.1 - p.2)‖)
      ((volume : Measure E).prod (volume : Measure E)) := by
    have h := (hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hg).norm
    simpa only [ContinuousLinearMap.mul_apply', norm_mul] using h
  have hle : (∫ ζ, ‖convFn f g ζ‖ ∂(volume : Measure E)) ≤
      ∫ ζ, (∫ ξ, ‖f ξ‖ * ‖g (ζ - ξ)‖ ∂(volume : Measure E)) ∂(volume : Measure E) := by
    apply integral_mono (integrable_convFn hf hg).norm hprod.integral_prod_left
    intro ζ
    calc
      ‖∫ ξ, f ξ * g (ζ - ξ) ∂(volume : Measure E)‖
        ≤ ∫ ξ, ‖f ξ * g (ζ - ξ)‖ ∂(volume : Measure E) := norm_integral_le_integral_norm _
      _ = ∫ ξ, ‖f ξ‖ * ‖g (ζ - ξ)‖ ∂(volume : Measure E) := by
          simp_rw [norm_mul]
  calc
    (∫ ζ, ‖convFn f g ζ‖ ∂(volume : Measure E))
      ≤ ∫ ζ, (∫ ξ, ‖f ξ‖ * ‖g (ζ - ξ)‖ ∂(volume : Measure E)) ∂(volume : Measure E) := hle
    _ = ∫ ξ, (∫ ζ, ‖f ξ‖ * ‖g (ζ - ξ)‖ ∂(volume : Measure E)) ∂(volume : Measure E) :=
        integral_integral_swap hprod
    _ = ∫ ξ, ‖f ξ‖ * (∫ η, ‖g η‖ ∂(volume : Measure E)) ∂(volume : Measure E) := by
        apply integral_congr_ae
        exact ae_of_all _ fun ξ => by
          dsimp only
          rw [integral_const_mul, integral_sub_right_eq_self (fun η => ‖g η‖) ξ]
    _ = (∫ ξ, ‖f ξ‖ ∂(volume : Measure E)) * (∫ η, ‖g η‖ ∂(volume : Measure E)) :=
        integral_mul_const _ _

/-- Convolution product on `L¹(E, ℂ)`. -/
def l1Conv (f g : E →₁[volume] ℂ) : E →₁[volume] ℂ :=
  (integrable_convFn (L1.integrable_coeFn f) (L1.integrable_coeFn g)).toL1 _

theorem l1Conv_coeFn (f g : E →₁[volume] ℂ) :
    (l1Conv f g : E → ℂ) =ᵐ[volume] convFn f g :=
  Integrable.coeFn_toL1 _

theorem norm_l1Conv_le (f g : E →₁[volume] ℂ) :
    ‖l1Conv f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  calc
    (∫ ζ, ‖l1Conv f g ζ‖ ∂(volume : Measure E))
      = ∫ ζ, ‖convFn f g ζ‖ ∂(volume : Measure E) := by
          apply integral_congr_ae
          filter_upwards [l1Conv_coeFn f g] with ζ hζ
          rw [hζ]
    _ ≤ (∫ ξ, ‖f ξ‖ ∂(volume : Measure E)) * (∫ η, ‖g η‖ ∂(volume : Measure E)) :=
        integral_norm_convFn_le (L1.integrable_coeFn f) (L1.integrable_coeFn g)

theorem fourierEvalL1_l1Conv (f g : E →₁[volume] ℂ) (x : E) :
    fourierEvalL1 (l1Conv f g) x = fourierEvalL1 f x * fourierEvalL1 g x := by
  have hf := L1.integrable_coeFn f
  have hg := L1.integrable_coeFn g
  have hprod0 := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hg
  have hprod : Integrable (fun p : E × E => planeWave p.1 x * (f p.2 * g (p.1 - p.2)))
      ((volume : Measure E).prod (volume : Measure E)) := by
    refine hprod0.norm.mono' ?_ ?_
    · exact ((continuous_planeWave_frequency x).comp continuous_fst).aestronglyMeasurable.mul
        hprod0.aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        rw [norm_mul, norm_planeWave, one_mul, ContinuousLinearMap.mul_apply']
  have hcongr : fourierEvalL1 (l1Conv f g) x =
      ∫ ζ, planeWave ζ x * convFn f g ζ ∂(volume : Measure E) := by
    unfold fourierEvalL1
    apply integral_congr_ae
    filter_upwards [l1Conv_coeFn f g] with ζ hζ
    rw [hζ]
  rw [hcongr]
  calc
    (∫ ζ, planeWave ζ x * convFn f g ζ ∂(volume : Measure E))
      = ∫ ζ, (∫ ξ, planeWave ζ x * (f ξ * g (ζ - ξ)) ∂(volume : Measure E))
          ∂(volume : Measure E) := by
          apply integral_congr_ae
          exact ae_of_all _ fun ζ => (integral_const_mul _ _).symm
    _ = ∫ ξ, (∫ ζ, planeWave ζ x * (f ξ * g (ζ - ξ)) ∂(volume : Measure E))
          ∂(volume : Measure E) := integral_integral_swap hprod
    _ = ∫ ξ, (planeWave ξ x * f ξ) * fourierEvalL1 g x ∂(volume : Measure E) := by
          apply integral_congr_ae
          exact ae_of_all _ fun ξ => by
            dsimp only
            have hshift := integral_add_right_eq_self (μ := (volume : Measure E))
              (fun η => planeWave (η + ξ) x * (f ξ * g η)) (-ξ)
            have hrewrite : (∫ ζ, planeWave ζ x * (f ξ * g (ζ - ξ)) ∂(volume : Measure E)) =
                ∫ η, planeWave (η + ξ) x * (f ξ * g η) ∂(volume : Measure E) := by
              rw [← hshift]
              apply integral_congr_ae
              exact ae_of_all _ fun ζ => by
                dsimp only
                rw [sub_eq_add_neg, neg_add_cancel_right]
            rw [hrewrite]
            unfold fourierEvalL1
            rw [← integral_const_mul]
            apply integral_congr_ae
            exact ae_of_all _ fun η => by
              dsimp only
              have hpw : planeWave (η + ξ) x = planeWave η x * planeWave ξ x := by
                unfold planeWave
                rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
              rw [hpw]
              ring
    _ = fourierEvalL1 f x * fourierEvalL1 g x := integral_mul_const _ _

theorem l1Conv_comm (f g : E →₁[volume] ℂ) : l1Conv f g = l1Conv g f :=
  ext_of_fourierEvalL1 fun x => by
    rw [fourierEvalL1_l1Conv, fourierEvalL1_l1Conv, mul_comm]

theorem l1Conv_assoc (f g h : E →₁[volume] ℂ) :
    l1Conv (l1Conv f g) h = l1Conv f (l1Conv g h) :=
  ext_of_fourierEvalL1 fun x => by
    simp only [fourierEvalL1_l1Conv, mul_assoc]

theorem l1Conv_zero_left (g : E →₁[volume] ℂ) : l1Conv 0 g = 0 :=
  ext_of_fourierEvalL1 fun x => by
    rw [fourierEvalL1_l1Conv, fourierEvalL1_zero, zero_mul]

theorem l1Conv_zero_right (f : E →₁[volume] ℂ) : l1Conv f 0 = 0 :=
  ext_of_fourierEvalL1 fun x => by
    rw [fourierEvalL1_l1Conv, fourierEvalL1_zero, mul_zero]

theorem l1Conv_add_left (f₁ f₂ g : E →₁[volume] ℂ) :
    l1Conv (f₁ + f₂) g = l1Conv f₁ g + l1Conv f₂ g :=
  ext_of_fourierEvalL1 fun x => by
    simp only [fourierEvalL1_l1Conv, fourierEvalL1_add, add_mul]

theorem l1Conv_add_right (f g₁ g₂ : E →₁[volume] ℂ) :
    l1Conv f (g₁ + g₂) = l1Conv f g₁ + l1Conv f g₂ :=
  ext_of_fourierEvalL1 fun x => by
    simp only [fourierEvalL1_l1Conv, fourierEvalL1_add, mul_add]

theorem l1Conv_smul_left (c : ℂ) (f g : E →₁[volume] ℂ) :
    l1Conv (c • f) g = c • l1Conv f g :=
  ext_of_fourierEvalL1 fun x => by
    simp only [fourierEvalL1_l1Conv, fourierEvalL1_smul, mul_assoc]

theorem l1Conv_smul_right (c : ℂ) (f g : E →₁[volume] ℂ) :
    l1Conv f (c • g) = c • l1Conv f g :=
  ext_of_fourierEvalL1 fun x => by
    simp only [fourierEvalL1_l1Conv, fourierEvalL1_smul, mul_left_comm]

/-! ### Translation in `L¹(E, ℂ)` and Bochner-integral convolution -/

/-- Translation `(l1Translate τ f)(ξ) = f(ξ - τ)` on `L¹(E, ℂ)`. -/
def l1Translate (τ : E) (f : E →₁[volume] ℂ) : E →₁[volume] ℂ :=
  ((L1.integrable_coeFn f).comp_sub_right τ).toL1 _

theorem l1Translate_coeFn (τ : E) (f : E →₁[volume] ℂ) :
    (l1Translate τ f : E → ℂ) =ᵐ[volume] fun ξ => f (ξ - τ) :=
  Integrable.coeFn_toL1 _

theorem fourierEvalL1_l1Translate (τ : E) (f : E →₁[volume] ℂ) (x : E) :
    fourierEvalL1 (l1Translate τ f) x = planeWave τ x * fourierEvalL1 f x := by
  unfold fourierEvalL1
  have h1 : (∫ ξ, planeWave ξ x * l1Translate τ f ξ ∂(volume : Measure E)) =
      ∫ ξ, planeWave ξ x * f (ξ - τ) ∂(volume : Measure E) := by
    apply integral_congr_ae
    filter_upwards [l1Translate_coeFn τ f] with ξ hξ
    rw [hξ]
  rw [h1]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure E))
    (fun η => planeWave (η + τ) x * f η) (-τ)
  have h2 : (∫ ξ, planeWave ξ x * f (ξ - τ) ∂(volume : Measure E)) =
      ∫ η, planeWave (η + τ) x * f η ∂(volume : Measure E) := by
    rw [← hshift]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by
      dsimp only
      rw [sub_eq_add_neg, neg_add_cancel_right]
  rw [h2, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun η => by
    dsimp only
    have hpw : planeWave (η + τ) x = planeWave τ x * planeWave η x := by
      unfold planeWave
      rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
    rw [hpw, mul_assoc]

theorem norm_l1Translate (τ : E) (f : E →₁[volume] ℂ) :
    ‖l1Translate τ f‖ = ‖f‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  calc
    (∫ ξ, ‖l1Translate τ f ξ‖ ∂(volume : Measure E))
      = ∫ ξ, ‖f (ξ - τ)‖ ∂(volume : Measure E) := by
          apply integral_congr_ae
          filter_upwards [l1Translate_coeFn τ f] with ξ hξ
          rw [hξ]
    _ = ∫ ξ, ‖f ξ‖ ∂(volume : Measure E) := integral_sub_right_eq_self (fun ξ => ‖f ξ‖) τ

theorem l1Translate_zero (f : E →₁[volume] ℂ) : l1Translate 0 f = f :=
  ext_of_fourierEvalL1 fun x => by
    rw [fourierEvalL1_l1Translate]
    have h0 : planeWave (0 : E) x = 1 := by
      unfold planeWave
      simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [h0, one_mul]

theorem l1Translate_add (τ σ : E) (f : E →₁[volume] ℂ) :
    l1Translate (τ + σ) f = l1Translate τ (l1Translate σ f) :=
  ext_of_fourierEvalL1 fun x => by
    rw [fourierEvalL1_l1Translate, fourierEvalL1_l1Translate, fourierEvalL1_l1Translate,
      ← mul_assoc]
    congr 1
    unfold planeWave
    rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem l1Translate_add_fn (τ : E) (f g : E →₁[volume] ℂ) :
    l1Translate τ (f + g) = l1Translate τ f + l1Translate τ g :=
  ext_of_fourierEvalL1 fun x => by
    simp only [fourierEvalL1_l1Translate, fourierEvalL1_add, mul_add]

theorem l1Translate_sub_fn (τ : E) (f g : E →₁[volume] ℂ) :
    l1Translate τ (f - g) = l1Translate τ f - l1Translate τ g := by
  apply eq_sub_of_add_eq
  rw [← l1Translate_add_fn, sub_add_cancel]

theorem l1Conv_l1Translate_left (τ : E) (f g : E →₁[volume] ℂ) :
    l1Conv (l1Translate τ f) g = l1Translate τ (l1Conv f g) :=
  ext_of_fourierEvalL1 fun x => by
    simp only [fourierEvalL1_l1Conv, fourierEvalL1_l1Translate, mul_assoc]

theorem l1Conv_l1Translate_right (τ : E) (f g : E →₁[volume] ℂ) :
    l1Conv f (l1Translate τ g) = l1Translate τ (l1Conv f g) := by
  rw [l1Conv_comm, l1Conv_l1Translate_left, l1Conv_comm]

theorem norm_l1Translate_sub_le_of_compact_continuous
    {g : E → ℂ} (hcg : HasCompactSupport g) (hg : Continuous g) (hgint : Integrable g volume)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ : E, ‖τ‖ < δ →
      ‖l1Translate τ (hgint.toL1 g) - hgint.toL1 g‖ < ε := by
  have hunif : UniformContinuous g := hcg.uniformContinuous_of_continuous hg
  let K : Set E := Metric.closedBall (0 : E) 1 + tsupport g
  have hKcomp : IsCompact K := (isCompact_closedBall (0 : E) 1).add hcg
  have hKfin : (volume : Measure E) K < ∞ := hKcomp.measure_lt_top
  let M : ℝ := ((volume : Measure E) K).toReal + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨δ₀, hδ₀, hdist⟩ := Metric.uniformContinuous_iff.mp hunif (ε / (2 * M)) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun τ hτ => ?_⟩
  have hτδ : ‖τ‖ < δ₀ := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτ1 : ‖τ‖ ≤ 1 := (lt_of_lt_of_le hτ (min_le_right _ _)).le
  rw [L1.norm_eq_integral_norm]
  have hae : (fun ξ => ‖(l1Translate τ (hgint.toL1 g) - hgint.toL1 g : E →₁[volume] ℂ) ξ‖)
      =ᵐ[volume] fun ξ => ‖g (ξ - τ) - g ξ‖ := by
    have h1 : (l1Translate τ (hgint.toL1 g) : E → ℂ) =ᵐ[volume] fun ξ => g (ξ - τ) := by
      have hsub : Measure.QuasiMeasurePreserving (fun ξ : E => ξ - τ) volume volume :=
        (measurePreserving_sub_right volume τ).quasiMeasurePreserving
      exact (l1Translate_coeFn τ _).trans (hsub.ae_eq_comp hgint.coeFn_toL1)
    filter_upwards [Lp.coeFn_sub (l1Translate τ (hgint.toL1 g)) (hgint.toL1 g), h1,
      hgint.coeFn_toL1] with ξ hs ht hg'
    rw [hs, Pi.sub_apply, ht, hg']
  rw [integral_congr_ae hae]
  have hbound : ∀ ξ : E, ‖g (ξ - τ) - g ξ‖ ≤ K.indicator (fun _ => ε / (2 * M)) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ K
    · rw [Set.indicator_of_mem hξ]
      have hd : dist (ξ - τ) ξ < δ₀ := by
        simpa only [dist_eq_norm, sub_sub_cancel_left, norm_neg] using hτδ
      exact (dist_eq_norm (g (ξ - τ)) (g ξ) ▸ hdist hd).le
    · rw [Set.indicator_of_notMem hξ]
      have hnot1 : ξ ∉ tsupport g := fun h => hξ ⟨0, Metric.mem_closedBall_self zero_le_one,
        ξ, h, zero_add ξ⟩
      have hnot2 : ξ - τ ∉ tsupport g := fun h => hξ ⟨τ, by simpa [Metric.mem_closedBall] using hτ1,
        ξ - τ, h, add_sub_cancel τ ξ⟩
      rw [image_eq_zero_of_notMem_tsupport hnot1, image_eq_zero_of_notMem_tsupport hnot2,
        sub_self, norm_zero]
  have hint_ind : Integrable (K.indicator (fun _ : E => ε / (2 * M))) (volume : Measure E) :=
    (integrableOn_const (hs := hKfin.ne)).integrable_indicator hKcomp.measurableSet
  have hint_diff : Integrable (fun ξ => ‖g (ξ - τ) - g ξ‖) (volume : Measure E) :=
    ((hgint.comp_sub_right τ).sub hgint).norm
  calc
    (∫ ξ, ‖g (ξ - τ) - g ξ‖ ∂(volume : Measure E))
      ≤ ∫ ξ, K.indicator (fun _ => ε / (2 * M)) ξ ∂(volume : Measure E) :=
          integral_mono hint_diff hint_ind hbound
    _ = ((volume : Measure E) K).toReal * (ε / (2 * M)) := by
          rw [integral_indicator_const _ hKcomp.measurableSet, Measure.real, smul_eq_mul]
    _ ≤ M * (ε / (2 * M)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
    _ = ε / 2 := by field_simp [hMpos.ne']
    _ < ε := half_lt_self hε

/-- Translation is strongly continuous on `L¹(E, ℂ)`. -/
theorem continuous_l1Translate (f : E →₁[volume] ℂ) :
    Continuous (fun τ : E => l1Translate τ f) := by
  rw [Metric.continuous_iff]
  intro τ₀ ε hε
  obtain ⟨g, hcg, hdist_fg, hg, hgint⟩ :=
    (L1.integrable_coeFn f).exists_hasCompactSupport_integral_sub_le (ε := ε / 3) (by positivity)
  obtain ⟨δ, hδ, htrans_g⟩ :=
    norm_l1Translate_sub_le_of_compact_continuous hcg hg hgint (ε / 3) (by positivity)
  have hfg : ‖f - hgint.toL1 g‖ ≤ ε / 3 := by
    rw [L1.norm_eq_integral_norm]
    have hae : (fun ξ => ‖(f - hgint.toL1 g : E →₁[volume] ℂ) ξ‖) =ᵐ[volume]
        fun ξ => ‖f ξ - g ξ‖ := by
      filter_upwards [Lp.coeFn_sub f (hgint.toL1 g), hgint.coeFn_toL1] with ξ hs hg'
      rw [hs, Pi.sub_apply, hg']
    rw [integral_congr_ae hae]
    exact hdist_fg
  refine ⟨δ, hδ, fun τ hτ => ?_⟩
  rw [dist_eq_norm]
  have hshift : l1Translate τ f - l1Translate τ₀ f =
      l1Translate τ₀ (l1Translate (τ - τ₀) f - f) := by
    rw [l1Translate_sub_fn, ← l1Translate_add, add_sub_cancel]
  rw [hshift, norm_l1Translate]
  let gL1 := hgint.toL1 g
  have hsplit : l1Translate (τ - τ₀) f - f =
      l1Translate (τ - τ₀) (f - gL1) + (l1Translate (τ - τ₀) gL1 - gL1) - (f - gL1) := by
    rw [l1Translate_sub_fn]
    abel
  have hnorm_sub : ‖τ - τ₀‖ < δ := by rwa [dist_eq_norm] at hτ
  calc
    ‖l1Translate (τ - τ₀) f - f‖
      = ‖l1Translate (τ - τ₀) (f - gL1) + (l1Translate (τ - τ₀) gL1 - gL1) - (f - gL1)‖ := by
          rw [hsplit]
    _ ≤ ‖l1Translate (τ - τ₀) (f - gL1) + (l1Translate (τ - τ₀) gL1 - gL1)‖ + ‖f - gL1‖ :=
          norm_sub_le _ _
    _ ≤ (‖l1Translate (τ - τ₀) (f - gL1)‖ + ‖l1Translate (τ - τ₀) gL1 - gL1‖) + ‖f - gL1‖ := by
          linarith [norm_add_le (l1Translate (τ - τ₀) (f - gL1))
            (l1Translate (τ - τ₀) gL1 - gL1)]
    _ = ‖f - gL1‖ + ‖l1Translate (τ - τ₀) gL1 - gL1‖ + ‖f - gL1‖ := by
          rw [norm_l1Translate]
    _ < ε / 3 + ε / 3 + ε / 3 := by
          have hgt := htrans_g (τ - τ₀) hnorm_sub
          linarith
    _ = ε := by ring

/-- Bochner integrability of `τ ↦ g(τ) • l1Translate τ f` in `L¹(E, ℂ)`. -/
theorem integrable_smul_l1Translate (g f : E →₁[volume] ℂ) :
    Integrable (fun τ : E => g τ • l1Translate τ f) (volume : Measure E) := by
  refine ((L1.integrable_coeFn g).norm.mul_const ‖f‖).mono' ?_ ?_
  · exact (L1.integrable_coeFn g).aestronglyMeasurable.smul
      (continuous_l1Translate f).aestronglyMeasurable
  · exact ae_of_all _ fun τ => by
      rw [norm_smul, norm_l1Translate]

/-- Convolution as a Bochner integral of translates in `L¹(E, ℂ)`. -/
theorem l1Conv_eq_integral_l1Translate (g f : E →₁[volume] ℂ) :
    l1Conv g f = ∫ τ : E, g τ • l1Translate τ f ∂(volume : Measure E) := by
  apply ext_of_fourierEvalL1
  intro x
  rw [← fourierEvalL1CLM_apply x (∫ τ : E, g τ • l1Translate τ f ∂(volume : Measure E)),
    ← (fourierEvalL1CLM x).integral_comp_comm (integrable_smul_l1Translate g f)]
  simp only [map_smul, fourierEvalL1CLM_apply, fourierEvalL1_l1Translate, smul_eq_mul]
  rw [fourierEvalL1_l1Conv]
  calc
    fourierEvalL1 g x * fourierEvalL1 f x
      = ∫ τ, (planeWave τ x * g τ) * fourierEvalL1 f x ∂(volume : Measure E) :=
          (integral_mul_const _ _).symm
    _ = ∫ τ, g τ * (planeWave τ x * fourierEvalL1 f x) ∂(volume : Measure E) := by
          apply integral_congr_ae
          exact ae_of_all _ fun τ => by ring

/-! ### The commutative unital Banach algebra `UnitizedL1 E = ℂ × L¹(E, ℂ)` -/

/-- The unitization `ℂ ⊕ L¹(E, ℂ)` of the convolution algebra `L¹(E, ℂ)`,
endowed with the exact `ℓ¹` norm `‖(c, f)‖ = ‖c‖ + ‖f‖_{L¹}`. -/
@[ext]
structure UnitizedL1 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  /-- The constant (scalar) part. -/
  constPart : ℂ
  /-- The integrable Fourier-density part. -/
  funcPart : E →₁[volume] ℂ

namespace UnitizedL1

instance : Zero (UnitizedL1 E) := ⟨⟨0, 0⟩⟩
instance : One (UnitizedL1 E) := ⟨⟨1, 0⟩⟩
instance : Add (UnitizedL1 E) := ⟨fun a b => ⟨a.constPart + b.constPart, a.funcPart + b.funcPart⟩⟩
instance : Neg (UnitizedL1 E) := ⟨fun a => ⟨-a.constPart, -a.funcPart⟩⟩
instance : Sub (UnitizedL1 E) := ⟨fun a b => ⟨a.constPart - b.constPart, a.funcPart - b.funcPart⟩⟩
instance : Mul (UnitizedL1 E) :=
  ⟨fun a b => ⟨a.constPart * b.constPart,
    a.constPart • b.funcPart + b.constPart • a.funcPart + l1Conv a.funcPart b.funcPart⟩⟩

@[simp] theorem zero_constPart : (0 : UnitizedL1 E).constPart = 0 := rfl
@[simp] theorem zero_funcPart : (0 : UnitizedL1 E).funcPart = 0 := rfl
@[simp] theorem one_constPart : (1 : UnitizedL1 E).constPart = 1 := rfl
@[simp] theorem one_funcPart : (1 : UnitizedL1 E).funcPart = 0 := rfl
@[simp] theorem add_constPart (a b : UnitizedL1 E) : (a + b).constPart = a.constPart + b.constPart := rfl
@[simp] theorem add_funcPart (a b : UnitizedL1 E) : (a + b).funcPart = a.funcPart + b.funcPart := rfl
@[simp] theorem neg_constPart (a : UnitizedL1 E) : (-a).constPart = -a.constPart := rfl
@[simp] theorem neg_funcPart (a : UnitizedL1 E) : (-a).funcPart = -a.funcPart := rfl
@[simp] theorem sub_constPart (a b : UnitizedL1 E) : (a - b).constPart = a.constPart - b.constPart := rfl
@[simp] theorem sub_funcPart (a b : UnitizedL1 E) : (a - b).funcPart = a.funcPart - b.funcPart := rfl
@[simp] theorem mul_constPart (a b : UnitizedL1 E) : (a * b).constPart = a.constPart * b.constPart := rfl
@[simp] theorem mul_funcPart (a b : UnitizedL1 E) :
    (a * b).funcPart = a.constPart • b.funcPart + b.constPart • a.funcPart +
      l1Conv a.funcPart b.funcPart := rfl

instance : CommRing (UnitizedL1 E) where
  add_assoc a b c := by apply UnitizedL1.ext <;> simp [add_assoc]
  zero_add a := by apply UnitizedL1.ext <;> simp
  add_zero a := by apply UnitizedL1.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply UnitizedL1.ext <;> simp
  add_comm a b := by apply UnitizedL1.ext <;> simp [add_comm]
  sub_eq_add_neg a b := by apply UnitizedL1.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    apply UnitizedL1.ext
    · simp only [mul_constPart, mul_assoc]
    · simp only [mul_funcPart, mul_constPart, smul_add, smul_smul,
        l1Conv_add_left, l1Conv_add_right, l1Conv_smul_left, l1Conv_smul_right,
        l1Conv_assoc, mul_comm]
      abel
  one_mul a := by
    apply UnitizedL1.ext
    · simp only [mul_constPart, one_constPart, one_mul]
    · simp only [mul_funcPart, one_constPart, one_funcPart, one_smul, smul_zero,
        add_zero, l1Conv_zero_left]
  mul_one a := by
    apply UnitizedL1.ext
    · simp only [mul_constPart, one_constPart, mul_one]
    · simp only [mul_funcPart, one_constPart, one_funcPart, one_smul, smul_zero,
        zero_add, add_zero, l1Conv_zero_right]
  mul_comm a b := by
    apply UnitizedL1.ext
    · exact mul_comm _ _
    · simp only [mul_funcPart, l1Conv_comm]
      abel
  left_distrib a b c := by
    apply UnitizedL1.ext
    · exact mul_add _ _ _
    · simp only [mul_funcPart, add_constPart, add_funcPart, smul_add, add_smul,
        l1Conv_add_right]
      abel
  right_distrib a b c := by
    apply UnitizedL1.ext
    · exact add_mul _ _ _
    · simp only [mul_funcPart, add_constPart, add_funcPart, smul_add, add_smul,
        l1Conv_add_left]
      abel
  zero_mul a := by
    apply UnitizedL1.ext
    · exact zero_mul _
    · simp only [mul_funcPart, zero_constPart, zero_funcPart, zero_smul, smul_zero,
        add_zero, l1Conv_zero_left]
  mul_zero a := by
    apply UnitizedL1.ext
    · exact mul_zero _
    · simp only [mul_funcPart, zero_constPart, zero_funcPart, zero_smul, smul_zero,
        add_zero, l1Conv_zero_right]

instance : Algebra ℂ (UnitizedL1 E) where
  smul z a := ⟨z * a.constPart, z • a.funcPart⟩
  algebraMap :=
    { toFun := fun z => ⟨z, 0⟩
      map_one' := rfl
      map_mul' := fun z w => by
        apply UnitizedL1.ext
        · rfl
        · simp only [mul_funcPart, smul_zero, add_zero, l1Conv_zero_left]
      map_zero' := rfl
      map_add' := fun z w => by apply UnitizedL1.ext <;> simp }
  commutes' z a := mul_comm _ _
  smul_def' z a := by
    apply UnitizedL1.ext
    · rfl
    · simp only [mul_funcPart, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, smul_zero, add_zero, l1Conv_zero_left]
      rfl

@[simp] theorem smul_constPart (z : ℂ) (a : UnitizedL1 E) : (z • a).constPart = z * a.constPart := rfl
@[simp] theorem smul_funcPart (z : ℂ) (a : UnitizedL1 E) : (z • a).funcPart = z • a.funcPart := rfl
@[simp] theorem algebraMap_constPart (z : ℂ) : (algebraMap ℂ (UnitizedL1 E) z).constPart = z := rfl
@[simp] theorem algebraMap_funcPart (z : ℂ) : (algebraMap ℂ (UnitizedL1 E) z).funcPart = 0 := rfl

instance : Norm (UnitizedL1 E) := ⟨fun a => ‖a.constPart‖ + ‖a.funcPart‖⟩

theorem norm_def (a : UnitizedL1 E) : ‖a‖ = ‖a.constPart‖ + ‖a.funcPart‖ := rfl

instance : MetricSpace (UnitizedL1 E) where
  dist a b := ‖a - b‖
  dist_self a := by simp only [sub_self, norm_def, zero_constPart, zero_funcPart, norm_zero, add_zero]
  dist_comm a b := by
    simp only [norm_def, sub_constPart, sub_funcPart, norm_sub_rev]
  dist_triangle a b c := by
    simp only [norm_def, sub_constPart, sub_funcPart]
    linarith [norm_sub_le_norm_sub_add_norm_sub a.constPart b.constPart c.constPart,
      norm_sub_le_norm_sub_add_norm_sub a.funcPart b.funcPart c.funcPart]
  eq_of_dist_eq_zero {a b} h := by
    simp only [norm_def, sub_constPart, sub_funcPart] at h
    have hc : ‖a.constPart - b.constPart‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (a.funcPart - b.funcPart)]) (norm_nonneg _)
    have hf : ‖a.funcPart - b.funcPart‖ = 0 :=
      le_antisymm (by linarith [norm_nonneg (a.constPart - b.constPart)]) (norm_nonneg _)
    apply UnitizedL1.ext
    · exact sub_eq_zero.mp (norm_eq_zero.mp hc)
    · exact sub_eq_zero.mp (norm_eq_zero.mp hf)

instance : NormedCommRing (UnitizedL1 E) where
  dist_eq := fun _ _ => rfl
  norm_mul_le a b := by
    simp only [norm_def, mul_constPart, mul_funcPart, norm_mul]
    have h1 : ‖a.constPart • b.funcPart + b.constPart • a.funcPart +
        l1Conv a.funcPart b.funcPart‖ ≤
        ‖a.constPart‖ * ‖b.funcPart‖ + ‖b.constPart‖ * ‖a.funcPart‖ +
          ‖a.funcPart‖ * ‖b.funcPart‖ := by
      calc
        ‖a.constPart • b.funcPart + b.constPart • a.funcPart + l1Conv a.funcPart b.funcPart‖
          ≤ ‖a.constPart • b.funcPart + b.constPart • a.funcPart‖ +
              ‖l1Conv a.funcPart b.funcPart‖ := norm_add_le _ _
        _ ≤ (‖a.constPart • b.funcPart‖ + ‖b.constPart • a.funcPart‖) +
              ‖a.funcPart‖ * ‖b.funcPart‖ :=
            add_le_add (norm_add_le _ _) (norm_l1Conv_le _ _)
        _ = ‖a.constPart‖ * ‖b.funcPart‖ + ‖b.constPart‖ * ‖a.funcPart‖ +
              ‖a.funcPart‖ * ‖b.funcPart‖ := by
            simp only [norm_smul]
    nlinarith

instance : NormOneClass (UnitizedL1 E) where
  norm_one := by simp only [norm_def, one_constPart, one_funcPart, norm_one, norm_zero, add_zero]

instance : NormedAlgebra ℂ (UnitizedL1 E) where
  norm_smul_le z a := by
    simp only [norm_def, smul_constPart, smul_funcPart, norm_mul, norm_smul, mul_add]
    exact le_rfl

instance : CompleteSpace (UnitizedL1 E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : CauchySeq (fun n => (u n).constPart) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm, norm_def, sub_constPart, sub_funcPart] at h
    rw [dist_eq_norm]
    linarith [norm_nonneg ((u m).funcPart - (u n).funcPart)]
  have hf : CauchySeq (fun n => (u n).funcPart) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [dist_eq_norm, norm_def, sub_constPart, sub_funcPart] at h
    rw [dist_eq_norm]
    linarith [norm_nonneg ((u m).constPart - (u n).constPart)]
  obtain ⟨c, hct⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨f, hft⟩ := cauchySeq_tendsto_of_complete hf
  refine ⟨⟨c, f⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hct hft ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hct (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hft (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_def, sub_constPart, sub_funcPart]
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [dist_eq_norm] at h1 h2
  linarith

/-- Embedding of `L¹(E, ℂ)` into `UnitizedL1 E` as the ideal with zero constant part. -/
def ofL1CLM : (E →₁[volume] ℂ) →L[ℂ] UnitizedL1 E :=
  LinearMap.mkContinuous
    { toFun := fun f => (⟨0, f⟩ : UnitizedL1 E)
      map_add' := fun f g => by
        apply UnitizedL1.ext
        · change (0 : ℂ) = 0 + 0; rw [add_zero]
        · rfl
      map_smul' := fun z f => by
        apply UnitizedL1.ext
        · change (0 : ℂ) = z * 0; rw [mul_zero]
        · rfl }
    1
    (fun f => by
      change ‖(0 : ℂ)‖ + ‖f‖ ≤ 1 * ‖f‖
      rw [norm_zero, zero_add, one_mul])

@[simp] theorem ofL1CLM_constPart (f : E →₁[volume] ℂ) : (ofL1CLM f).constPart = 0 := rfl
@[simp] theorem ofL1CLM_funcPart (f : E →₁[volume] ℂ) : (ofL1CLM f).funcPart = f := rfl

theorem ofL1CLM_mul (f g : E →₁[volume] ℂ) :
    ofL1CLM f * ofL1CLM g = ofL1CLM (l1Conv f g) := by
  apply UnitizedL1.ext
  · simp
  · simp

/-- Fourier evaluation `x ↦ c + ∫ e^{i x · ξ} f(ξ) dξ` on `UnitizedL1 E`. -/
def fourierEval (a : UnitizedL1 E) (x : E) : ℂ :=
  a.constPart + fourierEvalL1 a.funcPart x

theorem fourierEval_one (x : E) : fourierEval (1 : UnitizedL1 E) x = 1 := by
  simp only [fourierEval, one_constPart, one_funcPart, fourierEvalL1_zero, add_zero]

theorem fourierEval_mul (a b : UnitizedL1 E) (x : E) :
    fourierEval (a * b) x = fourierEval a x * fourierEval b x := by
  simp only [fourierEval, mul_constPart, mul_funcPart, fourierEvalL1_add,
    fourierEvalL1_smul, fourierEvalL1_l1Conv]
  ring

theorem norm_fourierEval_le (a : UnitizedL1 E) (x : E) :
    ‖fourierEval a x‖ ≤ ‖a‖ := by
  rw [fourierEval, norm_def]
  linarith [norm_add_le a.constPart (fourierEvalL1 a.funcPart x),
    norm_fourierEvalL1_le a.funcPart x]

theorem tendsto_fourierEval_cocompact (a : UnitizedL1 E) :
    Tendsto (fourierEval a) (cocompact E) (𝓝 a.constPart) := by
  simpa only [fourierEval, add_zero] using
    tendsto_const_nhds.add (tendsto_fourierEvalL1_cocompact a.funcPart)

end UnitizedL1

end Barron.Wiener

end
