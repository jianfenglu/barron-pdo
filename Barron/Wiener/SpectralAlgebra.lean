module

public import Barron.Wiener.Theorem
public import Barron.Fourier.Product.Basic
public import Barron.Fourier.SpectralSpace

/-!
# The unitized algebra `A₀ = ℂ + B⁰(E)` and Wiener inversion in `R̂⁰(E)`

This module identifies `L¹(E, ℂ)` with the zero-order spectral Barron space
`SpectralBarron 0 E` (up to the angular Fourier factor `(2π)^d`), proves
that `B⁰(E)` is closed under pointwise multiplication and hence is an ideal
in `A₀ = ℂ + B⁰(E)`, and transports Wiener's inverse theorem from
`UnitizedL1 E` to `A₀ ⊆ FourierRadon 0 E`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace Barron.Wiener

open Fourier FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Identification of `L¹(E, ℂ)` with `SpectralBarron 0 E` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_zero_order (ξ : E) : weight (0 : ℝ) ξ = 1 := by
  unfold weight
  exact Real.rpow_zero _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_zero_coe (ξ : E) : ((weight (0 : ℝ) ξ : ℝ) : ℂ) = 1 := by
  rw [weight_zero_order, Complex.ofReal_one]

/-- Map an `L¹` function `f` to the `SpectralBarron 0 E` element whose
Fourier density is `(2π)^d · f`, so its continuous representative is
precisely `fourierEvalL1 f`. -/
def spectralOfL1 (f : E →₁[volume] ℂ) : SpectralBarron 0 E :=
  let g : E → ℂ := fun ξ => (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) * f ξ
  have hg : Integrable (fun ξ => (weight (0 : ℝ) ξ : ℂ) * g ξ) (volume : Measure E) := by
    simpa only [weight_zero_coe, one_mul, g] using
      (L1.integrable_coeFn f).const_mul (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ)
  let u : FourierRadon 0 E :=
    ofWeightedMeasure (WeightedMeasure.ofWeightedDensity volume 0 g hg)
  ⟨u, (hasFourierDensity_iff_absolutelyContinuous u).mpr (by
    rw [fourierMeasure_ofWeightedMeasure]
    exact WeightedMeasure.variation_ofWeightedDensity_absolutelyContinuous volume 0 g hg)⟩

theorem finiteFourierMeasure_spectralOfL1 (f : E →₁[volume] ℂ) :
    finiteFourierMeasure (le_refl 0) (spectralOfL1 f).1 =
      (volume : Measure E).withDensityᵥ
        (fun ξ => (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) * f ξ) := by
  have h1 : finiteFourierMeasure (le_refl 0) (spectralOfL1 f).1 =
      WeightedMeasure.toFinite (fourierMeasure (spectralOfL1 f).1) := rfl
  rw [h1, spectralOfL1]
  dsimp only
  rw [fourierMeasure_ofWeightedMeasure, WeightedMeasure.toFinite_ofWeightedDensity]
  congr 1
  funext ξ
  rw [weight_zero_coe, one_mul]

/-- The bounded continuous representative of `spectralOfL1 f` is `fourierEvalL1 f`. -/
theorem toBoundedContinuous_spectralOfL1 (f : E →₁[volume] ℂ) (x : E) :
    toBoundedContinuous (le_refl 0) (spectralOfL1 f).1 x = fourierEvalL1 f x := by
  rw [toBoundedContinuous_apply, finiteFourierMeasure_spectralOfL1]
  let c : ℂ := (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ)
  have hmeas : (volume : Measure E).withDensityᵥ (fun ξ => c * f ξ) =
      (volume : Measure E).withDensityᵥ (c • f : E →₁[volume] ℂ) := by
    ext s hs
    rw [withDensityᵥ_apply ((L1.integrable_coeFn f).const_mul c) hs,
      withDensityᵥ_apply (L1.integrable_coeFn (c • f)) hs]
    apply setIntegral_congr_ae hs
    filter_upwards [Lp.coeFn_smul c f] with ξ hξ _
    rw [hξ, Pi.smul_apply, smul_eq_mul]
  rw [hmeas]
  change inverseStieltjes ((volume : Measure E).withDensityᵥ (c • f : E →₁[volume] ℂ)) x = _
  rw [inverseStieltjes_withDensityᵥ_L1, fourierEvalL1_smul]
  have hinv : ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) * c = 1 := by
    simp only [c, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ (by positivity)]
    exact Complex.ofReal_one
  rw [← mul_assoc, hinv, one_mul]

theorem norm_spectralOfL1 (f : E →₁[volume] ℂ) :
    ‖spectralOfL1 f‖ = (2 * Real.pi) ^ Module.finrank ℝ E * ‖f‖ := by
  change ‖(spectralOfL1 f).1‖ = _
  rw [norm_eq_fourierMeasure, spectralOfL1]
  dsimp only
  rw [fourierMeasure_ofWeightedMeasure, WeightedMeasure.norm_ofWeightedDensity,
    L1.norm_eq_integral_norm]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    rw [weight_zero_order, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]

theorem spectralOfL1_zero : spectralOfL1 (0 : E →₁[volume] ℂ) = 0 := by
  apply Subtype.ext
  apply toBoundedContinuous_injective (le_refl 0)
  ext x
  rw [toBoundedContinuous_spectralOfL1, fourierEvalL1_zero]
  change (0 : ℂ) = (toBoundedContinuousCLM (le_refl 0) 0) x
  rw [map_zero]
  rfl

theorem spectralOfL1_add (f g : E →₁[volume] ℂ) :
    spectralOfL1 (f + g) = spectralOfL1 f + spectralOfL1 g := by
  apply Subtype.ext
  apply toBoundedContinuous_injective (le_refl 0)
  ext x
  change toBoundedContinuous (le_refl 0) (spectralOfL1 (f + g)).1 x =
    (toBoundedContinuousCLM (le_refl 0) ((spectralOfL1 f).1 + (spectralOfL1 g).1)) x
  rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
    toBoundedContinuousCLM_apply, toBoundedContinuous_spectralOfL1,
    toBoundedContinuous_spectralOfL1, toBoundedContinuous_spectralOfL1, fourierEvalL1_add]

theorem spectralOfL1_smul (z : ℂ) (f : E →₁[volume] ℂ) :
    spectralOfL1 (z • f) = z • spectralOfL1 f := by
  apply Subtype.ext
  apply toBoundedContinuous_injective (le_refl 0)
  ext x
  change toBoundedContinuous (le_refl 0) (spectralOfL1 (z • f)).1 x =
    (toBoundedContinuousCLM (le_refl 0) (z • (spectralOfL1 f).1)) x
  rw [map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
    toBoundedContinuousCLM_apply, toBoundedContinuous_spectralOfL1,
    toBoundedContinuous_spectralOfL1, fourierEvalL1_smul]

theorem spectralOfL1_l1Conv (f g : E →₁[volume] ℂ) :
    (spectralOfL1 (l1Conv f g)).1 =
      product (le_refl 0) (spectralOfL1 f).1 (spectralOfL1 g).1 := by
  apply toBoundedContinuous_injective (le_refl 0)
  ext x
  rw [toBoundedContinuous_spectralOfL1, toBoundedContinuous_product,
    _root_.BoundedContinuousFunction.mul_apply,
    toBoundedContinuous_spectralOfL1, toBoundedContinuous_spectralOfL1,
    fourierEvalL1_l1Conv]

/-- The inverse map from `SpectralBarron 0 E` to `L¹(E, ℂ)`, dividing the
Fourier density by `(2π)^d`. -/
def l1OfSpectral (u : SpectralBarron 0 E) : E →₁[volume] ℂ :=
  let c : MeasureTheory.ComplexMeasure E := finiteFourierMeasure (le_refl 0) u.1
  ((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
    (c.integrable_rnDeriv volume).toL1 (c.rnDeriv volume)

theorem spectralOfL1_l1OfSpectral (u : SpectralBarron 0 E) :
    spectralOfL1 (l1OfSpectral u) = u := by
  apply Subtype.ext
  apply toBoundedContinuous_injective (le_refl 0)
  ext x
  rw [toBoundedContinuous_spectralOfL1, l1OfSpectral, fourierEvalL1_smul]
  let c : MeasureTheory.ComplexMeasure E := finiteFourierMeasure (le_refl 0) u.1
  have hac : c.variation ≪ volume := by
    rw [variation_finiteFourierMeasure (le_refl 0) u.1]
    exact (hasFourierDensity_iff_absolutelyContinuous u.1).mp u.2
  rw [toBoundedContinuous_apply]
  unfold fourierEvalL1
  congr 1
  rw [ComplexMeasure.integral_eq_integral_rnDeriv c volume hac]
  apply integral_congr_ae
  filter_upwards [(c.integrable_rnDeriv volume).coeFn_toL1] with ξ hξ
  rw [hξ]

theorem l1OfSpectral_spectralOfL1 (f : E →₁[volume] ℂ) :
    l1OfSpectral (spectralOfL1 f) = f := by
  apply ext_of_fourierEvalL1
  intro x
  rw [← toBoundedContinuous_spectralOfL1, spectralOfL1_l1OfSpectral,
    toBoundedContinuous_spectralOfL1]

/-- `B⁰(E)` is closed under the pointwise product of `R̂⁰(E)`. -/
theorem product_mem_spectralBarron (u v : SpectralBarron 0 E) :
    HasFourierDensity 0 (product (le_refl 0) u.1 v.1).toDistribution := by
  have hu : u = spectralOfL1 (l1OfSpectral u) := (spectralOfL1_l1OfSpectral u).symm
  have hv : v = spectralOfL1 (l1OfSpectral v) := (spectralOfL1_l1OfSpectral v).symm
  rw [hu, hv, ← spectralOfL1_l1Conv]
  exact (spectralOfL1 (l1Conv (l1OfSpectral u) (l1OfSpectral v))).2

/-- Pointwise multiplication inside `SpectralBarron 0 E`. -/
def spectralProduct (u v : SpectralBarron 0 E) : SpectralBarron 0 E :=
  ⟨product (le_refl 0) u.1 v.1, product_mem_spectralBarron u v⟩

/-- `B⁰(E)` is an ideal in `ℂ + B⁰(E)`: multiplying any `c + f` by `g ∈ B⁰`
stays in `B⁰`. -/
theorem product_unitized_mem_spectralBarron (c : ℂ) (f g : SpectralBarron 0 E) :
    HasFourierDensity 0 (product (le_refl 0) (constant 0 c + f.1) g.1).toDistribution := by
  have heq : product (le_refl 0) (constant 0 c + f.1) g.1 =
      (c • g + spectralProduct f g).1 := by
    apply toBoundedContinuous_injective (le_refl 0)
    ext x
    change toBoundedContinuous (le_refl 0) (product (le_refl 0) (constant 0 c + f.1) g.1) x =
      (toBoundedContinuousCLM (le_refl 0) (c • g.1 + product (le_refl 0) f.1 g.1)) x
    rw [toBoundedContinuous_product, map_add, _root_.BoundedContinuousFunction.add_apply,
      map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
      toBoundedContinuousCLM_apply, toBoundedContinuousCLM_apply, toBoundedContinuous_product,
      _root_.BoundedContinuousFunction.mul_apply, _root_.BoundedContinuousFunction.mul_apply]
    change (toBoundedContinuousCLM (le_refl 0) (constant 0 c + f.1)) x *
        toBoundedContinuous (le_refl 0) g.1 x = _
    rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
    change (c + toBoundedContinuous (le_refl 0) f.1 x) *
      toBoundedContinuous (le_refl 0) g.1 x = _
    ring
  rw [heq]
  exact (c • g + spectralProduct f g).2

/-! ### Algebra homomorphism from `UnitizedL1 E` into `FourierRadon 0 E` -/

namespace UnitizedL1

/-- The canonical map `UnitizedL1 E → FourierRadon 0 E`, sending `(c, f)`
to `c · 1 + spectralOfL1 f`. -/
def toFourierRadon (a : UnitizedL1 E) : FourierRadon 0 E :=
  FourierRadon.constant 0 a.constPart + (spectralOfL1 a.funcPart).1

theorem toBoundedContinuous_toFourierRadon (a : UnitizedL1 E) (x : E) :
    toBoundedContinuous (le_refl 0) a.toFourierRadon x = a.fourierEval x := by
  change (toBoundedContinuousCLM (le_refl 0) (constant 0 a.constPart + (spectralOfL1 a.funcPart).1)) x = _
  rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
    toBoundedContinuousCLM_apply, toBoundedContinuous_constant, toBoundedContinuous_spectralOfL1]
  rfl

theorem toFourierRadon_one :
    (1 : UnitizedL1 E).toFourierRadon = constant 0 1 := by
  unfold toFourierRadon
  simp only [one_constPart, one_funcPart, spectralOfL1_zero, ZeroMemClass.coe_zero, add_zero]

theorem toFourierRadon_mul (a b : UnitizedL1 E) :
    (a * b).toFourierRadon = product (le_refl 0) a.toFourierRadon b.toFourierRadon := by
  apply toBoundedContinuous_injective (le_refl 0)
  ext x
  rw [toBoundedContinuous_toFourierRadon, toBoundedContinuous_product,
    _root_.BoundedContinuousFunction.mul_apply,
    toBoundedContinuous_toFourierRadon, toBoundedContinuous_toFourierRadon,
    fourierEval_mul]

end UnitizedL1

/-- Wiener's inverse theorem in `A₀ = ℂ + B⁰(E) ⊆ R̂⁰(E)`: if `c ≠ 0` and
`c + f(x) ≠ 0` for all `x`, then `c + f` has an inverse `d + g ∈ A₀`. -/
theorem exists_unitized_inverse_of_ne_zero (c : ℂ) (f : SpectralBarron 0 E)
    (hc : c ≠ 0) (heval : ∀ x : E, c + toBoundedContinuous (le_refl 0) f.1 x ≠ 0) :
    ∃ (d' : ℂ) (g : SpectralBarron 0 E),
      product (le_refl 0) (constant 0 c + f.1) (constant 0 d' + g.1) = constant 0 1 := by
  let a : UnitizedL1 E := ⟨c, l1OfSpectral f⟩
  have ha_eq : a.toFourierRadon = constant 0 c + f.1 := by
    simp only [UnitizedL1.toFourierRadon, a, spectralOfL1_l1OfSpectral]
  have ha_eval (x : E) : a.fourierEval x = c + toBoundedContinuous (le_refl 0) f.1 x := by
    rw [← a.toBoundedContinuous_toFourierRadon, ha_eq]
    change (toBoundedContinuousCLM (le_refl 0) (constant 0 c + f.1)) x = _
    rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
    rfl
  have hunit : IsUnit a := isUnit_of_fourierEval_ne_zero hc (fun x => by rw [ha_eval]; exact heval x)
  obtain ⟨u, hu⟩ := hunit
  let b : UnitizedL1 E := ↑u⁻¹
  have hab : a * b = 1 := by
    change a * ↑u⁻¹ = 1
    rw [← hu]
    exact Units.mul_inv u
  refine ⟨b.constPart, spectralOfL1 b.funcPart, ?_⟩
  rw [← ha_eq, ← UnitizedL1.toFourierRadon, ← UnitizedL1.toFourierRadon_mul, hab,
    UnitizedL1.toFourierRadon_one]

/-- Wiener's inverse theorem in `A₀ = ℂ + B⁰(E)` in positive dimension,
from a uniform positive pointwise lower bound `|c + f(x)| ≥ δ`. -/
theorem exists_unitized_inverse_of_lower_bound (hpos : 0 < Module.finrank ℝ E)
    (c : ℂ) (f : SpectralBarron 0 E) {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ x : E, δ ≤ ‖c + toBoundedContinuous (le_refl 0) f.1 x‖) :
    ∃ (d' : ℂ) (g : SpectralBarron 0 E),
      product (le_refl 0) (constant 0 c + f.1) (constant 0 d' + g.1) = constant 0 1 := by
  let a : UnitizedL1 E := ⟨c, l1OfSpectral f⟩
  have ha_eq : a.toFourierRadon = constant 0 c + f.1 := by
    simp only [UnitizedL1.toFourierRadon, a, spectralOfL1_l1OfSpectral]
  have ha_eval (x : E) : a.fourierEval x = c + toBoundedContinuous (le_refl 0) f.1 x := by
    rw [← a.toBoundedContinuous_toFourierRadon, ha_eq]
    change (toBoundedContinuousCLM (le_refl 0) (constant 0 c + f.1)) x = _
    rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
    rfl
  have hunit : IsUnit a := isUnit_of_lower_bound hpos hδpos (fun x => by rw [ha_eval]; exact hδ x)
  obtain ⟨u, hu⟩ := hunit
  let b : UnitizedL1 E := ↑u⁻¹
  have hab : a * b = 1 := by
    change a * ↑u⁻¹ = 1
    rw [← hu]
    exact Units.mul_inv u
  refine ⟨b.constPart, spectralOfL1 b.funcPart, ?_⟩
  rw [← ha_eq, ← UnitizedL1.toFourierRadon, ← UnitizedL1.toFourierRadon_mul, hab,
    UnitizedL1.toFourierRadon_one]

end Barron.Wiener

end
