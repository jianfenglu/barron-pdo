module

public import Barron.Fourier.Stieltjes
public import Barron.Measure.ComplexConvolution
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!+# Pointwise products in Fourier–Radon spaces

At a nonnegative order, the actual Fourier measures are finite. Their native
complex convolution has the required weighted moment. Its inverse Fourier
transform, with the exact angular normalization, has bounded continuous
representative equal to the literal pointwise product.

The product is a bounded complex-bilinear operation on the original complete
normed space. Associativity, commutativity, and the actual constant-one unit
follow through the injective function representative. The original weighted
norm is retained, with factor `(2π)⁻ᵈ * (sqrt 2)^s`; no multiplicative norm
bound with constant one is installed as a typeclass assumption.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap BoundedContinuousFunction

namespace Barron

namespace Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angular plane-wave test is multiplicative under frequency addition. -/
theorem planeWave_add_frequency (ξ η x : E) :
    planeWave (ξ + η) x = planeWave ξ x * planeWave η x := by
  simp only [planeWave, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

end Fourier

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- Finite reconstruction retains the exact variation of the intrinsic Fourier measure. -/
theorem variation_finiteFourierMeasure (hs : 0 ≤ s) (u : FourierRadon s E) :
    (finiteFourierMeasure hs u).variation = (fourierMeasure u).1.variation := by
  rw [← LocalComplexMeasure.variation_ofComplexMeasure,
    ofComplexMeasure_finiteFourierMeasure]

/-- The actual finite Fourier measure has the original finite weighted moment. -/
theorem weightedMoment_finiteFourierMeasure_lt_top (hs : 0 ≤ s) (u : FourierRadon s E) :
    weightedMoment s (finiteFourierMeasure hs u).variation < ⊤ := by
  rw [variation_finiteFourierMeasure]
  exact (fourierMeasure u).2

/-- The actual convolution, admitted at the same weighted order. -/
def convolutionFourierMeasure (hs : 0 ≤ s) (u v : FourierRadon s E) : WeightedMeasure s E :=
  ⟨LocalComplexMeasure.ofComplexMeasure
    (ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v)), by
    change weightedMoment s (LocalComplexMeasure.ofComplexMeasure _).variation < ⊤
    rw [LocalComplexMeasure.variation_ofComplexMeasure]
    exact ComplexMeasure.weightedMoment_variation_conv_lt_top_of_nonneg hs _ _
      (weightedMoment_finiteFourierMeasure_lt_top hs u)
      (weightedMoment_finiteFourierMeasure_lt_top hs v)⟩

/-- The weighted convolution norm has the explicit Japanese-bracket constant. -/
theorem norm_convolutionFourierMeasure_le (hs : 0 ≤ s) (u v : FourierRadon s E) :
    ‖convolutionFourierMeasure hs u v‖ ≤ Real.sqrt 2 ^ s * ‖u‖ * ‖v‖ := by
  have hfin : ENNReal.ofReal (Real.sqrt 2 ^ s) *
      weightedMoment s (finiteFourierMeasure hs u).variation *
      weightedMoment s (finiteFourierMeasure hs v).variation < ⊤ :=
    ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (weightedMoment_finiteFourierMeasure_lt_top hs u))
      (weightedMoment_finiteFourierMeasure_lt_top hs v)
  have h := ENNReal.toReal_mono hfin.ne
    (ComplexMeasure.weightedMoment_variation_conv_le_of_nonneg hs
      (finiteFourierMeasure hs u) (finiteFourierMeasure hs v))
  change (weightedMoment s (LocalComplexMeasure.ofComplexMeasure
    (ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v))).variation).toReal
      ≤ Real.sqrt 2 ^ s * ‖u‖ * ‖v‖
  rw [LocalComplexMeasure.variation_ofComplexMeasure]
  simpa only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    variation_finiteFourierMeasure, norm_eq_fourierMeasure,
    WeightedMeasure.norm_eq_weightedMoment] using h

/-- The actual inverse Fourier transform of the correctly normalized convolution. -/
def product (hs : 0 ≤ s) (u v : FourierRadon s E) : FourierRadon s E :=
  ofWeightedMeasure
    (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) • convolutionFourierMeasure hs u v)

/-- The selected Fourier measure is the constructed normalized convolution measure. -/
theorem fourierMeasure_product (hs : 0 ≤ s) (u v : FourierRadon s E) :
    fourierMeasure (product hs u v) =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) • convolutionFourierMeasure hs u v) := by
  rw [product, fourierMeasure_ofWeightedMeasure]

/-- The Fourier measure identity holds on the actual intrinsic local carrier. -/
theorem fourierMeasure_product_val (hs : 0 ≤ s) (u v : FourierRadon s E) :
    (fourierMeasure (product hs u v)).1 =
      LocalComplexMeasure.ofComplexMeasure
        (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
          ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v)) := by
  rw [fourierMeasure_product]
  change (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
    LocalComplexMeasure.ofComplexMeasure
      (ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v))) = _
  exact (LocalComplexMeasure.ofComplexMeasureLinearMap.map_smul _ _).symm

/-- The product's actual native finite Fourier measure is the normalized convolution. -/
theorem finiteFourierMeasure_product (hs : 0 ≤ s) (u v : FourierRadon s E) :
    finiteFourierMeasure hs (product hs u v) =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
        ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v)) := by
  apply LocalComplexMeasure.ofComplexMeasure_injective
  rw [ofComplexMeasure_finiteFourierMeasure, fourierMeasure_product_val]

/-- The literal source norm bound, including its exact angular and Peetre factors. -/
theorem norm_product_le (hs : 0 ≤ s) (u v : FourierRadon s E) :
    ‖product hs u v‖ ≤
      (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ s) * ‖u‖ * ‖v‖ := by
  have ha : 0 ≤ ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ := by positivity
  rw [norm_eq_fourierMeasure, fourierMeasure_product, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (norm_convolutionFourierMeasure_le hs u v) ha).trans_eq
    (by ring)

/-- The constructed product is the literal pointwise product of the actual representatives. -/
theorem toBoundedContinuous_product (hs : 0 ≤ s) (u v : FourierRadon s E) :
    toBoundedContinuous hs (product hs u v) =
      toBoundedContinuous hs u * toBoundedContinuous hs v := by
  ext x
  change toBoundedContinuous hs (product hs u v) x =
    toBoundedContinuous hs u x * toBoundedContinuous hs v x
  simp only [toBoundedContinuous_apply, finiteFourierMeasure_product,
    ComplexMeasure.integral_smul_measure]
  rw [ComplexMeasure.integral_conv_mul (finiteFourierMeasure hs u) (finiteFourierMeasure hs v)
    (Fourier.continuous_planeWave_frequency x).measurable.stronglyMeasurable
    (fun ξ => (Fourier.norm_planeWave ξ x).le)
    (fun ξ η => Fourier.planeWave_add_frequency ξ η x)]
  ring

/-- The same pointwise identity for the continuous linear inclusion. -/
theorem toBoundedContinuousCLM_product (hs : 0 ≤ s) (u v : FourierRadon s E) :
    toBoundedContinuousCLM hs (product hs u v) =
      toBoundedContinuousCLM hs u * toBoundedContinuousCLM hs v :=
  toBoundedContinuous_product hs u v

/-- The resulting distribution represents the actual pointwise product of functions. -/
theorem product_represents (hs : 0 ≤ s) (u v : FourierRadon s E) :
    Barron.BoundedContinuousFunction.toTemperedDistribution volume
      (toBoundedContinuous hs u * toBoundedContinuous hs v) = (product hs u v).toDistribution := by
  rw [← toBoundedContinuous_product, toBoundedContinuous_represents]

/-- Fourier transform of the actual product distribution is the normalized finite convolution. -/
theorem angularFourierDistribution_product (hs : 0 ≤ s) (u v : FourierRadon s E) :
    Fourier.angularFourierDistribution E (product hs u v).toDistribution =
      ComplexMeasure.toTemperedDistribution
        (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
          ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v)) := by
  rw [← toBoundedContinuous_represents hs (product hs u v), toBoundedContinuous,
    Fourier.toTemperedDistribution_inverseStieltjesBCF,
    ContinuousLinearEquiv.apply_symm_apply, finiteFourierMeasure_product]

/-- At nonnegative order finite reconstruction recovers the actual Fourier atom of a plane wave. -/
theorem finiteFourierMeasure_planeWave (hs : 0 ≤ s) (ξ : E) :
    finiteFourierMeasure hs (planeWave s ξ) =
      (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) • VectorMeasure.dirac ξ (1 : ℂ) := by
  apply LocalComplexMeasure.ofComplexMeasure_injective
  rw [ofComplexMeasure_finiteFourierMeasure, fourierMeasure_planeWave]
  change ((((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) •
    LocalComplexMeasure.ofComplexMeasure (VectorMeasure.dirac ξ (1 : ℂ))) = _
  exact (LocalComplexMeasure.ofComplexMeasureLinearMap.map_smul _ _).symm

/-- The bounded continuous representative of the actual plane wave is its original exponential. -/
theorem toBoundedContinuous_planeWave_apply (hs : 0 ≤ s) (ξ x : E) :
    toBoundedContinuous hs (planeWave s ξ) x = Fourier.planeWave ξ x := by
  rw [toBoundedContinuous_apply, finiteFourierMeasure_planeWave,
    ComplexMeasure.integral_smul_measure, ComplexMeasure.integral_dirac_unit,
    Complex.ofReal_inv, ← mul_assoc]
  have h : (((2 * Real.pi) ^ Module.finrank ℝ E : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  rw [inv_mul_cancel₀ h, one_mul]

/-- The representative of each constant distribution is the actual constant function. -/
theorem toBoundedContinuous_constant (hs : 0 ≤ s) (z : ℂ) :
    toBoundedContinuous (E := E) hs (constant s z) =
      _root_.BoundedContinuousFunction.const E z := by
  ext x
  change (toBoundedContinuousCLM hs (z • planeWave s (0 : E))) x = z
  rw [map_smul]
  change z * toBoundedContinuous hs (planeWave s (0 : E)) x = z
  rw [toBoundedContinuous_planeWave_apply, Fourier.planeWave_zero, mul_one]

/-- Addition in the first argument distributes over the actual pointwise product. -/
theorem product_add_left (hs : 0 ≤ s) (u v w : FourierRadon s E) :
    product hs (u + v) w = product hs u w + product hs v w := by
  apply toBoundedContinuousCLM_injective hs
  simp only [toBoundedContinuousCLM_product, map_add, add_mul]

/-- Addition in the second argument distributes over the actual pointwise product. -/
theorem product_add_right (hs : 0 ≤ s) (u v w : FourierRadon s E) :
    product hs u (v + w) = product hs u v + product hs u w := by
  apply toBoundedContinuousCLM_injective hs
  simp only [toBoundedContinuousCLM_product, map_add, mul_add]

/-- The actual product is complex-linear in its first argument. -/
theorem product_smul_left (hs : 0 ≤ s) (z : ℂ) (u v : FourierRadon s E) :
    product hs (z • u) v = z • product hs u v := by
  apply toBoundedContinuousCLM_injective hs
  simp only [toBoundedContinuousCLM_product, map_smul, smul_mul_assoc]

/-- The actual product is complex-linear in its second argument. -/
theorem product_smul_right (hs : 0 ≤ s) (z : ℂ) (u v : FourierRadon s E) :
    product hs u (z • v) = z • product hs u v := by
  apply toBoundedContinuousCLM_injective hs
  simp only [toBoundedContinuousCLM_product, map_smul, mul_smul_comm]

/-- The actual product is associative on the original distribution carrier. -/
theorem product_assoc (hs : 0 ≤ s) (u v w : FourierRadon s E) :
    product hs (product hs u v) w = product hs u (product hs v w) := by
  apply toBoundedContinuousCLM_injective hs
  simp only [toBoundedContinuousCLM_product, mul_assoc]

/-- The actual product is commutative. -/
theorem product_comm (hs : 0 ≤ s) (u v : FourierRadon s E) :
    product hs u v = product hs v u := by
  apply toBoundedContinuousCLM_injective hs
  simp only [toBoundedContinuousCLM_product, mul_comm]

/-- The actual constant-one distribution is a left unit. -/
theorem constant_one_product (hs : 0 ≤ s) (u : FourierRadon s E) :
    product hs (constant s 1) u = u := by
  apply toBoundedContinuousCLM_injective hs
  rw [toBoundedContinuousCLM_product]
  have h : toBoundedContinuousCLM (E := E) hs (constant s 1) = 1 :=
    toBoundedContinuous_constant hs 1
  rw [h, one_mul]

/-- The actual constant-one distribution is a right unit. -/
theorem product_constant_one (hs : 0 ≤ s) (u : FourierRadon s E) :
    product hs u (constant s 1) = u := by
  rw [product_comm, constant_one_product]

/-- The product bundled as a complex-bilinear map on the existing vector space. -/
def productLinearMap (hs : 0 ≤ s) :
    FourierRadon s E →ₗ[ℂ] FourierRadon s E →ₗ[ℂ] FourierRadon s E :=
  LinearMap.mk₂ ℂ (product hs) (product_add_left hs) (product_smul_left hs)
    (product_add_right hs) (product_smul_right hs)

/-- The same actual product, continuous with the exact weighted-norm bound. -/
def productCLM (hs : 0 ≤ s) :
    FourierRadon s E →L[ℂ] FourierRadon s E →L[ℂ] FourierRadon s E :=
  (productLinearMap hs).mkContinuous₂
    (((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ s) (norm_product_le hs)

@[simp]
theorem productCLM_apply (hs : 0 ≤ s) (u v : FourierRadon s E) :
    productCLM hs u v = product hs u v := rfl

/-- The bilinear operator norm retains both exact source constants. -/
theorem norm_productCLM_le (hs : 0 ≤ s) :
    ‖productCLM (E := E) hs‖ ≤
      ((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ * Real.sqrt 2 ^ s :=
  LinearMap.mkContinuous₂_norm_le _ (by positivity) (norm_product_le hs)

/-- Multiplication is jointly continuous in the original complete norm topology. -/
theorem continuous_product (hs : 0 ≤ s) :
    Continuous (fun p : FourierRadon s E × FourierRadon s E => product hs p.1 p.2) :=
  ((productCLM hs).continuous.comp continuous_fst).clm_apply continuous_snd

end FourierRadon

end Barron

end
