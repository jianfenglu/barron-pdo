module

public import Barron.Fourier.KernelPairing
public import Barron.Fourier.Product
public import Barron.Fourier.Multiindex
public import Barron.Measure.WeightedIntegralLinear
public import Barron.Measure.WeightedMultiplierIntegral
import Mathlib.Tactic.Ring

/-!
# Actual monomial weak kernels and normalized spatial derivatives

This reconstructs the unavailable monomial-kernel packet from the checked
weighted multiplier, finite convolution and weak Fourier pairing APIs.
The resulting equality is an equality of actual Fourier–Radon elements.
No classical composition identity or remainder order estimate is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap NNReal

namespace Barron.ComplexMeasure

variable {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- The genuine finite convolution pairing in nested complex-integral notation. -/
theorem integral_conv_iterated (c d : MeasureTheory.ComplexMeasure E)
    {f : E → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    integral (conv c d) f = integral c (fun x => integral d (fun y => f (x + y))) := by
  rw [integral_conv c d hf hC]
  unfold integral
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with x
  rw [← integral_mul_const]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with y
  ring

end Barron.ComplexMeasure

namespace Barron.FourierRadon

section ProductPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

/-- At nonnegative moment the intrinsic Fourier integral equals the actual
finite reconstruction's integral, with the same test and no new weighting. -/
theorem integral_fourierMeasure_eq_finite (hs : 0 ≤ s) (u : FourierRadon s E)
    (f : E → ℂ) :
    WeightedMeasure.integral (fourierMeasure u) f =
      ComplexMeasure.integral (finiteFourierMeasure hs u) f :=
  WeightedMeasure.integral_eq_integral_toFinite_zero hs (fourierMeasure u) f

/-- The Fourier transform of the actual product has its genuine double
Schwartz pairing, in the literal original weighted measures. -/
theorem angularFourierDistribution_product_apply (hs : 0 ≤ s)
    (u v : FourierRadon s E) (φ : 𝓢(E, ℂ)) :
    Fourier.angularFourierDistribution E (product hs u v).toDistribution φ =
      (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
        WeightedMeasure.integral (fourierMeasure u)
          (fun η => WeightedMeasure.integral (fourierMeasure v) (fun θ => φ (η + θ)))) := by
  rw [angularFourierDistribution_product, ComplexMeasure.toTemperedDistribution_smul]
  change (((((2 * Real.pi) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
    ComplexMeasure.toTemperedDistribution
      (ComplexMeasure.conv (finiteFourierMeasure hs u) (finiteFourierMeasure hs v)) φ) = _
  rw [ComplexMeasure.toTemperedDistribution_apply_integral,
    ComplexMeasure.integral_conv_iterated _ _ φ.continuous.stronglyMeasurable
      (SchwartzMap.norm_le_seminorm ℂ φ)]
  simp_rw [integral_fourierMeasure_eq_finite hs]

end ProductPairing

open Differential

variable {d : ℕ} {s : ℝ}

/-- The monomial family has its literal polynomial growth order and no
factor beyond the actual norm of its coefficient. -/
theorem norm_monomial_smul_le (α : Fin d → ℕ)
    (v : FourierRadon s (EuclideanSpace ℝ (Fin d))) (η : EuclideanSpace ℝ (Fin d)) :
    ‖monomial α η • v‖ ≤ ‖v‖ * weight (multiindexOrder α : ℝ) η := by
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (norm_monomial_le α η) (norm_nonneg v)).trans_eq
    (mul_comm _ _)

/-- The actual normalized weak kernel associated to a scalar frequency
monomial multiplying a fixed Fourier–Radon coefficient. -/
def monomialWeakOutputCLM (hs : 0 ≤ s) (α : Fin d → ℕ)
    (v : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon s (EuclideanSpace ℝ (Fin d)) :=
  weakOutputCLM s (multiindexOrder α : ℝ) (by rw [abs_of_nonneg hs])
    (fun η => monomial α η • v) ((continuous_monomial α).smul continuous_const)
    ⟨‖v‖, norm_nonneg v⟩ (norm_monomial_smul_le α v)

/-- A monomial weak kernel is exactly the actual product with the normalized
spatial derivative `D^α`, including the empty multiindex and dimension zero. -/
theorem monomialWeakOutputCLM_eq_product (hs : 0 ≤ s) (α : Fin d → ℕ)
    (v : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (u : FourierRadon (s + (multiindexOrder α : ℝ)) (EuclideanSpace ℝ (Fin d))) :
    monomialWeakOutputCLM hs α v u = product hs v (multiindexDerivative s α u) := by
  apply ext
  apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
  ext φ
  rw [monomialWeakOutputCLM, angularFourierDistribution_weakOutputCLM_apply,
    product_comm hs v (multiindexDerivative s α u), angularFourierDistribution_product_apply,
    fourierMeasure_multiindexDerivative, WeightedMeasure.integral_multiplier]
  apply congrArg (fun z : ℂ =>
    (((((2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹ : ℝ) : ℂ) * z))
  apply congrArg (WeightedMeasure.integral (fourierMeasure u))
  funext η
  have hsmul : fourierMeasure (monomial α η • v) =
      monomial α η • fourierMeasure v :=
    (fourierLinearIsometryEquiv s).map_smul (monomial α η) v
  rw [hsmul]
  exact WeightedMeasure.integral_smul_measure_schwartz (monomial α η) (fourierMeasure v)
    (WeightedMeasure.translateSchwartzTest φ η)

end Barron.FourierRadon

end
