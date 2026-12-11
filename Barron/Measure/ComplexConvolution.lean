module

public import Barron.Measure.ComplexProduct
public import Barron.Measure.Moment

/-!
# Convolution of actual finite complex measures

Convolution is the native pushforward under addition of the genuine complex
product measure. Its variation is bounded by the positive convolution of the
two variation measures. Bounded measurable tests satisfy the actual Fubini
formula, and multiplicative tests turn convolution into multiplication.

The weighted estimates use the literal Japanese-bracket moments. Convolution
is constructed here for finite complex measures; no convolution of arbitrary
locally finite complex measures is asserted.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Barron.ComplexMeasure

section MeasurableMonoid

variable {E : Type*} [AddMonoid E] [MeasurableSpace E]

/-- Convolution is the actual complex product pushed forward under addition. -/
def conv (c d : MeasureTheory.ComplexMeasure E) : MeasureTheory.ComplexMeasure E :=
  (prod c d).map (fun z : E × E => z.1 + z.2)

/-- Convolution is bounded by the product of the two exact TV norms. -/
theorem norm_conv_le (c d : MeasureTheory.ComplexMeasure E) :
    ‖conv c d‖ ≤ ‖c‖ * ‖d‖ :=
  (norm_map_le (prod c d) _).trans_eq (norm_prod c d)

@[simp]
theorem conv_zero (c : MeasureTheory.ComplexMeasure E) : conv c 0 = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [norm_zero, mul_zero] using norm_conv_le c 0)
    (norm_nonneg _)

@[simp]
theorem zero_conv (c : MeasureTheory.ComplexMeasure E) : conv 0 c = 0 := by
  apply norm_eq_zero.mp
  exact le_antisymm (by simpa only [norm_zero, zero_mul] using norm_conv_le 0 c)
    (norm_nonneg _)

variable [MeasurableAdd₂ E]

/-- The variation of complex convolution is bounded by convolution of variations. -/
theorem variation_conv_le (c d : MeasureTheory.ComplexMeasure E) :
    (conv c d).variation ≤ c.variation.conv d.variation := by
  simpa only [conv, Measure.conv, variation_prod] using
    variation_map_le (prod c d) measurable_add

/-- Set values of convolution are genuine integrals over the addition preimage. -/
theorem conv_apply (c d : MeasureTheory.ComplexMeasure E) {s : Set E}
    (hs : MeasurableSet s) :
    conv c d s = ∫ z in (fun z : E × E => z.1 + z.2) ⁻¹' s,
      c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2
        ∂(c.variation.prod d.variation) := by
  rw [conv, MeasureTheory.VectorMeasure.map_apply _ measurable_add hs,
    prod_apply c d (measurable_add hs)]

/-- Bounded-test integration against convolution is integration of the
addition pullback against the complex product. -/
theorem integral_conv_eq_integral_prod (c d : MeasureTheory.ComplexMeasure E)
    {f : E → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    integral (conv c d) f = integral (prod c d) (fun z => f (z.1 + z.2)) :=
  integral_map (prod c d) measurable_add hf hC

/-- The bounded-test convolution integrand is actually integrable against
the positive product variation measure. -/
theorem integrable_conv_rnDeriv (c d : MeasureTheory.ComplexMeasure E)
    {f : E → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun z : E × E => f (z.1 + z.2) *
      (c.rnDeriv c.variation z.1 * d.rnDeriv d.variation z.2))
      (c.variation.prod d.variation) :=
  integrable_mul_prod_rnDeriv c d (hf.comp_measurable measurable_add)
    (fun z => hC (z.1 + z.2))

/-- The actual bounded-test Fubini formula for finite complex convolution. -/
theorem integral_conv (c d : MeasureTheory.ComplexMeasure E)
    {f : E → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    integral (conv c d) f = ∫ x, ∫ y,
      f (x + y) * (c.rnDeriv c.variation x * d.rnDeriv d.variation y)
        ∂d.variation ∂c.variation := by
  rw [integral_conv_eq_integral_prod c d hf hC]
  exact integral_prod c d (hf.comp_measurable measurable_add)
    (fun z => hC (z.1 + z.2))

/-- A bounded measurable multiplicative test turns complex convolution into
the product of its two actual complex integrals. -/
theorem integral_conv_mul (c d : MeasureTheory.ComplexMeasure E)
    {f : E → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hmul : ∀ x y, f (x + y) = f x * f y) :
    integral (conv c d) f = integral c f * integral d f := by
  rw [integral_conv_eq_integral_prod c d hf hC]
  simp_rw [hmul]
  exact integral_prod_mul c d f f

end MeasurableMonoid

section Weighted

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The all-real-order Peetre estimate for the actual finite convolution.
The second factor has moment order `|s|`. -/
theorem weightedMoment_variation_conv_le (s : ℝ) (c d : MeasureTheory.ComplexMeasure E) :
    weightedMoment s (conv c d).variation ≤ ENNReal.ofReal (Real.sqrt 2 ^ |s|) *
      weightedMoment s c.variation * weightedMoment |s| d.variation := by
  letI := isFiniteMeasure_variation d
  exact (weightedMoment_mono_measure s (variation_conv_le c d)).trans
    (weightedMoment_conv_le s c.variation d.variation)

/-- For nonnegative order, finite complex convolution preserves the same
moment order with the explicit source weight constant. -/
theorem weightedMoment_variation_conv_le_of_nonneg {s : ℝ} (hs : 0 ≤ s)
    (c d : MeasureTheory.ComplexMeasure E) :
    weightedMoment s (conv c d).variation ≤ ENNReal.ofReal (Real.sqrt 2 ^ s) *
      weightedMoment s c.variation * weightedMoment s d.variation := by
  simpa only [abs_of_nonneg hs] using weightedMoment_variation_conv_le s c d

/-- Finite moments of a nonnegative order imply a finite moment of that
same order for the constructed complex convolution. -/
theorem weightedMoment_variation_conv_lt_top_of_nonneg {s : ℝ} (hs : 0 ≤ s)
    (c d : MeasureTheory.ComplexMeasure E)
    (hc : weightedMoment s c.variation < ∞) (hd : weightedMoment s d.variation < ∞) :
    weightedMoment s (conv c d).variation < ∞ :=
  lt_of_le_of_lt (weightedMoment_variation_conv_le_of_nonneg hs c d)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc) hd)

end Weighted

end Barron.ComplexMeasure

end
