module

public import Barron.Measure.ComplexPolar
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Bounded tests and the exact total-variation dual norm

Integration against a bounded strongly measurable complex test is a continuous
complex-linear functional on the actual finite complex-measure space. Its
Lipschitz bound is the uniform bound of the test. Integrable tests also satisfy
the ordinary integral norm and difference estimates.

The canonical polar density gives an explicit strongly measurable test bounded
by one everywhere. Its integral is the real total-variation norm. Consequently,
bounds on all unit-bounded measurable test integrals imply bounds on that exact
norm. No topology, regularity, or extra finiteness premise on the base space is
needed.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Topology

namespace Barron.ComplexMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The actual native complex RN derivative is strongly measurable. -/
theorem stronglyMeasurable_rnDeriv (c : MeasureTheory.ComplexMeasure X) (μ : Measure X) :
    StronglyMeasurable (c.rnDeriv μ) := by
  apply Measurable.stronglyMeasurable
  apply measurable_of_re_im
  · change Measurable (c.re.rnDeriv μ)
    exact MeasureTheory.SignedMeasure.measurable_rnDeriv _ _
  · change Measurable (c.im.rnDeriv μ)
    exact MeasureTheory.SignedMeasure.measurable_rnDeriv _ _

/-- Bounded strongly measurable tests are integrable against actual variation. -/
theorem integrable_test_of_bounded (c : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable f c.variation := by
  letI := isFiniteMeasure_variation c
  exact Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)

/-- Changing a test on a variation-null set does not change its complex integral. -/
theorem integral_congr_test_ae (c : MeasureTheory.ComplexMeasure X)
    {f g : X → ℂ} (h : f =ᵐ[c.variation] g) : integral c f = integral c g := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

/-- Addition of variation-integrable tests preserves the actual complex integral. -/
theorem integral_add_test (c : MeasureTheory.ComplexMeasure X) {f g : X → ℂ}
    (hf : Integrable f c.variation) (hg : Integrable g c.variation) :
    integral c (fun x => f x + g x) = integral c f + integral c g := by
  simp only [integral, add_mul]
  exact MeasureTheory.integral_add (integrable_mul_rnDeriv_variation c hf)
    (integrable_mul_rnDeriv_variation c hg)

/-- Subtraction of variation-integrable tests preserves the actual complex integral. -/
theorem integral_sub_test (c : MeasureTheory.ComplexMeasure X) {f g : X → ℂ}
    (hf : Integrable f c.variation) (hg : Integrable g c.variation) :
    integral c (fun x => f x - g x) = integral c f - integral c g := by
  simp only [integral, sub_mul]
  exact MeasureTheory.integral_sub (integrable_mul_rnDeriv_variation c hf)
    (integrable_mul_rnDeriv_variation c hg)

/-- Complex scalars pull out of the test argument, also for the total integral convention. -/
theorem integral_smul_test (c : MeasureTheory.ComplexMeasure X) (z : ℂ) (f : X → ℂ) :
    integral c (fun x => z * f x) = z * integral c f := by
  simp only [integral, mul_assoc]
  exact MeasureTheory.integral_const_mul z _

/-- Bounded strongly measurable tests satisfy additivity with integrability discharged. -/
theorem integral_add_bounded_test (c : MeasureTheory.ComplexMeasure X) {f g : X → ℂ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D) :
    integral c (fun x => f x + g x) = integral c f + integral c g :=
  integral_add_test c (integrable_test_of_bounded c hf hC)
    (integrable_test_of_bounded c hg hD)

/-- Bounded strongly measurable tests satisfy subtraction with integrability discharged. -/
theorem integral_sub_bounded_test (c : MeasureTheory.ComplexMeasure X) {f g : X → ℂ}
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {C D : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D) :
    integral c (fun x => f x - g x) = integral c f - integral c g :=
  integral_sub_test c (integrable_test_of_bounded c hf hC)
    (integrable_test_of_bounded c hg hD)

/-- The complex integral is bounded by the ordinary integral of the test modulus. -/
theorem norm_integral_le_integral_norm (c : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} (hf : Integrable f c.variation) :
    ‖integral c f‖ ≤ ∫ x, ‖f x‖ ∂c.variation := by
  apply MeasureTheory.norm_integral_le_of_norm_le hf.norm
  filter_upwards [norm_rnDeriv_variation_ae c] with x hx
  simp only [norm_mul, hx, mul_one, le_refl]

/-- The difference of test integrals is bounded by their actual L1 difference. -/
theorem norm_integral_sub_test_le (c : MeasureTheory.ComplexMeasure X) {f g : X → ℂ}
    (hf : Integrable f c.variation) (hg : Integrable g c.variation) :
    ‖integral c f - integral c g‖ ≤ ∫ x, ‖f x - g x‖ ∂c.variation := by
  rw [← integral_sub_test c hf hg]
  exact norm_integral_le_integral_norm c (hf.sub hg)

/-- The zero measure has zero integral for every test. -/
@[simp]
theorem integral_zero_measure (f : X → ℂ) :
    integral (0 : MeasureTheory.ComplexMeasure X) f = 0 := by
  simpa only [zero_smul, zero_mul] using
    integral_smul_measure 0 (0 : MeasureTheory.ComplexMeasure X) f

/-- Negation of a measure negates the integral for every test. -/
theorem integral_neg_measure (c : MeasureTheory.ComplexMeasure X) (f : X → ℂ) :
    integral (-c) f = -integral c f := by
  simpa only [neg_one_smul, neg_one_mul] using integral_smul_measure (-1) c f

/-- Subtraction of measures is respected for bounded strongly measurable tests. -/
theorem integral_sub_measure (c d : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    integral (c - d) f = integral c f - integral d f := by
  rw [sub_eq_add_neg, integral_add_measure c (-d) hf hb, integral_neg_measure,
    sub_eq_add_neg]

/-- A bounded test is Lipschitz in the actual total-variation norm. -/
theorem norm_integral_sub_measure_le (c d : MeasureTheory.ComplexMeasure X)
    {f : X → ℂ} (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖integral c f - integral d f‖ ≤ C * ‖c - d‖ := by
  rw [← integral_sub_measure c d hf hb]
  exact norm_integral_le (c - d) hb

/-- Integration against a bounded strongly measurable test as an actual complex CLM. -/
def boundedTestCLM (f : X → ℂ) (hf : StronglyMeasurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) : MeasureTheory.ComplexMeasure X →L[ℂ] ℂ :=
  ({ toFun := fun c => integral c f
     map_add' := fun c d => integral_add_measure c d hf hb
     map_smul' := fun z c => by
       simpa only [RingHom.id_apply, smul_eq_mul] using integral_smul_measure z c f } :
    MeasureTheory.ComplexMeasure X →ₗ[ℂ] ℂ).mkContinuous C
      (fun c => norm_integral_le c hb)

@[simp]
theorem boundedTestCLM_apply (f : X → ℂ) (hf : StronglyMeasurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (c : MeasureTheory.ComplexMeasure X) :
    boundedTestCLM f hf hb c = integral c f := rfl

/-- The test's uniform bound is an operator-norm bound for its integral functional. -/
theorem norm_boundedTestCLM_le (f : X → ℂ) (hf : StronglyMeasurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C) :
    ‖boundedTestCLM f hf hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Integration commutes with finite sums of actual complex measures. -/
theorem integral_finset_sum_measure {ι : Type*} (s : Finset ι)
    (c : ι → MeasureTheory.ComplexMeasure X) {f : X → ℂ}
    (hf : StronglyMeasurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    integral (∑ i ∈ s, c i) f = ∑ i ∈ s, integral (c i) f :=
  map_sum (boundedTestCLM f hf hb) c s

/-- The explicit Lipschitz constant is the nonnegative uniform test bound. -/
theorem lipschitzWith_integral_measure {f : X → ℂ} (hf : StronglyMeasurable f)
    {C : ℝ≥0} (hb : ∀ x, ‖f x‖ ≤ C) :
    LipschitzWith C (fun c : MeasureTheory.ComplexMeasure X => integral c f) := by
  apply LipschitzWith.of_dist_le_mul
  intro c d
  simpa only [dist_eq_norm] using norm_integral_sub_measure_le c d hf hb

/-- Every bounded strongly measurable test gives a TV-continuous integral functional. -/
theorem continuous_integral_measure {f : X → ℂ} (hf : StronglyMeasurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Continuous (fun c : MeasureTheory.ComplexMeasure X => integral c f) :=
  (boundedTestCLM f hf hb).continuous

/-- The conjugate polar density, set to zero off the closed unit disk. The
modification occurs only on a variation-null set. -/
def unitPolarTest (c : MeasureTheory.ComplexMeasure X) : X → ℂ := by
  classical
  exact fun x => if ‖c.rnDeriv c.variation x‖ ≤ 1 then
    star (c.rnDeriv c.variation x) else 0

/-- The explicit unit polar test is strongly measurable on the original measurable space. -/
theorem stronglyMeasurable_unitPolarTest (c : MeasureTheory.ComplexMeasure X) :
    StronglyMeasurable (unitPolarTest c) := by
  have h := stronglyMeasurable_rnDeriv c c.variation
  exact h.star.ite (h.norm.measurableSet_le stronglyMeasurable_const) stronglyMeasurable_const

/-- The polar test is bounded by one at every point, not only almost everywhere. -/
theorem norm_unitPolarTest_le (c : MeasureTheory.ComplexMeasure X) (x : X) :
    ‖unitPolarTest c x‖ ≤ 1 := by
  classical
  by_cases hx : ‖c.rnDeriv c.variation x‖ ≤ 1
  · simpa only [unitPolarTest, if_pos hx, norm_star] using hx
  · simp only [unitPolarTest, if_neg hx, norm_zero, zero_le_one]

/-- The polar test is the conjugate canonical density almost everywhere. -/
theorem unitPolarTest_ae (c : MeasureTheory.ComplexMeasure X) :
    unitPolarTest c =ᵐ[c.variation] fun x => star (c.rnDeriv c.variation x) := by
  filter_upwards [norm_rnDeriv_variation_ae c] with x hx
  simp only [unitPolarTest, hx, le_refl, if_true]

/-- The unit polar test is genuinely integrable against the finite variation. -/
theorem integrable_unitPolarTest (c : MeasureTheory.ComplexMeasure X) :
    Integrable (unitPolarTest c) c.variation :=
  integrable_test_of_bounded c (stronglyMeasurable_unitPolarTest c) (norm_unitPolarTest_le c)

/-- The explicit unit test attains the real total-variation norm in the bilinear pairing. -/
theorem integral_unitPolarTest (c : MeasureTheory.ComplexMeasure X) :
    integral c (unitPolarTest c) = (‖c‖ : ℂ) := by
  calc
    integral c (unitPolarTest c) = ∫ _ : X, (1 : ℂ) ∂c.variation := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [unitPolarTest_ae c, norm_rnDeriv_variation_ae c] with x hp hn
      rw [hp, Complex.star_def, Complex.conj_mul', hn]
      simp only [Complex.ofReal_one, one_pow]
    _ = (‖c‖ : ℂ) := by
      rw [MeasureTheory.integral_const, Complex.real_smul, mul_one]
      rfl

/-- A bound on all measurable unit-test integrals bounds the actual TV norm. -/
theorem norm_le_of_integral_le (c : MeasureTheory.ComplexMeasure X) {B : ℝ}
    (h : ∀ f : X → ℂ, StronglyMeasurable f → (∀ x, ‖f x‖ ≤ 1) →
      ‖integral c f‖ ≤ B) : ‖c‖ ≤ B := by
  have hp := h (unitPolarTest c) (stronglyMeasurable_unitPolarTest c) (norm_unitPolarTest_le c)
  simpa only [integral_unitPolarTest, Complex.norm_real, norm_norm] using hp

/-- Exact dual characterization of a TV norm bound using unit-bounded measurable tests. -/
theorem norm_le_iff_integral_le (c : MeasureTheory.ComplexMeasure X) (B : ℝ) :
    ‖c‖ ≤ B ↔ ∀ f : X → ℂ, StronglyMeasurable f → (∀ x, ‖f x‖ ≤ 1) →
      ‖integral c f‖ ≤ B := by
  constructor
  · intro hc f _hf hb
    have hnorm : ‖integral c f‖ ≤ ‖c‖ := by
      simpa only [one_mul] using norm_integral_le c hb
    exact hnorm.trans hc
  · exact norm_le_of_integral_le c

end Barron.ComplexMeasure

end
