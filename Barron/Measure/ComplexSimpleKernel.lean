module

public import Barron.Measure.ComplexDuality
public import Barron.Measure.ComplexProduct
public import Barron.Measure.ComplexDensityIntegral

/-!
# Actual measures from finite simple families of complex measures

A finite simple family is integrated by taking a finite sum of products of
outer-measure restrictions and its constant inner measures. Bounded complex
densities and measurable pushforwards then give actual finite kernel measures.

The bounded-test formulas use genuine integrability and product Fubini. The
total-variation difference is bounded by the L1 distance of the simple families,
using the proved unit-test characterization of the exact TV norm. These are
finite-simple constructions; no limit of general measure-valued families or
pseudodifferential operator is defined here.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace Barron.ComplexMeasure

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Integrating a jointly strongly measurable test against a fixed complex
measure gives a strongly measurable scalar parameter function. -/
theorem stronglyMeasurable_integral_prod_right (d : MeasureTheory.ComplexMeasure Y)
    {g : X × Y → ℂ} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x => integral d (fun y => g (x, y))) := by
  letI := isFiniteMeasure_variation d
  exact (hg.mul (stronglyMeasurable_rnDeriv d d.variation).comp_snd).integral_prod_right'

/-- Bounded-test Fubini in terms of the actual nested complex integrals. -/
theorem integral_prod_nested (c : MeasureTheory.ComplexMeasure X)
    (d : MeasureTheory.ComplexMeasure Y) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) {C : ℝ≥0} (hb : ∀ z, ‖g z‖ ≤ C) :
    integral (prod c d) g = integral c (fun x => integral d (fun y => g (x, y))) := by
  rw [integral_prod c d hg hb]
  unfold integral
  apply MeasureTheory.integral_congr_ae
  exact ae_of_all _ fun x => by
    calc
      (∫ y, g (x, y) * (c.rnDeriv c.variation x * d.rnDeriv d.variation y)
          ∂d.variation) =
          ∫ y, (g (x, y) * d.rnDeriv d.variation y) * c.rnDeriv c.variation x
            ∂d.variation := by
        apply MeasureTheory.integral_congr_ae
        exact ae_of_all _ fun y => by ring
      _ = _ := MeasureTheory.integral_mul_const _ _

/-- A finite simple family is genuinely integrable in TV against finite outer variation. -/
theorem integrable_simpleFamily (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) :
    Integrable b c.variation := by
  letI := isFiniteMeasure_variation c
  obtain ⟨A, hA⟩ := b.exists_forall_norm_le
  exact Integrable.of_bound b.stronglyMeasurable.aestronglyMeasurable A (ae_of_all _ hA)

/-- A finite simple choice of inner measure preserves parameter measurability. -/
theorem stronglyMeasurable_integral_simpleFamily
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x => integral (b x) (fun y => g (x, y))) :=
  (b.measurable_bind (fun d x => integral d (fun y => g (x, y)))
    (fun d => (stronglyMeasurable_integral_prod_right d hg).measurable)).stronglyMeasurable

/-- Bounded jointly measurable tests give actual outer integrability for each simple family. -/
theorem integrable_integral_simpleFamily (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) {C : ℝ≥0} (hb : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun x => integral (b x) (fun y => g (x, y))) c.variation := by
  obtain ⟨A, hA⟩ := b.exists_forall_norm_le
  apply integrable_test_of_bounded c (stronglyMeasurable_integral_simpleFamily b hg)
    (C := (C : ℝ) * A)
  intro x
  exact (norm_integral_le (b x) (fun y => hb (x, y))).trans
    (mul_le_mul_of_nonneg_left (hA x) C.coe_nonneg)

/-- The scalar weak integral is bounded by the actual L1 norm of the simple family. -/
theorem norm_integral_simpleFamily_le (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) {C : ℝ≥0} (hb : ∀ z, ‖g z‖ ≤ C) :
    ‖integral c (fun x => integral (b x) (fun y => g (x, y)))‖ ≤
      (C : ℝ) * ∫ x, ‖b x‖ ∂c.variation := by
  have hi := integrable_integral_simpleFamily c b hg hb
  calc
    _ ≤ ∫ x, ‖integral (b x) (fun y => g (x, y))‖ ∂c.variation :=
      norm_integral_le_integral_norm c hi
    _ ≤ ∫ x, (C : ℝ) * ‖b x‖ ∂c.variation :=
      MeasureTheory.integral_mono hi.norm ((integrable_simpleFamily c b).norm.const_mul C)
        (fun x => norm_integral_le (b x) (fun y => hb (x, y)))
    _ = _ := MeasureTheory.integral_const_mul _ _

/-- The scalar weak-integral difference is controlled by the actual L1 TV difference. -/
theorem norm_integral_simpleFamily_sub_le (c : MeasureTheory.ComplexMeasure X)
    (b d : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) {C : ℝ≥0} (hb : ∀ z, ‖g z‖ ≤ C) :
    ‖integral c (fun x => integral (b x) (fun y => g (x, y))) -
      integral c (fun x => integral (d x) (fun y => g (x, y)))‖ ≤
        (C : ℝ) * ∫ x, ‖b x - d x‖ ∂c.variation := by
  have hib := integrable_integral_simpleFamily c b hg hb
  have hid := integrable_integral_simpleFamily c d hg hb
  calc
    _ ≤ ∫ x, ‖integral (b x) (fun y => g (x, y)) -
        integral (d x) (fun y => g (x, y))‖ ∂c.variation :=
      norm_integral_sub_test_le c hib hid
    _ ≤ ∫ x, (C : ℝ) * ‖b x - d x‖ ∂c.variation :=
      MeasureTheory.integral_mono (hib.sub hid).norm
        (((integrable_simpleFamily c b).sub (integrable_simpleFamily c d)).norm.const_mul C)
        (fun x => norm_integral_sub_measure_le (b x) (d x)
          (hg.comp_measurable measurable_prodMk_left) (fun y => hb (x, y)))
    _ = _ := MeasureTheory.integral_const_mul _ _

private theorem integral_restrict_indicator (c : MeasureTheory.ComplexMeasure X)
    (f : X → ℂ) {s : Set X} (hs : MeasurableSet s) :
    integral (c.restrict s) f = integral c (s.indicator f) := by
  rw [integral_restrict c f hs]
  unfold integral
  simp_rw [← Set.indicator_mul_left]
  rw [MeasureTheory.integral_indicator hs]

private theorem integral_finset_sum_test {ι : Type*} (c : MeasureTheory.ComplexMeasure X)
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) c.variation) :
    integral c (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, integral c (f i) := by
  simp only [integral, Finset.sum_mul]
  exact MeasureTheory.integral_finset_sum s
    (fun i hi => integrable_mul_rnDeriv_variation c (hf i hi))

/-- The actual finite product with a simple measure family: restrict the outer
measure to each measurable fiber and sum the genuine constant-inner products. -/
def simpleProduct (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) :
    MeasureTheory.ComplexMeasure (X × Y) := by
  classical
  exact ∑ d ∈ b.range, prod (c.restrict (b ⁻¹' {d})) d

/-- The finite simple-family product satisfies the genuine nested bounded-test formula. -/
theorem integral_simpleProduct (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) {C : ℝ≥0} (hb : ∀ z, ‖g z‖ ≤ C) :
    integral (simpleProduct c b) g =
      integral c (fun x => integral (b x) (fun y => g (x, y))) := by
  classical
  let f : MeasureTheory.ComplexMeasure Y → X → ℂ :=
    fun d x => (b ⁻¹' {d}).indicator (fun x => integral d (fun y => g (x, y))) x
  have hf (d : MeasureTheory.ComplexMeasure Y) : Integrable (f d) c.variation := by
    apply (integrable_test_of_bounded c (stronglyMeasurable_integral_prod_right d hg)
      (C := (C : ℝ) * ‖d‖) (fun x => norm_integral_le d (fun y => hb (x, y)))).indicator
        (b.measurableSet_fiber d)
  have hsum : (fun x => ∑ d ∈ b.range, f d x) =
      fun x => integral (b x) (fun y => g (x, y)) := by
    funext x
    calc
      ∑ d ∈ b.range, f d x = f (b x) x := by
        apply Finset.sum_eq_single (b x)
        · intro d _hd hdx
          apply Set.indicator_of_notMem
          simpa only [Set.mem_preimage, Set.mem_singleton_iff] using Ne.symm hdx
        · intro hx
          exact False.elim (hx (b.mem_range_self x))
      _ = _ := Set.indicator_of_mem (by simp) _
  calc
    integral (simpleProduct c b) g =
        ∑ d ∈ b.range, integral (prod (c.restrict (b ⁻¹' {d})) d) g :=
      integral_finset_sum_measure b.range _ hg hb
    _ = ∑ d ∈ b.range, integral c (f d) := by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [integral_prod_nested _ _ hg hb,
        integral_restrict_indicator c _ (b.measurableSet_fiber d)]
    _ = integral c (fun x => ∑ d ∈ b.range, f d x) :=
      (integral_finset_sum_test c b.range f (fun d _ => hf d)).symm
    _ = _ := congrArg (integral c) hsum

/-- The simple-family product has TV norm bounded by the actual L1 family norm. -/
theorem norm_simpleProduct_le (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) :
    ‖simpleProduct c b‖ ≤ ∫ x, ‖b x‖ ∂c.variation := by
  apply norm_le_of_integral_le
  intro g hg hb
  rw [integral_simpleProduct c b hg (C := 1) hb]
  simpa only [NNReal.coe_one, one_mul] using
    norm_integral_simpleFamily_le c b hg (C := 1) hb

/-- The actual TV error is at most the L1 error of the finite simple families. -/
theorem norm_simpleProduct_sub_le (c : MeasureTheory.ComplexMeasure X)
    (b d : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) :
    ‖simpleProduct c b - simpleProduct c d‖ ≤ ∫ x, ‖b x - d x‖ ∂c.variation := by
  apply norm_le_of_integral_le
  intro g hg hb
  rw [integral_sub_measure _ _ hg hb,
    integral_simpleProduct c b hg (C := 1) hb,
    integral_simpleProduct c d hg (C := 1) hb]
  simpa only [NNReal.coe_one, one_mul] using
    norm_integral_simpleFamily_sub_le c b d hg (C := 1) hb

/-- Apply a bounded complex density and native pushforward to the actual
simple-family product. Exact integral formulas below require the map to be
measurable, as in the native pushforward API. -/
def simpleKernel (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hb : ∀ z, ‖H z‖ ≤ C)
    (F : X × Y → Z) : MeasureTheory.ComplexMeasure Z :=
  (density (simpleProduct c b) H (integrable_test_of_bounded _ hH hb)).map F

/-- Genuine iterated integration for the bounded-density measurable pushforward. -/
theorem integral_simpleKernel (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hb : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) {ψ : Z → ℂ}
    (hψ : StronglyMeasurable ψ) {D : ℝ≥0} (hψb : ∀ z, ‖ψ z‖ ≤ D) :
    integral (simpleKernel c b H hH hb F) ψ =
      integral c (fun x => integral (b x) (fun y => ψ (F (x, y)) * H (x, y))) := by
  rw [simpleKernel, integral_map _ hF hψ hψb, integral_density]
  apply integral_simpleProduct c b ((hψ.comp_measurable hF).mul hH) (C := D * C)
  intro z
  simpa only [Pi.mul_apply, Function.comp_apply, norm_mul, NNReal.coe_mul] using
    mul_le_mul (hψb (F z)) (hb z) (norm_nonneg (H z)) D.coe_nonneg

/-- The bounded kernel has its actual finite-measure norm estimate. -/
theorem norm_simpleKernel_le (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hb : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    ‖simpleKernel c b H hH hb F‖ ≤ (C : ℝ) * ∫ x, ‖b x‖ ∂c.variation := by
  apply norm_le_of_integral_le
  intro ψ hψ hψb
  rw [integral_simpleKernel c b H hH hb hF hψ (D := 1) hψb]
  apply norm_integral_simpleFamily_le c b ((hψ.comp_measurable hF).mul hH) (C := C)
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
  exact (mul_le_mul (hψb (F z)) (hb z) (norm_nonneg (H z)) zero_le_one).trans_eq
    (one_mul _)

/-- The same bounded complex kernel sends L1 simple-family errors to actual TV errors. -/
theorem norm_simpleKernel_sub_le (c : MeasureTheory.ComplexMeasure X)
    (b d : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hb : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    ‖simpleKernel c b H hH hb F - simpleKernel c d H hH hb F‖ ≤
      (C : ℝ) * ∫ x, ‖b x - d x‖ ∂c.variation := by
  apply norm_le_of_integral_le
  intro ψ hψ hψb
  rw [integral_sub_measure _ _ hψ hψb,
    integral_simpleKernel c b H hH hb hF hψ (D := 1) hψb,
    integral_simpleKernel c d H hH hb hF hψ (D := 1) hψb]
  apply norm_integral_simpleFamily_sub_le c b d ((hψ.comp_measurable hF).mul hH) (C := C)
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
  exact (mul_le_mul (hψb (F z)) (hb z) (norm_nonneg (H z)) zero_le_one).trans_eq
    (one_mul _)

end Barron.ComplexMeasure

end
