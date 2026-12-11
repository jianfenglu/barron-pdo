module

public import Barron.Measure.ComplexKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
Positive variation tests and the literal positive double-integral kernel bound.
All recovered proof bodies are preserved; only the production module header changes.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace Barron.ComplexMeasure

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Positive bounded real tests are integrable against the actual variation. -/
theorem integrable_nonneg_variation_test (c : MeasureTheory.ComplexMeasure Y)
    {g : Y → ℝ} (hg : StronglyMeasurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ≥0} (hgC : ∀ y, g y ≤ C) : Integrable g c.variation := by
  letI := isFiniteMeasure_variation c
  exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun y => by
    simpa only [Real.norm_of_nonneg (hg0 y)] using hgC y)

/-- A positive bounded test is controlled by the exact variation mass. -/
theorem integral_variation_test_le (c : MeasureTheory.ComplexMeasure Y)
    {g : Y → ℝ} (hg : StronglyMeasurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ≥0} (hgC : ∀ y, g y ≤ C) :
    (∫ y, g y ∂c.variation) ≤ (C : ℝ) * ‖c‖ := by
  letI := isFiniteMeasure_variation c
  calc
    _ ≤ ∫ _ : Y, (C : ℝ) ∂c.variation :=
      MeasureTheory.integral_mono (integrable_nonneg_variation_test c hg hg0 hgC)
        (integrable_const _) hgC
    _ = _ := by
      rw [MeasureTheory.integral_const, smul_eq_mul, norm_eq_variation, mul_comm]
      rfl

private theorem integral_le_add_of_measure_le {μ ν κ : Measure Y}
    {g : Y → ℝ} (hle : μ ≤ ν + κ) (hg0 : ∀ y, 0 ≤ g y)
    (hν : Integrable g ν) (hκ : Integrable g κ) :
    (∫ y, g y ∂μ) ≤ (∫ y, g y ∂ν) + (∫ y, g y ∂κ) :=
  (MeasureTheory.integral_mono_measure hle (ae_of_all _ hg0)
    (hν.add_measure hκ)).trans_eq (MeasureTheory.integral_add_measure hν hκ)

/-- Keep complex-measure subadditivity behind an opaque theorem, with no
rewriting of a concrete measure through variation or a Bochner integral. -/
private theorem integral_variation_test_add_le (c d : MeasureTheory.ComplexMeasure Y)
    {g : Y → ℝ} (hg : StronglyMeasurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ≥0} (hgC : ∀ y, g y ≤ C) :
    (∫ y, g y ∂(c + d).variation) ≤
      (∫ y, g y ∂c.variation) + (∫ y, g y ∂d.variation) :=
  integral_le_add_of_measure_le (variation_add_le c d) hg0
    (integrable_nonneg_variation_test c hg hg0 hgC)
    (integrable_nonneg_variation_test d hg hg0 hgC)

/-- Abstract the elementary additive-group calculation before specializing the
functional to an actual variation integral. No positivity premise is needed. -/
private theorem subadditive_norm_bound_le_add_norm_sub {V : Type*}
    [SeminormedAddCommGroup V] (p : V → ℝ) (C : ℝ)
    (hadd : ∀ u v, p (u + v) ≤ p u + p v)
    (hbound : ∀ u, p u ≤ C * ‖u‖) (c d : V) :
    p c ≤ p d + C * ‖c - d‖ := by
  have heq : d + (c - d) = c :=
    (add_comm d (c - d)).trans (sub_add_cancel c d)
  calc
    p c = p (d + (c - d)) := congrArg p heq.symm
    _ ≤ p d + p (c - d) := hadd d (c - d)
    _ ≤ p d + C * ‖c - d‖ := add_le_add (le_refl (p d)) (hbound (c - d))

/-- Variation subadditivity controls a positive test when its complex measure varies. -/
theorem integral_variation_test_le_add (c d : MeasureTheory.ComplexMeasure Y)
    {g : Y → ℝ} (hg : StronglyMeasurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ≥0} (hgC : ∀ y, g y ≤ C) :
    (∫ y, g y ∂c.variation) ≤ (∫ y, g y ∂d.variation) + (C : ℝ) * ‖c - d‖ := by
  exact subadditive_norm_bound_le_add_norm_sub
    (fun e : MeasureTheory.ComplexMeasure Y => ∫ y, g y ∂e.variation) (C : ℝ)
    (fun u v => integral_variation_test_add_le u v hg hg0 hgC)
    (fun u => integral_variation_test_le u hg hg0 hgC) c d


/-- Positive bounded variation tests are Lipschitz in the original TV norm. -/
theorem norm_integral_variation_test_sub_le (c d : MeasureTheory.ComplexMeasure Y)
    {g : Y → ℝ} (hg : StronglyMeasurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ≥0} (hgC : ∀ y, g y ≤ C) :
    ‖(∫ y, g y ∂c.variation) - (∫ y, g y ∂d.variation)‖ ≤ (C : ℝ) * ‖c - d‖ := by
  rw [Real.norm_eq_abs, abs_le]
  have hcd := integral_variation_test_le_add c d hg hg0 hgC
  have hdc := integral_variation_test_le_add d c hg hg0 hgC
  rw [norm_sub_rev d c] at hdc
  constructor <;> linarith

/-- Continuity of a positive test integral needs no topology on its base space. -/
theorem continuous_integral_variation_test {g : Y → ℝ}
    (hg : StronglyMeasurable g) (hg0 : ∀ y, 0 ≤ g y)
    {C : ℝ≥0} (hgC : ∀ y, g y ≤ C) :
    Continuous (fun c : MeasureTheory.ComplexMeasure Y => ∫ y, g y ∂c.variation) := by
  have h : LipschitzWith C
      (fun c : MeasureTheory.ComplexMeasure Y => ∫ y, g y ∂c.variation) :=
    lipschitzWith_iff_norm_sub_le.mpr fun c d =>
      norm_integral_variation_test_sub_le c d hg hg0 hgC
  exact h.continuous

/-- A finite simple choice of variation measure preserves scalar measurability. -/
theorem stronglyMeasurable_integral_simpleVariationFamily
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) {g : X × Y → ℝ}
    (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun x => ∫ y, g (x, y) ∂(b x).variation) := by
  apply Measurable.stronglyMeasurable
  apply b.measurable_bind (fun c x => ∫ y, g (x, y) ∂c.variation)
  intro c
  letI := isFiniteMeasure_variation c
  exact hg.integral_prod_right'.measurable

/-- Positive jointly measurable bounded tests give measurable variation-family integrals. -/
theorem stronglyMeasurable_integral_variation_family
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {g : X × Y → ℝ} (hg : StronglyMeasurable g) (hg0 : ∀ z, 0 ≤ g z)
    {C : ℝ≥0} (hgC : ∀ z, g z ≤ C) :
    StronglyMeasurable (fun x => ∫ y, g (x, y) ∂(b x).variation) := by
  apply stronglyMeasurable_of_tendsto atTop
    (fun n => stronglyMeasurable_integral_simpleVariationFamily (hb.approx n) hg)
  apply tendsto_pi_nhds.mpr
  intro x
  exact (continuous_integral_variation_test
    (hg.comp_measurable measurable_prodMk_left) (fun y => hg0 (x, y))
    (fun y => hgC (x, y))).tendsto (b x) |>.comp (hb.tendsto_approx x)

/-- The positive iterated variation integral is genuinely integrable. -/
theorem integrable_integral_variation_family (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    (hbi : Integrable b c.variation) {g : X × Y → ℝ}
    (hg : StronglyMeasurable g) (hg0 : ∀ z, 0 ≤ g z)
    {C : ℝ≥0} (hgC : ∀ z, g z ≤ C) :
    Integrable (fun x => ∫ y, g (x, y) ∂(b x).variation) c.variation := by
  apply (hbi.norm.const_mul (C : ℝ)).mono'
    (stronglyMeasurable_integral_variation_family hb hg hg0 hgC).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg (fun y => hg0 (x, y)))]
  exact integral_variation_test_le (b x)
    (hg.comp_measurable measurable_prodMk_left) (fun y => hg0 (x, y)) (fun y => hgC (x, y))

/-- The actual kernel norm is bounded by its literal positive double integral,
before any uniform density or family bound is inserted. -/
theorem norm_kernel_le_integral_variation (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    ‖kernel c hb hA H hH hHC hF‖ ≤
      ∫ x, (∫ y, ‖H (x, y)‖ ∂(b x).variation) ∂c.variation := by
  have hbi := integrable_boundedFamily c hb hA
  have hmass := integrable_integral_variation_family c hb hbi hH.norm
    (fun z => norm_nonneg _) hHC
  apply norm_le_of_integral_le
  intro ψ hψ hψ1
  have hG : StronglyMeasurable (fun z => ψ (F z) * H z) :=
    (hψ.comp_measurable hF).mul hH
  have hGC : ∀ z, ‖ψ (F z) * H z‖ ≤ C := by
    intro z
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hψ1 (F z)) (norm_nonneg _)).trans
      (by simpa only [one_mul] using hHC z)
  have hi := integrable_integral_family c hb hbi hG hGC
  rw [integral_kernel c hb hA H hH hHC hF hψ (D := 1) hψ1]
  calc
    _ ≤ ∫ x, ‖integral (b x) (fun y => ψ (F (x, y)) * H (x, y))‖ ∂c.variation :=
      norm_integral_le_integral_norm c hi
    _ ≤ _ := by
      apply MeasureTheory.integral_mono hi.norm hmass
      intro x
      have hix := integrable_test_of_bounded (b x)
        (hG.comp_measurable measurable_prodMk_left) (fun y => hGC (x, y))
      calc
        _ ≤ ∫ y, ‖ψ (F (x, y)) * H (x, y)‖ ∂(b x).variation :=
          norm_integral_le_integral_norm (b x) hix
        _ ≤ _ := by
          apply MeasureTheory.integral_mono hix.norm
            (integrable_nonneg_variation_test (b x)
              (hH.norm.comp_measurable measurable_prodMk_left)
              (fun y => norm_nonneg _) (fun y => hHC (x, y)))
          intro y
          change ‖ψ (F (x, y)) * H (x, y)‖ ≤ ‖H (x, y)‖
          rw [norm_mul]
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hψ1 (F (x, y))) (norm_nonneg (H (x, y)))

end Barron.ComplexMeasure

end
