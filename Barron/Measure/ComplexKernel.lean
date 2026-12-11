module

public import Barron.Measure.ComplexSimpleKernel
public import Barron.Measure.ComplexComplete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual measures from strongly measurable complex-measure families

A uniformly TV-bounded strongly measurable family of finite complex measures
is approximated by native finite simple functions with the same bound. Their
actual bounded-density pushforward measures are Cauchy in total variation,
by the L1 error estimate. Completeness supplies a finite complex measure, and
bounded-test continuity identifies its integrals with the genuine nested
integrals. The exact existence and uniqueness theorem precedes the selected
kernel definition.

Only measurable spaces are used. In particular, no measure-valued Bochner
integral of translated families is required. Weighted local measures and
pseudodifferential operators are not constructed in this module.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace Barron.ComplexMeasure

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Bounded jointly strongly measurable tests give strongly measurable
parameter integrals for an actual strongly measurable complex-measure family. -/
theorem stronglyMeasurable_integral_family {b : X → MeasureTheory.ComplexMeasure Y}
    (hb : StronglyMeasurable b) {g : X × Y → ℂ} (hg : StronglyMeasurable g)
    {D : ℝ≥0} (hgb : ∀ z, ‖g z‖ ≤ D) :
    StronglyMeasurable (fun x => integral (b x) (fun y => g (x, y))) := by
  apply stronglyMeasurable_of_tendsto atTop
    (fun n => stronglyMeasurable_integral_simpleFamily (hb.approx n) hg)
  apply tendsto_pi_nhds.mpr
  intro x
  exact (continuous_integral_measure
    (hg.comp_measurable measurable_prodMk_left) (fun y => hgb (x, y))).tendsto
      (b x) |>.comp (hb.tendsto_approx x)

/-- Uniform TV boundedness gives genuine family integrability against finite
outer variation. -/
theorem integrable_boundedFamily (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) : Integrable b c.variation := by
  letI := isFiniteMeasure_variation c
  exact Integrable.of_bound hb.aestronglyMeasurable A (ae_of_all _ hA)

/-- Actual family integrability discharges the outer integral domain for a
bounded jointly strongly measurable test. -/
theorem integrable_integral_family (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    (hbi : Integrable b c.variation) {g : X × Y → ℂ} (hg : StronglyMeasurable g)
    {D : ℝ≥0} (hgb : ∀ z, ‖g z‖ ≤ D) :
    Integrable (fun x => integral (b x) (fun y => g (x, y))) c.variation := by
  apply (hbi.norm.const_mul (D : ℝ)).mono'
    (stronglyMeasurable_integral_family hb hg hgb).aestronglyMeasurable
  exact ae_of_all _ fun x => norm_integral_le (b x) (fun y => hgb (x, y))

/-- The nested scalar integral is bounded by the genuine L1 TV family norm. -/
theorem norm_integral_family_le (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    (hbi : Integrable b c.variation) {g : X × Y → ℂ} (hg : StronglyMeasurable g)
    {D : ℝ≥0} (hgb : ∀ z, ‖g z‖ ≤ D) :
    ‖integral c (fun x => integral (b x) (fun y => g (x, y)))‖ ≤
      (D : ℝ) * ∫ x, ‖b x‖ ∂c.variation := by
  have hi := integrable_integral_family c hb hbi hg hgb
  calc
    _ ≤ ∫ x, ‖integral (b x) (fun y => g (x, y))‖ ∂c.variation :=
      norm_integral_le_integral_norm c hi
    _ ≤ ∫ x, (D : ℝ) * ‖b x‖ ∂c.variation :=
      MeasureTheory.integral_mono hi.norm (hbi.norm.const_mul (D : ℝ))
        (fun x => norm_integral_le (b x) (fun y => hgb (x, y)))
    _ = _ := MeasureTheory.integral_const_mul _ _

/-- The nested scalar integrals are Lipschitz in the actual L1 TV distance
between the original families. -/
theorem norm_integral_family_sub_le (c : MeasureTheory.ComplexMeasure X)
    {b d : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    (hd : StronglyMeasurable d) (hbi : Integrable b c.variation)
    (hdi : Integrable d c.variation) {g : X × Y → ℂ} (hg : StronglyMeasurable g)
    {D : ℝ≥0} (hgb : ∀ z, ‖g z‖ ≤ D) :
    ‖integral c (fun x => integral (b x) (fun y => g (x, y))) -
      integral c (fun x => integral (d x) (fun y => g (x, y)))‖ ≤
        (D : ℝ) * ∫ x, ‖b x - d x‖ ∂c.variation := by
  have hib := integrable_integral_family c hb hbi hg hgb
  have hid := integrable_integral_family c hd hdi hg hgb
  calc
    _ ≤ ∫ x, ‖integral (b x) (fun y => g (x, y)) -
        integral (d x) (fun y => g (x, y))‖ ∂c.variation :=
      norm_integral_sub_test_le c hib hid
    _ ≤ ∫ x, (D : ℝ) * ‖b x - d x‖ ∂c.variation :=
      MeasureTheory.integral_mono (hib.sub hid).norm
        ((hbi.sub hdi).norm.const_mul (D : ℝ))
        (fun x => norm_integral_sub_measure_le (b x) (d x)
          (hg.comp_measurable measurable_prodMk_left) (fun y => hgb (x, y)))
    _ = _ := MeasureTheory.integral_const_mul _ _

/-- The bounded native simple approximants converge in the actual L1 TV
distance; the bound and all integral domains are proved from the input family. -/
theorem tendsto_integral_norm_approxBounded_sub (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) :
    Tendsto (fun n => ∫ x, ‖hb.approxBounded A n x - b x‖ ∂c.variation)
      atTop (𝓝 0) := by
  letI := isFiniteMeasure_variation c
  have h := tendsto_integral_of_dominated_convergence (μ := c.variation)
    (F := fun n x => ‖hb.approxBounded A n x - b x‖) (f := fun _ => (0 : ℝ))
    (fun _ => 2 * (A : ℝ))
    (fun n => ((hb.approxBounded A n).stronglyMeasurable.sub hb).norm.aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hb.norm_approxBounded_le A.coe_nonneg n x) (hA x)).trans_eq
          (two_mul (A : ℝ)).symm))
    (ae_of_all _ fun x => by
      simpa only [sub_self, norm_zero] using
        (hb.tendsto_approxBounded_of_norm_le (hA x)).sub_const (b x) |>.norm)
  simpa only [MeasureTheory.integral_zero] using h

/-- Nested bounded-test integrals of the simple approximants converge to
the genuine nested integral of the original family. -/
theorem tendsto_integral_integral_approxBounded (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) {g : X × Y → ℂ}
    (hg : StronglyMeasurable g) {D : ℝ≥0} (hgb : ∀ z, ‖g z‖ ≤ D) :
    Tendsto (fun n => integral c (fun x =>
      integral (hb.approxBounded A n x) (fun y => g (x, y)))) atTop
      (𝓝 (integral c (fun x => integral (b x) (fun y => g (x, y))))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n =>
    norm_integral_family_sub_le c (hb.approxBounded A n).stronglyMeasurable hb
      (integrable_simpleFamily c _) (integrable_boundedFamily c hb hA) hg hgb)
  simpa only [mul_zero] using
    (tendsto_integral_norm_approxBounded_sub c hb hA).const_mul (D : ℝ)

/-- The actual simple-kernel measures form a Cauchy sequence in total variation. -/
theorem cauchySeq_simpleKernel_approxBounded (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    CauchySeq (fun n => simpleKernel c (hb.approxBounded A n) H hH hHC F) := by
  let e : ℕ → ℝ := fun n => (C : ℝ) *
    ∫ x, ‖hb.approxBounded A n x - b x‖ ∂c.variation
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_integral_norm_approxBounded_sub c hb hA).const_mul (C : ℝ)
  have hi (n : ℕ) : Integrable (fun x => ‖hb.approxBounded A n x - b x‖)
      c.variation :=
    ((integrable_simpleFamily c _).sub (integrable_boundedFamily c hb hA)).norm
  have hdist (m n : ℕ) :
      dist (simpleKernel c (hb.approxBounded A m) H hH hHC F)
        (simpleKernel c (hb.approxBounded A n) H hH hHC F) ≤ e m + e n := by
    rw [dist_eq_norm]
    calc
      _ ≤ (C : ℝ) * ∫ x, ‖hb.approxBounded A m x - hb.approxBounded A n x‖
          ∂c.variation := norm_simpleKernel_sub_le c _ _ H hH hHC hF
      _ ≤ (C : ℝ) * ∫ x, ‖hb.approxBounded A m x - b x‖ +
          ‖hb.approxBounded A n x - b x‖ ∂c.variation := by
        apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
        apply MeasureTheory.integral_mono
          (((integrable_simpleFamily c _).sub (integrable_simpleFamily c _)).norm)
          ((hi m).add (hi n))
        intro x
        simpa only [norm_sub_rev (b x)] using
          norm_sub_le_norm_sub_add_norm_sub
            (hb.approxBounded A m x) (b x) (hb.approxBounded A n x)
      _ = e m + e n := by rw [MeasureTheory.integral_add (hi m) (hi n), mul_add]
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, fun m hm n hn => (hdist m n).trans_lt ?_⟩
  exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε)

/-- Equality against all bounded strongly measurable tests determines an
actual finite complex measure, by the proved total-variation duality. -/
theorem eq_of_integral_eq_bounded (c d : MeasureTheory.ComplexMeasure X)
    (h : ∀ f : X → ℂ, StronglyMeasurable f → ∀ D : ℝ≥0,
      (∀ x, ‖f x‖ ≤ D) → integral c f = integral d f) : c = d := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply norm_le_of_integral_le
  intro f hf hf1
  rw [integral_sub_measure c d hf hf1, h f hf 1 hf1, sub_self, norm_zero]

/-- A bounded strongly measurable family, a bounded jointly measurable complex
density, and a measurable pushforward produce exactly one actual finite complex
measure with the full bounded-test nested integral formula. -/
theorem existsUnique_kernel (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    ∃! k : MeasureTheory.ComplexMeasure Z,
      ∀ ψ : Z → ℂ, StronglyMeasurable ψ → ∀ D : ℝ≥0,
        (∀ z, ‖ψ z‖ ≤ D) → integral k ψ =
          integral c (fun x => integral (b x) (fun y => ψ (F (x, y)) * H (x, y))) := by
  obtain ⟨k, hk⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_simpleKernel_approxBounded c hb hA H hH hHC hF)
  have hpair : ∀ ψ : Z → ℂ, StronglyMeasurable ψ → ∀ D : ℝ≥0,
      (∀ z, ‖ψ z‖ ≤ D) → integral k ψ =
        integral c (fun x => integral (b x) (fun y => ψ (F (x, y)) * H (x, y))) := by
    intro ψ hψ D hψD
    have hl := (continuous_integral_measure hψ hψD).tendsto k |>.comp hk
    have hr := tendsto_integral_integral_approxBounded c hb hA
      ((hψ.comp_measurable hF).mul hH) (D := D * C) (fun z => by
        simpa only [Pi.mul_apply, Function.comp_apply, norm_mul, NNReal.coe_mul] using
          mul_le_mul (hψD (F z)) (hHC z) (norm_nonneg (H z)) D.coe_nonneg)
    have heq : (fun n => integral (simpleKernel c (hb.approxBounded A n) H hH hHC F) ψ) =
        fun n => integral c (fun x =>
          integral (hb.approxBounded A n x) (fun y => ψ (F (x, y)) * H (x, y))) := by
      funext n
      exact integral_simpleKernel c _ H hH hHC hF hψ hψD
    change Tendsto
      (fun n => integral (simpleKernel c (hb.approxBounded A n) H hH hHC F) ψ)
      atTop (𝓝 (integral k ψ)) at hl
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr
  refine ⟨k, hpair, ?_⟩
  intro k' hk'
  exact eq_of_integral_eq_bounded k' k
    (fun ψ hψ D hψD => (hk' ψ hψ D hψD).trans (hpair ψ hψ D hψD).symm)

/-- The actual kernel measure selected from the proved exact unique-existence
theorem. All construction-domain premises are arguments; there is no fallback
measure outside the domain. -/
def kernel (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) : MeasureTheory.ComplexMeasure Z :=
  (existsUnique_kernel c hb hA H hH hHC hF).exists.choose

/-- The selected kernel satisfies the full genuine bounded-test formula. -/
theorem integral_kernel (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) {ψ : Z → ℂ}
    (hψ : StronglyMeasurable ψ) {D : ℝ≥0} (hψD : ∀ z, ‖ψ z‖ ≤ D) :
    integral (kernel c hb hA H hH hHC hF) ψ =
      integral c (fun x => integral (b x) (fun y => ψ (F (x, y)) * H (x, y))) :=
  (existsUnique_kernel c hb hA H hH hHC hF).exists.choose_spec ψ hψ D hψD

/-- The exact bounded-test characterization and uniqueness accompany the
kernel construction. -/
theorem kernel_eq_iff (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) (k : MeasureTheory.ComplexMeasure Z) :
    k = kernel c hb hA H hH hHC hF ↔
      ∀ ψ : Z → ℂ, StronglyMeasurable ψ → ∀ D : ℝ≥0,
        (∀ z, ‖ψ z‖ ≤ D) → integral k ψ =
          integral c (fun x => integral (b x) (fun y => ψ (F (x, y)) * H (x, y))) := by
  constructor
  · rintro rfl ψ hψ D hψD
    exact integral_kernel c hb hA H hH hHC hF hψ hψD
  · intro hk
    apply eq_of_integral_eq_bounded
    intro ψ hψ D hψD
    exact (hk ψ hψ D hψD).trans
      (integral_kernel c hb hA H hH hHC hF hψ hψD).symm

/-- The exact kernel has TV norm at most the density bound times the actual
L1 TV norm of the original family. -/
theorem norm_kernel_le (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    ‖kernel c hb hA H hH hHC hF‖ ≤ (C : ℝ) * ∫ x, ‖b x‖ ∂c.variation := by
  apply norm_le_of_integral_le
  intro ψ hψ hψ1
  rw [integral_kernel c hb hA H hH hHC hF hψ (D := 1) hψ1]
  apply norm_integral_family_le c hb (integrable_boundedFamily c hb hA)
    ((hψ.comp_measurable hF).mul hH) (D := C)
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
  exact (mul_le_mul (hψ1 (F z)) (hHC z) (norm_nonneg (H z)) zero_le_one).trans_eq
    (one_mul _)

/-- The actual L1 family norm is bounded by the uniform family norm and the
outer total-variation norm. -/
theorem integral_norm_family_le (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) :
    (∫ x, ‖b x‖ ∂c.variation) ≤ (A : ℝ) * ‖c‖ := by
  letI := isFiniteMeasure_variation c
  calc
    _ ≤ ∫ _ : X, (A : ℝ) ∂c.variation :=
      MeasureTheory.integral_mono (integrable_boundedFamily c hb hA).norm
        (integrable_const _) hA
    _ = _ := by
      rw [MeasureTheory.integral_const, smul_eq_mul, norm_eq_variation, mul_comm]
      rfl

/-- The uniform kernel bound keeps both actual input norms and the exact
constant visible. -/
theorem norm_kernel_le_uniform (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    ‖kernel c hb hA H hH hHC hF‖ ≤ (C : ℝ) * (A : ℝ) * ‖c‖ := by
  exact (norm_kernel_le c hb hA H hH hHC hF).trans
    ((mul_le_mul_of_nonneg_left (integral_norm_family_le c hb hA) C.coe_nonneg).trans_eq
      (mul_assoc (C : ℝ) (A : ℝ) ‖c‖).symm)

/-- The actual kernel construction is Lipschitz in the L1 TV distance between
the original bounded strongly measurable families. -/
theorem norm_kernel_sub_le (c : MeasureTheory.ComplexMeasure X)
    {b d : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    (hd : StronglyMeasurable d) {A B : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A)
    (hB : ∀ x, ‖d x‖ ≤ B) (H : X × Y → ℂ) (hH : StronglyMeasurable H)
    {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C) {F : X × Y → Z} (hF : Measurable F) :
    ‖kernel c hb hA H hH hHC hF - kernel c hd hB H hH hHC hF‖ ≤
      (C : ℝ) * ∫ x, ‖b x - d x‖ ∂c.variation := by
  apply norm_le_of_integral_le
  intro ψ hψ hψ1
  rw [integral_sub_measure _ _ hψ hψ1,
    integral_kernel c hb hA H hH hHC hF hψ (D := 1) hψ1,
    integral_kernel c hd hB H hH hHC hF hψ (D := 1) hψ1]
  apply norm_integral_family_sub_le c hb hd
    (integrable_boundedFamily c hb hA) (integrable_boundedFamily c hd hB)
    ((hψ.comp_measurable hF).mul hH) (D := C)
  intro z
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
  exact (mul_le_mul (hψ1 (F z)) (hHC z) (norm_nonneg (H z)) zero_le_one).trans_eq
    (one_mul _)

/-- On finite simple families the uniquely characterized construction agrees
with the literal restricted-product construction. -/
theorem kernel_simpleFamily (c : MeasureTheory.ComplexMeasure X)
    (b : SimpleFunc X (MeasureTheory.ComplexMeasure Y)) {A : ℝ≥0}
    (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ) (hH : StronglyMeasurable H)
    {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C) {F : X × Y → Z} (hF : Measurable F) :
    kernel c b.stronglyMeasurable hA H hH hHC hF = simpleKernel c b H hH hHC F := by
  symm
  apply (kernel_eq_iff c b.stronglyMeasurable hA H hH hHC hF _).mpr
  intro ψ hψ D hψD
  exact integral_simpleKernel c b H hH hHC hF hψ hψD

/-- The actual bounded simple-kernel approximants converge in total variation
to the uniquely characterized kernel measure. -/
theorem tendsto_simpleKernel_approxBounded_kernel (c : MeasureTheory.ComplexMeasure X)
    {b : X → MeasureTheory.ComplexMeasure Y} (hb : StronglyMeasurable b)
    {A : ℝ≥0} (hA : ∀ x, ‖b x‖ ≤ A) (H : X × Y → ℂ)
    (hH : StronglyMeasurable H) {C : ℝ≥0} (hHC : ∀ z, ‖H z‖ ≤ C)
    {F : X × Y → Z} (hF : Measurable F) :
    Tendsto (fun n => simpleKernel c (hb.approxBounded A n) H hH hHC F) atTop
      (𝓝 (kernel c hb hA H hH hHC hF)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun n => (C : ℝ) *
        ∫ x, ‖hb.approxBounded A n x - b x‖ ∂c.variation) atTop (𝓝 0) from
      by simpa only [mul_zero] using
        (tendsto_integral_norm_approxBounded_sub c hb hA).const_mul (C : ℝ))
  rw [← kernel_simpleFamily c (hb.approxBounded A n)
    (hb.norm_approxBounded_le A.coe_nonneg n) H hH hHC hF]
  exact norm_kernel_sub_le c (hb.approxBounded A n).stronglyMeasurable hb
    (hb.norm_approxBounded_le A.coe_nonneg n) hA H hH hHC hF

end Barron.ComplexMeasure

end
