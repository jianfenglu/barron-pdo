module

public import Barron.Measure.WeightedTemperate

/-!
# Continuous multipliers between actual weighted measure spaces

If `‖g x‖ ≤ C * weight m x`, multiplication by `g` maps `M_(s+m)` to
`M_s` with norm at most `C`. The construction uses the bounded normalized
multiplier `weight (-m) * g` on the actual finite weighted image. It is
proved to equal continuous density multiplication of the intrinsic local
measure. For a temperate-growth multiplier, the actual distribution
embedding intertwines this operation with native distribution multiplication.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron.WeightedMeasure

variable {E : Type*} [NormedAddCommGroup E]

/-- Reciprocal weight normalization of a continuous multiplier. -/
def normalizedMultiplier (m : ℝ) (g : E → ℂ) (x : E) : ℂ :=
  (weight (-m) x : ℂ) * g x

theorem continuous_normalizedMultiplier (m : ℝ) {g : E → ℂ} (hg : Continuous g) :
    Continuous (normalizedMultiplier m g) :=
  (LocalComplexMeasure.continuous_complex_weight (-m)).mul hg

/-- The source growth estimate gives an actual global bound after normalization. -/
theorem norm_normalizedMultiplier_le {m C : ℝ} {g : E → ℂ}
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (x : E) :
    ‖normalizedMultiplier m g x‖ ≤ C := by
  rw [normalizedMultiplier, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (weight_nonneg (-m) x)]
  calc
    weight (-m) x * ‖g x‖ ≤ weight (-m) x * (C * weight m x) :=
      mul_le_mul_of_nonneg_left (hbound x) (weight_nonneg (-m) x)
    _ = C * (weight m x * weight (-m) x) := by ring
    _ = C := by rw [weight_mul_neg, mul_one]

variable [MeasurableSpace E] [BorelSpace E]

/-- In particular the normalized multiplier is integrable against every finite complex variation. -/
theorem integrable_normalizedMultiplier (c : MeasureTheory.ComplexMeasure E)
    (m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) :
    Integrable (normalizedMultiplier m g) c.variation := by
  letI := Barron.ComplexMeasure.isFiniteMeasure_variation c
  exact (integrable_const C).mono'
    (continuous_normalizedMultiplier m hg).aestronglyMeasurable
    (ae_of_all _ fun x => norm_normalizedMultiplier_le hbound x)

variable [ProperSpace E]

/-- Actual measure multiplication, constructed on its full stated growth domain. -/
def multiplier (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (μ : WeightedMeasure (s + m) E) :
    WeightedMeasure s E :=
  ofFinite s (Barron.ComplexMeasure.density (toFinite μ) (normalizedMultiplier m g)
    (integrable_normalizedMultiplier (toFinite μ) m g hg C hbound))

/-- The finite weighted image is multiplication by the bounded normalized function. -/
@[simp]
theorem toFinite_multiplier (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (μ : WeightedMeasure (s + m) E) :
    toFinite (multiplier s m g hg C hbound μ) =
      Barron.ComplexMeasure.density (toFinite μ) (normalizedMultiplier m g)
        (integrable_normalizedMultiplier (toFinite μ) m g hg C hbound) :=
  toFinite_ofFinite s _

/-- The construction is precisely density multiplication of the original intrinsic local measure. -/
theorem multiplier_val (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (μ : WeightedMeasure (s + m) E) :
    (multiplier s m g hg C hbound μ).1 = LocalComplexMeasure.density μ.1 g hg := by
  rw [multiplier, ofFinite_val, LocalComplexMeasure.ofComplexMeasure_density _ _
    (continuous_normalizedMultiplier m hg), val_eq_reweight_neg_toFinite μ]
  simp only [LocalComplexMeasure.reweight, LocalComplexMeasure.density_density]
  congr 1
  funext x
  simp only [normalizedMultiplier, neg_add, weight_add, Complex.ofReal_mul]
  ring

/-- The literal source norm satisfies the pointwise multiplier bound. -/
theorem norm_multiplier_le (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (μ : WeightedMeasure (s + m) E) :
    ‖multiplier s m g hg C hbound μ‖ ≤ C * ‖μ‖ := by
  letI := Barron.ComplexMeasure.isFiniteMeasure_variation (toFinite μ)
  rw [← norm_toFinite (multiplier s m g hg C hbound μ), toFinite_multiplier,
    Barron.ComplexMeasure.norm_density]
  calc
    (∫ x, ‖normalizedMultiplier m g x‖ ∂(toFinite μ).variation) ≤
        ∫ _ : E, C ∂(toFinite μ).variation :=
      integral_mono (integrable_normalizedMultiplier (toFinite μ) m g hg C hbound).norm
        (integrable_const C) (norm_normalizedMultiplier_le hbound)
    _ = C * ‖μ‖ := by
      rw [integral_const, smul_eq_mul, mul_comm]
      change C * ((toFinite μ).variation Set.univ).toReal = C * ‖μ‖
      rw [← Barron.ComplexMeasure.norm_eq_variation, norm_toFinite]

theorem multiplier_add (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (μ ν : WeightedMeasure (s + m) E) :
    multiplier s m g hg C hbound (μ + ν) =
      multiplier s m g hg C hbound μ + multiplier s m g hg C hbound ν := by
  apply Subtype.ext
  change (multiplier s m g hg C hbound (μ + ν)).1 =
    (multiplier s m g hg C hbound μ).1 + (multiplier s m g hg C hbound ν).1
  simp only [multiplier_val]
  exact LocalComplexMeasure.density_add_measure μ.1 ν.1 g hg

theorem multiplier_smul (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (z : ℂ) (μ : WeightedMeasure (s + m) E) :
    multiplier s m g hg C hbound (z • μ) = z • multiplier s m g hg C hbound μ := by
  apply Subtype.ext
  change (multiplier s m g hg C hbound (z • μ)).1 =
    z • (multiplier s m g hg C hbound μ).1
  simp only [multiplier_val]
  exact LocalComplexMeasure.density_smul_measure z μ.1 g hg

/-- Multiplication is a continuous linear map between the exact weighted norms. -/
def multiplierCLM (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) :
    WeightedMeasure (s + m) E →L[ℂ] WeightedMeasure s E :=
  LinearMap.mkContinuous
    { toFun := multiplier s m g hg C hbound
      map_add' := multiplier_add s m g hg C hbound
      map_smul' := multiplier_smul s m g hg C hbound }
    C (norm_multiplier_le s m g hg C hbound)

@[simp]
theorem multiplierCLM_apply (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) (μ : WeightedMeasure (s + m) E) :
    multiplierCLM s m g hg C hbound μ = multiplier s m g hg C hbound μ := rfl

/-- The multiplier operator norm has the same growth constant. -/
theorem norm_multiplierCLM_le (s m : ℝ) (g : E → ℂ) (hg : Continuous g) (C : ℝ)
    (hbound : ∀ x, ‖g x‖ ≤ C * weight m x) :
    ‖multiplierCLM s m g hg C hbound‖ ≤ C := by
  have hC : 0 ≤ C := by
    simpa only [weight_zero, mul_one] using (norm_nonneg (g 0)).trans (hbound 0)
  exact (multiplierCLM s m g hg C hbound).opNorm_le_bound hC
    (norm_multiplier_le s m g hg C hbound)

variable [InnerProductSpace ℝ E]

/-- Actual local multiplication agrees with native multiplication of tempered distributions. -/
theorem toTemperedDistribution_multiplier (s m : ℝ) (g : E → ℂ) (hg : Continuous g)
    (C : ℝ) (hbound : ∀ x, ‖g x‖ ≤ C * weight m x)
    (htemp : g.HasTemperateGrowth) (μ : WeightedMeasure (s + m) E) :
    toTemperedDistribution (multiplier s m g hg C hbound μ) =
      TemperedDistribution.smulLeftCLM ℂ g (toTemperedDistribution μ) := by
  ext φ
  rw [toTemperedDistribution_apply_integral, toFinite_multiplier,
    Barron.ComplexMeasure.integral_density,
    TemperedDistribution.smulLeftCLM_apply_apply, toTemperedDistribution_apply_integral]
  congr 1
  funext x
  simp only [normalizedMultiplier, SchwartzMap.smulLeftCLM_apply_apply htemp,
    smul_eq_mul, neg_add, weight_add, Complex.ofReal_mul]
  ring

end Barron.WeightedMeasure

end
