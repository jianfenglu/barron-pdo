module

public import Barron.Measure.Weighted

/-!
# Inclusion between weighted complex-measure orders

If `s₀ ≤ s₁`, an intrinsic local complex measure with finite order-`s₁`
moment also has finite order-`s₀` moment. The inclusion is the identity on the
actual local measure. It is complex linear, injective, and contractive for
the literal source norms. On proper normed Borel spaces it is a continuous
linear map of norm at most one.

All orders are real. No finite unweighted variation or positive dimension
assumption is imposed, and no Fourier representation is used.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

namespace LocalComplexMeasure

/-- Increasing the moment order decreases the actual weighted submodule. -/
theorem weightedSubmodule_antitone : Antitone (weightedSubmodule (E := E)) := by
  intro s₀ s₁ h μ hμ
  exact (weightedMoment_mono h μ.variation).trans_lt hμ

end LocalComplexMeasure

namespace WeightedMeasure

variable {s₀ s₁ s₂ : ℝ}

/-- The identity on intrinsic measures, as an inclusion from the stronger
moment condition into the weaker one. -/
def inclusion (h : s₀ ≤ s₁) : WeightedMeasure s₁ E →ₗ[ℂ] WeightedMeasure s₀ E :=
  Submodule.inclusion (LocalComplexMeasure.weightedSubmodule_antitone h)

/-- The inclusion preserves the actual underlying local complex measure. -/
@[simp]
theorem inclusion_apply_val (h : s₀ ≤ s₁) (μ : WeightedMeasure s₁ E) :
    (inclusion h μ).1 = μ.1 := rfl

/-- No two distinct weighted measures are identified by lowering the order. -/
theorem inclusion_injective (h : s₀ ≤ s₁) :
    Function.Injective (inclusion (E := E) h) :=
  Submodule.inclusion_injective _

/-- The literal moment norm decreases when the order decreases. -/
theorem norm_inclusion_le (h : s₀ ≤ s₁) (μ : WeightedMeasure s₁ E) :
    ‖inclusion h μ‖ ≤ ‖μ‖ := by
  change (weightedMoment s₀ μ.1.variation).toReal ≤ (weightedMoment s₁ μ.1.variation).toReal
  exact ENNReal.toReal_mono μ.2.ne (weightedMoment_mono h μ.1.variation)

/-- Equal-order inclusion is the actual identity linear map. -/
@[simp]
theorem inclusion_refl (s : ℝ) :
    inclusion (E := E) (le_refl s) =
      (LinearMap.id : WeightedMeasure s E →ₗ[ℂ] WeightedMeasure s E) := by
  ext μ
  rfl

/-- Successive order inclusions compose to the direct inclusion. -/
theorem inclusion_trans (h₀₁ : s₀ ≤ s₁) (h₁₂ : s₁ ≤ s₂) :
    (inclusion (E := E) h₀₁).comp (inclusion h₁₂) = inclusion (h₀₁.trans h₁₂) := by
  ext μ
  rfl

variable [ProperSpace E]

/-- Order inclusion as a continuous complex-linear contraction in the source norms. -/
def inclusionCLM (h : s₀ ≤ s₁) : WeightedMeasure s₁ E →L[ℂ] WeightedMeasure s₀ E :=
  (inclusion h).mkContinuous 1 fun μ => by
    simpa only [one_mul] using norm_inclusion_le h μ

@[simp]
theorem inclusionCLM_apply (h : s₀ ≤ s₁) (μ : WeightedMeasure s₁ E) :
    inclusionCLM h μ = inclusion h μ := rfl

/-- The continuous inclusion also has precisely the original local-measure values. -/
@[simp]
theorem inclusionCLM_apply_val (h : s₀ ≤ s₁) (μ : WeightedMeasure s₁ E) :
    (inclusionCLM h μ).1 = μ.1 := rfl

theorem inclusionCLM_injective (h : s₀ ≤ s₁) :
    Function.Injective (inclusionCLM (E := E) h) :=
  inclusion_injective h

/-- The operator norm is bounded by one, uniformly in the two real orders. -/
theorem norm_inclusionCLM_le (h : s₀ ≤ s₁) : ‖inclusionCLM (E := E) h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem inclusionCLM_refl (s : ℝ) :
    inclusionCLM (E := E) (le_refl s) = ContinuousLinearMap.id ℂ (WeightedMeasure s E) := by
  ext μ
  rfl

/-- Composition of the continuous inclusions agrees with direct order inclusion. -/
theorem inclusionCLM_trans (h₀₁ : s₀ ≤ s₁) (h₁₂ : s₁ ≤ s₂) :
    (inclusionCLM (E := E) h₀₁).comp (inclusionCLM h₁₂) =
      inclusionCLM (h₀₁.trans h₁₂) := by
  ext μ
  rfl

end WeightedMeasure

end Barron

end
