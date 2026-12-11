module

public import Barron.Fourier.RadonSpace
public import Barron.Measure.WeightedOrder

@[expose] public noncomputable section

namespace Barron.FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {s₀ s₁ s₂ : ℝ}

/-- Lowering the Fourier–Radon order preserves the actual distribution. -/
def inclusion (h : s₀ ≤ s₁) (u : FourierRadon s₁ E) : FourierRadon s₀ E where
  toDistribution := u.toDistribution
  hasFourierMeasure := ⟨WeightedMeasure.inclusion h (fourierMeasure u),
    (fourierMeasure_spec u).trans
      (WeightedMeasure.toTemperedDistribution_order_independent _ _ rfl)⟩

@[simp]
theorem inclusion_toDistribution (h : s₀ ≤ s₁) (u : FourierRadon s₁ E) :
    (inclusion h u).toDistribution = u.toDistribution := rfl

/-- The weighted Fourier measure changes only its admissible order. -/
theorem fourierMeasure_inclusion (h : s₀ ≤ s₁) (u : FourierRadon s₁ E) :
    fourierMeasure (inclusion h u) = WeightedMeasure.inclusion h (fourierMeasure u) := by
  apply fourierMeasure_eq_of_spec
  exact (fourierMeasure_spec u).trans
    (WeightedMeasure.toTemperedDistribution_order_independent _ _ rfl)

/-- In particular, the intrinsic local complex Fourier measure is unchanged. -/
@[simp]
theorem fourierMeasure_inclusion_val (h : s₀ ≤ s₁) (u : FourierRadon s₁ E) :
    (fourierMeasure (inclusion h u)).1 = (fourierMeasure u).1 := by
  rw [fourierMeasure_inclusion]
  rfl

/-- The source norm decreases when the order decreases. -/
theorem norm_inclusion_le (h : s₀ ≤ s₁) (u : FourierRadon s₁ E) :
    ‖inclusion h u‖ ≤ ‖u‖ := by
  rw [norm_eq_fourierMeasure, norm_eq_fourierMeasure, fourierMeasure_inclusion]
  exact WeightedMeasure.norm_inclusion_le h (fourierMeasure u)

/-- Order inclusion identifies no distinct distributions. -/
theorem inclusion_injective (h : s₀ ≤ s₁) :
    Function.Injective (inclusion (E := E) h) := by
  intro u v huv
  apply ext
  exact congrArg (fun w : FourierRadon s₀ E => w.toDistribution) huv

theorem inclusion_add (h : s₀ ≤ s₁) (u v : FourierRadon s₁ E) :
    inclusion h (u + v) = inclusion h u + inclusion h v := by
  apply ext
  simp only [inclusion_toDistribution, toDistribution_add]

theorem inclusion_smul (h : s₀ ≤ s₁) (z : ℂ) (u : FourierRadon s₁ E) :
    inclusion h (z • u) = z • inclusion h u := by
  apply ext
  simp only [inclusion_toDistribution, toDistribution_smul]

/-- The identity on distributions, bundled as a complex-linear order inclusion. -/
def inclusionLinearMap (h : s₀ ≤ s₁) : FourierRadon s₁ E →ₗ[ℂ] FourierRadon s₀ E where
  toFun := inclusion h
  map_add' := inclusion_add h
  map_smul' := inclusion_smul h

/-- The inclusion is continuous with operator norm at most one in the source norms. -/
def inclusionCLM (h : s₀ ≤ s₁) : FourierRadon s₁ E →L[ℂ] FourierRadon s₀ E :=
  (inclusionLinearMap h).mkContinuous 1 fun u => by
    simpa only [one_mul] using norm_inclusion_le h u

@[simp]
theorem inclusionCLM_apply (h : s₀ ≤ s₁) (u : FourierRadon s₁ E) :
    inclusionCLM h u = inclusion h u := rfl

@[simp]
theorem inclusionCLM_toDistribution (h : s₀ ≤ s₁) (u : FourierRadon s₁ E) :
    (inclusionCLM h u).toDistribution = u.toDistribution := rfl

theorem inclusionCLM_injective (h : s₀ ≤ s₁) :
    Function.Injective (inclusionCLM (E := E) h) :=
  inclusion_injective h

theorem norm_inclusionCLM_le (h : s₀ ≤ s₁) : ‖inclusionCLM (E := E) h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Equal-order inclusion is exactly the identity operator. -/
@[simp]
theorem inclusionCLM_refl (s : ℝ) :
    inclusionCLM (E := E) (le_refl s) = ContinuousLinearMap.id ℂ (FourierRadon s E) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext
  rfl

/-- Composing order inclusions preserves the same underlying distribution. -/
theorem inclusionCLM_trans (h₀₁ : s₀ ≤ s₁) (h₁₂ : s₁ ≤ s₂) :
    (inclusionCLM (E := E) h₀₁).comp (inclusionCLM h₁₂) =
      inclusionCLM (h₀₁.trans h₁₂) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext
  rfl

end Barron.FourierRadon

end
