module

public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Bounded continuous functions as regular tempered distributions

The native `L∞` construction assigns a regular distribution to every bounded
continuous complex function over a temperate positive measure. No finite
reference-mass assumption is used.
The evaluation formula is the ordinary bilinear integral, with a separate proof
of genuine integrability against Schwartz tests.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap BoundedContinuousFunction

namespace Barron.BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- A bounded continuous function lies in native `L∞` for every positive measure. -/
theorem memLp_top (μ : Measure E) (f : E →ᵇ ℂ) : MemLp f ∞ μ :=
  memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ f.norm_coe_le_norm)

variable (μ : Measure E) [μ.HasTemperateGrowth]

/-- The regular distribution obtained from the actual bounded continuous function. -/
def toTemperedDistribution (f : E →ᵇ ℂ) : TemperedDistribution E ℂ :=
  letI : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  Lp.toTemperedDistribution ((memLp_top μ f).toLp f)

/-- Evaluation of this regular distribution is literal bilinear integration. -/
theorem toTemperedDistribution_apply (f : E →ᵇ ℂ) (φ : 𝓢(E, ℂ)) :
    toTemperedDistribution μ f φ = ∫ x, φ x * f x ∂μ := by
  rw [toTemperedDistribution, Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(memLp_top μ f).coeFn_toLp] with x hx
  rw [hx, smul_eq_mul]

variable [SecondCountableTopology E]

/-- Every bounded-continuous/Schwartz product displayed in the pairing is integrable. -/
theorem integrable_schwartz_mul (f : E →ᵇ ℂ) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x => φ x * f x) μ :=
  φ.integrable.mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)

end Barron.BoundedContinuousFunction

end
