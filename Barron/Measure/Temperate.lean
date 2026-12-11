module

public import Barron.Measure.Moment
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Positive measures with a finite weighted moment are tempered

For every real order `s`, finiteness of `weightedMoment s μ` implies Mathlib's
`Measure.HasTemperateGrowth`. No finiteness assumption on the unweighted
measure is made. In particular, the result applies at negative orders.

The proof chooses a natural number `n ≥ -s` and bounds the integrable-growth
test `(1 + ‖x‖) ^ (-n)` by the Japanese-bracket weight of order `s`.
The resulting positive measure defines an actual complex-valued tempered
distribution by integration against Schwartz functions. Its evaluation
formula is independent of the moment order used to establish existence.

This supplies the positive-measure ingredient of Proposition 2.2 in Lu–Yang,
*Pseudodifferential Operators on Generalized Barron Spaces and Applications to
Elliptic PDEs*, p. 5. The paper's locally finite complex measures, their total
variation, and the Fourier isometric identification remain separate tasks.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- A finite extended moment is equivalent to integrability of its positive weight. -/
theorem integrable_weight_iff (s : ℝ) (μ : Measure E) :
    Integrable (weight s) μ ↔ weightedMoment s μ < ∞ := by
  rw [← lintegral_ofReal_ne_top_iff_integrable
    (measurable_weight s).aestronglyMeasurable
    (Filter.Eventually.of_forall (weight_nonneg s))]
  exact lt_top_iff_ne_top.symm

/-- Any finite real-order moment gives temperate growth, including at negative orders. -/
theorem hasTemperateGrowth_of_weightedMoment_lt_top {s : ℝ} {μ : Measure E}
    (hμ : weightedMoment s μ < ∞) : μ.HasTemperateGrowth := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-s)
  refine ⟨⟨n, ?_⟩⟩
  have hcont : Continuous (fun x : E => (1 + ‖x‖) ^ (-(n : ℝ))) :=
    (continuous_const.add continuous_norm).rpow_const fun x =>
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)))
  apply ((integrable_weight_iff s μ).mpr hμ).mono' hcont.measurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg x)) _)]
  calc
    (1 + ‖x‖) ^ (-(n : ℝ)) ≤ weight (-(n : ℝ)) x :=
      Real.rpow_le_rpow_of_nonpos (bracket_pos x) (bracket_le_one_add_norm x)
        (neg_nonpos.mpr (Nat.cast_nonneg n))
    _ ≤ weight s x := weight_mono (neg_le.mpr hn) x

section Distribution

variable [NormedSpace ℝ E] [SecondCountableTopology E]

/-- Every Schwartz test is integrable against a measure with a finite weighted moment. -/
theorem integrable_schwartz_of_weightedMoment_lt_top {s : ℝ} {μ : Measure E}
    (hμ : weightedMoment s μ < ∞) (φ : 𝓢(E, ℂ)) : Integrable φ μ := by
  letI : μ.HasTemperateGrowth := hasTemperateGrowth_of_weightedMoment_lt_top hμ
  exact φ.integrable

/-- The tempered distribution obtained by integrating Schwartz tests against `μ`. -/
def positiveMeasureDistribution {s : ℝ} (μ : Measure E)
    (hμ : weightedMoment s μ < ∞) : TemperedDistribution E ℂ :=
  letI : μ.HasTemperateGrowth := hasTemperateGrowth_of_weightedMoment_lt_top hμ
  μ.toTemperedDistribution

/-- The construction uses the bilinear distribution pairing, with no complex conjugation. -/
@[simp]
theorem positiveMeasureDistribution_apply {s : ℝ} (μ : Measure E)
    (hμ : weightedMoment s μ < ∞) (φ : 𝓢(E, ℂ)) :
    positiveMeasureDistribution μ hμ φ = ∫ x, φ x ∂μ := by
  letI : μ.HasTemperateGrowth := hasTemperateGrowth_of_weightedMoment_lt_top hμ
  exact μ.toTemperedDistribution_apply φ

/-- The integral evaluation formula uniquely characterizes the resulting distribution. -/
theorem positiveMeasureDistribution_unique {s : ℝ} (μ : Measure E)
    (hμ : weightedMoment s μ < ∞) (T : TemperedDistribution E ℂ)
    (hT : ∀ φ : 𝓢(E, ℂ), T φ = ∫ x, φ x ∂μ) :
    T = positiveMeasureDistribution μ hμ := by
  apply DFunLike.ext
  intro φ
  exact (hT φ).trans (positiveMeasureDistribution_apply μ hμ φ).symm

/-- Different finite moment orders give the same distribution of the same measure. -/
theorem positiveMeasureDistribution_order_independent {s t : ℝ} (μ : Measure E)
    (hs : weightedMoment s μ < ∞) (ht : weightedMoment t μ < ∞) :
    positiveMeasureDistribution μ hs = positiveMeasureDistribution μ ht := by
  exact positiveMeasureDistribution_unique μ ht (positiveMeasureDistribution μ hs)
    (positiveMeasureDistribution_apply μ hs)

end Distribution

end Barron

end
