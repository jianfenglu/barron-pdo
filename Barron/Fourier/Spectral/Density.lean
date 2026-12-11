module

public import Barron.Frozen.Spectral.Density

/-!
# Actual density and Fourier-measure identification

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace FourierRadon

variable {s : ℝ}

/-- The unique Fourier measure of zero is zero. -/
@[simp]
theorem fourierMeasure_zero : fourierMeasure (0 : FourierRadon s E) = 0 :=
  (fourierLinearIsometryEquiv s).map_zero

/-- The actual Fourier-measure map preserves the distribution sum. -/
theorem fourierMeasure_add (u v : FourierRadon s E) :
    fourierMeasure (u + v) = fourierMeasure u + fourierMeasure v :=
  (fourierLinearIsometryEquiv s).map_add u v

/-- The actual Fourier-measure map preserves complex scalar multiplication. -/
theorem fourierMeasure_smul (z : ℂ) (u : FourierRadon s E) :
    fourierMeasure (z • u) = z • fourierMeasure u :=
  (fourierLinearIsometryEquiv s).map_smul z u

/-- Every actual Fourier density identifies the same unique weighted local measure. -/
theorem fourierMeasure_eq_of_density (u : FourierRadon s E) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) (volume : Measure E))
    (hT : ∀ φ : 𝓢(E, ℂ), Fourier.angularFourierDistribution E u.toDistribution φ =
      ∫ x, φ x * g x ∂(volume : Measure E)) :
    fourierMeasure u = WeightedMeasure.ofWeightedDensity volume s g hg := by
  apply fourierMeasure_eq_of_spec
  apply DFunLike.ext
  intro φ
  exact (hT φ).trans
    (WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply volume s g hg φ).symm

/-- The independently defined Fourier-density locus is exactly the absolutely continuous locus. -/
theorem hasFourierDensity_iff_absolutelyContinuous (u : FourierRadon s E) :
    HasFourierDensity s u.toDistribution ↔
      (fourierMeasure u).1.variation ≪ (volume : Measure E) := by
  constructor
  · rintro ⟨g, _, hg, hT⟩
    rw [fourierMeasure_eq_of_density u g hg hT]
    exact WeightedMeasure.variation_ofWeightedDensity_absolutelyContinuous volume s g hg
  · intro h
    obtain ⟨g, hgm, hg, heq⟩ :=
      WeightedMeasure.exists_measurable_weightedDensity (fourierMeasure u) volume h
    refine ⟨g, hgm, hg, ?_⟩
    intro φ
    rw [fourierMeasure_spec, ← heq]
    exact WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply volume s g hg φ

/-- The norm formula holds for every representing density, without selecting one. -/
theorem norm_eq_integral_density (u : FourierRadon s E) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) (volume : Measure E))
    (hT : ∀ φ : 𝓢(E, ℂ), Fourier.angularFourierDistribution E u.toDistribution φ =
      ∫ x, φ x * g x ∂(volume : Measure E)) :
    ‖u‖ = ∫ x, weight s x * ‖g x‖ ∂(volume : Measure E) := by
  rw [norm_eq_fourierMeasure, fourierMeasure_eq_of_density u g hg hT]
  exact WeightedMeasure.norm_ofWeightedDensity volume s g hg

end FourierRadon

/-- A distribution with the independent weighted-density condition is genuinely Fourier–Radon. -/
def fourierRadonOfDensity {s : ℝ} (T : TemperedDistribution E ℂ)
    (hT : HasFourierDensity s T) : FourierRadon s E where
  toDistribution := T
  hasFourierMeasure := by
    obtain ⟨g, _, hg, hgT⟩ := hT
    refine ⟨WeightedMeasure.ofWeightedDensity volume s g hg, ?_⟩
    apply DFunLike.ext
    intro φ
    exact (hgT φ).trans
      (WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply volume s g hg φ).symm

@[simp]
theorem fourierRadonOfDensity_toDistribution {s : ℝ} (T : TemperedDistribution E ℂ)
    (hT : HasFourierDensity s T) :
    (fourierRadonOfDensity T hT).toDistribution = T := rfl

end Barron

end
