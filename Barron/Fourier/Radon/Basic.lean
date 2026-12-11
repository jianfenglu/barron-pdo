module

public import Barron.Frozen.FourierRadon.FourierMeasureUniqueness

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {s : ℝ}

@[ext]
theorem ext {u v : FourierRadon s E} (h : u.toDistribution = v.toDistribution) : u = v := by
  cases u
  cases v
  congr

/-- The wrapper embeds faithfully into the actual tempered-distribution carrier. -/
theorem toDistribution_injective :
    Function.Injective (toDistribution (s := s) (E := E)) :=
  fun _ _ h => ext h

/-- The underlying set is exactly the Fourier-measure locus in the source definition. -/
theorem exists_toDistribution_iff (T : TemperedDistribution E ℂ) :
    (∃ u : FourierRadon s E, u.toDistribution = T) ↔
      ∃ μ : WeightedMeasure s E, Fourier.angularFourierDistribution E T =
        WeightedMeasure.toTemperedDistribution μ := by
  constructor
  · rintro ⟨u, rfl⟩
    exact u.hasFourierMeasure
  · intro h
    exact ⟨⟨T, h⟩, rfl⟩

/-- The actual inverse angular Fourier transform of an admitted weighted measure. -/
def ofWeightedMeasure (μ : WeightedMeasure s E) : FourierRadon s E where
  toDistribution := (Fourier.angularFourierDistribution E).symm
    (WeightedMeasure.toTemperedDistribution μ)
  hasFourierMeasure := ⟨μ, (Fourier.angularFourierDistribution E).apply_symm_apply _⟩

@[simp]
theorem ofWeightedMeasure_toDistribution (μ : WeightedMeasure s E) :
    (ofWeightedMeasure μ).toDistribution = (Fourier.angularFourierDistribution E).symm
      (WeightedMeasure.toTemperedDistribution μ) := rfl

@[simp]
theorem fourierMeasure_ofWeightedMeasure (μ : WeightedMeasure s E) :
    fourierMeasure (ofWeightedMeasure μ) = μ := by
  apply fourierMeasure_eq_of_spec
  exact (Fourier.angularFourierDistribution E).apply_symm_apply _

@[simp]
theorem ofWeightedMeasure_fourierMeasure (u : FourierRadon s E) :
    ofWeightedMeasure (fourierMeasure u) = u := by
  apply ext
  apply (Fourier.angularFourierDistribution E).injective
  exact ((Fourier.angularFourierDistribution E).apply_symm_apply _).trans
    (fourierMeasure_spec u).symm

/-- The actual Fourier-measure map and inverse Fourier construction are mutually inverse. -/
def weightedEquiv (s : ℝ) : FourierRadon s E ≃ WeightedMeasure s E where
  toFun := fourierMeasure
  invFun := ofWeightedMeasure
  left_inv := ofWeightedMeasure_fourierMeasure
  right_inv := fourierMeasure_ofWeightedMeasure

end FourierRadon

end Barron

end
