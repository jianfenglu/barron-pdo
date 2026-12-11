module

public import Barron.Frozen.Spectral.Carrier

/-!
# Actual spectral inclusion, distribution and norm

Mechanically relocated from the exact author-approved commands.
Source proof seals are recorded separately from this file layout.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace SpectralBarron

variable {s : ℝ}

/-- The inclusion preserves the actual Fourier–Radon element and its exact norm. -/
def inclusion (s : ℝ) : SpectralBarron s E →ₗᵢ[ℂ] FourierRadon s E :=
  (spectralBarronSubmodule (E := E) s).subtypeₗᵢ

@[simp]
theorem inclusion_apply (s : ℝ) (u : SpectralBarron s E) : inclusion s u = u.1 := rfl

/-- The underlying actual tempered distribution. -/
def toDistribution (u : SpectralBarron s E) : TemperedDistribution E ℂ :=
  u.1.toDistribution

theorem toDistribution_injective :
    Function.Injective (toDistribution (s := s) (E := E)) := by
  intro u v huv
  apply Subtype.ext
  exact FourierRadon.toDistribution_injective huv

/-- Membership is the independent weighted density condition on the actual distribution. -/
theorem hasFourierDensity (u : SpectralBarron s E) :
    HasFourierDensity s u.toDistribution := u.2

/-- Every distribution in the independent density locus has an element of this carrier. -/
theorem exists_toDistribution_iff (T : TemperedDistribution E ℂ) :
    (∃ u : SpectralBarron s E, u.toDistribution = T) ↔ HasFourierDensity s T := by
  constructor
  · rintro ⟨u, rfl⟩
    exact u.hasFourierDensity
  · intro hT
    exact ⟨⟨fourierRadonOfDensity T hT, hT⟩, rfl⟩

/-- The inclusion is exactly the identity on tempered distributions. -/
@[simp]
theorem inclusion_toDistribution (u : SpectralBarron s E) :
    (inclusion s u).toDistribution = u.toDistribution := rfl

/-- Its range is exactly the absolutely continuous Fourier-measure subspace. -/
theorem range_inclusion (s : ℝ) :
    Set.range (inclusion (E := E) s) =
      {u : FourierRadon s E | (FourierRadon.fourierMeasure u).1.variation ≪ volume} := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact (FourierRadon.hasFourierDensity_iff_absolutelyContinuous v.1).mp v.2
  · intro hu
    exact ⟨⟨u, (FourierRadon.hasFourierDensity_iff_absolutelyContinuous u).mpr hu⟩, rfl⟩

/-- The source norm is the weighted modulus integral of any actual Fourier density. -/
theorem norm_eq_integral_density (u : SpectralBarron s E) (g : E → ℂ)
    (hg : Integrable (fun x => (weight s x : ℂ) * g x) (volume : Measure E))
    (hT : ∀ φ : 𝓢(E, ℂ), Fourier.angularFourierDistribution E u.toDistribution φ =
      ∫ x, φ x * g x ∂(volume : Measure E)) :
    ‖u‖ = ∫ x, weight s x * ‖g x‖ ∂(volume : Measure E) :=
  FourierRadon.norm_eq_integral_density u.1 g hg hT

/-- Norm convergence in the density subspace implies convergence as distributions. -/
def toDistributionCLM (s : ℝ) : SpectralBarron s E →L[ℂ] TemperedDistribution E ℂ :=
  (FourierRadon.toDistributionCLM s).comp
    (inclusion (E := E) s).toContinuousLinearMap

@[simp]
theorem toDistributionCLM_apply (s : ℝ) (u : SpectralBarron s E) :
    toDistributionCLM s u = u.toDistribution :=
  FourierRadon.toDistributionCLM_apply s u.1

end SpectralBarron

end Barron

end
