module

public import Barron.Parametrix.EllipticEstimate
public import Barron.Fourier.SpectralSpace

/-!
# Corollary 4.2: the global elliptic estimate on spectral Barron spaces

Two Fourier–Radon elements of different orders with the same tempered
distribution have the same local complex Fourier measure. Hence the
absolute continuity supplied by lower-order spectral Barron membership is
inherited by the higher-order representative produced by Theorem 4.1, and
its norm is the higher-order spectral Barron norm of the same distribution.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Barron

namespace FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The local complex Fourier measure depends only on the distribution,
not on the order at which it is regarded as a Fourier–Radon element. -/
theorem fourierMeasure_val_eq_of_toDistribution_eq {s₀ s₁ : ℝ}
    (u : FourierRadon s₀ E) (v : FourierRadon s₁ E)
    (h : u.toDistribution = v.toDistribution) :
    (fourierMeasure u).1 = (fourierMeasure v).1 := by
  have hu : inclusion (min_le_left s₀ s₁) u = inclusion (min_le_right s₀ s₁) v :=
    ext (by simpa only [inclusion_toDistribution] using h)
  rw [← fourierMeasure_inclusion_val (min_le_left s₀ s₁) u, hu,
    fourierMeasure_inclusion_val]

/-- Absolute continuity of the Fourier measure is a property of the
distribution alone. -/
theorem absolutelyContinuous_of_toDistribution_eq {s₀ s₁ : ℝ}
    (u : FourierRadon s₀ E) (v : FourierRadon s₁ E)
    (h : u.toDistribution = v.toDistribution)
    (hu : (fourierMeasure u).1.variation ≪ (volume : Measure E)) :
    (fourierMeasure v).1.variation ≪ (volume : Measure E) := by
  rwa [← fourierMeasure_val_eq_of_toDistribution_eq u v h]

end FourierRadon

namespace SpectralBarron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A Fourier–Radon element whose distribution is that of a spectral Barron
function of some other order is itself spectral Barron at its own order. -/
theorem hasFourierDensity_of_toDistribution_eq {s₀ s₁ : ℝ}
    (u : SpectralBarron s₀ E) (v : FourierRadon s₁ E)
    (h : u.toDistribution = v.toDistribution) :
    HasFourierDensity s₁ v.toDistribution := by
  apply (FourierRadon.hasFourierDensity_iff_absolutelyContinuous v).mpr
  exact FourierRadon.absolutelyContinuous_of_toDistribution_eq u.1 v h
    ((FourierRadon.hasFourierDensity_iff_absolutelyContinuous u.1).mp u.2)

end SpectralBarron

namespace Parametrix

open Symbol FourierRadon FourierRadon.InverseMechanism Operator

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Corollary 4.2. Under the hypotheses of Theorem 4.1, a lower-order
spectral Barron input whose PDO output is spectral Barron of order `s` is
spectral Barron of order `s + m`, with one constant for all such inputs. -/
theorem exists_spectralBarron_ellipticEstimate
    (ha : IsFourierRadonSymbol m ρ a)
    (hinv : HasUniformInverse m ha.nonneg a)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : SpectralBarron (s + m - N) (EuclideanSpace ℝ (Fin d)),
      ∀ f : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM ha.1 u.toDistribution = f.toDistribution →
          ∃ v : SpectralBarron (s + m) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧
              ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨C, hC, hest⟩ := exists_ellipticEstimate ha hinv N hN s hlower hupper
  refine ⟨C, hC, fun u f hLu => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hest u.1 f.1 hLu
  have hdens : HasFourierDensity (s + m) v.toDistribution :=
    SpectralBarron.hasFourierDensity_of_toDistribution_eq u v hv.symm
  exact ⟨⟨v, hdens⟩, hv, hnorm⟩

end Parametrix

end Barron

end
