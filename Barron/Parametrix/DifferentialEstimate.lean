module

public import Barron.Parametrix.SpectralEstimate
public import Barron.Frozen.Symbol.Polynomial

/-!
# Corollary 4.3: second-order operators with Fourier–Radon coefficients

The coefficient polynomial `∑_{|α| ≤ 2} a_α(x) ξ^α` is a Fourier–Radon
symbol of order two by Proposition 2.10. Under the uniform inverse
condition, Theorem 4.1 with `m = N = 2` gives the global estimate on the
window `2 - ρ ≤ s ≤ ρ - 1`, and Corollary 4.2 gives the spectral Barron
version. The only work here is the identification of the orders
`s + 2 - 2 = s` and `(2 : ℕ) = 2` on the actual carriers.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace Barron.Parametrix

open Symbol FourierRadon Operator Differential

variable {d : ℕ}

/-- An element of one Fourier–Radon order regarded at an equal order. -/
def castOrder {s t : ℝ} (h : s = t) (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    FourierRadon t (EuclideanSpace ℝ (Fin d)) :=
  inclusion h.symm.le u

@[simp]
theorem castOrder_toDistribution {s t : ℝ} (h : s = t)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    (castOrder h u).toDistribution = u.toDistribution := rfl

theorem norm_castOrder {s t : ℝ} (h : s = t)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    ‖castOrder h u‖ = ‖u‖ := by
  subst h
  rw [castOrder, norm_eq_fourierMeasure, norm_eq_fourierMeasure, fourierMeasure_inclusion]
  rfl

/-- A spectral Barron element regarded at an equal order. -/
def castSpectralOrder {s t : ℝ} (h : s = t)
    (u : SpectralBarron s (EuclideanSpace ℝ (Fin d))) :
    SpectralBarron t (EuclideanSpace ℝ (Fin d)) :=
  ⟨castOrder h u.1, SpectralBarron.hasFourierDensity_of_toDistribution_eq u _ rfl⟩

@[simp]
theorem castSpectralOrder_toDistribution {s t : ℝ} (h : s = t)
    (u : SpectralBarron s (EuclideanSpace ℝ (Fin d))) :
    (castSpectralOrder h u).toDistribution = u.toDistribution := rfl

theorem norm_castSpectralOrder {s t : ℝ} (h : s = t)
    (u : SpectralBarron s (EuclideanSpace ℝ (Fin d))) :
    ‖castSpectralOrder h u‖ = ‖u‖ :=
  norm_castOrder h u.1

/-- Corollary 4.3, Fourier–Radon form. The coefficients are Fourier–Radon of
order `ρ ≥ 3/2` with every derivative bounded; the normalized symbols have
the uniform inverse of Definition 2.11 with `m = 2`. Then for
`2 - ρ ≤ s ≤ ρ - 1` one constant controls every input of order `s` whose
image has order `s`, and the input has order `s + 2`. -/
theorem exists_secondOrder_ellipticEstimate
    (ρ : ℝ) (hρ : 3 / 2 ≤ ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous (by linarith) u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C)
    (hinv : HasUniformInverse 2 (by linarith : (0 : ℝ) ≤ ρ)
      (fun x ξ => ∑ α ∈ boundedDegreeMultiindices d 2, c α x * monomial α ξ))
    (s : ℝ) (hlower : 2 - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u f : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM
            (coefficientPolynomial_mem_fourierRadonSymbol ρ (by linarith) 2 c
              hFR hsmooth hbound).1 u.toDistribution = f.toDistribution →
          ∃ v : FourierRadon (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  have ha := coefficientPolynomial_mem_fourierRadonSymbol ρ (by linarith) 2 c
    hFR hsmooth hbound
  have hinv' : HasUniformInverse ((2 : ℕ) : ℝ) ha.nonneg
      (fun x ξ => ∑ α ∈ boundedDegreeMultiindices d 2, c α x * monomial α ξ) := by
    simpa only [Nat.cast_ofNat] using hinv
  obtain ⟨C, hC, hest⟩ := exists_ellipticEstimate ha hinv' 2 (by norm_num) s
    (by norm_num; linarith) hupper
  refine ⟨C, hC, fun u f hLu => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hest (castOrder (by norm_num) u) f hLu
  refine ⟨castOrder (by norm_num) v, hv, ?_⟩
  rw [norm_castOrder]
  simpa only [norm_castOrder] using hnorm

/-- Corollary 4.3, spectral Barron form, under the same hypotheses. -/
theorem exists_secondOrder_spectralBarron_ellipticEstimate
    (ρ : ℝ) (hρ : 3 / 2 ≤ ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous (by linarith) u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C)
    (hinv : HasUniformInverse 2 (by linarith : (0 : ℝ) ≤ ρ)
      (fun x ξ => ∑ α ∈ boundedDegreeMultiindices d 2, c α x * monomial α ξ))
    (s : ℝ) (hlower : 2 - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u f : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM
            (coefficientPolynomial_mem_fourierRadonSymbol ρ (by linarith) 2 c
              hFR hsmooth hbound).1 u.toDistribution = f.toDistribution →
          ∃ v : SpectralBarron (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  have ha := coefficientPolynomial_mem_fourierRadonSymbol ρ (by linarith) 2 c
    hFR hsmooth hbound
  have hinv' : HasUniformInverse ((2 : ℕ) : ℝ) ha.nonneg
      (fun x ξ => ∑ α ∈ boundedDegreeMultiindices d 2, c α x * monomial α ξ) := by
    simpa only [Nat.cast_ofNat] using hinv
  obtain ⟨C, hC, hest⟩ := exists_spectralBarron_ellipticEstimate ha hinv' 2
    (by norm_num) s (by norm_num; linarith) hupper
  refine ⟨C, hC, fun u f hLu => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hest (castSpectralOrder (by norm_num) u) f hLu
  refine ⟨castSpectralOrder (by norm_num) v, hv, ?_⟩
  rw [norm_castSpectralOrder]
  simpa only [norm_castSpectralOrder] using hnorm

end Barron.Parametrix

end
