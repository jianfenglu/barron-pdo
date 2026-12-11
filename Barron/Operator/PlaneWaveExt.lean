module

public import Barron.Fourier.Modulation
public import Barron.Operator.ClassicalPDO

/-!
# Plane waves determine the actual Schwartz transpose

The bilinear plane-wave pairing is the reflected angular Fourier transform.
Its injectivity gives equality of Schwartz tests and hence of the actual
transposed operators on every tempered distribution. This is a bridge for
composition proofs; it supplies no classical membership for a candidate symbol.
-/

@[expose] public noncomputable section

open scoped SchwartzMap

namespace Barron.Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Literal bilinear plane-wave pairings separate all native Schwartz tests. -/
theorem schwartz_eq_of_planeWave_pairings {φ ψ : 𝓢(E, ℂ)}
    (h : ∀ ξ : E, planeWaveDistribution ξ φ = planeWaveDistribution ξ ψ) :
    φ = ψ := by
  apply (angularFourier E).injective
  ext η
  simpa only [planeWaveDistribution_apply_eq_angularFourier, neg_neg] using h (-η)

/-- Two native Schwartz transposes which agree after pairing with every
plane wave agree on every Schwartz test. -/
theorem schwartzCLM_eq_of_planeWave_pairings
    (A B : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ))
    (h : ∀ (ξ : E) (φ : 𝓢(E, ℂ)),
      planeWaveDistribution ξ (A φ) = planeWaveDistribution ξ (B φ)) :
    A = B := by
  ext1 φ
  exact schwartz_eq_of_planeWave_pairings (fun ξ => h ξ φ)

end Barron.Fourier

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {m n p : ℝ}
  {a b c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Equality on actual plane waves determines the complete Schwartz
transpose composition, once the candidate is an actual classical symbol. -/
theorem classicalTranspose_comp_of_planeWaves
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (hc : IsClassicalSymbol p c)
    (h : ∀ ξ : EuclideanSpace ℝ (Fin d),
      classicalQuantizationDistributionCLM hc (planeWaveDistribution ξ) =
        classicalQuantizationDistributionCLM ha
          (classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ))) :
    classicalTransposeSchwartzCLM hc =
      (classicalTransposeSchwartzCLM hb).comp (classicalTransposeSchwartzCLM ha) := by
  apply schwartzCLM_eq_of_planeWave_pairings
  intro ξ φ
  have hφ := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => T φ) (h ξ)
  simpa only [classicalQuantizationDistributionCLM_apply,
    ContinuousLinearMap.comp_apply] using hφ

/-- The actual plane-wave composition identity extends to every tempered
distribution through the genuine Schwartz transposes. Classical membership
is a separate explicit input; this bridge does not prove that membership. -/
theorem classicalQuantizationDistributionCLM_comp_of_planeWaves
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b)
    (hc : IsClassicalSymbol p c)
    (h : ∀ ξ : EuclideanSpace ℝ (Fin d),
      classicalQuantizationDistributionCLM hc (planeWaveDistribution ξ) =
        classicalQuantizationDistributionCLM ha
          (classicalQuantizationDistributionCLM hb (planeWaveDistribution ξ))) :
    classicalQuantizationDistributionCLM hc =
      (classicalQuantizationDistributionCLM ha).comp
        (classicalQuantizationDistributionCLM hb) := by
  ext T φ
  change T (classicalTransposeSchwartzCLM hc φ) =
    T (classicalTransposeSchwartzCLM hb (classicalTransposeSchwartzCLM ha φ))
  rw [classicalTranspose_comp_of_planeWaves ha hb hc h]
  rfl

end Barron.Operator

end
