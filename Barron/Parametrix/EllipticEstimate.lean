module

public import Barron.Parametrix.BesselFinite
public import Barron.Symbol.UniformInverse

/-!
# Global elliptic regularity on the original Fourier–Radon scale

The actual bounded finite parametrix constructs a higher-order representative
of every lower-order input whose original PDO output lies in the target
space. One finite norm constant precedes all such inputs. The source theorem
uses only its original symbol and uniform inverse condition; an explicit
radial cutoff is constructed inside the proof.
-/

@[expose] public noncomputable section

open scoped ContDiff SchwartzMap

namespace Barron.Parametrix

open Symbol FourierRadon FourierRadon.InverseMechanism Operator

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {r s t : ℝ} {L Q G : Module.End ℂ 𝓢'(E, ℂ)}

/-- Actual bounded parametrix and error maps give a single uniform
regularity estimate. The output is a genuine higher-order representative
of the same original distribution. -/
theorem exists_norm_bound_of_parametrix
    (hQ : MapsFourierRadon Q s t) (hG : MapsFourierRadon G r t)
    (hidentity : Q * L = 1 - G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : FourierRadon r E, ∀ f : FourierRadon s E,
      L u.toDistribution = f.toDistribution →
        ∃ v : FourierRadon t E, v.toDistribution = u.toDistribution ∧
          ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨Qmap, hQmap⟩ := hQ
  obtain ⟨Gmap, hGmap⟩ := hG
  let C : ℝ := max ‖Qmap‖ ‖Gmap‖
  have hQC : ‖Qmap‖ ≤ C := le_max_left _ _
  have hGC : ‖Gmap‖ ≤ C := le_max_right _ _
  refine ⟨C, (norm_nonneg Qmap).trans hQC, fun u f hLu =>
    ⟨Qmap f + Gmap u, ?_, ?_⟩⟩
  · have hu := congrArg (fun T : Module.End ℂ 𝓢'(E, ℂ) => T u.toDistribution) hidentity
    change Q (L u.toDistribution) = u.toDistribution - G u.toDistribution at hu
    rw [hLu] at hu
    rw [toDistribution_add, hQmap, hGmap, hu, sub_add_cancel]
  · calc
      ‖Qmap f + Gmap u‖ ≤ ‖Qmap f‖ + ‖Gmap u‖ := norm_add_le _ _
      _ ≤ ‖Qmap‖ * ‖f‖ + ‖Gmap‖ * ‖u‖ :=
        add_le_add (Qmap.le_opNorm f) (Gmap.le_opNorm u)
      _ ≤ C * ‖f‖ + C * ‖u‖ := add_le_add
        (mul_le_mul_of_nonneg_right hQC (norm_nonneg f))
        (mul_le_mul_of_nonneg_right hGC (norm_nonneg u))
      _ = _ := (mul_add C _ _).symm

end Estimate

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The quantitative regularity conclusion from the literal chosen cutoff
inverse, before eliminating the source's cutoff choice. -/
theorem exists_ellipticEstimate_of_cutoffInverse
    (ha : IsFourierRadonSymbol m ρ a)
    (A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    (hrep : ∀ x ξ, toBoundedContinuous ha.nonneg (A ξ) x = a x ξ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ →
      HasProductInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ))
    (M : ℝ) (hM : ∀ ξ, R ≤ ‖ξ‖ →
      ‖algebraInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : FourierRadon (s + m - N) (EuclideanSpace ℝ (Fin d)),
      ∀ f : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM ha.1 u.toDistribution = f.toDistribution →
          ∃ v : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧
              ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨hb, hfinite⟩ := exists_cutoffInverse_besselFiniteParametrix
    ha A hrep hχ R ε hε hzero hone hunit M hM
  obtain ⟨hQ, hG, _, hidentity, _, _⟩ := hfinite N hN s hlower hupper
  exact exists_norm_bound_of_parametrix hQ hG hidentity

/-- Theorem4.1 with its exact original hypotheses. The uniform inverse
condition supplies genuine inverse witnesses; the cutoff and its bounds
are constructed internally. No higher regularity or norm estimate for the
input, inverse, or remainder is assumed. -/
theorem exists_ellipticEstimate
    (ha : IsFourierRadonSymbol m ρ a)
    (hinv : HasUniformInverse m ha.nonneg a)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : FourierRadon (s + m - N) (EuclideanSpace ℝ (Fin d)),
      ∀ f : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM ha.1 u.toDistribution = f.toDistribution →
          ∃ v : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧
              ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨R, hR, A, hrep, M, hinverse⟩ := hinv
  have hunit (ξ : EuclideanSpace ℝ (Fin d)) (hξ : R ≤ ‖ξ‖) :
      HasProductInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ) := by
    obtain ⟨Q, hPQ, hQP, _⟩ := hinverse ξ hξ
    exact ⟨Q, hPQ, hQP⟩
  have hbound (ξ : EuclideanSpace ℝ (Fin d)) (hξ : R ≤ ‖ξ‖) :
      ‖algebraInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M := by
    obtain ⟨Q, hPQ, hQP, hQ⟩ := hinverse ξ hξ
    rw [algebraInverse_eq ha.nonneg hPQ hQP]
    exact hQ
  exact exists_ellipticEstimate_of_cutoffInverse ha A hrep
    (contDiff_radialInverseCutoff R 1) R 1 zero_lt_one
    (radialInverseCutoff_zero hR.le zero_lt_one)
    (radialInverseCutoff_one hR.le zero_lt_one)
    hunit M hbound N hN s hlower hupper

end Barron.Parametrix

end
