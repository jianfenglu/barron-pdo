module

public import Barron.Operator.ClassicalKernelParameter
public import Barron.Analysis.MixedParameterIntegral
public import Barron.Symbol.Elementary

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory Filter
open scoped Topology ContDiff

namespace Barron.Fourier

variable {d : ℕ}
  {F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d) → ℂ}

/-- The source's actual ordinary spatial/frequency mixed partial commutes
with the angular Fourier integral. The hypotheses concern only the original
native parameter jets of the integrand. -/
theorem mixedPartial_angularIntegral_family
    (hF : ∀ η, ContDiff ℝ ∞ (fun z => F z η))
    (hMeas : ∀ n z, AEStronglyMeasurable
      (fun η => iteratedFDeriv ℝ n (fun p => F p η) z) volume)
    (hDom : ∀ n z₀,
      ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
        ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
          ∀ᵐ η ∂volume, ∀ z ∈ S, ‖iteratedFDeriv ℝ n (fun p => F p η) z‖ ≤ b η)
    (α β : Fin d → ℕ) (x ξ y : EuclideanSpace ℝ (Fin d)) :
    Symbol.mixedPartial α β (fun z ζ => angularIntegral (F (z, ζ)) y) x ξ =
      angularIntegral (fun η => Symbol.mixedPartial α β (fun z ζ => F (z, ζ) η) x ξ) y := by
  have hphase (n : ℕ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (η : EuclideanSpace ℝ (Fin d)) :
      iteratedFDeriv ℝ n (fun p => planeWave (-y) η • F p η) z =
        planeWave (-y) η • iteratedFDeriv ℝ n (fun p => F p η) z :=
    iteratedFDeriv_const_smul_apply'
      ((hF η).contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
  have hM (n : ℕ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable
        (fun η => iteratedFDeriv ℝ n (fun p => planeWave (-y) η • F p η) z) volume := by
    simp only [hphase]
    exact (continuous_planeWave (-y)).aestronglyMeasurable.smul (hMeas n z)
  have hD (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
        ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
          ∀ᵐ η ∂volume, ∀ z ∈ S,
            ‖iteratedFDeriv ℝ n (fun p => planeWave (-y) η • F p η) z‖ ≤ b η := by
    obtain ⟨S, hS, b, hb, hbound⟩ := hDom n z₀
    refine ⟨S, hS, b, hb, hbound.mono fun η hη z hz => ?_⟩
    rw [hphase, norm_smul, norm_planeWave, one_mul]
    exact hη z hz
  unfold angularIntegral
  rw [Symbol.mixedPartial_parameterIntegral
    (fun η => (hF η).const_smul (planeWave (-y) η)) hM hD]
  apply integral_congr_ae
  filter_upwards [] with η
  exact Symbol.mixedPartial_smul (planeWave (-y) η) (hF η) α β x ξ

end Barron.Fourier

end
