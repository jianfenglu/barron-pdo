module

public import Barron.Operator.ClassicalKernel
public import Barron.Analysis.ParameterIntegral
public import Barron.Analysis.CompactParameterIntegral
import Mathlib.Tactic.FieldSimp

/-!
Actual parameter derivatives commute with the angular Fourier integral when
its original native parameter derivatives have local integrable frequency
majorants. Finite frequency jets then give uniform decay of those actual
parameter derivatives. These are analytic input hypotheses only.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory Filter
open scoped Topology ContDiff FourierTransform

namespace Barron.Fourier

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Unbundled angular Fourier integral on an arbitrary complex normed target. -/
def angularIntegral (f : EuclideanSpace ℝ (Fin d) → W)
    (y : EuclideanSpace ℝ (Fin d)) : W :=
  ∫ η, planeWave (-y) η • f η

/-- Exact comparison with the native Fourier convention, without changing
any measure or suppressing the angular dilation. -/
theorem angularIntegral_eq_fourier (f : EuclideanSpace ℝ (Fin d) → W)
    (y : EuclideanSpace ℝ (Fin d)) :
    angularIntegral f y = 𝓕 f ((2 * Real.pi)⁻¹ • y) := by
  rw [angularIntegral, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with η
  simp only [planeWave, inner_neg_right, inner_smul_right]
  congr 2
  push_cast
  field_simp

/-- The angular Fourier integral of an actual L¹ function is continuous. -/
theorem continuous_angularIntegral {f : EuclideanSpace ℝ (Fin d) → W}
    (hf : Integrable f) : Continuous (angularIntegral f) := by
  apply continuous_of_dominated (bound := fun η => ‖f η‖)
  · intro y
    exact (continuous_planeWave (-y)).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · intro y
    exact ae_of_all _ fun η => by rw [norm_smul, norm_planeWave, one_mul]
  · exact hf.norm
  · filter_upwards [] with η
    have hphase : Continuous (fun y : EuclideanSpace ℝ (Fin d) => planeWave (-y) η) := by
      unfold planeWave
      fun_prop
    exact hphase.smul continuous_const

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {F : X → EuclideanSpace ℝ (Fin d) → W}
  (hF : ∀ η, ContDiff ℝ ∞ (fun x => F x η))
  (hMeas : ∀ (n : ℕ) (x : X), AEStronglyMeasurable
    (fun η => iteratedFDeriv ℝ n (fun z => F z η) x) volume)
  (hDom : ∀ (n : ℕ) (x₀ : X), ∃ s : Set X, s ∈ 𝓝 x₀ ∧
    ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
      ∀ᵐ η ∂volume, ∀ x ∈ s, ‖iteratedFDeriv ℝ n (fun z => F z η) x‖ ≤ b η)

include hF in
private theorem phase_iteratedFDeriv (n : ℕ) (x : X)
    (y η : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (fun z => planeWave (-y) η • F z η) x =
      planeWave (-y) η • iteratedFDeriv ℝ n (fun z => F z η) x :=
  iteratedFDeriv_const_smul_apply'
    ((hF η).contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))

include hF hMeas in
private theorem phase_measurable (y : EuclideanSpace ℝ (Fin d))
    (n : ℕ) (x : X) :
    AEStronglyMeasurable
      (fun η => iteratedFDeriv ℝ n (fun z => planeWave (-y) η • F z η) x) volume := by
  simp only [phase_iteratedFDeriv hF]
  exact (continuous_planeWave (-y)).aestronglyMeasurable.smul (hMeas n x)

include hF hDom in
private theorem phase_domination (y : EuclideanSpace ℝ (Fin d))
    (n : ℕ) (x₀ : X) : ∃ s : Set X, s ∈ 𝓝 x₀ ∧
      ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
        ∀ᵐ η ∂volume, ∀ x ∈ s,
          ‖iteratedFDeriv ℝ n (fun z => planeWave (-y) η • F z η) x‖ ≤ b η := by
  obtain ⟨s, hs, b, hb, hbound⟩ := hDom n x₀
  refine ⟨s, hs, b, hb, hbound.mono fun η hη x hx => ?_⟩
  rw [phase_iteratedFDeriv hF, norm_smul, norm_planeWave, one_mul]
  exact hη x hx

include hF hMeas hDom

variable [CompleteSpace W]

/-- Actual angular Fourier integration is smooth in the parameter under
proved local frequency majorants for the original derivative family. -/
theorem contDiff_angularIntegral_family (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun x => angularIntegral (F x) y) :=
  ParameterIntegral.contDiff_integral
    (fun η => (hF η).const_smul (planeWave (-y) η))
    (phase_measurable hF hMeas y) (phase_domination hF hDom y)

/-- Every native parameter derivative is the angular Fourier integral of
the original parameter derivative; this is an equality of actual functions. -/
theorem iteratedFDeriv_angularIntegral_family (n : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (fun x => angularIntegral (F x) y) =
      fun x => angularIntegral (fun η => iteratedFDeriv ℝ n (fun z => F z η) x) y := by
  funext x
  change iteratedFDeriv ℝ n (fun x => ∫ η, planeWave (-y) η • F x η) x = _
  rw [ParameterIntegral.iteratedFDeriv_integral
    (fun η => (hF η).const_smul (planeWave (-y) η))
    (phase_measurable hF hMeas y) (phase_domination hF hDom y)]
  exact integral_congr_ae (ae_of_all _ fun η => phase_iteratedFDeriv hF n x y η)

/-- Finite actual frequency jets give decay of the actual parameter jet,
uniform on any specified parameter set. This permits later local domination
for the outer physical-kernel integral. -/
theorem exists_angularIntegral_parameter_derivative_decay (n p : ℕ) (S : Set X)
    (hfreq : ∀ x ∈ S, ContDiff ℝ (p : ℕ)
      (fun η => iteratedFDeriv ℝ n (fun z => F z η) x))
    {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb : Integrable b)
    (hbnonneg : ∀ η, 0 ≤ b η) (C : ℕ → ℝ)
    (hC : ∀ k, k ≤ p → 0 ≤ C k)
    (hbound : ∀ k, k ≤ p → ∀ x ∈ S, ∀ η,
      ‖iteratedFDeriv ℝ k (fun ζ => iteratedFDeriv ℝ n (fun z => F z ζ) x) η‖ ≤ C k * b η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ S, ∀ y,
      ‖iteratedFDeriv ℝ n (fun z => angularIntegral (F z) y) x‖ ≤
        D * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  obtain ⟨D, hD, hdecay⟩ := exists_uniform_fourier_decay
    (f := fun x : S => fun η => iteratedFDeriv ℝ n (fun z => F z η) x.val)
    p (fun x => hfreq x.val x.property) hb hbnonneg C hC
    (fun k hk x η => hbound k hk x.val x.property η)
  refine ⟨D, hD, fun x hx y => ?_⟩
  rw [iteratedFDeriv_angularIntegral_family hF hMeas hDom]
  dsimp only
  rw [angularIntegral_eq_fourier]
  exact hdecay ⟨x, hx⟩ ((2 * Real.pi)⁻¹ • y)

end Barron.Fourier

end
