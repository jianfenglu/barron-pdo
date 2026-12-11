module

public import Barron.Operator.RegularizedKernel
public import Barron.Operator.AngularMixedIntegral

/-!
A smooth original amplitude with actual uniform mixed native jet bounds
below minus dimension has a genuine angular kernel with rapid physical
decay. All integral smoothness and domination conclusions are derived from
the original amplitude; no estimate on an integrated object is an input.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory Filter
open scoped Topology ContDiff FourierTransform

namespace Barron.Operator

open Symbol Differential Fourier

variable {d : ℕ} {m q : ℝ}
  {F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d) → ℂ}

/-- The normalized actual angular Fourier kernel of an original amplitude. -/
def amplitudeKernel
    (F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) • angularIntegral (F z) y

variable (hF : ContDiff ℝ ∞ (Function.uncurry F))
  (hbound : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (η : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (fun θ => iteratedFDeriv ℝ n (fun p => F p θ) z) η‖ ≤
        C * weight m z.2 * weight q η)
  (hq : q < -(d : ℝ))

include hF in
/-- Joint smoothness of every actual native parameter jet precedes integration. -/
theorem contDiff_amplitude_parameter_jet (n : ℕ) :
    ContDiff ℝ ∞ (fun p :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ n (fun z => F z p.2) p.1) :=
  ParameterIntegral.contDiff_iteratedFDeriv_fst hF n

include hF in
/-- Original native jets are measurable in their integration frequency. -/
theorem amplitude_parameter_measurable (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun η => iteratedFDeriv ℝ n (fun p => F p η) z) volume :=
  ((contDiff_amplitude_parameter_jet hF n).continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

include hbound hq in
/-- One compact parameter neighborhood has an actual integrable majorant
for every requested native parameter derivative of the original amplitude. -/
theorem amplitude_parameter_domination
    (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
      ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
        ∀ᵐ η ∂volume, ∀ z ∈ S,
          ‖iteratedFDeriv ℝ n (fun p => F p η) z‖ ≤ b η := by
  obtain ⟨C, hC, hCb⟩ := hbound n 0
  obtain ⟨M, _, hM⟩ := exists_local_frequency_weight_bound m z₀
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
    fun η => C * M * weight q η,
    (integrable_weight_of_order_lt_neg_dim hq).const_mul (C * M), ?_⟩
  exact ae_of_all _ fun η z hz => by
    have h := hCb z η
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM z hz) hC) (weight_nonneg _ _))

include hF hbound hq in
/-- The original amplitude estimates prove actual smooth parameter dependence. -/
theorem contDiff_amplitudeKernel_parameter (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun z => amplitudeKernel F z y) :=
  (contDiff_angularIntegral_family
    (fun η => hF.comp (contDiff_id.prodMk (contDiff_const (c := η))))
    (amplitude_parameter_measurable hF)
    (amplitude_parameter_domination hbound hq) y).const_smul _

include hF hbound hq in
/-- Actual native derivatives commute with the original Fourier integral. -/
theorem iteratedFDeriv_amplitudeKernel_parameter (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (fun p => amplitudeKernel F p y) z =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
        angularIntegral (fun η => iteratedFDeriv ℝ n (fun p => F p η) z) y := by
  change iteratedFDeriv ℝ n
    (fun p => ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) • angularIntegral (F p) y) z = _
  have hreg : ContDiff ℝ ∞ (fun p => angularIntegral (F p) y) :=
    contDiff_angularIntegral_family
      (fun η => hF.comp (contDiff_id.prodMk (contDiff_const (c := η))))
      (amplitude_parameter_measurable hF)
      (amplitude_parameter_domination hbound hq) y
  rw [iteratedFDeriv_const_smul_apply'
    (hreg.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))]
  congr 1
  exact congrFun (iteratedFDeriv_angularIntegral_family
    (fun η => hF.comp (contDiff_id.prodMk (contDiff_const (c := η))))
    (amplitude_parameter_measurable hF)
    (amplitude_parameter_domination hbound hq) n y) z

include hF hbound hq in
/-- Each original mixed native frequency bound gives rapid physical decay
of the actual parameter derivative, with its parameter weight retained. -/
theorem exists_amplitudeKernel_parameter_decay (n p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (y : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ n (fun v => amplitudeKernel F v y) z‖ ≤
        D * weight m z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  classical
  choose C hC hCb using hbound n
  have hfreq (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ContDiff ℝ (p : ℕ) (fun η => iteratedFDeriv ℝ n (fun v => F v η) z) :=
    ((contDiff_amplitude_parameter_jet hF n).comp
      (contDiff_const.prodMk contDiff_id)).of_le
        (by exact_mod_cast (le_top : (p : ℕ∞) ≤ ⊤))
  obtain ⟨D, hD, hdecay⟩ := exists_weighted_uniform_fourier_decay p hfreq
    (fun z => weight_pos m z.2) (integrable_weight_of_order_lt_neg_dim hq)
    (weight_nonneg q) C (fun k _ => hC k) (fun k _ => hCb k)
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  refine ⟨‖c‖ * D, mul_nonneg (norm_nonneg _) hD, fun z y => ?_⟩
  rw [iteratedFDeriv_amplitudeKernel_parameter hF hbound hq, norm_smul,
    angularIntegral_eq_fourier]
  change ‖c‖ * _ ≤ _
  calc
    _ ≤ ‖c‖ * (D * weight m z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y)) :=
      mul_le_mul_of_nonneg_left (hdecay z ((2 * Real.pi)⁻¹ • y)) (norm_nonneg _)
    _ = _ := by ring

include hF hbound hq in
/-- Every actual parameter jet is continuous in physical displacement. -/
theorem continuous_amplitudeKernel_parameter_jet (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y => iteratedFDeriv ℝ n (fun p => amplitudeKernel F p y) z) := by
  simp_rw [iteratedFDeriv_amplitudeKernel_parameter hF hbound hq]
  exact (continuous_angularIntegral
    (ParameterIntegral.integrable_iteratedFDeriv
      (amplitude_parameter_measurable hF)
      (amplitude_parameter_domination hbound hq) n z)).const_smul _

include hF hbound hq in
/-- All physical derivative integrals have genuine local common L1 majorants. -/
theorem amplitudeKernel_parameter_domination
    (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
      ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
        ∀ᵐ y ∂volume, ∀ z ∈ S,
          ‖iteratedFDeriv ℝ n (fun p => amplitudeKernel F p y) z‖ ≤ b y := by
  obtain ⟨D, hD, hdecay⟩ := exists_amplitudeKernel_parameter_decay hF hbound hq n (d + 1)
  obtain ⟨M, _, hM⟩ := exists_local_frequency_weight_bound m z₀
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
    fun y => D * M * weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y), ?_, ?_⟩
  · have hw := integrable_weight_of_order_lt_neg_dim (d := d)
      (m := -((d + 1 : ℕ) : ℝ)) (by push_cast; linarith)
    exact (hw.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).const_mul (D * M)
  · exact ae_of_all _ fun y z hz => (hdecay z y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM z hz) hD)
        (weight_nonneg _ _))

include hF hbound hq in
/-- Ordinary mixed spatial/base-frequency differentiation commutes with
the actual angular kernel, derived from original native amplitude jets. -/
theorem mixedPartial_amplitudeKernel (α β : Fin d → ℕ)
    (x ξ y : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (fun v ζ => amplitudeKernel F (v, ζ) y) x ξ =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) • angularIntegral
        (fun η => mixedPartial α β (fun v ζ => F (v, ζ) η) x ξ) y := by
  change mixedPartial α β
    (fun v ζ => ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * angularIntegral (F (v, ζ)) y) x ξ = _
  rw [mixedPartial_smul _ (a := fun v ζ => angularIntegral (F (v, ζ)) y)
    (contDiff_angularIntegral_family
      (fun η => hF.comp (contDiff_id.prodMk (contDiff_const (c := η))))
      (amplitude_parameter_measurable hF)
      (amplitude_parameter_domination hbound hq) y)]
  exact congrArg (fun c : ℂ => ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * c)
    (mixedPartial_angularIntegral_family
      (fun η => hF.comp (contDiff_id.prodMk (contDiff_const (c := η))))
      (amplitude_parameter_measurable hF)
      (amplitude_parameter_domination hbound hq) α β x ξ y)

end Barron.Operator

end
