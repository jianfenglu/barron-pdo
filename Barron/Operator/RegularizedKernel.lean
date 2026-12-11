module

public import Barron.Operator.RegularizedAmplitude
public import Barron.Operator.ClassicalKernelParameter
import Mathlib.Tactic.Linarith

/-!
The physical kernel of the actual shifted and Bessel-regularized symbol.
All parameter smoothness and all integrable physical derivative majorants
are derived from the original classical symbol estimates.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory Filter
open scoped Topology ContDiff FourierTransform

namespace Barron

variable {d : ℕ}

/-- A positive parameter weight can be retained in the actual Fourier
decay estimate by normalizing each original frequency slice. -/
theorem exists_weighted_uniform_fourier_decay {Z W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : Z → EuclideanSpace ℝ (Fin d) → W} (p : ℕ)
    (hf : ∀ z, ContDiff ℝ (p : ℕ) (f z))
    {w : Z → ℝ} (hw : ∀ z, 0 < w z)
    {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb : Integrable b)
    (hbnonneg : ∀ η, 0 ≤ b η) (C : ℕ → ℝ)
    (hC : ∀ n, n ≤ p → 0 ≤ C n)
    (hbound : ∀ n, n ≤ p → ∀ z η,
      ‖iteratedFDeriv ℝ n (f z) η‖ ≤ C n * w z * b η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z y,
      ‖𝓕 (f z) y‖ ≤ D * w z * weight (-(p : ℝ)) y := by
  let g : Z → EuclideanSpace ℝ (Fin d) → W :=
    fun z η => (((w z)⁻¹ : ℝ) : ℂ) • f z η
  have hg (z : Z) : ContDiff ℝ (p : ℕ) (g z) :=
    (hf z).const_smul (((w z)⁻¹ : ℝ) : ℂ)
  have hgbound (n : ℕ) (hn : n ≤ p) (z : Z) (η : EuclideanSpace ℝ (Fin d)) :
      ‖iteratedFDeriv ℝ n (g z) η‖ ≤ C n * b η := by
    change ‖iteratedFDeriv ℝ n (fun η => (((w z)⁻¹ : ℝ) : ℂ) • f z η) η‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply'
      ((hf z).contDiffAt.of_le (by exact_mod_cast hn)), norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw z))]
    calc
      _ ≤ (w z)⁻¹ * (C n * w z * b η) :=
        mul_le_mul_of_nonneg_left (hbound n hn z η) (inv_nonneg.mpr (hw z).le)
      _ = _ := by field_simp [(hw z).ne']
  obtain ⟨D, hD, hdecay⟩ := exists_uniform_fourier_decay p hg hb hbnonneg C hC hgbound
  refine ⟨D, hD, fun z y => ?_⟩
  have h := hdecay z y
  have hfourier : 𝓕 (g z) y = (((w z)⁻¹ : ℝ) : ℂ) • 𝓕 (f z) y := by
    simp only [Real.fourier_eq', g]
    simp_rw [smul_comm _ (((w z)⁻¹ : ℝ) : ℂ)]
    exact integral_smul _ _
  rw [hfourier, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (hw z))] at h
  calc
    _ = w z * ((w z)⁻¹ * ‖𝓕 (f z) y‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ (hw z).ne', one_mul]
    _ ≤ w z * (D * weight (-(p : ℝ)) y) :=
      mul_le_mul_of_nonneg_left h (hw z).le
    _ = _ := by ring

namespace Operator

open Symbol Differential Fourier

variable {m s : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Every fixed integration-frequency slice is actually smooth in its
original joint spatial and base-frequency parameters. -/
theorem contDiff_regularizedAmplitude_parameter
    (ha : IsClassicalSymbol m a) (s : ℝ) (η : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun z => regularizedAmplitude a s z η) :=
  (contDiff_regularizedAmplitude ha s).comp (contDiff_id.prodMk contDiff_const)

/-- The parameter jet is genuinely jointly smooth before integration. -/
theorem contDiff_regularizedAmplitude_parameter_jet
    (ha : IsClassicalSymbol m a) (s : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun p :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ n (fun z => regularizedAmplitude a s z p.2) p.1) :=
  ParameterIntegral.contDiff_iteratedFDeriv_fst (contDiff_regularizedAmplitude ha s) n

/-- Every parameter derivative is measurable in the original integration
frequency; no representative is selected. -/
theorem regularizedAmplitude_parameter_measurable
    (ha : IsClassicalSymbol m a) (s : ℝ) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun η => iteratedFDeriv ℝ n (fun p => regularizedAmplitude a s p η) z) volume :=
  ((contDiff_regularizedAmplitude_parameter_jet ha s n).continuous.comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable

/-- A compact parameter ball provides a common bound on the original
frequency weight. The bound is derived internally. -/
theorem exists_local_frequency_weight_bound (m : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball z₀ 1, weight m z.2 ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ 1).exists_bound_of_continuousOn
    ((continuous_weight m).comp continuous_snd).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z hz => ?_⟩
  have hMz : weight m z.2 ≤ M := by
    simpa only [Function.comp_apply, Real.norm_eq_abs,
      abs_of_nonneg (weight_nonneg _ _)] using hM z (Metric.ball_subset_closedBall hz)
  exact hMz.trans (le_max_left _ _)

/-- Original source estimates imply the local integrable majorants needed
for all actual parameter derivatives, with the same regularization order. -/
theorem regularizedAmplitude_parameter_domination
    (ha : IsClassicalSymbol m a) (hs : |m| - s < -(d : ℝ))
    (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
      ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
        ∀ᵐ η ∂volume, ∀ z ∈ S,
          ‖iteratedFDeriv ℝ n (fun p => regularizedAmplitude a s p η) z‖ ≤ b η := by
  obtain ⟨C, hC, hbound⟩ := exists_regularizedAmplitude_mixed_native_bound ha s n 0
  obtain ⟨M, _, hM⟩ := exists_local_frequency_weight_bound m z₀
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
    fun η => C * M * weight (|m| - s) η,
    (integrable_weight_of_order_lt_neg_dim hs).const_mul (C * M), ?_⟩
  exact ae_of_all _ fun η z hz => by
    have h := hbound z η
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM z hz) hC) (weight_nonneg _ _))

/-- The actual normalized physical kernel, with the paper's angular
Fourier phase, retaining both original parameters. -/
def regularizedKernel
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (s : ℝ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) • angularIntegral (regularizedAmplitude a s z) y

/-- This is precisely the existing physical PDO kernel of the genuine
shifted and frequency-regularized classical symbol. -/
theorem regularizedKernel_eq_classicalKernel (s : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    regularizedKernel a s z y =
      classicalKernel (fun x η => regularizedAmplitude a s (x, z.2) η) z.1 y := by
  simp only [regularizedKernel, classicalKernel, angularIntegral_eq_fourier, smul_eq_mul]

/-- Actual smooth parameter dependence follows from the original symbol
bounds and one fixed negative regularization order. -/
theorem contDiff_regularizedKernel_parameter (ha : IsClassicalSymbol m a)
    (hs : |m| - s < -(d : ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun z => regularizedKernel a s z y) :=
  (contDiff_angularIntegral_family
    (contDiff_regularizedAmplitude_parameter ha s)
    (regularizedAmplitude_parameter_measurable ha s)
    (regularizedAmplitude_parameter_domination ha hs) y).const_smul _

/-- The native parameter jet is the actual Fourier integral of the native
parameter jet of the original amplitude. -/
theorem iteratedFDeriv_regularizedKernel_parameter
    (ha : IsClassicalSymbol m a) (hs : |m| - s < -(d : ℝ)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (fun p => regularizedKernel a s p y) z =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
        angularIntegral (fun η => iteratedFDeriv ℝ n
          (fun p => regularizedAmplitude a s p η) z) y := by
  change iteratedFDeriv ℝ n
    (fun p => ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
      angularIntegral (regularizedAmplitude a s p) y) z = _
  have hreg : ContDiff ℝ ∞ (fun p => angularIntegral (regularizedAmplitude a s p) y) :=
    contDiff_angularIntegral_family
    (contDiff_regularizedAmplitude_parameter ha s)
    (regularizedAmplitude_parameter_measurable ha s)
    (regularizedAmplitude_parameter_domination ha hs) y
  rw [iteratedFDeriv_const_smul_apply'
    (hreg.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))]
  congr 1
  exact congrFun (iteratedFDeriv_angularIntegral_family
    (contDiff_regularizedAmplitude_parameter ha s)
    (regularizedAmplitude_parameter_measurable ha s)
    (regularizedAmplitude_parameter_domination ha hs) n y) z

/-- Each actual parameter jet has uniform rapid physical decay. The
original frequency weight is retained exactly, before every parameter. -/
theorem exists_regularizedKernel_parameter_decay
    (ha : IsClassicalSymbol m a) (hs : |m| - s < -(d : ℝ)) (n p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (y : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ n (fun q => regularizedKernel a s q y) z‖ ≤
        D * weight m z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  classical
  choose C hC hbound using exists_regularizedAmplitude_mixed_native_bound ha s n
  have hfreq (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      ContDiff ℝ (p : ℕ)
        (fun η => iteratedFDeriv ℝ n (fun q => regularizedAmplitude a s q η) z) :=
    ((contDiff_regularizedAmplitude_parameter_jet ha s n).comp
      (contDiff_const.prodMk contDiff_id)).of_le
        (by exact_mod_cast (le_top : (p : ℕ∞) ≤ ⊤))
  obtain ⟨D, hD, hdecay⟩ := exists_weighted_uniform_fourier_decay p hfreq
    (fun z => weight_pos m z.2) (integrable_weight_of_order_lt_neg_dim hs)
    (weight_nonneg (|m| - s)) C (fun k _ => hC k) (fun k _ => hbound k)
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  refine ⟨‖c‖ * D, mul_nonneg (norm_nonneg _) hD, fun z y => ?_⟩
  rw [iteratedFDeriv_regularizedKernel_parameter ha hs, norm_smul,
    angularIntegral_eq_fourier]
  change ‖c‖ * _ ≤ _
  calc
    _ ≤ ‖c‖ * (D * weight m z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y)) :=
      mul_le_mul_of_nonneg_left (hdecay z ((2 * Real.pi)⁻¹ • y)) (norm_nonneg _)
    _ = _ := by ring

/-- Actual parameter derivatives of the physical kernel are continuous,
hence measurable, in the physical integration variable. -/
theorem continuous_regularizedKernel_parameter_jet
    (ha : IsClassicalSymbol m a) (hs : |m| - s < -(d : ℝ)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y => iteratedFDeriv ℝ n (fun p => regularizedKernel a s p y) z) := by
  simp_rw [iteratedFDeriv_regularizedKernel_parameter ha hs]
  exact (continuous_angularIntegral
    (ParameterIntegral.integrable_iteratedFDeriv
      (regularizedAmplitude_parameter_measurable ha s)
      (regularizedAmplitude_parameter_domination ha hs) n z)).const_smul _

/-- The outer physical integral has genuine local common integrable
majorants for every actual parameter derivative of the kernel. -/
theorem regularizedKernel_parameter_domination
    (ha : IsClassicalSymbol m a) (hs : |m| - s < -(d : ℝ))
    (n : ℕ) (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
      ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
        ∀ᵐ y ∂volume, ∀ z ∈ S,
          ‖iteratedFDeriv ℝ n (fun p => regularizedKernel a s p y) z‖ ≤ b y := by
  obtain ⟨D, hD, hdecay⟩ := exists_regularizedKernel_parameter_decay ha hs n (d + 1)
  obtain ⟨M, _, hM⟩ := exists_local_frequency_weight_bound m z₀
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
    fun y => D * M * weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y), ?_, ?_⟩
  · have hw := integrable_weight_of_order_lt_neg_dim (d := d)
      (m := -((d + 1 : ℕ) : ℝ)) (by push_cast; linarith)
    exact (hw.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).const_mul (D * M)
  · exact ae_of_all _ fun y z hz => (hdecay z y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM z hz) hD)
        (weight_nonneg _ _))

end Operator
end Barron

end
