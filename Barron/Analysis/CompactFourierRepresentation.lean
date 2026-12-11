module

public import Barron.Analysis.CompactFourierIntegrability
public import Barron.Fourier.Modulation
public import Barron.Fourier.SpectralSpace
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Paley–Wiener–Schwartz representation for compact cutoffs of distributions

This module connects the distributional angular Fourier transform of
`cutoffTempered χ T` (for any `T : ComplexDistribution Ω` and `χ : 𝓓(Ω, ℂ)`)
to the smooth polynomially-growing function `cutoffFourierValue χ T`, derives
the exact pointwise Fourier convolution formula for `cutoffFourierValue (ϕ * χ) T`,
and proves that every compact cutoff lies in `SpectralBarron (-M) (ℝ^d)` for
sufficiently large `M ≥ 0`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter
open scoped Distributions SchwartzMap ContDiff Topology

namespace Barron.TestFunctionSchwartz

variable {d : ℕ}

/-! ### Integrability of negative-order Japanese brackets -/

/-- For every `r > d`, `ξ ↦ weight (-r) ξ` is integrable on `ℝ^d`. -/
theorem integrable_weight_neg {r : ℝ} (hr : (d : ℝ) < r) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => weight (-r) ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < r := by
    rwa [finrank_euclideanSpace_fin]
  have h := integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin d)) (μ := volume) hfin
  refine h.congr (ae_of_all _ fun ξ => ?_)
  dsimp only
  unfold weight bracket
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-! ### Identification of the distributional Fourier transform of `cutoffTempered χ T` -/

/-- Pointwise integrand `φ(ξ) · χ(x) e^{-i ⟨x, ξ⟩}` used to express
`χ · \hat{φ}` as a Bochner integral in `CompactJet`. -/
def cutoffFourierIntegrand {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  φ ξ • cutoffPlaneWaveSupported χ ξ x

theorem iteratedFDeriv_cutoffFourierIntegrand {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (fun z => cutoffFourierIntegrand χ φ z ξ) x =
      φ ξ • iteratedFDeriv ℝ n (cutoffPlaneWaveSupported χ ξ : EuclideanSpace ℝ (Fin d) → ℂ) x := by
  have hsmul : (fun z => cutoffFourierIntegrand χ φ z ξ) =
      (ContinuousLinearMap.lsmul ℝ ℂ (φ ξ)) ∘
        (cutoffPlaneWaveSupported χ ξ : EuclideanSpace ℝ (Fin d) → ℂ) := by
    funext z
    rfl
  rw [hsmul, ContinuousLinearMap.iteratedFDeriv_comp_left _
    (cutoffPlaneWaveSupported χ ξ).contDiff.contDiffAt (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  ext v
  rfl

theorem cutoffFourierIntegrand_measurable {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable
      (fun ξ => iteratedFDeriv ℝ n (fun z => cutoffFourierIntegrand χ φ z ξ) x)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  simp_rw [iteratedFDeriv_cutoffFourierIntegrand]
  have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ n (cutoffPlaneWaveSupported χ ξ : EuclideanSpace ℝ (Fin d) → ℂ) x) :=
    (contDiff_cutoffPlaneWave_nativeJet_joint χ n).continuous.comp
      (f := fun ξ : EuclideanSpace ℝ (Fin d) => (x, ξ))
      (continuous_const.prodMk continuous_id)
  exact (φ.continuous.smul hc).aestronglyMeasurable

theorem cutoffFourierIntegrand_domination {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ s : Set (EuclideanSpace ℝ (Fin d)), s ∈ 𝓝 x₀ ∧
      ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
        ∀ᵐ ξ, ∀ x ∈ s,
          ‖iteratedFDeriv ℝ n (fun z => cutoffFourierIntegrand χ φ z ξ) x‖ ≤ b ξ := by
  obtain ⟨D, _, hb⟩ := exists_cutoffPlaneWave_jet_bound χ n
  refine ⟨Set.univ, Filter.univ_mem, fun ξ => D * ((1 + ‖ξ‖) ^ n * ‖φ ξ‖),
    (integrable_one_add_norm_pow_mul_schwartz φ n).const_mul D, ?_⟩
  exact ae_of_all _ fun ξ x _ => by
    rw [iteratedFDeriv_cutoffFourierIntegrand, norm_smul]
    have hnative : ‖iteratedFDeriv ℝ n (cutoffPlaneWaveSupported χ ξ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤
        ContDiffMapSupportedIn.supSeminorm ℂ (EuclideanSpace ℝ (Fin d)) ℂ ⊤ (cutoffSupport χ) n
          (cutoffPlaneWaveSupported χ ξ) :=
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℂ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr le_rfl))
    calc
      _ ≤ ‖φ ξ‖ * (D * (1 + ‖ξ‖) ^ n) :=
        mul_le_mul_of_nonneg_left (hnative.trans (hb ξ)) (norm_nonneg _)
      _ = _ := by ring

theorem integral_cutoffFourierIntegrand {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∫ ξ, cutoffFourierIntegrand χ φ x ξ) =
      χ x * Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ x := by
  rw [Fourier.angularFourier_apply_eq_integral, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    have hp : Fourier.planeWave (-ξ) x =
        Complex.exp (-Complex.I * (inner ℝ ξ x : ℂ)) := by
      unfold Fourier.planeWave
      rw [inner_neg_right, Complex.ofReal_neg, real_inner_comm x ξ]
      congr 1
      ring
    simp only [cutoffFourierIntegrand, cutoffPlaneWaveSupported_apply, smul_eq_mul, hp]
    ring

theorem iteratedFDeriv_cutoffAngularFourier {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (n : ℕ) :
    iteratedFDeriv ℝ n (fun x => χ x * Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ x) =
      fun x => ∫ ξ, φ ξ •
        iteratedFDeriv ℝ n (cutoffPlaneWaveSupported χ ξ : EuclideanSpace ℝ (Fin d) → ℂ) x := by
  have hs (ξ : EuclideanSpace ℝ (Fin d)) :
      ContDiff ℝ ∞ (fun x => cutoffFourierIntegrand χ φ x ξ) := by
    change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => φ ξ * cutoffPlaneWaveSupported χ ξ x)
    exact contDiff_const.mul (cutoffPlaneWaveSupported χ ξ).contDiff
  have h := ParameterIntegral.iteratedFDeriv_integral hs
    (cutoffFourierIntegrand_measurable χ φ) (cutoffFourierIntegrand_domination χ φ) n
  simpa only [integral_cutoffFourierIntegrand, iteratedFDeriv_cutoffFourierIntegrand] using h

/-- In the Banach space `CompactJet (cutoffSupport χ) N`, the jet of
`χ · \hat{φ}` equals the Bochner integral `∫ ξ, φ(ξ) • jet(χ · e^{-i ⟨·, ξ⟩})`. -/
theorem compactJet_cutoffAngularFourier_eq_integral {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (N : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    compactJetCLM (cutoffSupport χ) N
        (cutoffToSupportedCLM χ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ)) =
      ∫ ξ, φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ) := by
  letI : NormedAddCommGroup (CompactJet (cutoffSupport χ) N) := inferInstance
  letI : NormedSpace ℂ (CompactJet (cutoffSupport χ) N) := inferInstance
  letI : NormedSpace ℝ (CompactJet (cutoffSupport χ) N) := inferInstance
  have hint := integrable_cutoffPlaneWave_compactJet χ N φ
  funext i
  apply ContinuousMap.ext
  intro x
  let ev : CompactJet (cutoffSupport χ) N →L[ℝ]
      (EuclideanSpace ℝ (Fin d) [×i.val]→L[ℝ] ℂ) :=
    (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.proj (R := ℝ) i)
  have hev : ev (∫ ξ, φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) =
      ∫ ξ, ev (φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) :=
    (ev.integral_comp_comm hint).symm
  change compactJetCLM (cutoffSupport χ) N
      (cutoffToSupportedCLM χ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ)) i x =
    ev (∫ ξ, φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ))
  rw [hev, compactJetCLM_apply]
  have hfun : (cutoffToSupportedCLM χ
        (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ) :
      EuclideanSpace ℝ (Fin d) → ℂ) =
      fun z => χ z * Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ z := by
    funext z
    exact cutoffSchwartzCLM_apply χ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ) z
  rw [hfun, iteratedFDeriv_cutoffAngularFourier χ φ i.val]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change φ ξ • iteratedFDeriv ℝ i.val
        (cutoffPlaneWaveSupported χ ξ : EuclideanSpace ℝ (Fin d) → ℂ) x =
      (φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) i x
    rw [Pi.smul_apply, ContinuousMap.smul_apply, compactJetCLM_apply]

/-- Paley–Wiener–Schwartz Fourier representation for every compact cutoff of
an arbitrary distribution `T ∈ 𝓓'(Ω)`: the distributional angular Fourier
transform of `cutoffTempered χ T` is integration against the smooth function
`cutoffFourierValue χ T`. -/
theorem angularFourierDistribution_cutoffTempered {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) (cutoffTempered χ T) φ =
      ∫ ξ, φ ξ * cutoffFourierValue χ T ξ := by
  obtain ⟨N, L, hL⟩ := exists_fixedSupport_compactJet_factorization T
    (cutoffSupport χ) χ.tsupport_subset
  letI : NormedAddCommGroup (CompactJet (cutoffSupport χ) N) := inferInstance
  letI : NormedSpace ℂ (CompactJet (cutoffSupport χ) N) := inferInstance
  letI : NormedSpace ℝ (CompactJet (cutoffSupport χ) N) := inferInstance
  rw [Fourier.angularFourierDistribution_apply, cutoffTempered_apply]
  change T (TestFunction.ofSupportedIn χ.tsupport_subset
    (cutoffToSupportedCLM χ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ))) = _
  rw [hL, compactJet_cutoffAngularFourier_eq_integral χ N φ]
  have hint := integrable_cutoffPlaneWave_compactJet χ N φ
  have hcomm := (L.restrictScalars ℝ).integral_comp_comm hint
  change (L.restrictScalars ℝ)
    (∫ ξ, φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) = _
  rw [← hcomm]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    change L (φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) =
      φ ξ * cutoffFourierValue χ T ξ
    rw [map_smul, smul_eq_mul, cutoffFourierValue, hL]

/-! ### Products of compact cutoffs and exact Fourier convolution -/

/-- Pointwise product of a global compactly supported test function `ϕ ∈ 𝓓(ℝ^d)`
with a test function `χ ∈ 𝓓(Ω)`, staying supported inside `tsupport χ ⊆ Ω`. -/
def mulTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) (χ : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  TestFunction.ofSupportedIn (K := cutoffSupport χ) χ.tsupport_subset
    ⟨fun x => ϕ x * χ x, ϕ.contDiff.mul χ.contDiff, fun x hx => by
      change ϕ x * χ x = 0
      rw [image_eq_zero_of_notMem_tsupport (f := χ) hx, mul_zero]⟩

@[simp]
theorem mulTest_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) (χ : 𝓓(Ω, ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    mulTest ϕ χ x = ϕ x * χ x := rfl

theorem cutoffTempered_mulTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) (χ : 𝓓(Ω, ℂ))
    (T : ComplexDistribution Ω) :
    cutoffTempered (mulTest ϕ χ) T =
      TemperedDistribution.smulLeftCLM ℂ (ϕ : EuclideanSpace ℝ (Fin d) → ℂ) (cutoffTempered χ T) := by
  ext φ
  rw [cutoffTempered_apply, TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_apply]
  congr 1
  ext x
  have hϕ : Function.HasTemperateGrowth (ϕ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    (toSchwartz ϕ).hasTemperateGrowth
  simp only [cutoffToTestCLM_apply, mulTest_apply]
  rw [SchwartzMap.smulLeftCLM_apply_apply hϕ]
  simp only [smul_eq_mul]
  ring

/-- Shifted-reflected Schwartz map `η ↦ ψ (ξ - η)`. -/
def schwartzSubLeft (ξ : EuclideanSpace ℝ (Fin d))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
    (WeightedMeasure.translateSchwartzTest ψ ξ)

@[simp]
theorem schwartzSubLeft_apply (ξ : EuclideanSpace ℝ (Fin d))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    schwartzSubLeft ξ ψ η = ψ (ξ - η) := by
  change ψ (ξ + (-η)) = ψ (ξ - η)
  rw [sub_eq_add_neg]

/-- Forward angular Fourier transform of `η ↦ \hat{φ}(ξ - η)` recovers
`(2π)^d · φ(x) · e^{-i ⟨x, ξ⟩}` by Fourier inversion. -/
theorem angularFourier_schwartzSubLeft_angularFourier
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ x : EuclideanSpace ℝ (Fin d)) :
    Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
        (schwartzSubLeft ξ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ)) x =
      (((2 * Real.pi) ^ d : ℝ) : ℂ) *
        (φ x * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ))) := by
  rw [Fourier.angularFourier_apply_eq_integral]
  simp_rw [schwartzSubLeft_apply]
  have hsub :
      (∫ η : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ η x : ℂ)) *
            Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ (ξ - η)) =
        ∫ θ : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (inner ℝ (ξ - θ) x : ℂ)) *
            Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ θ := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun θ : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ (ξ - θ) x : ℂ)) *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ θ) ξ
    simpa only [sub_sub_cancel] using h
  rw [hsub]
  have hfactor :
      (fun θ : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ (ξ - θ) x : ℂ)) *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ θ) =
      fun θ : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) *
          (Complex.exp (Complex.I * (inner ℝ θ x : ℂ)) *
            Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ θ) := by
    funext θ
    rw [inner_sub_left, Complex.ofReal_sub, real_inner_comm x ξ,
      show -Complex.I * ((inner ℝ x ξ : ℂ) - (inner ℝ θ x : ℂ)) =
        -Complex.I * (inner ℝ x ξ : ℂ) + Complex.I * (inner ℝ θ x : ℂ) by ring,
      Complex.exp_add, mul_assoc]
  rw [hfactor, integral_const_mul]
  have hinv := congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) => f x)
    ((Fourier.angularFourier (EuclideanSpace ℝ (Fin d))).symm_apply_apply φ)
  dsimp only at hinv
  rw [Fourier.angularFourier_symm_apply_eq_integral, finrank_euclideanSpace_fin,
    Complex.real_smul] at hinv
  have hint :
      (∫ θ : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (inner ℝ θ x : ℂ)) *
            Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ θ) =
        (((2 * Real.pi) ^ d : ℝ) : ℂ) * φ x := by
    calc
      (∫ θ : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (inner ℝ θ x : ℂ)) *
            Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ θ)
          = (((2 * Real.pi) ^ d : ℝ) : ℂ) *
              (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
                ∫ θ : EuclideanSpace ℝ (Fin d),
                  Complex.exp (Complex.I * (inner ℝ θ x : ℂ)) *
                    Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ θ) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
              Complex.ofReal_one, one_mul]
      _ = (((2 * Real.pi) ^ d : ℝ) : ℂ) * φ x := by rw [hinv]
  rw [hint]
  ring

/-- Exact pointwise Fourier convolution formula for a product of compact cutoffs
of any distribution `T ∈ 𝓓'(Ω)`:
`F(ϕ χ T)(ξ) = (2π)^{-d} ∫ \hat{ϕ}(ξ - η) F(χ T)(η) dη`. -/
theorem cutoffFourierValue_mulTest {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) (χ : 𝓓(Ω, ℂ))
    (T : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue (mulTest ϕ χ) T ξ =
      (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
        ∫ η, Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕ) (ξ - η) *
          cutoffFourierValue χ T η := by
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  let ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    c • schwartzSubLeft ξ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕ))
  have htest :
      cutoffToTestCLM χ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ) =
        TestFunction.ofSupportedIn (mulTest ϕ χ).tsupport_subset
          (cutoffPlaneWaveSupported (mulTest ϕ χ) ξ) := by
    ext x
    rw [cutoffToTestCLM_apply]
    change χ x * Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ x =
      (cutoffPlaneWaveSupported (mulTest ϕ χ) ξ) x
    rw [cutoffPlaneWaveSupported_apply, mulTest_apply]
    have hpw : Fourier.planeWave (-ξ) x =
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) := by
      unfold Fourier.planeWave
      rw [inner_neg_right, Complex.ofReal_neg]
      congr 1
      ring
    rw [hpw]
    rw [show Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) ψ =
        c • Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
          (schwartzSubLeft ξ (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕ))) from
      map_smul _ _ _]
    rw [SchwartzMap.smul_apply, smul_eq_mul,
      angularFourier_schwartzSubLeft_angularFourier (toSchwartz ϕ) ξ x]
    have hinv : c * (((2 * Real.pi) ^ d : ℝ) : ℂ) = 1 := by
      dsimp only [c]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
    calc
      χ x * (c * ((((2 * Real.pi) ^ d : ℝ) : ℂ) *
          (toSchwartz ϕ x * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)))))
          = χ x * ((c * (((2 * Real.pi) ^ d : ℝ) : ℂ)) *
              (ϕ x * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)))) := by
            simp only [toSchwartz_apply]; ring
      _ = (ϕ x * χ x) * Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) := by
            rw [hinv, one_mul]; ring
  have hrep := angularFourierDistribution_cutoffTempered χ T ψ
  rw [Fourier.angularFourierDistribution_apply, cutoffTempered_apply, htest] at hrep
  change cutoffFourierValue (mulTest ϕ χ) T ξ = ∫ η, ψ η * cutoffFourierValue χ T η at hrep
  rw [hrep]
  have hintegrand :
      (fun η => ψ η * cutoffFourierValue χ T η) =
        fun η => c * (Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz ϕ) (ξ - η) *
          cutoffFourierValue χ T η) := by
    funext η
    simp only [ψ, SchwartzMap.smul_apply, smul_eq_mul, schwartzSubLeft_apply, mul_assoc]
  rw [hintegrand, integral_const_mul]

/-! ### Linearity of `cutoffFourierValue` -/

theorem cutoffFourierValue_add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (T₁ T₂ : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ (T₁ + T₂) ξ =
      cutoffFourierValue χ T₁ ξ + cutoffFourierValue χ T₂ ξ := rfl

theorem cutoffFourierValue_sub {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (T₁ T₂ : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ (T₁ - T₂) ξ =
      cutoffFourierValue χ T₁ ξ - cutoffFourierValue χ T₂ ξ := rfl

theorem cutoffFourierValue_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (c : ℂ) (T : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ (c • T) ξ = c * cutoffFourierValue χ T ξ := rfl

theorem cutoffFourierValue_neg {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ (-T) ξ = -cutoffFourierValue χ T ξ := rfl

theorem cutoffFourierValue_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue χ 0 ξ = 0 := rfl

theorem cutoffFourierValue_add_cutoff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ₁ χ₂ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue (χ₁ + χ₂) T ξ =
      cutoffFourierValue χ₁ T ξ + cutoffFourierValue χ₂ T ξ := by
  have heq :
      TestFunction.ofSupportedIn (χ₁ + χ₂).tsupport_subset
          (cutoffPlaneWaveSupported (χ₁ + χ₂) ξ) =
        TestFunction.ofSupportedIn χ₁.tsupport_subset (cutoffPlaneWaveSupported χ₁ ξ) +
          TestFunction.ofSupportedIn χ₂.tsupport_subset (cutoffPlaneWaveSupported χ₂ ξ) := by
    ext x
    change (cutoffPlaneWaveSupported (χ₁ + χ₂) ξ) x =
      (cutoffPlaneWaveSupported χ₁ ξ) x + (cutoffPlaneWaveSupported χ₂ ξ) x
    simp only [cutoffPlaneWaveSupported_apply]
    change (χ₁ x + χ₂ x) * Fourier.planeWave (-ξ) x = _
    ring
  change T (TestFunction.ofSupportedIn (χ₁ + χ₂).tsupport_subset
      (cutoffPlaneWaveSupported (χ₁ + χ₂) ξ)) = _
  rw [heq, map_add]
  rfl

theorem cutoffFourierValue_smul_cutoff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℂ) (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    cutoffFourierValue (c • χ) T ξ = c * cutoffFourierValue χ T ξ := by
  have heq :
      TestFunction.ofSupportedIn (c • χ).tsupport_subset
          (cutoffPlaneWaveSupported (c • χ) ξ) =
        c • TestFunction.ofSupportedIn χ.tsupport_subset (cutoffPlaneWaveSupported χ ξ) := by
    ext x
    change (cutoffPlaneWaveSupported (c • χ) ξ) x = c * (cutoffPlaneWaveSupported χ ξ) x
    simp only [cutoffPlaneWaveSupported_apply]
    change (c * χ x) * Fourier.planeWave (-ξ) x = _
    ring
  change T (TestFunction.ofSupportedIn (c • χ).tsupport_subset
      (cutoffPlaneWaveSupported (c • χ) ξ)) = _
  rw [heq, map_smul, smul_eq_mul]
  rfl

/-! ### Negative-order spectral Barron membership and exact Fourier–Radon equivalence -/

/-- If `|F(χ T)(ξ)| ≤ C ⟨ξ⟩^k`, then `χ T ∈ B^{-M}` for every `M > k + d`. -/
theorem integrable_weight_neg_cutoffFourierValue_of_growth
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω)
    {k : ℝ} {C : ℝ} (hbound : ∀ ξ, ‖cutoffFourierValue χ T ξ‖ ≤ C * weight k ξ)
    {M : ℝ} (hM : k + (d : ℝ) < M) :
    Integrable (fun ξ => (weight (-M) ξ : ℂ) * cutoffFourierValue χ T ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous (fun ξ => (weight (-M) ξ : ℂ) * cutoffFourierValue χ T ξ) :=
    (Complex.continuous_ofReal.comp (continuous_weight (-M))).mul
      (contDiff_cutoffFourierValue χ T).continuous
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => max C 0 * weight (-(M - k)) ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_weight_neg (d := d) (by linarith)).const_mul (max C 0)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  calc
    weight (-M) ξ * ‖cutoffFourierValue χ T ξ‖
        ≤ weight (-M) ξ * (C * weight k ξ) :=
          mul_le_mul_of_nonneg_left (hbound ξ) (weight_nonneg _ _)
    _ ≤ weight (-M) ξ * (max C 0 * weight k ξ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (weight_nonneg _ _))
            (weight_nonneg _ _)
    _ = max C 0 * (weight (-M) ξ * weight k ξ) := by ring
    _ = max C 0 * weight (-(M - k)) ξ := by
          rw [← weight_add]
          congr 2
          ring

/-- Every compact cutoff `χ T` of an arbitrary distribution `T ∈ 𝓓'(Ω)` belongs to
`SpectralBarron (-M)` for some `M ≥ 0`. -/
theorem exists_neg_order_hasFourierDensity_cutoff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) :
    ∃ M : ℝ, 0 ≤ M ∧
      Integrable (fun ξ => (weight (-M) ξ : ℂ) * cutoffFourierValue χ T ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      HasFourierDensity (-M) (cutoffTempered χ T) := by
  obtain ⟨N, C, _, hbound⟩ := exists_cutoffFourier_growth χ T
  let M : ℝ := (N : ℝ) + (d : ℝ) + 1
  have hM0 : 0 ≤ M := by positivity
  have hint := integrable_weight_neg_cutoffFourierValue_of_growth χ T hbound (M := M) (by
    dsimp only [M]; linarith)
  refine ⟨M, hM0, hint, cutoffFourierValue χ T, (contDiff_cutoffFourierValue χ T).continuous.measurable,
    hint, angularFourierDistribution_cutoffTempered χ T⟩

/-- For any distribution `T ∈ 𝓓'(Ω)`, compact cutoff `χ ∈ 𝓓(Ω)`, and any real order `s`,
if `u ∈ R̂^s(ℝ^d)` represents `cutoffTempered χ T`, then `cutoffFourierValue χ T` is
weighted-`L¹` integrable at order `s`, `cutoffTempered χ T` lies in `B^s(ℝ^d)`, and
`‖u‖ = ∫ ⟨ξ⟩^s |F(χ T)(ξ)| dξ`. -/
theorem integrable_weight_cutoffFourierValue_of_fourierRadon
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω)
    {s : ℝ} (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (hu : u.toDistribution = cutoffTempered χ T) :
    Integrable (fun ξ => (weight s ξ : ℂ) * cutoffFourierValue χ T ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨M, _, hMint, _⟩ := exists_neg_order_hasFourierDensity_cutoff χ T
  let μc : WeightedMeasure (-M) (EuclideanSpace ℝ (Fin d)) :=
    WeightedMeasure.ofWeightedDensity volume (-M) (cutoffFourierValue χ T) hMint
  have hdist :
      WeightedMeasure.toTemperedDistribution (FourierRadon.fourierMeasure u) =
        WeightedMeasure.toTemperedDistribution μc := by
    ext φ
    rw [← FourierRadon.fourierMeasure_spec, hu, angularFourierDistribution_cutoffTempered χ T φ,
      WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply]
  have hval : (FourierRadon.fourierMeasure u).1 = μc.1 :=
    (WeightedMeasure.toTemperedDistribution_eq_iff_val_eq _ _).mp hdist
  have hvar :
      (FourierRadon.fourierMeasure u).1.variation =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
          (fun ξ => ENNReal.ofReal ‖cutoffFourierValue χ T ξ‖) := by
    rw [hval]
    exact WeightedMeasure.variation_ofWeightedDensity volume (-M) (cutoffFourierValue χ T) hMint
  have hmom :
      (∫⁻ ξ, ENNReal.ofReal (weight s ξ) ∂(FourierRadon.fourierMeasure u).1.variation) < ⊤ :=
    (FourierRadon.fourierMeasure u).2
  rw [hvar, MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀
    ((contDiff_cutoffFourierValue χ T).continuous.norm.measurable.ennreal_ofReal.aemeasurable)
    (measurable_ennreal_weight s).aemeasurable] at hmom
  have hcont : Continuous (fun ξ => (weight s ξ : ℂ) * cutoffFourierValue χ T ξ) :=
    (Complex.continuous_ofReal.comp (continuous_weight s)).mul
      (contDiff_cutoffFourierValue χ T).continuous
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq ?_) hmom
  apply lintegral_congr
  intro ξ
  rw [← ofReal_norm_eq_enorm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (weight_nonneg s ξ),
    ENNReal.ofReal_mul (weight_nonneg s ξ), mul_comm]
  rfl

/-- For a compact cutoff `χ T`, membership in `R̂^s(ℝ^d)`, membership in `B^s(ℝ^d)`, and
weighted `L¹` integrability of `cutoffFourierValue χ T` are all equivalent. -/
theorem exists_fourierRadon_cutoffTempered_iff
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) (s : ℝ) :
    (∃ u : FourierRadon s (EuclideanSpace ℝ (Fin d)), u.toDistribution = cutoffTempered χ T) ↔
      Integrable (fun ξ => (weight s ξ : ℂ) * cutoffFourierValue χ T ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  constructor
  · rintro ⟨u, hu⟩
    exact integrable_weight_cutoffFourierValue_of_fourierRadon χ T u hu
  · intro hint
    have hdens : HasFourierDensity s (cutoffTempered χ T) :=
      ⟨cutoffFourierValue χ T, (contDiff_cutoffFourierValue χ T).continuous.measurable, hint,
        angularFourierDistribution_cutoffTempered χ T⟩
    exact ⟨fourierRadonOfDensity (cutoffTempered χ T) hdens, rfl⟩

theorem hasFourierDensity_cutoffTempered_iff
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) (s : ℝ) :
    HasFourierDensity s (cutoffTempered χ T) ↔
      Integrable (fun ξ => (weight s ξ : ℂ) * cutoffFourierValue χ T ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  constructor
  · intro hdens
    exact integrable_weight_cutoffFourierValue_of_fourierRadon χ T
      (fourierRadonOfDensity (cutoffTempered χ T) hdens) rfl
  · intro hint
    exact ⟨cutoffFourierValue χ T, (contDiff_cutoffFourierValue χ T).continuous.measurable, hint,
      angularFourierDistribution_cutoffTempered χ T⟩

/-- Exact norm identity for any `R̂^s` element representing a compact cutoff `χ T`. -/
theorem norm_fourierRadon_cutoffTempered
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω)
    {s : ℝ} (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (hu : u.toDistribution = cutoffTempered χ T) :
    ‖u‖ = ∫ ξ, weight s ξ * ‖cutoffFourierValue χ T ξ‖ := by
  have hint := integrable_weight_cutoffFourierValue_of_fourierRadon χ T u hu
  exact FourierRadon.norm_eq_integral_density u (cutoffFourierValue χ T) hint
    (fun φ => by rw [hu]; exact angularFourierDistribution_cutoffTempered χ T φ)

end Barron.TestFunctionSchwartz

end
