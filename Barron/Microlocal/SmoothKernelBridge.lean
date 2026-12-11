module

public import Barron.Microlocal.EllipticFiniteSeminorm

/-!
# Smooth-kernel bridge between `IsCompactSmoothingOp` / `ProperPDO` and `IsSmoothKernelOp`

This module connects the behavioral smoothing-remainder interface of `ProperPDO`
(`IsCompactSmoothingOp`, used in `ProperPDO.local_rep` and `ProperPDO.off_diag` across
Theorems A.11–A.16) to the explicit smooth-kernel interface (`IsSmoothKernelOp`) used in
the finite-seminorm quantitative estimates of Theorem A.14:

- `exists_isSmoothKernelOp_of_isCompactSmoothingOp`: given any `IsCompactSmoothingOp K_out S`
  and any smooth compactly supported input cutoff `η ∈ 𝓓(⊤, ℂ)`, the input-localized operator
  `S_η(w) := S(η w)` is represented on **all** of `𝓢'(ℝ^d)` by a smooth compactly supported
  integral kernel `K_loc ∈ C_c^∞(K_out × tsupport η)`, defined explicitly by
  `K_loc(x, y) := η(y) (S δ_y)(x)`.
- `ProperPDO.exists_local_rep_smoothKernel` and `ProperPDO.exists_off_diag_smoothKernel`:
  every `A : ProperPDO X m` admits an explicit `IsSmoothKernelOp` witness for its localized
  remainder `A.local_rep` and off-diagonal remainder `A.off_diag`, with no extra hypothesis on `A`.
- `theorem_A_14_canonical`: upgrades the public Theorem A.14 endpoint so the fixed compact
  kernel support `K_ker₂` is produced internally from the input cutoffs, `A` itself (and every
  `A' : ProperPDO X m`) automatically admits a smooth-kernel witness in `C_c^∞(K_sym × K_ker₂)`,
  and the uniform finite-seminorm constant `C > 0` (quantified before `∀ A'`) directly bounds
  both `(A.10)` and `(A.11)`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry Barron.Symbol Barron.Operator
  Barron.Differential Barron.Fourier Barron.FourierRadon

variable {d : ℕ}

/-! ### Part 1: Elementary complex exponential Taylor bounds -/

private theorem norm_le_weight_one (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖ξ‖ ≤ weight 1 ξ := by
  simp only [weight, Real.rpow_one]
  exact norm_le_bracket ξ

private theorem norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa only [mul_one] using h1.const_mul Complex.I
    simpa only [mul_comm] using hlin.cexp
  have hint : IntervalIntegrable
      (fun r : ℝ => Complex.I * Complex.exp (Complex.I * (r : ℂ))) volume 0 t :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (f := fun r : ℝ => Complex.I * Complex.exp (Complex.I * (r : ℂ)))
    (a := 0) (b := t) (fun s _ => by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I])
  simpa only [sub_zero, one_mul] using hbd

private theorem norm_exp_I_mul_sub_one_sub_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)) - 1 - Complex.I * (r : ℂ))
        (Complex.I * (Complex.exp (Complex.I * (s : ℂ)) - 1)) s := by
    intro s _
    have hlin : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa only [mul_one] using h1.const_mul Complex.I
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (Complex.I * (r : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := by
      simpa only [mul_comm] using hlin.cexp
    have hsub := (hexp.sub_const 1).sub hlin
    convert hsub using 1
    ring
  have hint : IntervalIntegrable
      (fun r : ℝ => Complex.I * (Complex.exp (Complex.I * (r : ℂ)) - 1)) volume 0 t :=
    (continuous_const.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  by_cases ht : 0 ≤ t
  · have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht
      (f := fun r : ℝ => Complex.I * (Complex.exp (Complex.I * (r : ℂ)) - 1))
    have h2 : (∫ r in (0 : ℝ)..t, ‖Complex.I * (Complex.exp (Complex.I * (r : ℂ)) - 1)‖) ≤
        ∫ r in (0 : ℝ)..t, r := by
      refine intervalIntegral.integral_mono_on ht hint.norm
        (continuous_id.intervalIntegrable 0 t) fun s hs => ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_exp_I_mul_sub_one_le s).trans (by rw [abs_of_nonneg hs.1])
    have h3 : ∫ r in (0 : ℝ)..t, r = t ^ 2 / 2 := by
      have hsq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
        (f := fun r : ℝ => r ^ 2 / 2) (f' := fun r => r)
        (fun s _ => by
          have h := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
          convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 t)
      rw [hsq]; ring
    exact h1.trans (h2.trans h3.le)
  · push_neg at ht
    rw [intervalIntegral.integral_symm, norm_neg]
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.le
      (f := fun r : ℝ => Complex.I * (Complex.exp (Complex.I * (r : ℂ)) - 1))
    have h2 : (∫ r in t..(0 : ℝ), ‖Complex.I * (Complex.exp (Complex.I * (r : ℂ)) - 1)‖) ≤
        ∫ r in t..(0 : ℝ), (-r) := by
      refine intervalIntegral.integral_mono_on ht.le hint.symm.norm
        (continuous_neg.intervalIntegrable t 0) fun s hs => ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact (norm_exp_I_mul_sub_one_le s).trans (by rw [abs_of_nonpos hs.2])
    have h3 : ∫ r in t..(0 : ℝ), (-r) = t ^ 2 / 2 := by
      have hsq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := (0 : ℝ))
        (f := fun r : ℝ => -(r ^ 2 / 2)) (f' := fun r => -r)
        (fun s _ => by
          have h := ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).neg
          convert h using 1; ring)
        (continuous_neg.intervalIntegrable t 0)
      rw [hsq]; ring
    exact h1.trans (h2.trans h3.le)

private theorem hasFDerivAt_of_quadratic_remainder
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} {K : ℝ}
    (hK : ∀ h : E, ‖f (x + h) - f x - L h‖ ≤ K * ‖h‖ ^ 2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let δ : ℝ := c / (max K 0 + 1)
  have hδ : 0 < δ := div_pos hc (by linarith [le_max_right K 0])
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have h1 : ‖f (x + h) - f x - L h‖ ≤ (max K 0 + 1) * ‖h‖ * ‖h‖ := by
    have hK' : K ≤ max K 0 + 1 := by linarith [le_max_left K 0]
    have hle := hK h
    calc
      ‖f (x + h) - f x - L h‖ ≤ K * ‖h‖ ^ 2 := hle
      _ ≤ (max K 0 + 1) * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hK' (sq_nonneg _)
      _ = (max K 0 + 1) * ‖h‖ * ‖h‖ := by ring
  have h2 : (max K 0 + 1) * ‖h‖ ≤ c := by
    have hpos : 0 < max K 0 + 1 := by linarith [le_max_right K 0]
    have hlt := mul_lt_mul_of_pos_left hh hpos
    have heq : (max K 0 + 1) * δ = c := mul_div_cancel₀ c hpos.ne'
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))

private theorem inner_euclidean_eq_sum (x y : EuclideanSpace ℝ (Fin d)) :
    (inner ℝ x y : ℂ) = ∑ j : Fin d, (y j : ℂ) * (x j : ℂ) := by
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  rfl

theorem fourierRadon_toDistribution_add {s : ℝ}
    (u v : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    (u + v).toDistribution = u.toDistribution + v.toDistribution := by
  have h := (FourierRadon.toDistributionCLM s).map_add u v
  simpa only [FourierRadon.toDistributionCLM_apply] using h

theorem fourierRadon_toDistribution_sub {s : ℝ}
    (u v : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    (u - v).toDistribution = u.toDistribution - v.toDistribution := by
  have h := (FourierRadon.toDistributionCLM s).map_sub u v
  simpa only [FourierRadon.toDistributionCLM_apply] using h

theorem fourierRadon_toDistribution_smul {s : ℝ} (z : ℂ)
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    (z • u).toDistribution = z • u.toDistribution := by
  have h := (FourierRadon.toDistributionCLM s).map_smul z u
  simpa only [FourierRadon.toDistributionCLM_apply, RingHom.id_apply] using h

/-! ### Part 2: Smoothness of `y ↦ δ_y` in negative-order `SpectralBarron (-M)` -/

theorem integrable_weight_neg_mul_osc
    {M r C : ℝ} (hrM : r + (d : ℝ) < M)
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ) (y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ => (weight (-M) ξ : ℂ) * (P ξ * Fourier.planeWave (-y) ξ)) volume := by
  have hint : Integrable (fun ξ => C * weight (-(M - r)) ξ) volume :=
    (integrable_weight_neg (d := d) (by linarith)).const_mul C
  refine hint.mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact ((Complex.continuous_ofReal.comp (continuous_weight (-M))).measurable.mul
      (hPm.mul (Fourier.continuous_planeWave (-y)).measurable)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _),
      Fourier.norm_planeWave, mul_one]
    calc
      weight (-M) ξ * ‖P ξ‖ ≤ weight (-M) ξ * (C * weight r ξ) :=
        mul_le_mul_of_nonneg_left (hPbd ξ) (weight_nonneg _ _)
      _ = C * (weight (-M) ξ * weight r ξ) := by ring
      _ = C * weight (-(M - r)) ξ := by rw [← weight_add]; congr 2; ring

private theorem integrable_schwartz_mul_osc
    {r C : ℝ}
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ)
    (y : EuclideanSpace ℝ (Fin d)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun ξ => φ ξ * (P ξ * Fourier.planeWave (-y) ξ)) volume := by
  have hφ : Integrable (fun ξ => weight r ξ * ‖φ ξ‖) volume := by
    have h1 : Integrable (fun ξ => (weight r ξ : ℂ) * φ ξ) volume :=
      ((weightSchwartzCLM r φ).integrable (μ := volume)).congr
        (ae_of_all _ fun ξ => weightSchwartzCLM_apply r φ ξ)
    exact WeightedMeasure.integrable_weight_mul_norm volume r _ h1
  refine (hφ.const_mul C).mono' ?_ (ae_of_all _ fun ξ => ?_)
  · exact (φ.continuous.measurable.mul
      (hPm.mul (Fourier.continuous_planeWave (-y)).measurable)).aestronglyMeasurable
  · rw [norm_mul, norm_mul, Fourier.norm_planeWave, mul_one]
    calc
      ‖φ ξ‖ * ‖P ξ‖ ≤ ‖φ ξ‖ * (C * weight r ξ) :=
        mul_le_mul_of_nonneg_left (hPbd ξ) (norm_nonneg _)
      _ = C * (weight r ξ * ‖φ ξ‖) := by ring

/-- Construct the `SpectralBarron (-M)` element whose Fourier density is
`ξ ↦ P ξ * planeWave (-y) ξ`, for any polynomially bounded measurable `P`. -/
def spectralBarronOfOscDensity
    {M r C : ℝ} (hrM : r + (d : ℝ) < M)
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ) (y : EuclideanSpace ℝ (Fin d)) :
    SpectralBarron (-M) (EuclideanSpace ℝ (Fin d)) := by
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ => P ξ * Fourier.planeWave (-y) ξ
  have hgm : Measurable g := hPm.mul (Fourier.continuous_planeWave (-y)).measurable
  have hg_int : Integrable (fun ξ => (weight (-M) ξ : ℂ) * g ξ) volume :=
    integrable_weight_neg_mul_osc hrM hPm hPbd y
  let μ : WeightedMeasure (-M) (EuclideanSpace ℝ (Fin d)) :=
    WeightedMeasure.ofWeightedDensity volume (-M) g hg_int
  let u : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) := FourierRadon.ofWeightedMeasure μ
  have hu_dens : HasFourierDensity (-M) u.toDistribution := by
    refine ⟨g, hgm, hg_int, fun φ => ?_⟩
    change Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
      ((Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).symm
        (WeightedMeasure.toTemperedDistribution μ)) φ = _
    rw [(Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).apply_symm_apply]
    exact WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply volume (-M) g hg_int φ
  exact ⟨u, hu_dens⟩

private theorem angularFourierDistribution_spectralBarronOfOscDensity
    {M r C : ℝ} (hrM : r + (d : ℝ) < M)
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ) (y : EuclideanSpace ℝ (Fin d))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
      (spectralBarronOfOscDensity hrM hPm hPbd y).toDistribution φ =
      ∫ ξ, φ ξ * (P ξ * Fourier.planeWave (-y) ξ) := by
  change Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
    ((Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).symm
      (WeightedMeasure.toTemperedDistribution _)) φ = _
  rw [(Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).apply_symm_apply]
  exact WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply volume (-M) _ _ φ

/-- The Dirac delta `δ_y` as an element of `SpectralBarron (-M)` whenever `M > d`. -/
def deltaSpectralBarron {M : ℝ} (hM : (d : ℝ) < M) (y : EuclideanSpace ℝ (Fin d)) :
    SpectralBarron (-M) (EuclideanSpace ℝ (Fin d)) :=
  spectralBarronOfOscDensity (M := M) (r := 0) (C := 1) (P := fun _ => (1 : ℂ)) (by linarith)
    measurable_const (fun ξ => by simp [weight_zero_order]) y

@[simp]
theorem deltaSpectralBarron_toDistribution {M : ℝ} (hM : (d : ℝ) < M)
    (y : EuclideanSpace ℝ (Fin d)) :
    (deltaSpectralBarron hM y).toDistribution = TemperedDistribution.delta y := by
  apply (Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
  ext φ
  rw [deltaSpectralBarron, angularFourierDistribution_spectralBarronOfOscDensity]
  change (∫ ξ, φ ξ * (1 * Fourier.planeWave (-y) ξ)) =
    Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) φ y
  rw [Fourier.angularFourier_apply_eq_integral]
  congr 1; funext ξ
  rw [one_mul, Fourier.planeWave, inner_neg_right, Complex.ofReal_neg]
  ring_nf

private theorem continuous_spectralBarronOfOscDensity
    {M r C : ℝ} (hC : 0 ≤ C) (hrM : r + (d : ℝ) + 1 < M)
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ) :
    Continuous (spectralBarronOfOscDensity (by linarith : r + (d : ℝ) < M) hPm hPbd) := by
  have hint_lip : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      weight (-M) ξ * (C * weight (r + 1) ξ)) volume := by
    have h1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        C * weight (-(M - (r + 1))) ξ) volume :=
      (integrable_weight_neg (d := d) (by linarith)).const_mul C
    exact h1.congr (ae_of_all _ fun ξ => by
      change C * weight (-(M - (r + 1))) ξ = weight (-M) ξ * (C * weight (r + 1) ξ)
      rw [← mul_assoc, mul_comm (weight (-M) ξ) C, mul_assoc, ← weight_add]; congr 2; ring)
  let K_lip : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), weight (-M) ξ * (C * weight (r + 1) ξ)
  have hK_nn : 0 ≤ K_lip := integral_nonneg fun ξ =>
    mul_nonneg (weight_nonneg _ _) (mul_nonneg hC (weight_nonneg _ _))
  have hrM0 : r + (d : ℝ) < M := by linarith
  have hlip : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d),
      ‖spectralBarronOfOscDensity hrM0 hPm hPbd y₁ -
        spectralBarronOfOscDensity hrM0 hPm hPbd y₂‖ ≤ K_lip * ‖y₁ - y₂‖ := by
    intro y₁ y₂
    let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
      P ξ * Fourier.planeWave (-y₁) ξ - P ξ * Fourier.planeWave (-y₂) ξ
    have hg_int : Integrable (fun ξ => (weight (-M) ξ : ℂ) * g ξ) volume := by
      have h1 := integrable_weight_neg_mul_osc hrM0 hPm hPbd y₁
      have h2 := integrable_weight_neg_mul_osc hrM0 hPm hPbd y₂
      exact (h1.sub h2).congr (ae_of_all _ fun ξ => by
        change (weight (-M) ξ : ℂ) * (P ξ * Fourier.planeWave (-y₁) ξ) -
          (weight (-M) ξ : ℂ) * (P ξ * Fourier.planeWave (-y₂) ξ) = (weight (-M) ξ : ℂ) * g ξ
        dsimp only [g]; ring)
    have hT : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
          (spectralBarronOfOscDensity hrM0 hPm hPbd y₁ -
            spectralBarronOfOscDensity hrM0 hPm hPbd y₂).toDistribution φ =
          ∫ ξ, φ ξ * g ξ := by
      intro φ
      have hsub_dist : (spectralBarronOfOscDensity hrM0 hPm hPbd y₁ -
          spectralBarronOfOscDensity hrM0 hPm hPbd y₂).toDistribution =
          (spectralBarronOfOscDensity hrM0 hPm hPbd y₁).toDistribution -
          (spectralBarronOfOscDensity hrM0 hPm hPbd y₂).toDistribution :=
        fourierRadon_toDistribution_sub _ _
      rw [hsub_dist, map_sub, ContinuousLinearMap.sub_apply,
        angularFourierDistribution_spectralBarronOfOscDensity,
        angularFourierDistribution_spectralBarronOfOscDensity,
        ← integral_sub (integrable_schwartz_mul_osc hPm hPbd y₁ φ)
          (integrable_schwartz_mul_osc hPm hPbd y₂ φ)]
      congr 1; funext ξ; dsimp only [g]; ring
    rw [SpectralBarron.norm_eq_integral_density _ g hg_int hT]
    have hdom : ∀ ξ, weight (-M) ξ * ‖g ξ‖ ≤
        (weight (-M) ξ * (C * weight (r + 1) ξ)) * ‖y₁ - y₂‖ := by
      intro ξ
      have hpw : Fourier.planeWave (-y₁) ξ - Fourier.planeWave (-y₂) ξ =
          Fourier.planeWave (-y₂) ξ *
            (Complex.exp (Complex.I * (-(inner ℝ ξ (y₁ - y₂)) : ℝ)) - 1) := by
        simp only [Fourier.planeWave, mul_sub, mul_one, ← Complex.exp_add]
        congr 1
        rw [inner_sub_right, inner_neg_right, inner_neg_right]
        push_cast; ring_nf
      have hng : ‖g ξ‖ ≤ C * weight (r + 1) ξ * ‖y₁ - y₂‖ := by
        have hfac : g ξ = P ξ * (Fourier.planeWave (-y₁) ξ - Fourier.planeWave (-y₂) ξ) := by
          dsimp only [g]; ring
        rw [hfac, hpw, norm_mul, norm_mul, Fourier.norm_planeWave, one_mul]
        have hexp := norm_exp_I_mul_sub_one_le (-(inner ℝ ξ (y₁ - y₂)))
        rw [abs_neg] at hexp
        have hcs : |inner ℝ ξ (y₁ - y₂)| ≤ ‖ξ‖ * ‖y₁ - y₂‖ := abs_real_inner_le_norm _ _
        have hw1 : ‖ξ‖ ≤ weight 1 ξ := norm_le_weight_one ξ
        calc
          ‖P ξ‖ * ‖Complex.exp (Complex.I * ((-(inner ℝ ξ (y₁ - y₂)) : ℝ) : ℂ)) - 1‖
              ≤ (C * weight r ξ) * (weight 1 ξ * ‖y₁ - y₂‖) :=
                mul_le_mul (hPbd ξ) (hexp.trans (hcs.trans
                  (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _))))
                  (norm_nonneg _) (mul_nonneg hC (weight_nonneg _ _))
          _ = C * (weight r ξ * weight 1 ξ) * ‖y₁ - y₂‖ := by ring
          _ = C * weight (r + 1) ξ * ‖y₁ - y₂‖ := by rw [← weight_add]
      calc
        weight (-M) ξ * ‖g ξ‖ ≤ weight (-M) ξ * (C * weight (r + 1) ξ * ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left hng (weight_nonneg _ _)
        _ = (weight (-M) ξ * (C * weight (r + 1) ξ)) * ‖y₁ - y₂‖ := by ring
    have hgnorm_int : Integrable (fun ξ => weight (-M) ξ * ‖g ξ‖) volume :=
      WeightedMeasure.integrable_weight_mul_norm volume (-M) g hg_int
    calc
      ∫ ξ, weight (-M) ξ * ‖g ξ‖ ≤ ∫ ξ, (weight (-M) ξ * (C * weight (r + 1) ξ)) * ‖y₁ - y₂‖ :=
        integral_mono hgnorm_int (hint_lip.mul_const _) hdom
      _ = K_lip * ‖y₁ - y₂‖ := integral_mul_const _ _
  exact (LipschitzWith.of_dist_le_mul fun y₁ y₂ => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (hlip y₁ y₂).trans (by rw [Real.coe_toNNReal _ hK_nn])).continuous

private theorem hasFDerivAt_spectralBarronOfOscDensity
    {M r C : ℝ} (hC : 0 ≤ C) (hrM : r + (d : ℝ) + 2 < M)
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (spectralBarronOfOscDensity (by linarith : r + (d : ℝ) < M) hPm hPbd)
      (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (spectralBarronOfOscDensity (M := M) (r := r + 1) (C := C)
          (P := fun ξ => (-Complex.I * (ξ j : ℂ)) * P ξ) (by linarith)
          ((measurable_const.mul (Complex.continuous_ofReal.comp
            (EuclideanSpace.proj j).continuous).measurable).mul hPm)
          (fun ξ => by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have hj : |ξ j| ≤ weight 1 ξ :=
              (PiLp.norm_apply_le ξ j).trans (norm_le_weight_one ξ)
            calc
              |ξ j| * ‖P ξ‖ ≤ weight 1 ξ * (C * weight r ξ) :=
                mul_le_mul hj (hPbd ξ) (norm_nonneg _) (weight_nonneg _ _)
              _ = C * (weight r ξ * weight 1 ξ) := by ring
              _ = C * weight (r + 1) ξ := by rw [← weight_add]) y)) y := by
  have hrM0 : r + (d : ℝ) < M := by linarith
  let F : EuclideanSpace ℝ (Fin d) → SpectralBarron (-M) (EuclideanSpace ℝ (Fin d)) :=
    spectralBarronOfOscDensity hrM0 hPm hPbd
  let Pj : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun j ξ => (-Complex.I * (ξ j : ℂ)) * P ξ
  have hPj_m : ∀ j, Measurable (Pj j) := fun j =>
    (measurable_const.mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj j).continuous).measurable).mul hPm
  have hPj_bd : ∀ j ξ, ‖Pj j ξ‖ ≤ C * weight (r + 1) ξ := by
    intro j ξ
    dsimp only [Pj]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hj : |ξ j| ≤ weight 1 ξ :=
      (PiLp.norm_apply_le ξ j).trans (norm_le_weight_one ξ)
    calc
      |ξ j| * ‖P ξ‖ ≤ weight 1 ξ * (C * weight r ξ) :=
        mul_le_mul hj (hPbd ξ) (norm_nonneg _) (weight_nonneg _ _)
      _ = C * (weight r ξ * weight 1 ξ) := by ring
      _ = C * weight (r + 1) ξ := by rw [← weight_add]
  let Fj : Fin d → EuclideanSpace ℝ (Fin d) → SpectralBarron (-M) (EuclideanSpace ℝ (Fin d)) :=
    fun j => spectralBarronOfOscDensity (by linarith) (hPj_m j) (hPj_bd j)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] SpectralBarron (-M) (EuclideanSpace ℝ (Fin d)) :=
    ∑ j : Fin d, (EuclideanSpace.proj j).smulRight (Fj j y)
  have hint_quad : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      weight (-M) ξ * ((C / 2) * weight (r + 2) ξ)) volume := by
    have h1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (C / 2) * weight (-(M - (r + 2))) ξ) volume :=
      (integrable_weight_neg (d := d) (by linarith)).const_mul (C / 2)
    exact h1.congr (ae_of_all _ fun ξ => by
      change (C / 2) * weight (-(M - (r + 2))) ξ =
        weight (-M) ξ * ((C / 2) * weight (r + 2) ξ)
      rw [← mul_assoc, mul_comm (weight (-M) ξ) (C / 2), mul_assoc, ← weight_add]
      congr 2; ring)
  let K_q : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), weight (-M) ξ * ((C / 2) * weight (r + 2) ξ)
  refine hasFDerivAt_of_quadratic_remainder (K := K_q) fun h => ?_
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
    P ξ * Fourier.planeWave (-y) ξ *
      (Complex.exp (Complex.I * (-(inner ℝ ξ h) : ℝ)) - 1 -
        Complex.I * ((-(inner ℝ ξ h) : ℝ) : ℂ))
  have hg_eq : ∀ ξ, g ξ =
      P ξ * Fourier.planeWave (-(y + h)) ξ - P ξ * Fourier.planeWave (-y) ξ -
        ∑ j : Fin d, (h j : ℂ) * (Pj j ξ * Fourier.planeWave (-y) ξ) := by
    intro ξ
    have hpw : Fourier.planeWave (-(y + h)) ξ =
        Fourier.planeWave (-y) ξ * Complex.exp (Complex.I * (-(inner ℝ ξ h) : ℝ)) := by
      simp only [Fourier.planeWave, ← Complex.exp_add]
      congr 1
      rw [neg_add, inner_add_right, inner_neg_right, inner_neg_right]
      push_cast; ring
    have hsum : ∑ j : Fin d, (h j : ℂ) * (Pj j ξ * Fourier.planeWave (-y) ξ) =
        P ξ * Fourier.planeWave (-y) ξ * (Complex.I * ((-(inner ℝ ξ h) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_neg, inner_euclidean_eq_sum ξ h, mul_neg, mul_neg,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Pj]; ring
    dsimp only [g]
    rw [hpw, hsum]
    ring
  have hg_int : Integrable (fun ξ => (weight (-M) ξ : ℂ) * g ξ) volume := by
    have h1 := integrable_weight_neg_mul_osc hrM0 hPm hPbd (y + h)
    have h2 := integrable_weight_neg_mul_osc hrM0 hPm hPbd y
    have h3 : Integrable (fun ξ => ∑ j : Fin d,
        (h j : ℂ) * ((weight (-M) ξ : ℂ) * (Pj j ξ * Fourier.planeWave (-y) ξ))) volume :=
      integrable_finset_sum Finset.univ fun j _ =>
        (integrable_weight_neg_mul_osc (by linarith) (hPj_m j) (hPj_bd j) y).const_mul _
    exact ((h1.sub h2).sub h3).congr (ae_of_all _ fun ξ => by
      change (weight (-M) ξ : ℂ) * (P ξ * Fourier.planeWave (-(y + h)) ξ) -
        (weight (-M) ξ : ℂ) * (P ξ * Fourier.planeWave (-y) ξ) -
        ∑ j : Fin d, (h j : ℂ) * ((weight (-M) ξ : ℂ) * (Pj j ξ * Fourier.planeWave (-y) ξ)) =
        (weight (-M) ξ : ℂ) * g ξ
      rw [hg_eq ξ, mul_sub, mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring)
  have hLyh_dist : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d)) (L h).toDistribution φ =
        ∑ j : Fin d, (h j : ℂ) * ∫ ξ, φ ξ * (Pj j ξ * Fourier.planeWave (-y) ξ) := by
    intro φ
    have hLyh : L h = ∑ j : Fin d, ((h j : ℂ) • Fj j y) := by
      simp only [L, ContinuousLinearMap.coe_sum', Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Complex.coe_smul (h j) (Fj j y)).symm
    rw [hLyh]
    have htoDist : (∑ j : Fin d, ((h j : ℂ) • Fj j y)).toDistribution =
        ∑ j : Fin d, (h j : ℂ) • (Fj j y).toDistribution := by
      change ((∑ j : Fin d, ((h j : ℂ) • Fj j y)).1).toDistribution = _
      rw [AddSubmonoidClass.coe_finset_sum, ← FourierRadon.toDistributionCLM_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [FourierRadon.toDistributionCLM_apply]
      exact fourierRadon_toDistribution_smul (h j : ℂ) (Fj j y).1
    rw [htoDist, map_sum, ContinuousLinearMap.coe_sum', Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      angularFourierDistribution_spectralBarronOfOscDensity]
  have hT : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
        (F (y + h) - F y - L h).toDistribution φ = ∫ ξ, φ ξ * g ξ := by
    intro φ
    have hsub_dist : (F (y + h) - F y - L h).toDistribution =
        (F (y + h)).toDistribution - (F y).toDistribution - (L h).toDistribution := by
      change ((F (y + h)).1 - (F y).1 - (L h).1).toDistribution = _
      rw [fourierRadon_toDistribution_sub, fourierRadon_toDistribution_sub]
      rfl
    rw [hsub_dist, map_sub, map_sub, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.sub_apply, angularFourierDistribution_spectralBarronOfOscDensity,
      angularFourierDistribution_spectralBarronOfOscDensity, hLyh_dist]
    have hsum_int : (∑ j : Fin d, (h j : ℂ) * ∫ ξ, φ ξ * (Pj j ξ * Fourier.planeWave (-y) ξ)) =
        ∫ ξ, ∑ j : Fin d, (h j : ℂ) * (φ ξ * (Pj j ξ * Fourier.planeWave (-y) ξ)) := by
      rw [integral_finset_sum Finset.univ fun j _ =>
        (integrable_schwartz_mul_osc (hPj_m j) (hPj_bd j) y φ).const_mul _]
      refine Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    have hsub1 : Integrable (fun ξ => φ ξ * (P ξ * Fourier.planeWave (-(y + h)) ξ) -
        φ ξ * (P ξ * Fourier.planeWave (-y) ξ)) volume :=
      (integrable_schwartz_mul_osc hPm hPbd (y + h) φ).sub
        (integrable_schwartz_mul_osc hPm hPbd y φ)
    have hsum_i : Integrable (fun ξ => ∑ j : Fin d,
        (h j : ℂ) * (φ ξ * (Pj j ξ * Fourier.planeWave (-y) ξ))) volume :=
      integrable_finset_sum Finset.univ fun j _ =>
        (integrable_schwartz_mul_osc (hPj_m j) (hPj_bd j) y φ).const_mul _
    rw [hsum_int, ← integral_sub (integrable_schwartz_mul_osc hPm hPbd (y + h) φ)
        (integrable_schwartz_mul_osc hPm hPbd y φ),
      ← integral_sub hsub1 hsum_i]
    congr 1; funext ξ
    rw [hg_eq ξ, mul_sub, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [SpectralBarron.norm_eq_integral_density _ g hg_int hT]
  have hdom : ∀ ξ, weight (-M) ξ * ‖g ξ‖ ≤
      (weight (-M) ξ * ((C / 2) * weight (r + 2) ξ)) * ‖h‖ ^ 2 := by
    intro ξ
    have hng : ‖g ξ‖ ≤ (C / 2) * weight (r + 2) ξ * ‖h‖ ^ 2 := by
      dsimp only [g]
      rw [norm_mul, norm_mul, Fourier.norm_planeWave, mul_one]
      have hexp := norm_exp_I_mul_sub_one_sub_le (-(inner ℝ ξ h))
      have hcs : (-(inner ℝ ξ h)) ^ 2 ≤ (weight 1 ξ * ‖h‖) ^ 2 := by
        rw [neg_sq]
        have habs : |inner ℝ ξ h| ≤ weight 1 ξ * ‖h‖ :=
          (abs_real_inner_le_norm ξ h).trans
            (mul_le_mul_of_nonneg_right (norm_le_weight_one ξ) (norm_nonneg _))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        simpa only [sq_abs] using hsq
      have hw2 : (weight 1 ξ) ^ 2 = weight 2 ξ := by
        rw [sq, ← weight_add]; norm_num
      have hrem : (-(inner ℝ ξ h)) ^ 2 / 2 ≤ weight 2 ξ * ‖h‖ ^ 2 / 2 := by
        have hle : (weight 1 ξ * ‖h‖) ^ 2 = weight 2 ξ * ‖h‖ ^ 2 := by rw [mul_pow, hw2]
        linarith
      calc
        ‖P ξ‖ * ‖Complex.exp (Complex.I * ((-(inner ℝ ξ h) : ℝ) : ℂ)) - 1 -
            Complex.I * ((-(inner ℝ ξ h) : ℝ) : ℂ)‖
            ≤ (C * weight r ξ) * (weight 2 ξ * ‖h‖ ^ 2 / 2) :=
              mul_le_mul (hPbd ξ) (hexp.trans hrem) (norm_nonneg _)
                (mul_nonneg hC (weight_nonneg _ _))
        _ = (C / 2) * (weight r ξ * weight 2 ξ) * ‖h‖ ^ 2 := by ring
        _ = (C / 2) * weight (r + 2) ξ * ‖h‖ ^ 2 := by rw [← weight_add]
    calc
      weight (-M) ξ * ‖g ξ‖ ≤ weight (-M) ξ * ((C / 2) * weight (r + 2) ξ * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hng (weight_nonneg _ _)
      _ = (weight (-M) ξ * ((C / 2) * weight (r + 2) ξ)) * ‖h‖ ^ 2 := by ring
  have hgnorm_int : Integrable (fun ξ => weight (-M) ξ * ‖g ξ‖) volume :=
    WeightedMeasure.integrable_weight_mul_norm volume (-M) g hg_int
  calc
    ∫ ξ, weight (-M) ξ * ‖g ξ‖ ≤
        ∫ ξ, (weight (-M) ξ * ((C / 2) * weight (r + 2) ξ)) * ‖h‖ ^ 2 :=
      integral_mono hgnorm_int (hint_quad.mul_const _) hdom
    _ = K_q * ‖h‖ ^ 2 := integral_mul_const _ _

private theorem contDiff_spectralBarronOfOscDensity :
    ∀ (n : ℕ) {M r C : ℝ}, 0 ≤ C → (hrM : r + (n : ℝ) + (d : ℝ) + 1 < M) →
      ∀ {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
        (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ),
      ContDiff ℝ (n : ℕ) (spectralBarronOfOscDensity (by linarith : r + (d : ℝ) < M) hPm hPbd)
  | 0, _, _, _, hC, hrM, _, hPm, hPbd => by
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_spectralBarronOfOscDensity hC (by push_cast at hrM; linarith) hPm hPbd
  | n + 1, M, r, C, hC, hrM, P, hPm, hPbd => by
      have hderiv := fun y =>
        hasFDerivAt_spectralBarronOfOscDensity hC (by push_cast at hrM; linarith) hPm hPbd y
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = ((n : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_fderiv]
      refine ⟨fun y => (hderiv y).differentiableAt, fun h => False.elim (by simp at h), ?_⟩
      have hfeq : fderiv ℝ (spectralBarronOfOscDensity (by linarith : r + (d : ℝ) < M) hPm hPbd) =
          fun y => ∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
            (spectralBarronOfOscDensity (M := M) (r := r + 1) (C := C)
              (P := fun ξ => (-Complex.I * (ξ j : ℂ)) * P ξ) (by push_cast at hrM; linarith)
              ((measurable_const.mul (Complex.continuous_ofReal.comp
                (EuclideanSpace.proj j).continuous).measurable).mul hPm)
              (fun ξ => by
                rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
                have hj : |ξ j| ≤ weight 1 ξ :=
                  (PiLp.norm_apply_le ξ j).trans (norm_le_weight_one ξ)
                calc
                  |ξ j| * ‖P ξ‖ ≤ weight 1 ξ * (C * weight r ξ) :=
                    mul_le_mul hj (hPbd ξ) (norm_nonneg _) (weight_nonneg _ _)
                  _ = C * (weight r ξ * weight 1 ξ) := by ring
                  _ = C * weight (r + 1) ξ := by rw [← weight_add]) y) :=
        funext fun y => (hderiv y).fderiv
      rw [hfeq]
      refine ContDiff.sum fun j _ => ?_
      have hih := contDiff_spectralBarronOfOscDensity n (M := M) (r := r + 1) (C := C)
        (P := fun ξ => (-Complex.I * (ξ j : ℂ)) * P ξ) hC (by push_cast at hrM; linarith)
        ((measurable_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj j).continuous).measurable).mul hPm)
        (fun ξ => by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hj : |ξ j| ≤ weight 1 ξ :=
            (PiLp.norm_apply_le ξ j).trans (norm_le_weight_one ξ)
          calc
            |ξ j| * ‖P ξ‖ ≤ weight 1 ξ * (C * weight r ξ) :=
              mul_le_mul hj (hPbd ξ) (norm_nonneg _) (weight_nonneg _ _)
            _ = C * (weight r ξ * weight 1 ξ) := by ring
            _ = C * weight (r + 1) ξ := by rw [← weight_add])
      have hsmul : ContDiff ℝ ∞
          (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
            (SpectralBarron (-M) (EuclideanSpace ℝ (Fin d))) (EuclideanSpace.proj j)) :=
        ContinuousLinearMap.contDiff _
      exact (hsmul.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).comp hih

/-- The Dirac family `y ↦ δ_y : ℝ^d → SpectralBarron (-M)` is `C^n` whenever `M > d + n + 1`. -/
theorem contDiff_deltaSpectralBarron (n : ℕ) {M : ℝ} (hM : (d : ℝ) + (n : ℝ) + 1 < M) :
    ContDiff ℝ (n : ℕ) (deltaSpectralBarron (d := d) (M := M) (by linarith)) :=
  contDiff_spectralBarronOfOscDensity (d := d) n (M := M) (r := 0) (C := 1)
    (P := fun _ => (1 : ℂ)) zero_le_one (by linarith) measurable_const
    (fun ξ => by simp [weight_zero_order])

/-! ### Part 3: Smoothness of `x ↦ eval_x : ℝ^d → (FourierRadon s →L[ℂ] ℂ)` -/

/-- Weighted oscillatory evaluation functional
`u ↦ (2π)^{-d} ∫ ⟨ξ⟩^{-s} P(ξ) e^{i⟨x, ξ⟩} dμ_s(ξ)` on `FourierRadon s`. -/
private def evalWeightedCLM (s : ℝ) {r C : ℝ} (hC : 0 ≤ C) (hrs : r ≤ s)
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ) (x : EuclideanSpace ℝ (Fin d)) :
    FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ := by
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
    (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) * ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x)
  have hfm : StronglyMeasurable f :=
    (measurable_const.mul
      (((Complex.continuous_ofReal.comp (continuous_weight (-s))).measurable.mul hPm).mul
        (Fourier.continuous_planeWave_frequency x).measurable)).stronglyMeasurable
  have hfbd : ∀ ξ, ‖f ξ‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * C := by
    intro ξ
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
      Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), Fourier.norm_planeWave, mul_one]
    have hw : weight (-s) ξ * ‖P ξ‖ ≤ C := by
      calc
        weight (-s) ξ * ‖P ξ‖ ≤ weight (-s) ξ * (C * weight r ξ) :=
          mul_le_mul_of_nonneg_left (hPbd ξ) (weight_nonneg _ _)
        _ = C * (weight (-s) ξ * weight r ξ) := by ring
        _ = C * weight (r - s) ξ := by rw [← weight_add]; congr 2; ring
        _ ≤ C * weight 0 ξ := mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC
        _ = C := by rw [weight_zero_order, mul_one]
    exact mul_le_mul_of_nonneg_left hw (by positivity)
  exact (Barron.ComplexMeasure.boundedTestCLM f hfm hfbd).comp
    ((WeightedMeasure.finiteLinearIsometryEquiv s).toLinearIsometry.toContinuousLinearMap.comp
      (FourierRadon.fourierLinearIsometryEquiv s).toLinearIsometry.toContinuousLinearMap)

private theorem evalWeightedCLM_apply (s : ℝ) {r C : ℝ} (hC : 0 ≤ C) (hrs : r ≤ s)
    {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
    (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ) (x : EuclideanSpace ℝ (Fin d))
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    evalWeightedCLM s hC hrs hPm hPbd x u =
      Barron.ComplexMeasure.integral (WeightedMeasure.toFinite (FourierRadon.fourierMeasure u))
        (fun ξ => (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
          ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x)) := rfl

private theorem evalWeightedCLM_one_eq_toBoundedContinuous {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    evalWeightedCLM s (r := 0) (C := 1) (P := fun _ => (1 : ℂ)) zero_le_one hs measurable_const
      (fun ξ => by simp [weight_zero_order]) x u =
      FourierRadon.toBoundedContinuous hs u x := by
  rw [evalWeightedCLM_apply, FourierRadon.toBoundedContinuous_apply, finrank_euclideanSpace_fin]
  have hfin : FourierRadon.finiteFourierMeasure hs u =
      Barron.ComplexMeasure.density (WeightedMeasure.toFinite (FourierRadon.fourierMeasure u))
        (fun ξ => (weight (0 - s) ξ : ℂ))
        (WeightedMeasure.integrable_change_weight (FourierRadon.fourierMeasure u)
          (WeightedMeasure.inclusion hs (FourierRadon.fourierMeasure u)) rfl) :=
    WeightedMeasure.toFinite_eq_density_changeOrder (FourierRadon.fourierMeasure u)
      (WeightedMeasure.inclusion hs (FourierRadon.fourierMeasure u)) rfl
  rw [hfin, Barron.ComplexMeasure.integral_density, ← Barron.ComplexMeasure.integral_smul_test]
  congr 1; funext ξ
  simp only [zero_sub, mul_one]
  ring

private theorem contDiff_evalWeightedCLM :
    ∀ (n : ℕ) {s r C : ℝ} (hC : 0 ≤ C) (hrs : r + (n : ℝ) + 1 ≤ s)
      {P : EuclideanSpace ℝ (Fin d) → ℂ} (hPm : Measurable P)
      (hPbd : ∀ ξ, ‖P ξ‖ ≤ C * weight r ξ),
      ContDiff ℝ (n : ℕ) (evalWeightedCLM s hC (by linarith : r ≤ s) hPm hPbd)
  | 0, s, r, C, hC, hrs, P, hPm, hPbd => by
      rw [Nat.cast_zero, contDiff_zero]
      let K_lip : ℝ := ((2 * Real.pi) ^ d)⁻¹ * C
      have hK_nn : 0 ≤ K_lip := by positivity
      have hlip : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
          ‖evalWeightedCLM s hC (by linarith) hPm hPbd x₁ -
            evalWeightedCLM s hC (by linarith) hPm hPbd x₂‖ ≤ K_lip * ‖x₁ - x₂‖ := by
        intro x₁ x₂
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_nn (norm_nonneg _)) fun u => ?_
        rw [ContinuousLinearMap.sub_apply, evalWeightedCLM_apply, evalWeightedCLM_apply]
        let c := WeightedMeasure.toFinite (FourierRadon.fourierMeasure u)
        let f₁ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
          (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) * ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x₁)
        let f₂ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
          (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) * ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x₂)
        have hfm : ∀ x, StronglyMeasurable (fun ξ =>
            (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) * ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x)) :=
          fun x => (measurable_const.mul
            (((Complex.continuous_ofReal.comp (continuous_weight (-s))).measurable.mul hPm).mul
              (Fourier.continuous_planeWave_frequency x).measurable)).stronglyMeasurable
        have hfbd : ∀ x ξ, ‖(((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
            ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x)‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * C := by
          intro x ξ
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
            Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), Fourier.norm_planeWave, mul_one]
          have hw : weight (-s) ξ * ‖P ξ‖ ≤ C := by
            calc
              weight (-s) ξ * ‖P ξ‖ ≤ weight (-s) ξ * (C * weight r ξ) :=
                mul_le_mul_of_nonneg_left (hPbd ξ) (weight_nonneg _ _)
              _ = C * weight (r - s) ξ := by rw [← mul_assoc, mul_comm _ C, mul_assoc, ← weight_add]; congr 2; ring
              _ ≤ C * weight 0 ξ := mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC
              _ = C := by rw [weight_zero_order, mul_one]
          exact mul_le_mul_of_nonneg_left hw (by positivity)
        rw [← Barron.ComplexMeasure.integral_sub_bounded_test c (hfm x₁) (hfm x₂) (hfbd x₁) (hfbd x₂)]
        have hdiff_bd : ∀ ξ, ‖f₁ ξ - f₂ ξ‖ ≤ K_lip * ‖x₁ - x₂‖ := by
          intro ξ
          have hpw : Fourier.planeWave ξ x₁ - Fourier.planeWave ξ x₂ =
              Fourier.planeWave ξ x₂ * (Complex.exp (Complex.I * (inner ℝ (x₁ - x₂) ξ : ℝ)) - 1) := by
            simp only [Fourier.planeWave, mul_sub, mul_one, ← Complex.exp_add]
            congr 1; congr 1; rw [inner_sub_left]; push_cast; ring
          have hfac : f₁ ξ - f₂ ξ =
              (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
                ((weight (-s) ξ : ℂ) * P ξ * (Fourier.planeWave ξ x₁ - Fourier.planeWave ξ x₂)) := by
            dsimp only [f₁, f₂]; ring
          rw [hfac, hpw, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
            Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), Fourier.norm_planeWave, one_mul]
          have hexp : ‖Complex.exp (Complex.I * (inner ℝ (x₁ - x₂) ξ : ℝ)) - 1‖ ≤
              weight 1 ξ * ‖x₁ - x₂‖ :=
            (norm_exp_I_mul_sub_one_le _).trans
              ((abs_real_inner_le_norm _ _).trans (by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (norm_le_weight_one ξ) (norm_nonneg _)))
          have hw : weight (-s) ξ * ‖P ξ‖ * weight 1 ξ ≤ C := by
            calc
              weight (-s) ξ * ‖P ξ‖ * weight 1 ξ
                  ≤ weight (-s) ξ * (C * weight r ξ) * weight 1 ξ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hPbd ξ) (weight_nonneg _ _)) (weight_nonneg _ _)
              _ = C * weight (r + 1 - s) ξ := by
                    have h1 : weight (-s) ξ * weight r ξ * weight 1 ξ = weight (r + 1 - s) ξ := by
                      rw [← weight_add, ← weight_add]; congr 1; ring
                    calc
                      weight (-s) ξ * (C * weight r ξ) * weight 1 ξ
                          = C * (weight (-s) ξ * weight r ξ * weight 1 ξ) := by ring
                      _ = C * weight (r + 1 - s) ξ := by rw [h1]
              _ ≤ C * weight 0 ξ := mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC
              _ = C := by rw [weight_zero_order, mul_one]
          calc
            ((2 * Real.pi) ^ d)⁻¹ * (weight (-s) ξ * ‖P ξ‖ *
                ‖Complex.exp (Complex.I * (inner ℝ (x₁ - x₂) ξ : ℝ)) - 1‖)
                ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (-s) ξ * ‖P ξ‖ * (weight 1 ξ * ‖x₁ - x₂‖)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hexp (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))
                    (by positivity)
            _ = ((2 * Real.pi) ^ d)⁻¹ * ((weight (-s) ξ * ‖P ξ‖ * weight 1 ξ) * ‖x₁ - x₂‖) := by ring
            _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (C * ‖x₁ - x₂‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (by positivity)
            _ = K_lip * ‖x₁ - x₂‖ := by dsimp only [K_lip]; ring
        have hbd := Barron.ComplexMeasure.norm_integral_le c hdiff_bd
        rwa [WeightedMeasure.norm_toFinite, ← FourierRadon.norm_eq_fourierMeasure] at hbd
      exact (LipschitzWith.of_dist_le_mul fun x₁ x₂ => by
        rw [dist_eq_norm, dist_eq_norm]
        exact (hlip x₁ x₂).trans (by rw [Real.coe_toNNReal _ hK_nn])).continuous
  | n + 1, s, r, C, hC, hrs, P, hPm, hPbd => by
      have hrs0 : r ≤ s := by push_cast at hrs; linarith
      let G : EuclideanSpace ℝ (Fin d) → (FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ) :=
        evalWeightedCLM s hC hrs0 hPm hPbd
      let Pj : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun j ξ => (Complex.I * (ξ j : ℂ)) * P ξ
      have hPj_m : ∀ j, Measurable (Pj j) := fun j =>
        (measurable_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj j).continuous).measurable).mul hPm
      have hPj_bd : ∀ j ξ, ‖Pj j ξ‖ ≤ C * weight (r + 1) ξ := by
        intro j ξ
        dsimp only [Pj]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hj : |ξ j| ≤ weight 1 ξ :=
          (PiLp.norm_apply_le ξ j).trans (norm_le_weight_one ξ)
        calc
          |ξ j| * ‖P ξ‖ ≤ weight 1 ξ * (C * weight r ξ) :=
            mul_le_mul hj (hPbd ξ) (norm_nonneg _) (weight_nonneg _ _)
          _ = C * (weight r ξ * weight 1 ξ) := by ring
          _ = C * weight (r + 1) ξ := by rw [← weight_add]
      have hPj_hrs : (r + 1) + (n : ℝ) + 1 ≤ s := by push_cast at hrs; linarith
      let Gj : Fin d → EuclideanSpace ℝ (Fin d) → (FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ) :=
        fun j => evalWeightedCLM s hC (by linarith) (hPj_m j) (hPj_bd j)
      let L : EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) →L[ℝ] (FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ)) :=
        fun x => ∑ j : Fin d, (EuclideanSpace.proj j).smulRight (Gj j x)
      have hL_cd : ContDiff ℝ (n : ℕ) L := by
        refine ContDiff.sum fun j _ => ?_
        have hih : ContDiff ℝ (n : ℕ) (Gj j) :=
          contDiff_evalWeightedCLM n hC hPj_hrs (hPj_m j) (hPj_bd j)
        have hsmul : ContDiff ℝ ∞
            (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
              (FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ) (EuclideanSpace.proj j)) :=
          ContinuousLinearMap.contDiff _
        exact (hsmul.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).comp hih
      have hG_deriv : ∀ x, HasFDerivAt G (L x) x := by
        intro x
        let K_q : ℝ := ((2 * Real.pi) ^ d)⁻¹ * (C / 2)
        have hKq_nn : 0 ≤ K_q := by positivity
        refine hasFDerivAt_of_quadratic_remainder (K := K_q) fun h => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKq_nn (sq_nonneg _)) fun u => ?_
        let c := WeightedMeasure.toFinite (FourierRadon.fourierMeasure u)
        let f_xh : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
          (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
            ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ (x + h))
        let f_x : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ =>
          (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
            ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x)
        let f_j : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun j ξ =>
          (h j : ℂ) * ((((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) *
            ((weight (-s) ξ : ℂ) * Pj j ξ * Fourier.planeWave ξ x))
        have hint_xh : Integrable f_xh c.variation :=
          Barron.ComplexMeasure.integrable_test_of_bounded c
            ((measurable_const.mul (((Complex.continuous_ofReal.comp
              (continuous_weight (-s))).measurable.mul hPm).mul
              (Fourier.continuous_planeWave_frequency (x + h)).measurable)).stronglyMeasurable)
            (C := ((2 * Real.pi) ^ d)⁻¹ * C) fun ξ => by
              dsimp only [f_xh]
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
                Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), Fourier.norm_planeWave, mul_one]
              exact mul_le_mul_of_nonneg_left (by
                calc
                  weight (-s) ξ * ‖P ξ‖ ≤ weight (-s) ξ * (C * weight r ξ) :=
                    mul_le_mul_of_nonneg_left (hPbd ξ) (weight_nonneg _ _)
                  _ = C * weight (r - s) ξ := by rw [← mul_assoc, mul_comm _ C, mul_assoc, ← weight_add]; congr 2; ring
                  _ ≤ C * weight 0 ξ := mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC
                  _ = C := by rw [weight_zero_order, mul_one]) (by positivity)
        have hint_x : Integrable f_x c.variation :=
          Barron.ComplexMeasure.integrable_test_of_bounded c
            ((measurable_const.mul (((Complex.continuous_ofReal.comp
              (continuous_weight (-s))).measurable.mul hPm).mul
              (Fourier.continuous_planeWave_frequency x).measurable)).stronglyMeasurable)
            (C := ((2 * Real.pi) ^ d)⁻¹ * C) fun ξ => by
              dsimp only [f_x]
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
                Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), Fourier.norm_planeWave, mul_one]
              exact mul_le_mul_of_nonneg_left (by
                calc
                  weight (-s) ξ * ‖P ξ‖ ≤ weight (-s) ξ * (C * weight r ξ) :=
                    mul_le_mul_of_nonneg_left (hPbd ξ) (weight_nonneg _ _)
                  _ = C * weight (r - s) ξ := by rw [← mul_assoc, mul_comm _ C, mul_assoc, ← weight_add]; congr 2; ring
                  _ ≤ C * weight 0 ξ := mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC
                  _ = C := by rw [weight_zero_order, mul_one]) (by positivity)
        have hint_j : ∀ j, Integrable (f_j j) c.variation := fun j =>
          Barron.ComplexMeasure.integrable_test_of_bounded c
            ((measurable_const.mul (measurable_const.mul (((Complex.continuous_ofReal.comp
              (continuous_weight (-s))).measurable.mul (hPj_m j)).mul
              (Fourier.continuous_planeWave_frequency x).measurable))).stronglyMeasurable)
            (C := |h j| * (((2 * Real.pi) ^ d)⁻¹ * C)) fun ξ => by
              dsimp only [f_j]
              rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
                Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), Fourier.norm_planeWave, mul_one]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
              calc
                weight (-s) ξ * ‖Pj j ξ‖ ≤ weight (-s) ξ * (C * weight (r + 1) ξ) :=
                  mul_le_mul_of_nonneg_left (hPj_bd j ξ) (weight_nonneg _ _)
                _ = C * weight (r + 1 - s) ξ := by rw [← mul_assoc, mul_comm _ C, mul_assoc, ← weight_add]; congr 2; ring
                _ ≤ C * weight 0 ξ := mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hC
                _ = C := by rw [weight_zero_order, mul_one]
        have hL_eval : (L x h) u = Barron.ComplexMeasure.integral c (fun ξ => ∑ j : Fin d, f_j j ξ) := by
          have h1 : (L x h) u = ∑ j : Fin d, (h j : ℂ) * (Gj j x u) := by
            simp only [L, ContinuousLinearMap.coe_sum', Finset.sum_apply,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, Complex.real_smul]
            rfl
          rw [h1]
          have hsum_int : ∀ (t : Finset (Fin d)),
              (∑ j ∈ t, (h j : ℂ) * (Gj j x u)) =
                Barron.ComplexMeasure.integral c (fun ξ => ∑ j ∈ t, f_j j ξ) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp [Barron.ComplexMeasure.integral]
            | insert a s' ha ih =>
                rw [Finset.sum_insert ha, ih]
                have hsingle : (h a : ℂ) * Gj a x u = Barron.ComplexMeasure.integral c (f_j a) := by
                  rw [evalWeightedCLM_apply, ← Barron.ComplexMeasure.integral_smul_test]
                rw [hsingle, ← Barron.ComplexMeasure.integral_add_test c (hint_j a)
                  (integrable_finset_sum s' fun j _ => hint_j j)]
                congr 1; funext ξ; rw [Finset.sum_insert ha]
          exact hsum_int Finset.univ
        have heval : (G (x + h) - G x - L x h) u =
            Barron.ComplexMeasure.integral c (fun ξ => f_xh ξ - f_x ξ - ∑ j : Fin d, f_j j ξ) := by
          have hsub1 : Integrable (fun ξ => f_xh ξ - f_x ξ) c.variation := hint_xh.sub hint_x
          rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
            evalWeightedCLM_apply, evalWeightedCLM_apply, hL_eval,
            ← Barron.ComplexMeasure.integral_sub_test c hint_xh hint_x,
            ← Barron.ComplexMeasure.integral_sub_test c hsub1
              (integrable_finset_sum Finset.univ fun j _ => hint_j j)]
        rw [heval]
        have hrem_bd : ∀ ξ, ‖f_xh ξ - f_x ξ - ∑ j : Fin d, f_j j ξ‖ ≤ K_q * ‖h‖ ^ 2 := by
          intro ξ
          have hfac : f_xh ξ - f_x ξ - ∑ j : Fin d, f_j j ξ =
              (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) * ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x *
                (Complex.exp (Complex.I * (inner ℝ h ξ : ℝ)) - 1 - Complex.I * (inner ℝ h ξ : ℂ))) := by
            have hpw : Fourier.planeWave ξ (x + h) =
                Fourier.planeWave ξ x * Complex.exp (Complex.I * (inner ℝ h ξ : ℝ)) := by
              simp only [Fourier.planeWave, ← Complex.exp_add]
              congr 1; rw [inner_add_left]; push_cast; ring
            have hsum : ∑ j : Fin d, f_j j ξ =
                (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)) * ((weight (-s) ξ : ℂ) * P ξ * Fourier.planeWave ξ x *
                  (Complex.I * (inner ℝ h ξ : ℂ))) := by
              rw [real_inner_comm ξ h, inner_euclidean_eq_sum ξ h]
              simp only [f_j, Pj, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
            dsimp only [f_xh, f_x]
            rw [hpw, hsum]
            ring
          rw [hfac, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
            Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _), Fourier.norm_planeWave, mul_one]
          have hexp : ‖Complex.exp (Complex.I * (inner ℝ h ξ : ℝ)) - 1 -
              Complex.I * (inner ℝ h ξ : ℂ)‖ ≤ weight 2 ξ * ‖h‖ ^ 2 / 2 := by
            have h1 := norm_exp_I_mul_sub_one_sub_le (inner ℝ h ξ)
            have habs : |inner ℝ h ξ| ≤ weight 1 ξ * ‖h‖ :=
              (abs_real_inner_le_norm h ξ).trans (by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right (norm_le_weight_one ξ) (norm_nonneg _))
            have hsq : (inner ℝ h ξ) ^ 2 ≤ weight 2 ξ * ‖h‖ ^ 2 := by
              have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
              simpa only [sq_abs, mul_pow, show (weight 1 ξ) ^ 2 = weight 2 ξ by
                rw [sq, ← weight_add]; norm_num] using hs
            exact h1.trans (by linarith)
          have hw2 : weight (-s) ξ * ‖P ξ‖ * weight 2 ξ ≤ C := by
            calc
              weight (-s) ξ * ‖P ξ‖ * weight 2 ξ
                  ≤ weight (-s) ξ * (C * weight r ξ) * weight 2 ξ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left (hPbd ξ) (weight_nonneg _ _)) (weight_nonneg _ _)
              _ = C * weight (r + 2 - s) ξ := by
                    have h1 : weight (-s) ξ * weight r ξ * weight 2 ξ = weight (r + 2 - s) ξ := by
                      rw [← weight_add, ← weight_add]; congr 1; ring
                    calc
                      weight (-s) ξ * (C * weight r ξ) * weight 2 ξ
                          = C * (weight (-s) ξ * weight r ξ * weight 2 ξ) := by ring
                      _ = C * weight (r + 2 - s) ξ := by rw [h1]
              _ ≤ C * weight 0 ξ := mul_le_mul_of_nonneg_left
                    (weight_mono (by push_cast at hrs; linarith) ξ) hC
              _ = C := by rw [weight_zero_order, mul_one]
          calc
            ((2 * Real.pi) ^ d)⁻¹ * (weight (-s) ξ * ‖P ξ‖ *
                ‖Complex.exp (Complex.I * (inner ℝ h ξ : ℝ)) - 1 - Complex.I * (inner ℝ h ξ : ℂ)‖)
                ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (-s) ξ * ‖P ξ‖ * (weight 2 ξ * ‖h‖ ^ 2 / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hexp (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))
                    (by positivity)
            _ = ((2 * Real.pi) ^ d)⁻¹ * ((weight (-s) ξ * ‖P ξ‖ * weight 2 ξ) * (‖h‖ ^ 2 / 2)) := by ring
            _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (C * (‖h‖ ^ 2 / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hw2 (by positivity)) (by positivity)
            _ = K_q * ‖h‖ ^ 2 := by dsimp only [K_q]; ring
        have hbd := Barron.ComplexMeasure.norm_integral_le c hrem_bd
        rwa [WeightedMeasure.norm_toFinite, ← FourierRadon.norm_eq_fourierMeasure] at hbd
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = ((n : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_fderiv]
      refine ⟨fun x => (hG_deriv x).differentiableAt, fun h => False.elim (by simp at h), ?_⟩
      have hfeq : fderiv ℝ G = L := funext fun x => (hG_deriv x).fderiv
      rw [hfeq]
      exact hL_cd

/-! ### Part 4: Bounded CLM lift of `IsCompactSmoothingOp` and exact Bochner identities -/

/-- Lift an `IsCompactSmoothingOp` to a genuine continuous linear map
`FourierRadon (-M) →L[ℂ] SpectralBarron t` for every `t ∈ ℝ` and `M ≥ 0`. -/
def IsCompactSmoothingOp.toCLM
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S) (t M : ℝ) (hM : 0 ≤ M) :
    FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      SpectralBarron t (EuclideanSpace ℝ (Fin d)) := by
  have hbd := hS.bound_fourierRadon t M hM
  let C : ℝ := hbd.choose
  have hC : ∀ wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)),
      ∃ g : SpectralBarron t (EuclideanSpace ℝ (Fin d)),
        g.toDistribution = S wM.toDistribution ∧ ‖g‖ ≤ C * ‖wM‖ := hbd.choose_spec.2
  let f : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) →
      SpectralBarron t (EuclideanSpace ℝ (Fin d)) := fun wM => (hC wM).choose
  have hf_dist : ∀ wM, (f wM).toDistribution = S wM.toDistribution := fun wM => (hC wM).choose_spec.1
  have hf_norm : ∀ wM, ‖f wM‖ ≤ C * ‖wM‖ := fun wM => (hC wM).choose_spec.2
  refine ({ toFun := f
            map_add' := fun u v => SpectralBarron.toDistribution_injective ?_
            map_smul' := fun z u => SpectralBarron.toDistribution_injective ?_ } :
    FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) →ₗ[ℂ]
      SpectralBarron t (EuclideanSpace ℝ (Fin d))).mkContinuous C hf_norm
  · rw [hf_dist (u + v), fourierRadon_toDistribution_add u v, map_add]
    change _ = ((f u).1 + (f v).1).toDistribution
    rw [fourierRadon_toDistribution_add (f u).1 (f v).1]
    exact congrArg₂ (· + ·) (hf_dist u).symm (hf_dist v).symm
  · rw [RingHom.id_apply, hf_dist (z • u), fourierRadon_toDistribution_smul z u, map_smul]
    change _ = (z • (f u).1).toDistribution
    rw [fourierRadon_toDistribution_smul z (f u).1]
    exact congrArg (z • ·) (hf_dist u).symm

theorem IsCompactSmoothingOp.toCLM_toDistribution
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S) (t M : ℝ) (hM : 0 ≤ M)
    (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))) :
    (hS.toCLM t M hM wM).toDistribution = S wM.toDistribution := by
  unfold IsCompactSmoothingOp.toCLM
  exact ((hS.bound_fourierRadon t M hM).choose_spec.2 wM).choose_spec.1

/-- Evaluation of a `FourierRadon s` element on a fixed Schwartz test function `φ` as a CLM. -/
private def evalDistCLM (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    FourierRadon s (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ :=
  (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ φ).comp (FourierRadon.toDistributionCLM s)

private theorem evalDistCLM_apply (s : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (u : FourierRadon s (EuclideanSpace ℝ (Fin d))) :
    evalDistCLM s φ u = u.toDistribution φ := by
  simp only [evalDistCLM, ContinuousLinearMap.comp_apply, FourierRadon.toDistributionCLM_apply]
  rfl

/-- If a `FourierRadon s` (`s ≥ 0`) element has the same tempered distribution as a test function `φ`,
then its bounded continuous representative equals `φ` pointwise everywhere. -/
private theorem toBoundedContinuous_eq_test_of_toDistribution_eq
    {s : ℝ} (hs : 0 ≤ s) (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (hdist : (toSchwartz φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = u.toDistribution)
    (x : EuclideanSpace ℝ (Fin d)) :
    FourierRadon.toBoundedContinuous hs u x = φ x := by
  have hzero : ∀ ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ),
      (∫ z, (FourierRadon.toBoundedContinuous hs u z - φ z) * ψ z) = 0 := by
    intro ψ
    have h1 : (∫ z, FourierRadon.toBoundedContinuous hs u z * ψ z) =
        u.toDistribution (toSchwartz ψ) := by
      rw [← FourierRadon.toBoundedContinuous_represents hs u,
        Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
      congr 1; funext z; rw [toSchwartz_apply, mul_comm]
    have h2 : (∫ z, φ z * ψ z) = (toSchwartz φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (toSchwartz ψ) := by
      rw [SchwartzMap.coe_apply]
      congr 1; funext z; rw [toSchwartz_apply, toSchwartz_apply, smul_eq_mul, mul_comm]
    have hint1 : Integrable (fun z => FourierRadon.toBoundedContinuous hs u z * ψ z) volume :=
      ((FourierRadon.toBoundedContinuous hs u).continuous.mul ψ.contDiff.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun z hz => by
          by_contra hn; exact hz (by simp [image_eq_zero_of_notMem_tsupport hn]))
    have hint2 : Integrable (fun z => φ z * ψ z) volume :=
      (φ.contDiff.continuous.mul ψ.contDiff.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun z hz => by
          by_contra hn; exact hz (by simp [image_eq_zero_of_notMem_tsupport hn]))
    have hsub : (fun z => (FourierRadon.toBoundedContinuous hs u z - φ z) * ψ z) =
        fun z => FourierRadon.toBoundedContinuous hs u z * ψ z - φ z * ψ z := by
      funext z; ring
    rw [hsub, integral_sub hint1 hint2, h1, h2, hdist, sub_self]
  have hcont : ContinuousOn (fun z => FourierRadon.toBoundedContinuous hs u z - φ z)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) :=
    ((FourierRadon.toBoundedContinuous hs u).continuous.sub φ.contDiff.continuous).continuousOn
  exact sub_eq_zero.mp (continuousOn_eq_zero_of_integral_test_eq_zero hcont hzero x trivial)

/-- Continuity of the modulated cutoff plane-wave family
`ξ ↦ testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ))`. -/
private theorem continuous_testToSpectralBarron_cutoffPlaneWave
    {M : ℝ} (hM : 0 ≤ M) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ))) := by
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz η)
  have hft : ∀ ξ ζ : EuclideanSpace ℝ (Fin d),
      Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
        (toSchwartz (cutoffPlaneWave η (-ξ))) ζ = g (ζ - ξ) := by
    intro ξ ζ
    have hmod : toSchwartz (cutoffPlaneWave η (-ξ)) =
        Fourier.modulationSchwartzCLM ξ (toSchwartz η) := by
      ext y
      rw [toSchwartz_apply, cutoffPlaneWave_apply, neg_neg,
        Fourier.modulationSchwartzCLM_apply, toSchwartz_apply, mul_comm]
    rw [hmod, Fourier.angularFourier_modulationSchwartzCLM]
  have hnorm_sub : ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin d),
      ‖testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ₁)) -
        testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ₂))‖ =
        ∫ ζ, weight (-M) ζ * ‖g (ζ - ξ₁) - g (ζ - ξ₂)‖ := by
    intro ξ₁ ξ₂
    let f : EuclideanSpace ℝ (Fin d) → ℂ := fun ζ => g (ζ - ξ₁) - g (ζ - ξ₂)
    have hf_int : Integrable (fun ζ => (weight (-M) ζ : ℂ) * f ζ) volume := by
      have h1 : Integrable (fun ζ => (weight (-M) ζ : ℂ) *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₁))) ζ) volume :=
        ((weightSchwartzCLM (-M) (Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₁))))).integrable (μ := volume)).congr
          (ae_of_all _ fun ζ => weightSchwartzCLM_apply (-M) _ ζ)
      have h2 : Integrable (fun ζ => (weight (-M) ζ : ℂ) *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₂))) ζ) volume :=
        ((weightSchwartzCLM (-M) (Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₂))))).integrable (μ := volume)).congr
          (ae_of_all _ fun ζ => weightSchwartzCLM_apply (-M) _ ζ)
      exact (h1.sub h2).congr (ae_of_all _ fun ζ => by
        change (weight (-M) ζ : ℂ) * Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₁))) ζ -
          (weight (-M) ζ : ℂ) * Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₂))) ζ = (weight (-M) ζ : ℂ) * f ζ
        rw [hft, hft]; dsimp only [f]; ring)
    have hT : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        Fourier.angularFourierDistribution (EuclideanSpace ℝ (Fin d))
          (testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ₁)) -
            testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ₂))).toDistribution φ =
          ∫ ζ, φ ζ * f ζ := by
      intro φ
      have hsub_dist : (testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ₁)) -
          testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ₂))).toDistribution =
          (toSchwartz (cutoffPlaneWave η (-ξ₁)) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) -
          (toSchwartz (cutoffPlaneWave η (-ξ₂)) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :=
        fourierRadon_toDistribution_sub _ _
      rw [hsub_dist, map_sub, ContinuousLinearMap.sub_apply,
        Fourier.angularFourierDistribution_coe, Fourier.angularFourierDistribution_coe,
        SchwartzMap.coe_apply, SchwartzMap.coe_apply]
      have hi1 : Integrable (fun ζ => φ ζ *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₁))) ζ) volume :=
        (φ.integrable.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 _)).mono'
          (φ.continuous.mul (Fourier.angularFourier _ _).continuous).aestronglyMeasurable
          (ae_of_all _ fun ζ => by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ _ ζ) (norm_nonneg _))
      have hi2 : Integrable (fun ζ => φ ζ *
          Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
            (toSchwartz (cutoffPlaneWave η (-ξ₂))) ζ) volume :=
        (φ.integrable.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 _)).mono'
          (φ.continuous.mul (Fourier.angularFourier _ _).continuous).aestronglyMeasurable
          (ae_of_all _ fun ζ => by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ _ ζ) (norm_nonneg _))
      simp only [smul_eq_mul]
      rw [← integral_sub hi1 hi2]
      congr 1; funext ζ; rw [hft, hft]; dsimp only [f]; ring
    exact SpectralBarron.norm_eq_integral_density _ f hf_int hT
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let s_dec : ℝ := M + (d : ℝ) + 1
  have hs_dec_nn : 0 ≤ s_dec := by dsimp only [s_dec]; positivity
  let C_g : ℝ := SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM s_dec g)
  have hCg_nn : 0 ≤ C_g := apply_nonneg _ _
  have hCg : ∀ u : EuclideanSpace ℝ (Fin d), ‖g u‖ ≤ C_g * weight (-s_dec) u := by
    intro u
    have h1 : weight s_dec u * ‖g u‖ ≤ C_g := by
      have h2 := SchwartzMap.norm_le_seminorm ℂ (weightSchwartzCLM s_dec g) u
      rwa [weightSchwartzCLM_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (weight_nonneg _ _)] at h2
    calc
      ‖g u‖ = (weight s_dec u * ‖g u‖) * weight (-s_dec) u := by
        rw [mul_comm (weight s_dec u), mul_assoc, ← weight_add, add_neg_cancel, weight_zero_order, mul_one]
      _ ≤ C_g * weight (-s_dec) u := mul_le_mul_of_nonneg_right h1 (weight_nonneg _ _)
  let W_ball : ℝ := Real.sqrt (1 + (‖ξ₀‖ + 1) ^ 2) ^ s_dec
  let B₀ : ℝ := Real.sqrt 2 ^ s_dec * W_ball * C_g
  have htend : Tendsto (fun ξ : EuclideanSpace ℝ (Fin d) =>
      ∫ ζ, weight (-M) ζ * ‖g (ζ - ξ) - g (ζ - ξ₀)‖) (𝓝 ξ₀) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
    rw [h0]
    have hdom_int : Integrable (fun ζ : EuclideanSpace ℝ (Fin d) =>
        (2 * B₀) * weight (-(d + 1 : ℝ)) ζ) volume :=
      (integrable_weight_neg (d := d) (by linarith)).const_mul _
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ζ => (2 * B₀) * weight (-(d + 1 : ℝ)) ζ) ?_ ?_ hdom_int ?_
    · exact Eventually.of_forall fun ξ =>
        ((continuous_weight (-M)).mul ((g.continuous.comp (continuous_id.sub continuous_const)).sub
          (g.continuous.comp (continuous_id.sub continuous_const))).norm).aestronglyMeasurable
    · refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun ξ hξ => ae_of_all _ fun ζ => ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))]
      have hξ_norm : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
        have h1 : ‖ξ - ξ₀‖ < 1 := by simpa only [dist_eq_norm] using hξ
        have h2 : ‖ξ‖ ≤ ‖ξ - ξ₀‖ + ‖ξ₀‖ := by simpa only [sub_add_cancel] using norm_add_le (ξ - ξ₀) ξ₀
        linarith
      have hξ₀_norm : ‖ξ₀‖ ≤ ‖ξ₀‖ + 1 := by linarith
      have hw_bound : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ ‖ξ₀‖ + 1 →
          weight (-M) ζ * ‖g (ζ - v)‖ ≤ B₀ * weight (-(d + 1 : ℝ)) ζ := by
        intro v hv
        have hpeetre : weight (-s_dec) (ζ - v) ≤
            Real.sqrt 2 ^ s_dec * weight s_dec v * weight (-s_dec) ζ := by
          have hp := weight_add_le (-s_dec) ζ (-v)
          rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg hs_dec_nn] at hp
          have hneg : weight s_dec (-v) = weight s_dec v := by simp [weight, bracket]
          rw [hneg] at hp
          linarith [show Real.sqrt 2 ^ s_dec * weight (-s_dec) ζ * weight s_dec v =
              Real.sqrt 2 ^ s_dec * weight s_dec v * weight (-s_dec) ζ by ring]
        have hwv : weight s_dec v ≤ W_ball := by
          dsimp only [W_ball, weight, bracket]
          refine Real.rpow_le_rpow (Real.sqrt_nonneg _) ?_ hs_dec_nn
          refine Real.sqrt_le_sqrt ?_
          have hsq := pow_le_pow_left₀ (norm_nonneg v) hv 2
          linarith
        have hw_comb : weight (-M) ζ * weight (-s_dec) ζ ≤ weight (-(d + 1 : ℝ)) ζ := by
          rw [← weight_add]
          exact weight_mono (by dsimp only [s_dec]; linarith) ζ
        have hpeetre2 : weight (-s_dec) (ζ - v) ≤ Real.sqrt 2 ^ s_dec * W_ball * weight (-s_dec) ζ :=
          hpeetre.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwv (by positivity)) (weight_nonneg _ _))
        calc
          weight (-M) ζ * ‖g (ζ - v)‖
              ≤ weight (-M) ζ * (C_g * weight (-s_dec) (ζ - v)) :=
                mul_le_mul_of_nonneg_left (hCg (ζ - v)) (weight_nonneg _ _)
          _ ≤ weight (-M) ζ * (C_g * (Real.sqrt 2 ^ s_dec * W_ball * weight (-s_dec) ζ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpeetre2 hCg_nn) (weight_nonneg _ _)
          _ = B₀ * (weight (-M) ζ * weight (-s_dec) ζ) := by dsimp only [B₀]; ring
          _ ≤ B₀ * weight (-(d + 1 : ℝ)) ζ :=
                mul_le_mul_of_nonneg_left hw_comb (by dsimp only [B₀, W_ball]; positivity)
      have htri : ‖g (ζ - ξ) - g (ζ - ξ₀)‖ ≤ ‖g (ζ - ξ)‖ + ‖g (ζ - ξ₀)‖ := norm_sub_le _ _
      calc
        weight (-M) ζ * ‖g (ζ - ξ) - g (ζ - ξ₀)‖
            ≤ weight (-M) ζ * (‖g (ζ - ξ)‖ + ‖g (ζ - ξ₀)‖) :=
              mul_le_mul_of_nonneg_left htri (weight_nonneg _ _)
        _ = weight (-M) ζ * ‖g (ζ - ξ)‖ + weight (-M) ζ * ‖g (ζ - ξ₀)‖ := mul_add _ _ _
        _ ≤ B₀ * weight (-(d + 1 : ℝ)) ζ + B₀ * weight (-(d + 1 : ℝ)) ζ :=
              add_le_add (hw_bound ξ hξ_norm) (hw_bound ξ₀ hξ₀_norm)
        _ = (2 * B₀) * weight (-(d + 1 : ℝ)) ζ := by ring
    · exact ae_of_all _ fun ζ => by
        have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
            weight (-M) ζ * ‖g (ζ - ξ) - g (ζ - ξ₀)‖) :=
          continuous_const.mul ((g.continuous.comp (continuous_const.sub continuous_id)).sub
            continuous_const).norm
        simpa only [sub_self, norm_zero, mul_zero] using (hc.continuousAt (x := ξ₀)).tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  refine ⟨δ, hδ_pos, fun {ξ} hξ => ?_⟩
  rw [dist_eq_norm, hnorm_sub]
  have h1 := hδ hξ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ζ =>
    mul_nonneg (weight_nonneg _ _) (norm_nonneg _))] at h1
  exact h1

private theorem norm_testToSpectralBarron_cutoffPlaneWave_le
    {M : ℝ} (hM : 0 ≤ M) (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ))‖ ≤
      Real.sqrt 2 ^ M * weight (-M) ξ * ‖testToSpectralBarron M η‖ := by
  have hmod : toSchwartz (cutoffPlaneWave η (-ξ)) =
      Fourier.modulationSchwartzCLM ξ (toSchwartz η) := by
    ext y
    rw [toSchwartz_apply, cutoffPlaneWave_apply, neg_neg,
      Fourier.modulationSchwartzCLM_apply, toSchwartz_apply, mul_comm]
  rw [norm_testToSpectralBarron, norm_testToSpectralBarron, hmod]
  simp_rw [Fourier.angularFourier_modulationSchwartzCLM]
  let g := Fourier.angularFourier (EuclideanSpace ℝ (Fin d)) (toSchwartz η)
  have hsub : (∫ ζ, weight (-M) ζ * ‖g (ζ - ξ)‖) = ∫ u, weight (-M) (u + ξ) * ‖g u‖ := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun u => weight (-M) (u + ξ) * ‖g u‖) ξ
    simpa only [sub_add_cancel] using h
  rw [hsub]
  have hint_lhs : Integrable (fun u => weight (-M) (u + ξ) * ‖g u‖) volume := by
    have h1 := (integrable_weight_mul_norm_angularFourier (-M)
      (toSchwartz (cutoffPlaneWave η (-ξ)))).comp_add_right ξ
    exact h1.congr (ae_of_all _ fun u => by
      change weight (-M) (u + ξ) * ‖Fourier.angularFourier (EuclideanSpace ℝ (Fin d))
          (toSchwartz (cutoffPlaneWave η (-ξ))) (u + ξ)‖ = weight (-M) (u + ξ) * ‖g u‖
      rw [hmod, Fourier.angularFourier_modulationSchwartzCLM, add_sub_cancel_right])
  have hint_rhs : Integrable (fun u => (Real.sqrt 2 ^ M * weight (-M) ξ) *
      (weight M u * ‖g u‖)) volume :=
    (integrable_weight_mul_norm_angularFourier M (toSchwartz η)).const_mul _
  calc
    ∫ u, weight (-M) (u + ξ) * ‖g u‖
        ≤ ∫ u, (Real.sqrt 2 ^ M * weight (-M) ξ) * (weight M u * ‖g u‖) := by
          refine integral_mono hint_lhs hint_rhs fun u => ?_
          have hp := weight_add_le (-M) ξ u
          rw [abs_neg, abs_of_nonneg hM, add_comm] at hp
          calc
            weight (-M) (u + ξ) * ‖g u‖
                ≤ (Real.sqrt 2 ^ M * weight (-M) ξ * weight M u) * ‖g u‖ :=
                  mul_le_mul_of_nonneg_right hp (norm_nonneg _)
            _ = (Real.sqrt 2 ^ M * weight (-M) ξ) * (weight M u * ‖g u‖) := by ring
    _ = Real.sqrt 2 ^ M * weight (-M) ξ * ∫ u, weight M u * ‖g u‖ := integral_const_mul _ _

/-! ### Part 5: The Schwartz Kernel Bridge (`IsCompactSmoothingOp` → `IsSmoothKernelOp`) -/

/-- Canonical kernel `K₀(x, y) := (S δ_y)(x)` attached to an `IsCompactSmoothingOp`. -/
private def canonicalKernel
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S)
    (x y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  FourierRadon.toBoundedContinuous (le_refl 0)
    (hS.toCLM 0 ((d : ℝ) + 2) (by positivity)
      (deltaSpectralBarron (M := (d : ℝ) + 2) (by linarith) y).1).1 x

private theorem canonicalKernel_test
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S) (y : EuclideanSpace ℝ (Fin d)) :
    ∃ φ_y : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ),
      tsupport (φ_y : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_out ∧
      (toSchwartz φ_y : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = S (TemperedDistribution.delta y) ∧
      ∀ x, canonicalKernel hS x y = φ_y x := by
  obtain ⟨φ_y, hφ_supp, hφ_eq⟩ := hS.maps_to_test (TemperedDistribution.delta y)
  refine ⟨φ_y, hφ_supp, hφ_eq, fun x => ?_⟩
  apply toBoundedContinuous_eq_test_of_toDistribution_eq (le_refl 0) _ φ_y
  rw [hφ_eq]
  have h1 := hS.toCLM_toDistribution 0 ((d : ℝ) + 2) (by positivity)
    (deltaSpectralBarron (M := (d : ℝ) + 2) (by linarith) y).1
  have h2 : (deltaSpectralBarron (M := (d : ℝ) + 2) (by linarith) y).1.toDistribution =
      TemperedDistribution.delta y :=
    deltaSpectralBarron_toDistribution (M := (d : ℝ) + 2) (by linarith) y
  exact (h1.trans (congrArg S h2)).symm

private theorem canonicalKernel_indep
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S)
    (t M : ℝ) (ht : 0 ≤ t) (hM_gt : (d : ℝ) < M) (hM_nn : 0 ≤ M)
    (x y : EuclideanSpace ℝ (Fin d)) :
    canonicalKernel hS x y = FourierRadon.toBoundedContinuous ht
      (hS.toCLM t M hM_nn (deltaSpectralBarron hM_gt y).1).1 x := by
  obtain ⟨φ_y, _, hφ_eq, hK₀_eq⟩ := canonicalKernel_test hS y
  rw [hK₀_eq x]
  symm
  apply toBoundedContinuous_eq_test_of_toDistribution_eq ht _ φ_y
  rw [hφ_eq]
  have h1 := hS.toCLM_toDistribution t M hM_nn (deltaSpectralBarron hM_gt y).1
  have h2 : (deltaSpectralBarron hM_gt y).1.toDistribution = TemperedDistribution.delta y :=
    deltaSpectralBarron_toDistribution hM_gt y
  exact (h1.trans (congrArg S h2)).symm

private theorem canonicalKernel_smooth
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S) :
    ContDiff ℝ ∞ (Function.uncurry (canonicalKernel hS)) := by
  rw [contDiff_infty]
  intro n
  let t_n : ℝ := (n : ℝ) + 1
  let M_n : ℝ := (d : ℝ) + (n : ℝ) + 2
  have ht_nn : 0 ≤ t_n := by dsimp only [t_n]; positivity
  have hMn_gt : (d : ℝ) < M_n := by dsimp only [M_n]; linarith
  have hMn_nn : 0 ≤ M_n := by dsimp only [M_n]; positivity
  let E := EuclideanSpace ℝ (Fin d)
  let B := FourierRadon t_n E
  let g₁ : E → (B →L[ℂ] ℂ) := evalWeightedCLM t_n (r := 0) (C := 1) (P := fun _ => (1 : ℂ))
    zero_le_one ht_nn measurable_const (fun ξ => by simp [weight_zero_order])
  have hg₁_cd : ContDiff ℝ (n : ℕ) g₁ :=
    contDiff_evalWeightedCLM n (r := 0) (C := 1) (P := fun _ => (1 : ℂ)) zero_le_one
      (by dsimp only [t_n]; linarith) measurable_const (fun ξ => by simp [weight_zero_order])
  let T_n : SpectralBarron (-M_n) E →L[ℂ] B :=
    (SpectralBarron.inclusion t_n).toContinuousLinearMap.comp
      ((hS.toCLM t_n M_n hMn_nn).comp (SpectralBarron.inclusion (-M_n)).toContinuousLinearMap)
  let g₂ : E → B := fun y => T_n (deltaSpectralBarron hMn_gt y)
  have hle_inf : ((n : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
    exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  have hg₂_cd : ContDiff ℝ (n : ℕ) g₂ :=
    ((T_n.restrictScalars ℝ).contDiff.of_le hle_inf).comp
      (contDiff_deltaSpectralBarron n (M := M_n) (by dsimp only [M_n]; linarith))
  have hbil : ContDiff ℝ ∞ (fun p : (B →L[ℂ] ℂ) × B => p.1 p.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := B) (F := ℂ)).contDiff.restrict_scalars ℝ
  have hpair_cd : ContDiff ℝ (n : ℕ) (fun p : E × E => (g₁ p.1, g₂ p.2)) :=
    (hg₁_cd.comp contDiff_fst).prodMk (hg₂_cd.comp contDiff_snd)
  have hcomp_cd : ContDiff ℝ (n : ℕ) (fun p : E × E => g₁ p.1 (g₂ p.2)) :=
    (hbil.of_le hle_inf).comp hpair_cd
  have heq : Function.uncurry (canonicalKernel hS) = fun p : E × E => g₁ p.1 (g₂ p.2) := by
    funext ⟨x, y⟩
    change canonicalKernel hS x y = g₁ x (g₂ y)
    rw [canonicalKernel_indep hS t_n M_n ht_nn hMn_gt hMn_nn x y]
    exact (evalWeightedCLM_one_eq_toBoundedContinuous ht_nn x (g₂ y)).symm
  rw [heq]
  exact hcomp_cd

private theorem canonicalKernel_test_pairing
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S)
    (ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    S (toSchwartz ψ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) φ =
      ∫ y, ψ y * (∫ x, φ x * canonicalKernel hS x y) := by
  let M₀ : ℝ := (d : ℝ) + 2
  have hM₀_gt : (d : ℝ) < M₀ := by dsimp only [M₀]; linarith
  have hM₀_nn : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hδ_cont : Continuous (fun y => (deltaSpectralBarron (d := d) (M := M₀) hM₀_gt y).1) := by
    have h0 := contDiff_deltaSpectralBarron 0 (d := d) (M := M₀) (by dsimp only [M₀]; push_cast; linarith)
    rw [Nat.cast_zero, contDiff_zero] at h0
    exact (SpectralBarron.inclusion (-M₀)).continuous.comp h0
  let f_int : EuclideanSpace ℝ (Fin d) → FourierRadon (-M₀) (EuclideanSpace ℝ (Fin d)) :=
    fun y => ψ y • (deltaSpectralBarron hM₀_gt y).1
  have hf_cont : Continuous f_int := ψ.contDiff.continuous.smul hδ_cont
  have hf_cs : HasCompactSupport f_int :=
    HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy => by
      by_contra hn
      exact hy (by dsimp only [f_int]; rw [image_eq_zero_of_notMem_tsupport hn, zero_smul])
  have hf_int : Integrable f_int volume := hf_cont.integrable_of_hasCompactSupport hf_cs
  let I_ψ : FourierRadon (-M₀) (EuclideanSpace ℝ (Fin d)) := ∫ y, f_int y
  have hI_dist : I_ψ.toDistribution = (toSchwartz ψ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    ext χ
    let L_χ : FourierRadon (-M₀) (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
      (evalDistCLM (-M₀) χ).restrictScalars ℝ
    have hcomm := L_χ.integral_comp_comm hf_int
    have hLHS : I_ψ.toDistribution χ = L_χ I_ψ := (evalDistCLM_apply (-M₀) χ I_ψ).symm
    rw [hLHS, ← hcomm]
    have hpt : (fun y => L_χ (f_int y)) = fun y => ψ y * χ y := by
      funext y
      change evalDistCLM (-M₀) χ (ψ y • (deltaSpectralBarron hM₀_gt y).1) = ψ y * χ y
      rw [evalDistCLM_apply, fourierRadon_toDistribution_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      have hd : (deltaSpectralBarron hM₀_gt y).1.toDistribution = TemperedDistribution.delta y :=
        deltaSpectralBarron_toDistribution hM₀_gt y
      rw [hd]
      rfl
    rw [hpt, SchwartzMap.coe_apply]
    congr 1; funext y; rw [toSchwartz_apply, smul_eq_mul, mul_comm]
  let L_Sφ : FourierRadon (-M₀) (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
    ((evalDistCLM 0 φ).comp
      ((SpectralBarron.inclusion 0).toContinuousLinearMap.comp
        (hS.toCLM 0 M₀ hM₀_nn))).restrictScalars ℝ
  have hcommS := L_Sφ.integral_comp_comm hf_int
  have hLHS : S (toSchwartz ψ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) φ = L_Sφ I_ψ := by
    rw [← hI_dist]
    have h1 := hS.toCLM_toDistribution 0 M₀ hM₀_nn I_ψ
    have h2 : L_Sφ I_ψ = (hS.toCLM 0 M₀ hM₀_nn I_ψ).toDistribution φ :=
      evalDistCLM_apply 0 φ (hS.toCLM 0 M₀ hM₀_nn I_ψ).1
    rw [h2, h1]
  rw [hLHS, ← hcommS]
  congr 1; funext y
  have hy1 : L_Sφ (f_int y) = (hS.toCLM 0 M₀ hM₀_nn (f_int y)).toDistribution φ :=
    evalDistCLM_apply 0 φ (hS.toCLM 0 M₀ hM₀_nn (f_int y)).1
  rw [hy1, hS.toCLM_toDistribution]
  have hfy_dist : (f_int y).toDistribution = ψ y • TemperedDistribution.delta y := by
    change (ψ y • (deltaSpectralBarron hM₀_gt y).1).toDistribution = _
    rw [fourierRadon_toDistribution_smul]
    exact congrArg (fun T => ψ y • T) (deltaSpectralBarron_toDistribution hM₀_gt y)
  rw [hfy_dist, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  congr 1
  obtain ⟨φ_y, _, hφ_eq, hK₀_eq⟩ := canonicalKernel_test hS y
  rw [← hφ_eq, SchwartzMap.coe_apply]
  congr 1; funext x; rw [hK₀_eq x, toSchwartz_apply, smul_eq_mul]

private theorem canonicalKernel_fourierRadon_pairing
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    {K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hKloc_eq : ∀ x y, K_loc x y = η y * canonicalKernel hS x y)
    (hKloc_sm : ContDiff ℝ ∞ (Function.uncurry K_loc))
    (hKloc_supp₁ : ∀ x ∉ K_out, ∀ y, K_loc x y = 0)
    (hKloc_supp₂ : ∀ x, ∀ y ∉ tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ), K_loc x y = 0)
    {M : ℝ} (hM : 0 ≤ M) (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    S (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ) wM.toDistribution) φ =
      wM.toDistribution (kernelTransposeSchwartz hS.isCompact_out η.hasCompactSupport
        hKloc_sm hKloc_supp₁ hKloc_supp₂ φ) := by
  let c : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)) :=
    WeightedMeasure.toFinite (FourierRadon.fourierMeasure wM)
  haveI : IsFiniteMeasure c.variation := Barron.ComplexMeasure.isFiniteMeasure_variation c
  let F_ξ : EuclideanSpace ℝ (Fin d) → FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) :=
    fun ξ => ((c.rnDeriv c.variation ξ) * (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * (weight M ξ : ℂ))) •
      (testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ))).1
  have hF_meas : AEStronglyMeasurable F_ξ c.variation := by
    have h1 : StronglyMeasurable (c.rnDeriv c.variation) :=
      Barron.ComplexMeasure.stronglyMeasurable_rnDeriv c c.variation
    have h2 : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * (weight M ξ : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_weight M))
    have h3 : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ))).1) :=
      (SpectralBarron.inclusion (-M)).continuous.comp (continuous_testToSpectralBarron_cutoffPlaneWave hM η)
    exact (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable).smul h3.aestronglyMeasurable
  let B_F : ℝ := ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ M * ‖testToSpectralBarron M η‖
  have hF_int : Integrable F_ξ c.variation := by
    refine Integrable.of_bound hF_meas B_F ?_
    filter_upwards [Barron.ComplexMeasure.norm_rnDeriv_variation_ae c] with ξ hξ
    dsimp only [F_ξ]
    rw [norm_smul, norm_mul, hξ, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * Real.pi) ^ d)⁻¹),
      Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    have hbd : ‖(testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ))).1‖ ≤
        Real.sqrt 2 ^ M * weight (-M) ξ * ‖testToSpectralBarron M η‖ :=
      norm_testToSpectralBarron_cutoffPlaneWave_le hM η ξ
    calc
      ((2 * Real.pi) ^ d)⁻¹ * weight M ξ *
          ‖(testToSpectralBarron (-M) (cutoffPlaneWave η (-ξ))).1‖
          ≤ ((2 * Real.pi) ^ d)⁻¹ * weight M ξ *
              (Real.sqrt 2 ^ M * weight (-M) ξ * ‖testToSpectralBarron M η‖) :=
            mul_le_mul_of_nonneg_left hbd
              (mul_nonneg (by positivity) (weight_nonneg _ _))
      _ = ((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ M * (weight M ξ * weight (-M) ξ) *
            ‖testToSpectralBarron M η‖ := by ring
      _ = B_F := by rw [← weight_add, add_neg_cancel, weight_zero_order, mul_one]
  let J : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) := ∫ ξ, F_ξ ξ ∂c.variation
  have hJ_dist : J.toDistribution =
      TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ) wM.toDistribution := by
    ext χ
    let L_χ : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
      (evalDistCLM (-M) χ).restrictScalars ℝ
    have hcomm := L_χ.integral_comp_comm hF_int
    have hLHS : J.toDistribution χ = L_χ J := (evalDistCLM_apply (-M) χ J).symm
    rw [hLHS, ← hcomm]
    rw [TemperedDistribution.smulLeftCLM_apply_apply,
      FourierRadon.toDistribution_eq_inverseFourier,
      Fourier.angularFourierDistribution_symm_apply,
      WeightedMeasure.toTemperedDistribution_apply]
    congr 1; funext ξ
    have hξ_eval : L_χ (F_ξ ξ) =
        ((c.rnDeriv c.variation ξ) * (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * (weight M ξ : ℂ))) *
          ((toSchwartz (cutoffPlaneWave η (-ξ)) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) χ) := by
      change evalDistCLM (-M) χ (F_ξ ξ) = _
      rw [evalDistCLM_apply]
      dsimp only [F_ξ]
      rw [fourierRadon_toDistribution_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      rfl
    rw [hξ_eval, neg_neg, SchwartzMap.coe_apply, Fourier.angularFourier_symm_apply_eq_integral,
      finrank_euclideanSpace_fin, Complex.real_smul]
    have hint_eq : (∫ y, χ y • (toSchwartz (cutoffPlaneWave η (-ξ)) y)) =
        ∫ y, Complex.exp (Complex.I * (inner ℝ y ξ : ℂ)) *
          (SchwartzMap.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ) χ) y := by
      congr 1; funext y
      rw [toSchwartz_apply, cutoffPlaneWave_apply, neg_neg, smul_eq_mul, Fourier.planeWave,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test η), smul_eq_mul]
      ring
    rw [hint_eq]
    ring
  let L_Sφ : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℂ :=
    ((evalDistCLM 0 φ).comp
      ((SpectralBarron.inclusion 0).toContinuousLinearMap.comp
        (hS.toCLM 0 M hM))).restrictScalars ℝ
  have hcommS := L_Sφ.integral_comp_comm hF_int
  have hLHS : S (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)
      wM.toDistribution) φ = L_Sφ J := by
    rw [← hJ_dist]
    have h1 := hS.toCLM_toDistribution 0 M hM J
    have h2 : L_Sφ J = (hS.toCLM 0 M hM J).toDistribution φ :=
      evalDistCLM_apply 0 φ (hS.toCLM 0 M hM J).1
    rw [h2, h1]
  rw [hLHS, ← hcommS, FourierRadon.toDistribution_eq_inverseFourier,
    Fourier.angularFourierDistribution_symm_apply, WeightedMeasure.toTemperedDistribution_apply]
  congr 1; funext ξ
  have hξ_S : L_Sφ (F_ξ ξ) = (hS.toCLM 0 M hM (F_ξ ξ)).toDistribution φ :=
    evalDistCLM_apply 0 φ (hS.toCLM 0 M hM (F_ξ ξ)).1
  rw [hξ_S, hS.toCLM_toDistribution]
  have hF_dist : (F_ξ ξ).toDistribution =
      ((c.rnDeriv c.variation ξ) * (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * (weight M ξ : ℂ))) •
        (toSchwartz (cutoffPlaneWave η (-ξ)) : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    dsimp only [F_ξ]
    rw [fourierRadon_toDistribution_smul]
    rfl
  rw [hF_dist, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    canonicalKernel_test_pairing hS (cutoffPlaneWave η (-ξ)) φ,
    neg_neg, Fourier.angularFourier_symm_apply_eq_integral, finrank_euclideanSpace_fin, Complex.real_smul]
  have hinner : (∫ y, cutoffPlaneWave η (-ξ) y * ∫ x, φ x * canonicalKernel hS x y) =
      ∫ y, Complex.exp (Complex.I * (inner ℝ y ξ : ℂ)) *
        kernelTransposeSchwartz hS.isCompact_out η.hasCompactSupport
          hKloc_sm hKloc_supp₁ hKloc_supp₂ φ y := by
    congr 1; funext y
    rw [cutoffPlaneWave_apply, neg_neg, Fourier.planeWave, kernelTransposeSchwartz_apply]
    rw [show (∫ x, φ x * K_loc x y) = η y * ∫ x, φ x * canonicalKernel hS x y by
      rw [← integral_const_mul]; congr 1; funext x; rw [hKloc_eq x y]; ring]
    ring
  rw [hinner]
  ring

/-- **Main Bridge Theorem (`IsCompactSmoothingOp` → `IsSmoothKernelOp`)**:
Given any compactly supported smoothing operator `S` (`IsCompactSmoothingOp K_out S`) and any
smooth compactly supported input cutoff `η ∈ 𝓓(⊤, ℂ)`, the input-localized operator
`S_η(w) := S(η w)` admits a smooth compactly supported integral kernel
`K_loc ∈ C_c^∞(K_out × tsupport η)` (explicitly `K_loc(x, y) = η(y) (S δ_y)(x)`) such that
`IsSmoothKernelOp K_out (tsupport η) K_loc S_η` holds on **all** of `𝓢'(ℝ^d)`. -/
theorem exists_isSmoothKernelOp_of_isCompactSmoothingOp
    {K_out : Set (EuclideanSpace ℝ (Fin d))}
    {S : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (hS : IsCompactSmoothingOp K_out S)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ)) :
    ∃ K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ,
      IsSmoothKernelOp K_out (tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)) K_loc
        (S.comp (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap) := by
  let K_in : Set (EuclideanSpace ℝ (Fin d)) := tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)
  have hKin : IsCompact K_in := η.hasCompactSupport
  let K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x y => η y * canonicalKernel hS x y
  have hKloc_sm : ContDiff ℝ ∞ (Function.uncurry K_loc) :=
    (η.contDiff.comp contDiff_snd).mul (canonicalKernel_smooth hS)
  have hKloc_supp₁ : ∀ x ∉ K_out, ∀ y, K_loc x y = 0 := fun x hx y => by
    obtain ⟨φ_y, hφ_supp, _, hK₀_eq⟩ := canonicalKernel_test hS y
    dsimp only [K_loc]
    rw [hK₀_eq x, image_eq_zero_of_notMem_tsupport (fun hm => hx (hφ_supp hm)), mul_zero]
  have hKloc_supp₂ : ∀ x, ∀ y ∉ K_in, K_loc x y = 0 := fun x y hy => by
    dsimp only [K_loc]; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  obtain ⟨η₂, _, U_η, _, hKin_Uη, _, hη₂1⟩ :=
    exists_cutoff_eq_one_on_compact (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) hKin (subset_univ _)
  refine ⟨K_loc, ⟨hS.isCompact_out, hKin, hKloc_sm, hKloc_supp₁, hKloc_supp₂, fun w φ => ?_⟩⟩
  obtain ⟨M, hM0, _, hdens⟩ :=
    exists_neg_order_hasFourierDensity_cutoff η₂ (restrictTempered ⊤ w)
  let wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d)) :=
    fourierRadonOfDensity (cutoffTempered η₂ (restrictTempered ⊤ w)) hdens
  have hwM_eq : wM.toDistribution =
      TemperedDistribution.smulLeftCLM ℂ (η₂ : EuclideanSpace ℝ (Fin d) → ℂ) w := by
    change cutoffTempered η₂ (restrictTempered ⊤ w) = _
    exact cutoffTempered_restrictTempered η₂ w
  have hsmul_eq : TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ) w =
      TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ) wM.toDistribution := by
    ext ψ
    rw [hwM_eq, TemperedDistribution.smulLeftCLM_apply_apply,
      TemperedDistribution.smulLeftCLM_apply_apply, TemperedDistribution.smulLeftCLM_apply_apply]
    congr 1; ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test η),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test η₂),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test η)]
    simp only [smul_eq_mul]
    by_cases hy : y ∈ K_in
    · rw [hη₂1 y (hKin_Uη hy), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  change S (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ) w) φ = _
  rw [hsmul_eq,
    canonicalKernel_fourierRadon_pairing hS η (fun _ _ => rfl) hKloc_sm hKloc_supp₁ hKloc_supp₂ hM0 wM φ,
    hwM_eq, TemperedDistribution.smulLeftCLM_apply_apply]
  congr 1; ext y
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test η₂), smul_eq_mul]
  by_cases hy : y ∈ K_in
  · rw [hη₂1 y (hKin_Uη hy), one_mul]
  · rw [kernelTransposeSchwartz_apply]
    have hzero : (∫ x, φ x * K_loc x y) = 0 := by
      simp [hKloc_supp₂ _ y hy]
    rw [hzero, mul_zero]

/-- **ProperPDO Local-Representation Adapter**: for EVERY `A : ProperPDO X m` and any cutoffs
`χ, ψ ∈ 𝓓(X, ℂ)` (`ψ = 1` near `tsupport χ`) and any input envelope cutoff `η ∈ 𝓓(⊤, ℂ)` equal
to `1` on `tsupport ψ`, `A`'s localized remainder in `A.local_rep χ ψ` admits an explicit
`IsSmoothKernelOp (tsupport χ) (tsupport η)` witness on **all** of `𝓢'(ℝ^d)`. -/
theorem ProperPDO.exists_local_rep_smoothKernel
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ} (A : ProperPDO X m)
    (χ ψ : 𝓓(X, ℂ))
    (hψ : ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧
      tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U ∧ ∀ x ∈ U, ψ x = 1)
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (hη1 : ∀ x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ), η x = 1) :
    ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
      (S_ker : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      IsSmoothKernelOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)) K_loc S_ker ∧
      ∀ u : ComplexDistribution X,
        cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
          classicalQuantizationDistributionCLM (isClassicalSymbol_cutoffSymbol A.isLocalSymbol χ)
            (cutoffTempered ψ u) + S_ker (cutoffTempered ψ u) := by
  obtain ⟨S, hS, hrep⟩ := A.local_rep χ ψ hψ
  obtain ⟨K_loc, hS_ker⟩ := exists_isSmoothKernelOp_of_isCompactSmoothingOp hS η
  let S_ker := S.comp (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap
  refine ⟨K_loc, S_ker, hS_ker, fun u => ?_⟩
  have hcut_eq : TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)
      (cutoffTempered ψ u) = cutoffTempered ψ u := by
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_apply, cutoffTempered_apply]
    congr 1; ext y
    rw [cutoffToTestCLM_apply, cutoffToTestCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test η), smul_eq_mul]
    by_cases hy : y ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    · rw [hη1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  change _ = _ + S (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)
    (cutoffTempered ψ u))
  rw [hcut_eq]
  exact hrep u

/-- **ProperPDO Off-Diagonal Adapter**: for EVERY `A : ProperPDO X m`, disjointly supported
cutoffs `χ, ψ ∈ 𝓓(X, ℂ)`, and any input envelope cutoff `η ∈ 𝓓(⊤, ℂ)` equal to `1` on
`tsupport ψ`, `A.off_diag χ ψ` admits an explicit `IsSmoothKernelOp` witness on `𝓢'(ℝ^d)`. -/
theorem ProperPDO.exists_off_diag_smoothKernel
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ} (A : ProperPDO X m)
    (χ ψ : 𝓓(X, ℂ))
    (hdisj : Disjoint (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
      (tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)))
    (η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℂ))
    (hη1 : ∀ x ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ), η x = 1) :
    ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
      (S_ker : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      IsSmoothKernelOp (tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport (η : EuclideanSpace ℝ (Fin d) → ℂ)) K_loc S_ker ∧
      ∀ u : ComplexDistribution X,
        cutoffTempered χ (A.op (mulSmoothDist (ψ : EuclideanSpace ℝ (Fin d) → ℂ) ψ.contDiff.contDiffOn u)) =
          S_ker (cutoffTempered ψ u) := by
  obtain ⟨S, hS, hrep⟩ := A.off_diag χ ψ hdisj
  obtain ⟨K_loc, hS_ker⟩ := exists_isSmoothKernelOp_of_isCompactSmoothingOp hS η
  let S_ker := S.comp (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)).toLinearMap
  refine ⟨K_loc, S_ker, hS_ker, fun u => ?_⟩
  have hcut_eq : TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)
      (cutoffTempered ψ u) = cutoffTempered ψ u := by
    ext φ
    rw [TemperedDistribution.smulLeftCLM_apply_apply, cutoffTempered_apply, cutoffTempered_apply]
    congr 1; ext y
    rw [cutoffToTestCLM_apply, cutoffToTestCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_test η), smul_eq_mul]
    by_cases hy : y ∈ tsupport (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    · rw [hη1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]
  change _ = S (TemperedDistribution.smulLeftCLM ℂ (η : EuclideanSpace ℝ (Fin d) → ℂ)
    (cutoffTempered ψ u))
  rw [hcut_eq]
  exact hrep u

/-- Every smooth compactly supported kernel `K_loc ∈ C_c^∞(K₁ × K₂)` has a finite `C^J` bound. -/
theorem exists_hasFiniteSmoothKernelBound
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hsm : ContDiff ℝ ∞ (Function.uncurry K_loc))
    (hsupp₁ : ∀ x ∉ K₁, ∀ y, K_loc x y = 0)
    (hsupp₂ : ∀ x, ∀ y ∉ K₂, K_loc x y = 0)
    (J : ℕ) :
    ∃ B_K ≥ 0, HasFiniteSmoothKernelBound J B_K K_loc := by
  have hpair : ∀ (α β : Fin d → ℕ), ∃ B ≥ 0,
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖mixedPartial α β K_loc x y‖ ≤ B := by
    intro α β
    have hcont : Continuous (Function.uncurry (mixedPartial α β K_loc)) :=
      (contDiff_multiindexPartial_fst α (contDiff_multiindexPartial_snd β hsm)).continuous
    obtain ⟨B, hB⟩ := (hK₁.prod hK₂).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x y => ?_⟩
    by_cases hp : (x, y) ∈ K₁ ×ˢ K₂
    · exact (hB (x, y) hp).trans (le_max_left _ _)
    · have hzero : mixedPartial α β K_loc x y = 0 := by
        by_cases hx : x ∈ K₁
        · have hy : y ∉ K₂ := fun h => hp ⟨hx, h⟩
          have hloc : (fun z => multiindexPartial β (K_loc z) y) = 0 := by
            funext z
            have hloc_y : K_loc z =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin d) → ℂ) :=
              Filter.eventually_of_mem (hK₂.isClosed.isOpen_compl.mem_nhds hy) fun w hw =>
                hsupp₂ z w hw
            rw [multiindexPartial_eq_of_eventuallyEq hloc_y β, multiindexPartial_zero_function β]
            rfl
          rw [mixedPartial, hloc, multiindexPartial_zero_function α]; rfl
        · have hloc_x : (fun z => multiindexPartial β (K_loc z) y) =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem (hK₁.isClosed.isOpen_compl.mem_nhds hx) fun z hz => by
              change multiindexPartial β (K_loc z) y = 0
              have hfun : K_loc z = 0 := funext fun w => hsupp₁ z hz w
              rw [hfun, multiindexPartial_zero_function β]; rfl
          rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc_x α,
            multiindexPartial_zero_function α]; rfl
      rw [hzero, norm_zero]
      exact le_max_right _ _
  choose B_ab hBab0 hBab using hpair
  let S_idx : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    (boundedDegreeMultiindices d J) ×ˢ (boundedDegreeMultiindices d J)
  let B_K : ℝ := ∑ p ∈ S_idx, B_ab p.1 p.2
  refine ⟨B_K, Finset.sum_nonneg fun p _ => hBab0 p.1 p.2, fun α β hle x y => ?_⟩
  have hmem : (α, β) ∈ S_idx :=
    Finset.mem_product.mpr ⟨(mem_boundedDegreeMultiindices J α).mpr (by omega),
      (mem_boundedDegreeMultiindices J β).mpr (by omega)⟩
  exact (hBab α β x y).trans (Finset.single_le_sum (fun p _ => hBab0 p.1 p.2) hmem)

/-- Every local classical symbol admits a finite `HasFiniteSymbolBoundOn` on any compact subset. -/
private theorem exists_finiteSymbolBoundOn_of_local
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsLocalClassicalSymbol X m a)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKX : K ⊆ X) (J : ℕ) :
    ∃ B ≥ 0, HasFiniteSymbolBoundOn m K J B a := by
  choose C hC0 hC using fun α β => ha.2 K hK hKX α β
  let S_idx : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    (boundedDegreeMultiindices d J) ×ˢ (boundedDegreeMultiindices d J)
  let B : ℝ := ∑ p ∈ S_idx, C p.1 p.2
  refine ⟨B, Finset.sum_nonneg fun p _ => hC0 p.1 p.2, fun α β hle x hx ξ => ?_⟩
  have hmem : (α, β) ∈ S_idx :=
    Finset.mem_product.mpr ⟨(mem_boundedDegreeMultiindices J α).mpr (by omega),
      (mem_boundedDegreeMultiindices J β).mpr (by omega)⟩
  exact (hC α β x hx ξ).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun p _ => hC0 p.1 p.2) hmem) (weight_nonneg _ _))

/-! ### Part 6: Upgraded canonical public Theorem A.14 endpoint -/

/-- **Theorem A.14 (canonical source form with automatic `ProperPDO` smooth-kernel bridge)**:
For any `A : ProperPDO X m` non-characteristic at `(x₀, ξ₀)`, yields cutoffs `χ₀, χ₁, χ₂, ρ_U`,
neighborhoods `U₀, U₁, U₂, U, Γ`, compact `K_sym = tsupport ρ_U ⊆ U`, proper-input envelope
`K_in ⊆ X`, proper subcones `Γ₀ ⋐ Γ₁ ⋐ Γ`, and elliptic constants `(c, R)` such that:
1. Both `(A.10)` and `(A.11)` hold for `A`;
2. **(A.10) finite-seminorm & canonical smooth-kernel dependence**: for every compact `K ⊆ X` and
   orders `s, M` (`M ≥ 0`), produces fixed cutoffs `(ρ_K, U_K)` and fixed compact kernel support
   `K_ker₂` together with finite derivative orders `(J_a, J_K)` such that:
   - **Universal `ProperPDO` kernel bridge**: EVERY `A' : ProperPDO X m` (in particular `A`
     itself, with ZERO extra hypothesis) admits an explicit `IsSmoothKernelOp K_sym K_ker₂ K_loc S_A`
     witness with a finite `C^{J_K}` bound `B_K` realizing `A'.local_rep ρ_U ρ_K`;
   - **Uniform finite-seminorm constant**: for all `B, B_K ≥ 0`, there exists `C > 0` quantified
     BEFORE `∀ A' : ProperPDO X m` such that `(A.10)` holds with constant `C` for every elliptic `A'`
     with symbol seminorms `≤ B` on `K_sym` up to order `J_a` and localized smooth-kernel seminorms
     `≤ B_K` up to order `J_K` (so `B_K = 0` when the realization has zero smoothing remainder);
3. **(A.11) finite-seminorm & canonical smooth-kernel dependence**: the exact same universal
   `ProperPDO` bridge and uniform finite-seminorm estimate hold for the intrinsic local estimate
   `(A.11)` across all `A' : ProperPDO X m` whose proper input projection over `tsupport χ₁` lies
   in `K_in`. -/
theorem theorem_A_14_canonical {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) (hell : (x₀, ξ₀) ∉ A.characteristicSet) :
    ∃ (χ₀ χ₁ χ₂ ρ_U : 𝓓(X, ℂ))
      (U₀ U₁ U₂ U Γ K_sym K_in Γ₀ Γ₁ : Set (EuclideanSpace ℝ (Fin d))) (c R : ℝ),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      0 < c ∧ 0 < R ∧
      (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) ∧
      IsOpen U₀ ∧ x₀ ∈ U₀ ∧ U₀ ⊆ X ∧ (∀ x ∈ U₀, χ₀ x = 1) ∧
      tsupport (χ₀ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₁ ∧
      IsOpen U₁ ∧ U₁ ⊆ X ∧ (∀ x ∈ U₁, χ₁ x = 1) ∧
      IsCompact K_in ∧ K_in ⊆ X ∧
      IsOpen U₂ ∧ K_in ⊆ U₂ ∧ tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U₂ ∧ U₂ ⊆ X ∧
      (∀ x ∈ U₂, χ₂ x = 1) ∧
      IsCompact K_sym ∧ K_sym ⊆ U ∧
      tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ) = K_sym ∧
      IsProperSubcone Γ₀ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧ ξ₀ ∈ Γ₀ ∧
      -- (1) Compact-input (A.10) for `A`
      (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
        (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      -- (2) Intrinsic local (A.11) for `A`
      (∀ (s M : ℝ), 0 ≤ M →
        ∃ C > 0, ∀ (u : ComplexDistribution X)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = cutoffTempered χ₂ u →
          IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A.op u)) →
          IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
          conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
            C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A.op u)) + ‖wM‖)) ∧
      -- (3) Canonical smooth-kernel bridge & uniform finite-seminorm dependence for (A.10)
      (∀ (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKX : K ⊆ X)
        (s M : ℝ), 0 ≤ M →
          ∃ (ρ_K : 𝓓(X, ℂ)) (U_K K_ker₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
            IsOpen U_K ∧ K ⊆ U_K ∧ K_sym ⊆ U_K ∧ U_K ⊆ X ∧ (∀ x ∈ U_K, ρ_K x = 1) ∧
            IsCompact K_ker₂ ∧
            -- Universal `ProperPDO` kernel witness (applies to `A` and every `A' : ProperPDO X m`)
            (∀ A' : ProperPDO X m,
              ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
                (B_K : ℝ),
                0 ≤ B_K ∧
                IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                ∀ u : ComplexDistribution X,
                  cutoffTempered ρ_U
                    (A'.op (mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u)) =
                  classicalQuantizationDistributionCLM
                    (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                    (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) ∧
            -- Uniform finite-seminorm constant BEFORE `∀ A'`
            (∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
              ∃ C > 0, ∀ (A' : ProperPDO X m),
                (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A'.symbol x ξ‖) →
                HasFiniteSymbolBoundOn m K_sym J_a B A'.symbol →
                (∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                   (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
                  IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                  HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                  ∀ u : ComplexDistribution X,
                    cutoffTempered ρ_U
                      (A'.op (mulSmoothDist (ρ_K : EuclideanSpace ℝ (Fin d) → ℂ) ρ_K.contDiff.contDiffOn u)) =
                    classicalQuantizationDistributionCLM
                      (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                      (cutoffTempered ρ_K u) + S_A (cutoffTempered ρ_K u)) →
                ∀ (u : ComplexDistribution X) (huK : VanishesOutside u K)
                  (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                  wM.toDistribution = compactExtend u ⟨K, hK, hKX, huK⟩ →
                  IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) →
                  IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                  conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) + ‖wM‖))) ∧
      -- (4) Canonical smooth-kernel bridge & uniform finite-seminorm dependence for (A.11)
      (∀ (s M : ℝ), 0 ≤ M →
          ∃ (ρ₂ : 𝓓(X, ℂ)) (U_ρ₂ K_ker₂ : Set (EuclideanSpace ℝ (Fin d))) (J_a J_K : ℕ),
            IsOpen U_ρ₂ ∧ tsupport (χ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ U_ρ₂ ∧
            K_sym ⊆ U_ρ₂ ∧ U_ρ₂ ⊆ X ∧ (∀ x ∈ U_ρ₂, ρ₂ x = 1) ∧
            IsCompact K_ker₂ ∧
            -- Universal `ProperPDO` kernel witness (applies to `A` and every `A' : ProperPDO X m`)
            (∀ A' : ProperPDO X m,
              ∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
                (B_K : ℝ),
                0 ≤ B_K ∧
                IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                ∀ u : ComplexDistribution X,
                  cutoffTempered ρ_U
                    (A'.op (mulSmoothDist (ρ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ρ₂.contDiff.contDiffOn u)) =
                  classicalQuantizationDistributionCLM
                    (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                    (cutoffTempered ρ₂ u) + S_A (cutoffTempered ρ₂ u)) ∧
            -- Uniform finite-seminorm constant BEFORE `∀ A'`
            (∀ {B B_K : ℝ}, 0 ≤ B → 0 ≤ B_K →
              ∃ C > 0, ∀ (A' : ProperPDO X m),
                (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A'.symbol x ξ‖) →
                HasFiniteSymbolBoundOn m K_sym J_a B A'.symbol →
                (∀ u₁ u₂ : ComplexDistribution X,
                  (∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆ K_in → u₁ φ = u₂ φ) →
                  ∀ φ : 𝓓(X, ℂ), tsupport (φ : EuclideanSpace ℝ (Fin d) → ℂ) ⊆
                    tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ) → A'.op u₁ φ = A'.op u₂ φ) →
                (∃ (K_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
                   (S_A : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) →ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
                  IsSmoothKernelOp K_sym K_ker₂ K_loc S_A ∧
                  HasFiniteSmoothKernelBound J_K B_K K_loc ∧
                  ∀ u : ComplexDistribution X,
                    cutoffTempered ρ_U
                      (A'.op (mulSmoothDist (ρ₂ : EuclideanSpace ℝ (Fin d) → ℂ) ρ₂.contDiff.contDiffOn u)) =
                    classicalQuantizationDistributionCLM
                      (isClassicalSymbol_cutoffSymbol A'.isLocalSymbol ρ_U)
                      (cutoffTempered ρ₂ u) + S_A (cutoffTempered ρ₂ u)) →
                ∀ (u : ComplexDistribution X)
                  (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
                  wM.toDistribution = cutoffTempered χ₂ u →
                  IsConicRadonFinite s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) →
                  IsConicRadonFinite (s + m) Γ₀ (cutoffFourierValue χ₀ u) ∧
                  conicRadonSeminorm (s + m) Γ₀ (cutoffFourierValue χ₀ u) ≤
                    C * (conicRadonSeminorm s Γ₁ (cutoffFourierValue χ₁ (A'.op u)) + ‖wM‖))) := by
  have hme : IsMicrolocallyElliptic X m A.symbol x₀ ξ₀ :=
    (notMem_characteristicSet_iff hx₀ hξ₀).mp hell
  rcases hme with ⟨_, _, U, Γ, hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, c, R, hc, hR, hbd⟩
  obtain ⟨χ₀, χ₁, ρ_U, U₀, U₁, K_sym, Γ₀, Γ₁,
    hU₀_open, hx₀U₀, hU₀U, hχ₀1, hχ₀U₁, hU₁_open, hU₁U, hχ₁1, _,
    hKsym_comp, hKsym_U, hρU_supp, hΓ₀₁, hΓ₁Γ, hξ₀Γ₀, hA10_unif, hA11_unif⟩ :=
    theorem_A_14_finite_seminorm hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR
  obtain ⟨K_in, hKin, hKinX, hprop_in_A⟩ :=
    A.proper_input (tsupport (χ₁ : EuclideanSpace ℝ (Fin d) → ℂ)) χ₁.hasCompactSupport χ₁.tsupport_subset
  obtain ⟨χ₂, U₂, hU₂_open, hKin_U₂, hχ₁_U₂, hU₂X, hχ₂1, hA11_Kin⟩ := hA11_unif K_in hKin hKinX
  refine ⟨χ₀, χ₁, χ₂, ρ_U, U₀, U₁, U₂, U, Γ, K_sym, K_in, Γ₀, Γ₁, c, R,
    hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, hc, hR, hbd,
    hU₀_open, hx₀U₀, hU₀U.trans hUX, hχ₀1, hχ₀U₁,
    hU₁_open, hU₁U.trans hUX, hχ₁1,
    hKin, hKinX, hU₂_open, hKin_U₂, hχ₁_U₂, hU₂X, hχ₂1,
    hKsym_comp, hKsym_U, hρU_supp, hΓ₀₁, hΓ₁Γ, hξ₀Γ₀, ?_, ?_, ?_, ?_⟩
  · -- (1) Compact-input (A.10) for `A` via its actual smooth-kernel witness
    intro K hK hKX s M hM
    obtain ⟨ρ_K, U_K, J_a, hUK_open, _, hKsym_UK, _, hρK1, hbd10⟩ := hA10_unif K hK hKX s M hM
    obtain ⟨η_K, _, V_K, _, hρK_VK, _, hηK1⟩ := exists_cutoff_eq_one_on_compact
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) ρ_K.hasCompactSupport (subset_univ _)
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨K_loc, S_A, hS_ker, hrep⟩ := A.exists_local_rep_smoothKernel ρ_U ρ_K
      ⟨U_K, hUK_open, hρU_supp ▸ hKsym_UK, hρK1⟩ η_K (fun x hx => hηK1 x (hρK_VK hx))
    rw [hρU_supp] at hS_ker
    obtain ⟨B_A, hBA, hA_bd⟩ := exists_finiteSymbolBoundOn_of_local
      A.isLocalSymbol hKsym_comp (hKsym_U.trans hUX) J_a
    obtain ⟨B_K, hBK, hK_bd⟩ := exists_hasFiniteSmoothKernelBound
      hS_ker.isCompact₁ hS_ker.isCompact₂ hS_ker.smooth hS_ker.support₁ hS_ker.support₂ J_K
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp η_K.hasCompactSupport t_S M
    obtain ⟨C, hC_pos, hC⟩ := hbd10 hBA (mul_nonneg hCker_pos.le hBK)
    refine ⟨C, hC_pos, hC A hbd hA_bd ⟨S_A, hrep, fun wM => ?_⟩⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hK_bd wM
    exact ⟨g.1, hg_dist, hg_le⟩
  · -- (2) Intrinsic local (A.11) for `A` via its actual smooth-kernel witness
    intro s M hM
    obtain ⟨ρ₂, U_ρ₂, J_a, hUρ₂_open, _, hKsym_Uρ₂, _, hρ₂1, hbd11⟩ := hA11_Kin s M hM
    obtain ⟨η₂, _, V₂, _, hρ₂_V₂, _, hη₂1⟩ := exists_cutoff_eq_one_on_compact
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) ρ₂.hasCompactSupport (subset_univ _)
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨K_loc, S_A, hS_ker, hrep⟩ := A.exists_local_rep_smoothKernel ρ_U ρ₂
      ⟨U_ρ₂, hUρ₂_open, hρU_supp ▸ hKsym_Uρ₂, hρ₂1⟩ η₂ (fun x hx => hη₂1 x (hρ₂_V₂ hx))
    rw [hρU_supp] at hS_ker
    obtain ⟨B_A, hBA, hA_bd⟩ := exists_finiteSymbolBoundOn_of_local
      A.isLocalSymbol hKsym_comp (hKsym_U.trans hUX) J_a
    obtain ⟨B_K, hBK, hK_bd⟩ := exists_hasFiniteSmoothKernelBound
      hS_ker.isCompact₁ hS_ker.isCompact₂ hS_ker.smooth hS_ker.support₁ hS_ker.support₂ J_K
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp η₂.hasCompactSupport t_S M
    obtain ⟨C, hC_pos, hC⟩ := hbd11 hBA (mul_nonneg hCker_pos.le hBK)
    refine ⟨C, hC_pos, hC A hbd hA_bd hprop_in_A ⟨S_A, hrep, fun wM => ?_⟩⟩
    obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hK_bd wM
    exact ⟨g.1, hg_dist, hg_le⟩
  · -- (3) Canonical smooth-kernel bridge & uniform finite-seminorm dependence for (A.10)
    intro K hK hKX s M hM
    obtain ⟨ρ_K, U_K, J_a, hUK_open, hK_UK, hKsym_UK, hUKX, hρK1, hbd10⟩ := hA10_unif K hK hKX s M hM
    obtain ⟨η_K, _, V_K, _, hρK_VK, _, hηK1⟩ := exists_cutoff_eq_one_on_compact
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) ρ_K.hasCompactSupport (subset_univ _)
    let K_ker₂ : Set (EuclideanSpace ℝ (Fin d)) := tsupport (η_K : EuclideanSpace ℝ (Fin d) → ℂ)
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp η_K.hasCompactSupport t_S M
    refine ⟨ρ_K, U_K, K_ker₂, J_a, J_K, hUK_open, hK_UK, hKsym_UK, hUKX, hρK1,
      η_K.hasCompactSupport, ?_, ?_⟩
    · intro A'
      obtain ⟨K_loc, S_A, hS_ker, hrep⟩ := A'.exists_local_rep_smoothKernel ρ_U ρ_K
        ⟨U_K, hUK_open, hρU_supp ▸ hKsym_UK, hρK1⟩ η_K (fun x hx => hηK1 x (hρK_VK hx))
      rw [hρU_supp] at hS_ker
      obtain ⟨B_K, hBK, hK_bd⟩ := exists_hasFiniteSmoothKernelBound
        hS_ker.isCompact₁ hS_ker.isCompact₂ hS_ker.smooth hS_ker.support₁ hS_ker.support₂ J_K
      exact ⟨K_loc, S_A, B_K, hBK, hS_ker, hK_bd, hrep⟩
    · intro B B_K hB hBK
      obtain ⟨C, hC_pos, hC⟩ := hbd10 hB (mul_nonneg hCker_pos.le hBK)
      refine ⟨C, hC_pos, fun A' hell' hA'_bd hK_rep => hC A' hell' hA'_bd ?_⟩
      rcases hK_rep with ⟨K_loc, S_A, hS_ker, hKloc_bd, hrep⟩
      refine ⟨S_A, hrep, fun wM => ?_⟩
      obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hKloc_bd wM
      exact ⟨g.1, hg_dist, hg_le⟩
  · -- (4) Canonical smooth-kernel bridge & uniform finite-seminorm dependence for (A.11)
    intro s M hM
    obtain ⟨ρ₂, U_ρ₂, J_a, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1, hbd11⟩ := hA11_Kin s M hM
    obtain ⟨η₂, _, V₂, _, hρ₂_V₂, _, hη₂1⟩ := exists_cutoff_eq_one_on_compact
      (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin d)))) ρ₂.hasCompactSupport (subset_univ _)
    let K_ker₂ : Set (EuclideanSpace ℝ (Fin d)) := tsupport (η₂ : EuclideanSpace ℝ (Fin d) → ℂ)
    let t_S : ℝ := max s (-max (M + m) 0)
    let J_K : ℕ := 2 * ⌈(|t_S| + (d : ℝ) + 1) / 2⌉₊ + 2 * ⌈M / 2⌉₊
    obtain ⟨C_ker, hCker_pos, hker_bd⟩ :=
      smoothKernelOp_fourierRadon_bound_of_finite_seminorm hKsym_comp η₂.hasCompactSupport t_S M
    refine ⟨ρ₂, U_ρ₂, K_ker₂, J_a, J_K, hUρ₂_open, hχ₂_Uρ₂, hKsym_Uρ₂, hUρ₂X, hρ₂1,
      η₂.hasCompactSupport, ?_, ?_⟩
    · intro A'
      obtain ⟨K_loc, S_A, hS_ker, hrep⟩ := A'.exists_local_rep_smoothKernel ρ_U ρ₂
        ⟨U_ρ₂, hUρ₂_open, hρU_supp ▸ hKsym_Uρ₂, hρ₂1⟩ η₂ (fun x hx => hη₂1 x (hρ₂_V₂ hx))
      rw [hρU_supp] at hS_ker
      obtain ⟨B_K, hBK, hK_bd⟩ := exists_hasFiniteSmoothKernelBound
        hS_ker.isCompact₁ hS_ker.isCompact₂ hS_ker.smooth hS_ker.support₁ hS_ker.support₂ J_K
      exact ⟨K_loc, S_A, B_K, hBK, hS_ker, hK_bd, hrep⟩
    · intro B B_K hB hBK
      obtain ⟨C, hC_pos, hC⟩ := hbd11 hB (mul_nonneg hCker_pos.le hBK)
      refine ⟨C, hC_pos, fun A' hell' hA'_bd hprop_in hK_rep => hC A' hell' hA'_bd hprop_in ?_⟩
      rcases hK_rep with ⟨K_loc, S_A, hS_ker, hKloc_bd, hrep⟩
      refine ⟨S_A, hrep, fun wM => ?_⟩
      obtain ⟨g, hg_dist, hg_le⟩ := hker_bd hBK hS_ker hKloc_bd wM
      exact ⟨g.1, hg_dist, hg_le⟩

end Barron.Microlocal

end
