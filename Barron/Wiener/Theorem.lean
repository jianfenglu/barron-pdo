module

public import Barron.Wiener.L1Algebra
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wiener's inverse theorem for the unitized `L¹` convolution algebra

Every character of the commutative unital complex Banach algebra
`UnitizedL1 E = ℂ ⊕ L¹(E, ℂ)` is either the character at infinity
`(c, f) ↦ c` or point evaluation `(c, f) ↦ c + ∫ e^{i x · ξ} f(ξ) dξ`
for some `x ∈ E`. Combined with Mathlib's Gelfand–Mazur theorem
(`WeakDual.CharacterSpace.exists_apply_eq_zero`), this proves Wiener's
theorem: `(c, f)` is invertible in `UnitizedL1 E` whenever `c ≠ 0` and
`c + ∫ e^{i x · ξ} f(ξ) dξ ≠ 0` for every `x ∈ E`.

In positive dimension, the Riemann–Lebesgue lemma automatically implies
`|c| ≥ δ` from a uniform pointwise lower bound `|c + ∫ e^{i x · ξ} f(ξ) dξ| ≥ δ`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Barron.Wiener

open Fourier

/-! ### Continuous characters of `(ℝ, +)` and `(E, +)` -/

/-- Every continuous group homomorphism `ℝ → 𝕊¹` has the form `t ↦ exp(i a t)`. -/
theorem continuous_hom_unit_circle_real {γ : ℝ → ℂ}
    (hcont : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hnorm : ∀ t : ℝ, ‖γ t‖ = 1) :
    ∃ a : ℝ, ∀ t : ℝ, γ t = Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) := by
  have hre_cont : Continuous (fun t : ℝ => (γ t).re) := Complex.continuous_re.comp hcont
  have hre0 : (γ 0).re = 1 := by rw [h0]; rfl
  have hnhds : ∀ᶠ u in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < (γ u).re :=
    (hre_cont.tendsto 0).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
  let I : ℂ := ∫ u in (0 : ℝ)..(δ / 2), γ u
  have hI_re_pos : 0 < I.re := by
    have hint : IntervalIntegrable γ volume 0 (δ / 2) := hcont.intervalIntegrable 0 (δ / 2)
    have hre_eq : I.re = ∫ u in (0 : ℝ)..(δ / 2), (γ u).re := by
      simpa only [I, Complex.reCLM_apply] using
        (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    rw [hre_eq]
    have hmono : (∫ _ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ)) ≤
        ∫ u in (0 : ℝ)..(δ / 2), (γ u).re := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hre_cont.intervalIntegrable 0 (δ / 2))
      intro u hu
      have hdist : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
        linarith [hu.2]
      exact (hδ hdist).le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hI_ne : I ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hI_re_pos
    exact lt_irrefl 0 hI_re_pos
  have hmul_eq (t : ℝ) : γ t * I =
      (∫ v in (0 : ℝ)..(t + δ / 2), γ v) - (∫ v in (0 : ℝ)..t, γ v) := by
    have h1 : γ t * I = ∫ u in (0 : ℝ)..(δ / 2), γ (t + u) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      exact (hadd t u).symm
    have h2 : (∫ u in (0 : ℝ)..(δ / 2), γ (t + u)) = ∫ v in t..(t + δ / 2), γ v := by
      simpa only [add_zero] using
        intervalIntegral.integral_comp_add_left γ t (a := 0) (b := δ / 2)
    have h3 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 t)
      (hcont.intervalIntegrable (μ := volume) t (t + δ / 2))
    rw [h1, h2]
    exact eq_sub_of_add_eq' h3
  let c : ℂ := (γ (δ / 2) - 1) / I
  have hderiv (t : ℝ) : HasDerivAt γ (c * γ t) t := by
    have hF1 : HasDerivAt (fun s : ℝ => ∫ v in (0 : ℝ)..s, γ v) (γ t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (μ := volume) 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    have hF2 : HasDerivAt (fun s : ℝ => ∫ v in (0 : ℝ)..(s + δ / 2), γ v) (γ (t + δ / 2)) t := by
      have hbase : HasDerivAt (fun s : ℝ => ∫ v in (0 : ℝ)..s, γ v) (γ (t + δ / 2)) (t + δ / 2) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable (μ := volume) 0 (t + δ / 2))
          (hcont.stronglyMeasurableAtFilter volume (𝓝 (t + δ / 2))) hcont.continuousAt
      have hlin : HasDerivAt (fun s : ℝ => s + δ / 2) 1 t := by
        simpa using (hasDerivAt_id t).add_const (δ / 2)
      simpa only [Function.comp_def, one_smul] using hbase.scomp t hlin
    have hmul_deriv : HasDerivAt (fun s : ℝ => γ s * I) (γ (t + δ / 2) - γ t) t := by
      have heq : (fun s : ℝ => γ s * I) =
          fun s : ℝ => (∫ v in (0 : ℝ)..(s + δ / 2), γ v) - (∫ v in (0 : ℝ)..s, γ v) :=
        funext hmul_eq
      rw [heq]
      exact hF2.sub hF1
    have hdiv := hmul_deriv.div_const I
    have hfun : (fun s : ℝ => γ s * I / I) = γ := by
      funext s
      exact mul_div_cancel_right₀ (γ s) hI_ne
    rw [hfun] at hdiv
    have hval : (γ (t + δ / 2) - γ t) / I = c * γ t := by
      rw [hadd, mul_comm (γ t) (γ (δ / 2))]
      simp only [c]
      ring
    rwa [hval] at hdiv
  let g : ℝ → ℂ := fun t => Complex.exp (-c * (t : ℂ)) * γ t
  have hg_deriv (t : ℝ) : HasDerivAt g 0 t := by
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-c * (s : ℂ)))
        (Complex.exp (-c * (t : ℂ)) * (-c)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -c * (s : ℂ)) (-c) t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-c)
      exact hlin.cexp
    have hprod := hexp.mul (hderiv t)
    have hzero : Complex.exp (-c * (t : ℂ)) * (-c) * γ t +
        Complex.exp (-c * (t : ℂ)) * (c * γ t) = 0 := by ring
    rwa [hzero] at hprod
  have hg_const : ∀ t : ℝ, g t = 1 := by
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
    simpa only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0, one_mul] using h
  have hγ_exp (t : ℝ) : γ t = Complex.exp (c * (t : ℂ)) := by
    have h := hg_const t
    simp only [g] at h
    calc
      γ t = Complex.exp (c * (t : ℂ)) * (Complex.exp (-c * (t : ℂ)) * γ t) := by
            rw [← mul_assoc, ← Complex.exp_add]
            have hz : c * (t : ℂ) + -c * (t : ℂ) = 0 := by ring
            rw [hz, Complex.exp_zero, one_mul]
      _ = Complex.exp (c * (t : ℂ)) * 1 := by rw [h]
      _ = Complex.exp (c * (t : ℂ)) := mul_one _
  have hre_zero : c.re = 0 := by
    have h1 : ‖Complex.exp c‖ = 1 := by
      have hn := hnorm 1
      rw [hγ_exp 1, Complex.ofReal_one, mul_one] at hn
      exact hn
    rw [Complex.norm_exp] at h1
    exact Real.exp_injective (by rw [h1, Real.exp_zero])
  refine ⟨c.im, fun t => ?_⟩
  rw [hγ_exp t]
  congr 1
  have hc_eq : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext
    · simp only [hre_zero, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero]
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
  conv_lhs => rw [hc_eq]
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Every continuous group homomorphism `E → 𝕊¹` on a finite-dimensional real
inner product space has the form `ξ ↦ exp(i ⟪x, ξ⟫)`. -/
theorem continuous_hom_unit_circle {γ : E → ℂ}
    (hcont : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ ξ η : E, γ (ξ + η) = γ ξ * γ η)
    (hnorm : ∀ ξ : E, ‖γ ξ‖ = 1) :
    ∃ x : E, ∀ ξ : E, γ ξ = planeWave ξ x := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ∃ a : ℝ, ∀ t : ℝ, γ (t • b i) = Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) := by
    apply continuous_hom_unit_circle_real
    · exact hcont.comp (continuous_id.smul continuous_const)
    · simpa only [zero_smul] using h0
    · intro s t
      rw [add_smul, hadd]
    · intro t
      exact hnorm (t • b i)
  choose a ha using hcoord
  refine ⟨∑ i, a i • b i, fun ξ => ?_⟩
  have hγ_sum : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (f : Fin (Module.finrank ℝ E) → E),
      γ (∑ i ∈ s, f i) = ∏ i ∈ s, γ (f i) := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using h0
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.prod_insert hk, hadd, ih]
  have hrepr : ∑ i, inner ℝ (b i) ξ • b i = ξ := b.sum_repr' ξ
  calc
    γ ξ = γ (∑ i, inner ℝ (b i) ξ • b i) := by rw [hrepr]
    _ = ∏ i, γ (inner ℝ (b i) ξ • b i) := hγ_sum _ _
    _ = ∏ i, Complex.exp (Complex.I * ((a i * inner ℝ (b i) ξ : ℝ) : ℂ)) := by
          apply Finset.prod_congr rfl
          intro i _
          exact ha i (inner ℝ (b i) ξ)
    _ = Complex.exp (∑ i, Complex.I * ((a i * inner ℝ (b i) ξ : ℝ) : ℂ)) :=
          (Complex.exp_sum _ _).symm
    _ = planeWave ξ (∑ i, a i • b i) := by
          unfold planeWave
          congr 1
          rw [← Finset.mul_sum, sum_inner]
          congr 1
          push_cast
          apply Finset.sum_congr rfl
          intro i _
          rw [real_inner_smul_left]
          push_cast
          rfl

/-! ### Character classification and Wiener's inverse theorem -/

variable [MeasurableSpace E] [BorelSpace E]

/-- Every character of `UnitizedL1 E` is either projection onto `constPart`
or Fourier evaluation at some point `x ∈ E`. -/
theorem characterSpace_classification (χ : WeakDual.characterSpace ℂ (UnitizedL1 E)) :
    (∀ a : UnitizedL1 E, χ a = a.constPart) ∨
      ∃ x : E, ∀ a : UnitizedL1 E, χ a = UnitizedL1.fourierEval a x := by
  let φ : UnitizedL1 E →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom χ
  have hφ_eq (a : UnitizedL1 E) : φ a = χ a := rfl
  have hsplit (a : UnitizedL1 E) :
      a = algebraMap ℂ (UnitizedL1 E) a.constPart + UnitizedL1.ofL1CLM a.funcPart := by
    apply UnitizedL1.ext <;> simp
  have hχ_split (a : UnitizedL1 E) :
      χ a = a.constPart + χ (UnitizedL1.ofL1CLM a.funcPart) := by
    calc
      χ a = φ a := rfl
      _ = φ (algebraMap ℂ (UnitizedL1 E) a.constPart + UnitizedL1.ofL1CLM a.funcPart) := by
            rw [← hsplit a]
      _ = a.constPart + χ (UnitizedL1.ofL1CLM a.funcPart) := by
            rw [map_add, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hφ_eq]
  by_cases hvanish : ∀ f : E →₁[volume] ℂ, χ (UnitizedL1.ofL1CLM f) = 0
  · left
    intro a
    rw [hχ_split a, hvanish a.funcPart, add_zero]
  · right
    push_neg at hvanish
    obtain ⟨f₀, hf₀⟩ := hvanish
    let γ : E → ℂ := fun τ => χ (UnitizedL1.ofL1CLM (l1Translate τ f₀)) / χ (UnitizedL1.ofL1CLM f₀)
    have hγ_mul (τ : E) (g : E →₁[volume] ℂ) :
        χ (UnitizedL1.ofL1CLM (l1Translate τ g)) = γ τ * χ (UnitizedL1.ofL1CLM g) := by
      have hmul : χ (UnitizedL1.ofL1CLM (l1Translate τ g)) * χ (UnitizedL1.ofL1CLM f₀) =
          χ (UnitizedL1.ofL1CLM (l1Translate τ f₀)) * χ (UnitizedL1.ofL1CLM g) := by
        calc
          χ (UnitizedL1.ofL1CLM (l1Translate τ g)) * χ (UnitizedL1.ofL1CLM f₀)
            = φ (UnitizedL1.ofL1CLM (l1Translate τ g) * UnitizedL1.ofL1CLM f₀) :=
                (map_mul φ _ _).symm
          _ = φ (UnitizedL1.ofL1CLM (l1Conv (l1Translate τ g) f₀)) := by
                rw [UnitizedL1.ofL1CLM_mul]
          _ = φ (UnitizedL1.ofL1CLM (l1Conv (l1Translate τ f₀) g)) := by
                rw [l1Conv_l1Translate_left, l1Conv_l1Translate_left, l1Conv_comm]
          _ = φ (UnitizedL1.ofL1CLM (l1Translate τ f₀) * UnitizedL1.ofL1CLM g) := by
                rw [UnitizedL1.ofL1CLM_mul]
          _ = χ (UnitizedL1.ofL1CLM (l1Translate τ f₀)) * χ (UnitizedL1.ofL1CLM g) :=
                map_mul φ _ _
      simp only [γ]
      rw [div_mul_eq_mul_div, ← hmul, mul_div_cancel_right₀ _ hf₀]
    have hγ0 : γ 0 = 1 := by
      simp only [γ, l1Translate_zero, div_self hf₀]
    have hγadd (τ σ : E) : γ (τ + σ) = γ τ * γ σ := by
      have h := hγ_mul τ (l1Translate σ f₀)
      rw [← l1Translate_add] at h
      simp only [γ]
      rw [h, mul_div_assoc]
    have hγpow (τ : E) (n : ℕ) : γ (n • τ) = (γ τ) ^ n := by
      induction n with
      | zero => simpa only [zero_smul, pow_zero] using hγ0
      | succ n ih =>
        rw [add_smul, one_smul, hγadd, ih, pow_succ]
    have hγbound (τ : E) : ‖γ τ‖ ≤ ‖f₀‖ / ‖χ (UnitizedL1.ofL1CLM f₀)‖ := by
      simp only [γ, norm_div]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      calc
        ‖χ (UnitizedL1.ofL1CLM (l1Translate τ f₀))‖
          = ‖φ (UnitizedL1.ofL1CLM (l1Translate τ f₀))‖ := rfl
        _ ≤ ‖UnitizedL1.ofL1CLM (l1Translate τ f₀)‖ := AlgHom.norm_apply_le_self φ _
        _ = ‖l1Translate τ f₀‖ := by
              simp only [UnitizedL1.norm_def, UnitizedL1.ofL1CLM_constPart,
                UnitizedL1.ofL1CLM_funcPart, norm_zero, zero_add]
        _ = ‖f₀‖ := norm_l1Translate τ f₀
    have hγ_le_one (τ : E) : ‖γ τ‖ ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      let M : ℝ := ‖f₀‖ / ‖χ (UnitizedL1.ofL1CLM f₀)‖
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hgt) (M + 1)).exists
      have hle : ‖γ τ‖ ^ n ≤ M := by
        simpa only [← norm_pow, ← hγpow τ n] using hγbound (n • τ)
      linarith
    have hγnorm (τ : E) : ‖γ τ‖ = 1 := by
      apply le_antisymm (hγ_le_one τ)
      have hprod : ‖γ τ‖ * ‖γ (-τ)‖ = 1 := by
        rw [← norm_mul, ← hγadd, add_neg_cancel, hγ0, norm_one]
      have hneg := hγ_le_one (-τ)
      nlinarith [norm_nonneg (γ τ)]
    let L : (E →₁[volume] ℂ) →L[ℂ] ℂ := φ.toContinuousLinearMap.comp UnitizedL1.ofL1CLM
    have hL_apply (g : E →₁[volume] ℂ) : L g = χ (UnitizedL1.ofL1CLM g) := rfl
    have hγcont : Continuous γ :=
      (L.continuous.comp (continuous_l1Translate f₀)).div_const _
    obtain ⟨x, hx⟩ := continuous_hom_unit_circle hγcont hγ0 hγadd hγnorm
    refine ⟨x, fun a => ?_⟩
    rw [hχ_split a, UnitizedL1.fourierEval]
    congr 1
    have hg_eq : χ (UnitizedL1.ofL1CLM a.funcPart) * χ (UnitizedL1.ofL1CLM f₀) =
        fourierEvalL1 a.funcPart x * χ (UnitizedL1.ofL1CLM f₀) := by
      calc
        χ (UnitizedL1.ofL1CLM a.funcPart) * χ (UnitizedL1.ofL1CLM f₀)
          = φ (UnitizedL1.ofL1CLM a.funcPart * UnitizedL1.ofL1CLM f₀) := (map_mul φ _ _).symm
        _ = L (l1Conv a.funcPart f₀) := by rw [UnitizedL1.ofL1CLM_mul]; rfl
        _ = L (∫ τ : E, a.funcPart τ • l1Translate τ f₀ ∂(volume : Measure E)) := by
              rw [l1Conv_eq_integral_l1Translate]
        _ = ∫ τ : E, L (a.funcPart τ • l1Translate τ f₀) ∂(volume : Measure E) :=
              (L.integral_comp_comm (integrable_smul_l1Translate a.funcPart f₀)).symm
        _ = ∫ τ : E, a.funcPart τ * (planeWave τ x * χ (UnitizedL1.ofL1CLM f₀))
              ∂(volume : Measure E) := by
              apply integral_congr_ae
              exact ae_of_all _ fun τ => by
                dsimp only
                rw [map_smul, smul_eq_mul, hL_apply, hγ_mul, hx]
        _ = ∫ τ : E, (planeWave τ x * a.funcPart τ) * χ (UnitizedL1.ofL1CLM f₀)
              ∂(volume : Measure E) := by
              apply integral_congr_ae
              exact ae_of_all _ fun τ => by ring
        _ = fourierEvalL1 a.funcPart x * χ (UnitizedL1.ofL1CLM f₀) := integral_mul_const _ _
    exact mul_right_cancel₀ hf₀ hg_eq

/-- Wiener's inverse theorem for `UnitizedL1 E`: an element `(c, f)` is
invertible if and only if `c ≠ 0` and its Fourier transform is nonvanishing. -/
theorem isUnit_of_fourierEval_ne_zero {a : UnitizedL1 E}
    (hc : a.constPart ≠ 0) (heval : ∀ x : E, UnitizedL1.fourierEval a x ≠ 0) :
    IsUnit a := by
  by_contra hnu
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hnu
  rcases characterSpace_classification χ with hinf | ⟨x, hx⟩
  · exact hc ((hinf a).symm.trans hχ)
  · exact heval x ((hx a).symm.trans hχ)

/-- In positive dimension, a uniform pointwise lower bound on `fourierEval a`
forces the same lower bound on `‖a.constPart‖` via Riemann–Lebesgue. -/
theorem norm_constPart_ge_of_lower_bound (hpos : 0 < Module.finrank ℝ E)
    {a : UnitizedL1 E} {δ : ℝ} (hδ : ∀ x : E, δ ≤ ‖UnitizedL1.fourierEval a x‖) :
    δ ≤ ‖a.constPart‖ := by
  haveI : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hpos⟩⟩
  haveI : Nontrivial E := by
    let b := stdOrthonormalBasis ℝ E
    exact ⟨⟨b ⟨0, hpos⟩, 0, b.orthonormal.ne_zero ⟨0, hpos⟩⟩⟩
  have hnc : ¬ CompactSpace E := by
    intro hcomp
    have hbd : Bornology.IsBounded (Set.univ : Set E) := isCompact_univ.isBounded
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨C, hC⟩ := hbd.subset_closedBall (0 : E)
    have hnormv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let t : ℝ := (max C 0 + 1) / ‖v‖
    have hmem : t • v ∈ Metric.closedBall (0 : E) C := hC (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
    have hval : t * ‖v‖ = max C 0 + 1 := by
      simp only [t]
      field_simp [hnormv.ne']
    linarith [le_max_left C 0]
  haveI : NoncompactSpace E := ⟨fun h => hnc ⟨h⟩⟩
  have htend : Tendsto (fun x : E => ‖UnitizedL1.fourierEval a x‖)
      (cocompact E) (𝓝 ‖a.constPart‖) :=
    (UnitizedL1.tendsto_fourierEval_cocompact a).norm
  exact ge_of_tendsto htend (Eventually.of_forall hδ)

/-- Wiener's inverse theorem in positive dimension from a uniform positive
pointwise lower bound. -/
theorem isUnit_of_lower_bound (hpos : 0 < Module.finrank ℝ E)
    {a : UnitizedL1 E} {δ : ℝ} (hδpos : 0 < δ)
    (hδ : ∀ x : E, δ ≤ ‖UnitizedL1.fourierEval a x‖) :
    IsUnit a := by
  apply isUnit_of_fourierEval_ne_zero
  · intro hc
    have hle := norm_constPart_ge_of_lower_bound hpos hδ
    rw [hc, norm_zero] at hle
    linarith
  · intro x hx
    have hle := hδ x
    rw [hx, norm_zero] at hle
    linarith

end Barron.Wiener

end
