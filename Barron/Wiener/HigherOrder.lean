module

public import Barron.Wiener.SpectralAlgebra
public import Barron.Analysis.BoundedContinuousDerivative
public import Barron.Analysis.Weight
public import Barron.Analysis.WeightSchwartz
public import Barron.Fourier.Multiindex.Basic
public import Barron.Fourier.RadonOrder
public import Barron.Fourier.SpectralStrict
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Lemma 4.4: higher-order inverse closure in `A_k = ℂ + B^k(ℝ^d)`

This module proves Lemma 4.4 of the pinned manuscript (p. 17):
for every integer `k : ℕ`, if `h ∈ A_k = ℂ + B^k(ℝ^d)` is invertible in
`A_0 = ℂ + B^0(ℝ^d)`, then its inverse belongs to `A_k`.

The proof follows the paper's differentiation argument along each
coordinate direction `e_j`:
1. Every `u ∈ R̂^k(ℝ^d)` has `C^k` bounded continuous representative, with
   `m`-th derivative along `e_j` represented by `i^m D_j^m u` (`m ≤ k`).
2. Since `h` is `C^k` and nonvanishing, `q = h⁻¹` is `C^k`. Differentiating
   `h · q = 1` along `e_j` up to order `k` via the 1D Leibniz rule and
   using that `B^0` is an ideal in `A_0` shows by induction that every
   `∂_j^m q` (`1 ≤ m ≤ k`) is represented in `B^0`.
3. Passing to tempered distributions identifies `ξ_j^k ĝ(ξ)` with an `L¹`
   density for each `j`, and the pointwise bound
   `⟨ξ⟩^k ≤ (d + 1)^k (1 + ∑_j |ξ_j|^k)` upgrades `g` from `B^0` to `B^k`.

We also record the direct-sum norm `‖c + f‖_{A_k} = |c| + ‖f‖_{B^k}` and its
uniqueness in positive dimension `d ≥ 1`, while keeping the algebraic
inverse-closure statement valid for every `d : ℕ` (including `d = 0`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction SchwartzMap

namespace Barron.Wiener

open Fourier FourierRadon Differential

variable {d : ℕ}

/-! ### Coordinate weight domination -/

/-- Pure coordinate powers dominate the integer-order Japanese bracket:
`⟨ξ⟩^k ≤ (d + 1)^k · (1 + ∑_j |ξ_j|^k)`. -/
theorem weight_nat_le_coord_pow_sum (k : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weight (k : ℝ) ξ ≤ ((d + 1 : ℝ) ^ k) * (1 + ∑ j : Fin d, ‖ξ j‖ ^ k) := by
  have h1 : weight (1 : ℝ) ξ ≤ 1 + ∑ j : Fin d, ‖ξ j‖ := by
    have hsq_nonneg : 0 ≤ 1 + ∑ j : Fin d, ‖ξ j‖ :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => norm_nonneg _)
    have hsq : 1 + ‖ξ‖ ^ 2 ≤ (1 + ∑ j : Fin d, ‖ξ j‖) ^ 2 := by
      have hnorm_sq : ‖ξ‖ ^ 2 = ∑ j : Fin d, ‖ξ j‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)]
      have hsum_sq : ∑ j : Fin d, ‖ξ j‖ ^ 2 ≤ (∑ j : Fin d, ‖ξ j‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
      have hsum_nonneg : 0 ≤ ∑ j : Fin d, ‖ξ j‖ :=
        Finset.sum_nonneg fun j _ => norm_nonneg _
      rw [hnorm_sq]
      nlinarith
    unfold weight bracket
    rw [Real.rpow_one]
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hsq_nonneg])
  -- Handle `d = 0` and `d ≥ 1` uniformly using `insert 1` in the `Finset`.
  let S : Finset ℝ := insert (1 : ℝ) (Finset.univ.image (fun j : Fin d => ‖ξ j‖))
  let M' : ℝ := S.sup' (Finset.insert_nonempty _ _) id
  have h1_le_M : (1 : ℝ) ≤ M' := Finset.le_sup' id (Finset.mem_insert_self 1 _)
  have hcoord_le_M (j : Fin d) : ‖ξ j‖ ≤ M' :=
    Finset.le_sup' id (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun i : Fin d => ‖ξ i‖) (Finset.mem_univ j)))
  have hM_nonneg : 0 ≤ M' := zero_le_one.trans h1_le_M
  have hsum_le : 1 + ∑ j : Fin d, ‖ξ j‖ ≤ (d + 1 : ℝ) * M' := by
    have hs : ∑ j : Fin d, ‖ξ j‖ ≤ ∑ _j : Fin d, M' :=
      Finset.sum_le_sum fun j _ => hcoord_le_M j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hMpow_le : M' ^ k ≤ 1 + ∑ j : Fin d, ‖ξ j‖ ^ k := by
    obtain ⟨m, hmS, hmEq⟩ := Finset.exists_mem_eq_sup' (s := S) (Finset.insert_nonempty _ _) id
    have hM'eq : M' = m := hmEq
    rw [hM'eq]
    rcases Finset.mem_insert.mp hmS with rfl | hmImg
    · rw [one_pow]
      linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin d => ‖ξ j‖ ^ k)
        (fun j _ => pow_nonneg (norm_nonneg _) k)]
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmImg
      have hsingle : ‖ξ j‖ ^ k ≤ ∑ i : Fin d, ‖ξ i‖ ^ k :=
        Finset.single_le_sum (fun i _ => pow_nonneg (norm_nonneg _) k) (Finset.mem_univ j)
      linarith
  have hw_pow : weight (k : ℝ) ξ = weight (1 : ℝ) ξ ^ k := by
    unfold weight
    rw [Real.rpow_one, Real.rpow_natCast]
  rw [hw_pow]
  calc
    weight (1 : ℝ) ξ ^ k ≤ ((d + 1 : ℝ) * M') ^ k :=
      pow_le_pow_left₀ (weight_nonneg 1 ξ) (h1.trans hsum_le) k
    _ = ((d + 1 : ℝ) ^ k) * M' ^ k := mul_pow _ _ _
    _ ≤ ((d + 1 : ℝ) ^ k) * (1 + ∑ j : Fin d, ‖ξ j‖ ^ k) :=
      mul_le_mul_of_nonneg_left hMpow_le (by positivity)

/-! ### Coordinate differentiation of `FourierRadon k` representatives -/

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- One-step Fourier derivative along coordinate `j`, lowering order from
`n + 1` to `n`. -/
def coordDerivStep (n : ℕ) (j : Fin d)
    (u : FourierRadon ((n + 1 : ℕ) : ℝ) (EuclideanSpace ℝ (Fin d))) :
    FourierRadon (n : ℝ) (EuclideanSpace ℝ (Fin d)) :=
  multiindexDerivative (n : ℝ) (Pi.single j 1)
    (inclusion (by
      have ho : multiindexOrder (Pi.single j (1 : ℕ)) = 1 := by
        unfold multiindexOrder
        simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
      rw [ho]
      push_cast
      exact le_rfl) u)

theorem coordDerivStep_toDistribution (n : ℕ) (j : Fin d)
    (u : FourierRadon ((n + 1 : ℕ) : ℝ) (EuclideanSpace ℝ (Fin d))) :
    (coordDerivStep n j u).toDistribution =
      normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) u.toDistribution := by
  unfold coordDerivStep
  rw [multiindexDerivative_toDistribution, inclusion_toDistribution,
    multiindexDerivCLM_single, pow_one]

private theorem toBoundedContinuous_coordDerivStep_eq (n : ℕ) (j : Fin d)
    (u : FourierRadon ((n + 1 : ℕ) : ℝ) (EuclideanSpace ℝ (Fin d)))
    (c : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)))
    (hc : c = finiteFourierMeasure (Nat.cast_nonneg (n + 1)) u)
    (x : EuclideanSpace ℝ (Fin d)) :
    toBoundedContinuous (Nat.cast_nonneg n) (coordDerivStep n j u) x =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ ξ, (ξ j : ℂ) * Fourier.planeWave ξ x * c.rnDeriv c.variation ξ ∂c.variation := by
  have hvar : c.variation = (fourierMeasure u).1.variation := by
    rw [hc]
    exact variation_finiteFourierMeasure (Nat.cast_nonneg (n + 1)) u
  have hlt : (∫⁻ ξ, ENNReal.ofReal (weight ((n + 1 : ℕ) : ℝ) ξ) ∂c.variation) < ⊤ := by
    rw [hvar]
    exact (fourierMeasure u).2
  have hw_int : Integrable (fun ξ => weight ((n + 1 : ℕ) : ℝ) ξ) c.variation := by
    refine ⟨(continuous_weight _).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt ?_ hlt
    apply lintegral_mono
    intro ξ
    dsimp only
    rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (weight_nonneg _ _)]
  have ho : multiindexOrder (Pi.single j (1 : ℕ)) = 1 := by
    unfold multiindexOrder
    simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
  have hmon_int : Integrable (fun ξ => monomial (Pi.single j 1) ξ) c.variation := by
    refine hw_int.mono' (continuous_monomial _).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have hm := norm_monomial_le (Pi.single j 1) ξ
    rw [ho, Nat.cast_one] at hm
    exact hm.trans (weight_mono (by norm_cast; omega) ξ)
  have hcj_eq : finiteFourierMeasure (Nat.cast_nonneg n) (coordDerivStep n j u) =
      ComplexMeasure.density c (monomial (Pi.single j 1)) hmon_int := by
    apply LocalComplexMeasure.ofComplexMeasure_injective
    have hu_loc : (fourierMeasure u).1 = LocalComplexMeasure.ofComplexMeasure c := by
      rw [hc]
      exact (ofComplexMeasure_finiteFourierMeasure (Nat.cast_nonneg (n + 1)) u).symm
    have hstep_loc : (fourierMeasure (coordDerivStep n j u)).1 =
        LocalComplexMeasure.density (fourierMeasure u).1
          (monomial (Pi.single j 1)) (continuous_monomial _) := by
      unfold coordDerivStep
      rw [fourierMeasure_multiindexDerivative_val, fourierMeasure_inclusion_val]
    rw [ofComplexMeasure_finiteFourierMeasure, hstep_loc, hu_loc]
    exact (LocalComplexMeasure.ofComplexMeasure_density c (monomial (Pi.single j 1))
      (continuous_monomial _) hmon_int).symm
  rw [toBoundedContinuous_apply, hcj_eq, finrank_euclideanSpace_fin]
  congr 1
  rw [ComplexMeasure.integral_density c (monomial (Pi.single j 1)) hmon_int
    (fun ξ => Fourier.planeWave ξ x)]
  unfold ComplexMeasure.integral
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only
    rw [monomial_single, pow_one]
    ring

/-- The bounded continuous representative of `u ∈ R̂^{n+1}(ℝ^d)` has Fréchet
derivative along every vector `v` given by `∑ j, v_j · (i · (D_j u)(x))`. -/
theorem hasFDerivAt_toBoundedContinuous_succ (n : ℕ)
    (u : FourierRadon ((n + 1 : ℕ) : ℝ) (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z => toBoundedContinuous (Nat.cast_nonneg (n + 1)) u z)
      (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
        (Complex.I * toBoundedContinuous (Nat.cast_nonneg n) (coordDerivStep n j u) x)) x := by
  let c : MeasureTheory.ComplexMeasure (EuclideanSpace ℝ (Fin d)) :=
    finiteFourierMeasure (Nat.cast_nonneg (n + 1)) u
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := c.variation
  let r : EuclideanSpace ℝ (Fin d) → ℂ := c.rnDeriv ν
  let factor : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  have hrep : (fun z => toBoundedContinuous (Nat.cast_nonneg (n + 1)) u z) =
      fun z => factor * ∫ ξ, Fourier.planeWave ξ z * r ξ ∂ν := by
    funext z
    rw [toBoundedContinuous_apply]
    unfold ComplexMeasure.integral
    simp only [finrank_euclideanSpace_fin, factor, c, ν, r]
  have hweight_int : Integrable (fun ξ => weight ((n + 1 : ℕ) : ℝ) ξ * ‖r ξ‖) ν := by
    have hnorm_rn : ∀ᵐ ξ ∂ν, ‖r ξ‖ = 1 :=
      ComplexMeasure.norm_rnDeriv_variation_ae c
    have hvar : ν = (fourierMeasure u).1.variation :=
      variation_finiteFourierMeasure (Nat.cast_nonneg (n + 1)) u
    have hlt : (∫⁻ ξ, ENNReal.ofReal (weight ((n + 1 : ℕ) : ℝ) ξ) ∂ν) < ⊤ := by
      rw [hvar]
      exact (fourierMeasure u).2
    have hw_int : Integrable (fun ξ => weight ((n + 1 : ℕ) : ℝ) ξ) ν := by
      refine ⟨(continuous_weight _).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt ?_ hlt
      apply lintegral_mono
      intro ξ
      dsimp only
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (weight_nonneg _ _)]
    refine hw_int.congr ?_
    filter_upwards [hnorm_rn] with ξ hξ
    rw [hξ, mul_one]
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun z ξ => Fourier.planeWave ξ z * r ξ
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :=
    fun z ξ => (innerSL ℝ ξ).smulRight (Complex.I * Fourier.planeWave ξ z * r ξ)
  have hF_deriv (z ξ : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (fun w => F w ξ) (F' z ξ) z := by
    have hlin : HasFDerivAt (fun w => Complex.I * ((inner ℝ w ξ : ℝ) : ℂ))
        ((innerSL ℝ ξ).smulRight Complex.I) z := by
      have h1 : HasFDerivAt (fun w => inner ℝ w ξ) (innerSL ℝ ξ) z := by
        have := (innerSL ℝ ξ).hasFDerivAt (x := z)
        simpa only [innerSL_apply_apply, real_inner_comm] using this
      have h2 := Complex.ofRealCLM.hasFDerivAt.comp z h1
      have h3 := h2.const_mul Complex.I
      convert h3 using 1
      ext v
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, ContinuousLinearMap.smul_apply,
        innerSL_apply_apply, smul_eq_mul, Complex.real_smul, mul_comm]
    have hexp : HasFDerivAt (fun w => Fourier.planeWave ξ w)
        ((innerSL ℝ ξ).smulRight (Complex.I * Fourier.planeWave ξ z)) z := by
      have h := hlin.cexp
      convert h using 1
      ext v
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, innerSL_apply_apply, Complex.real_smul]
      unfold Fourier.planeWave
      ring
    have hmul := hexp.mul_const (r ξ)
    convert hmul using 1
    ext v
    simp only [F', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, innerSL_apply_apply, Complex.real_smul]
    ring
  have hbound (z ξ : EuclideanSpace ℝ (Fin d)) :
      ‖F' z ξ‖ ≤ weight ((n + 1 : ℕ) : ℝ) ξ * ‖r ξ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
    intro v
    simp only [F', ContinuousLinearMap.smulRight_apply, norm_smul, norm_mul,
      Complex.norm_I, one_mul, Fourier.norm_planeWave, Real.norm_eq_abs, innerSL_apply_apply]
    have hcs : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
    have hξw : ‖ξ‖ ≤ weight ((n + 1 : ℕ) : ℝ) ξ := by
      calc
        ‖ξ‖ ≤ weight (1 : ℝ) ξ := by
          unfold weight
          rw [Real.rpow_one]
          exact norm_le_bracket ξ
        _ ≤ weight ((n + 1 : ℕ) : ℝ) ξ := weight_mono (by norm_cast; omega) ξ
    calc
      |inner ℝ ξ v| * ‖r ξ‖ ≤ (‖ξ‖ * ‖v‖) * ‖r ξ‖ :=
        mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ ≤ (weight ((n + 1 : ℕ) : ℝ) ξ * ‖v‖) * ‖r ξ‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hξw (norm_nonneg v)) (norm_nonneg _)
      _ = weight ((n + 1 : ℕ) : ℝ) ξ * ‖r ξ‖ * ‖v‖ := by ring
  have hF_meas (z : EuclideanSpace ℝ (Fin d)) : AEStronglyMeasurable (F z) ν :=
    ((continuous_planeWave_frequency z).aestronglyMeasurable).mul
      (c.integrable_rnDeriv ν).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) ν := by
    let eCLM (j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (1 : ℂ)
    have hF'_sum (ξ : EuclideanSpace ℝ (Fin d)) :
        F' x ξ = ∑ j : Fin d,
          ((ξ j : ℝ) • ((Complex.I * Fourier.planeWave ξ x * r ξ).re • eCLM j +
            (Complex.I * Fourier.planeWave ξ x * r ξ).im •
              ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight Complex.I))) := by
      ext v
      simp only [F', eCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, Complex.real_smul, mul_one]
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      have hz := Complex.re_add_im (Complex.I * Fourier.planeWave ξ x * r ξ)
      change ((v j : ℂ) * (ξ j : ℂ)) * (Complex.I * Fourier.planeWave ξ x * r ξ) =
        (ξ j : ℂ) * ((Complex.I * Fourier.planeWave ξ x * r ξ).re * (v j : ℂ) +
          (Complex.I * Fourier.planeWave ξ x * r ξ).im * ((v j : ℂ) * Complex.I))
      conv_lhs => rw [← hz]
      ring
    have hsum_meas : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d,
          ((ξ j : ℝ) • ((Complex.I * Fourier.planeWave ξ x * r ξ).re • eCLM j +
            (Complex.I * Fourier.planeWave ξ x * r ξ).im •
              ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight Complex.I)))) ν := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
      have hcoord : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) => ξ j) ν :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
      have hz : AEStronglyMeasurable
          (fun ξ : EuclideanSpace ℝ (Fin d) => Complex.I * Fourier.planeWave ξ x * r ξ) ν :=
        (continuous_const.mul (continuous_planeWave_frequency x)).aestronglyMeasurable.mul
          (c.integrable_rnDeriv ν).aestronglyMeasurable
      have hre : AEStronglyMeasurable
          (fun ξ : EuclideanSpace ℝ (Fin d) => (Complex.I * Fourier.planeWave ξ x * r ξ).re) ν :=
        Complex.continuous_re.comp_aestronglyMeasurable hz
      have him : AEStronglyMeasurable
          (fun ξ : EuclideanSpace ℝ (Fin d) => (Complex.I * Fourier.planeWave ξ x * r ξ).im) ν :=
        Complex.continuous_im.comp_aestronglyMeasurable hz
      exact hcoord.smul ((hre.smul aestronglyMeasurable_const).add
        (him.smul aestronglyMeasurable_const))
    exact hsum_meas.congr (ae_of_all _ fun ξ => (hF'_sum ξ).symm)
  have hF_int : Integrable (F x) ν := integrable_inverseStieltjes_pairing c x
  have hderiv_int : HasFDerivAt (fun z => ∫ ξ, F z ξ ∂ν) (∫ ξ, F' x ξ ∂ν) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_of_all _ fun ξ z _ => hbound z ξ) hweight_int
      (ae_of_all _ fun ξ z _ => hF_deriv z ξ)
  have hderiv_scaled := hderiv_int.const_mul factor
  rw [hrep]
  convert hderiv_scaled using 1
  ext v
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hF'_int : Integrable (F' x) ν := hweight_int.mono' hF'_meas (ae_of_all _ fun ξ => hbound x ξ)
  have heval_int : (∫ ξ, F' x ξ ∂ν) v = ∫ ξ, F' x ξ v ∂ν := by
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) →L[ℝ] ℂ :=
      ContinuousLinearMap.apply ℝ ℂ v
    exact (ev.integral_comp_comm hF'_int).symm
  rw [heval_int, ← integral_const_mul]
  have hterm_int (j : Fin d) :
      Integrable (fun ξ => factor * ((v j : ℂ) * (Complex.I * ((ξ j : ℂ) * Fourier.planeWave ξ x * r ξ)))) ν := by
    refine (hweight_int.const_mul (‖factor‖ * ‖v j‖)).mono' ?_ ?_
    · have hcont_pre : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
          factor * (v j : ℂ) * Complex.I * (ξ j : ℂ) * Fourier.planeWave ξ x) :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).mul (continuous_planeWave_frequency x))
      exact (hcont_pre.aestronglyMeasurable.mul (c.integrable_rnDeriv ν).aestronglyMeasurable).congr
        (ae_of_all _ fun ξ => by
          change (factor * (v j : ℂ) * Complex.I * (ξ j : ℂ) * Fourier.planeWave ξ x) * r ξ = _
          ring)
    · exact ae_of_all _ fun ξ => by
        dsimp only
        simp only [norm_mul, Complex.norm_I, one_mul, Fourier.norm_planeWave, mul_one,
          Complex.norm_real]
        have hξj : ‖ξ j‖ ≤ weight ((n + 1 : ℕ) : ℝ) ξ := by
          calc
            ‖ξ j‖ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ j
            _ ≤ weight (1 : ℝ) ξ := by
                unfold weight; rw [Real.rpow_one]; exact norm_le_bracket ξ
            _ ≤ weight ((n + 1 : ℕ) : ℝ) ξ := weight_mono (by norm_cast; omega) ξ
        calc
          ‖factor‖ * (‖v j‖ * (‖ξ j‖ * ‖r ξ‖))
            = (‖factor‖ * ‖v j‖) * (‖ξ j‖ * ‖r ξ‖) := by ring
          _ ≤ (‖factor‖ * ‖v j‖) * (weight ((n + 1 : ℕ) : ℝ) ξ * ‖r ξ‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hξj (norm_nonneg _))
                (mul_nonneg (norm_nonneg factor) (norm_nonneg (v j)))
  have hsum_eq : (∑ j : Fin d, (v j : ℝ) •
      (Complex.I * toBoundedContinuous (Nat.cast_nonneg n) (coordDerivStep n j u) x)) =
      ∑ j : Fin d, ∫ ξ, factor * ((v j : ℂ) * (Complex.I * ((ξ j : ℂ) * Fourier.planeWave ξ x * r ξ))) ∂ν := by
    apply Finset.sum_congr rfl
    intro j _
    rw [toBoundedContinuous_coordDerivStep_eq n j u c rfl x, Complex.real_smul, ← integral_const_mul,
      ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by dsimp only; ring
  rw [show (∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j v : ℝ) •
      (Complex.I * toBoundedContinuous (Nat.cast_nonneg n) (coordDerivStep n j u) x)) =
      ∑ j : Fin d, (v j : ℝ) •
      (Complex.I * toBoundedContinuous (Nat.cast_nonneg n) (coordDerivStep n j u) x) from rfl,
    hsum_eq, ← integral_finset_sum _ (fun j _ => hterm_int j)]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by
    dsimp only [F', ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [Complex.real_smul, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    push_cast
    rw [← Finset.mul_sum]
    have hinner : (∑ j : Fin d, (v j : ℂ) * (Complex.I * ((ξ j : ℂ) * Fourier.planeWave ξ x * r ξ))) =
        (∑ j : Fin d, (v j : ℂ) * (ξ j : ℂ)) * (Complex.I * Fourier.planeWave ξ x * r ξ) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hinner]

/-- Every element of `FourierRadon k (ℝ^d)` (`k : ℕ`) has a `C^k` bounded
continuous representative. -/
theorem contDiff_toBoundedContinuous_nat (k : ℕ)
    (u : FourierRadon (k : ℝ) (EuclideanSpace ℝ (Fin d))) :
    ContDiff ℝ k (fun x => toBoundedContinuous (Nat.cast_nonneg k) u x) := by
  induction k with
  | zero =>
    simpa only [Nat.cast_zero, contDiff_zero] using
      (toBoundedContinuous (Nat.cast_nonneg 0) u).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_toBoundedContinuous_succ n u x).differentiableAt,
      fun h => absurd h (by simp), ?_⟩
    have hfderiv : fderiv ℝ (fun x => toBoundedContinuous (Nat.cast_nonneg (n + 1)) u x) =
        fun x => ∑ j : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight
          (Complex.I * toBoundedContinuous (Nat.cast_nonneg n) (coordDerivStep n j u) x) := by
      funext x
      exact (hasFDerivAt_toBoundedContinuous_succ n u x).fderiv
    rw [hfderiv]
    refine ContDiff.sum fun j _ => ?_
    have hclm : ContDiff ℝ n
        (fun z : ℂ => (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight z) :=
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) ℂ)
        (EuclideanSpace.proj (𝕜 := ℝ) j)).contDiff
    exact hclm.comp (contDiff_const.mul (ih (coordDerivStep n j u)))

/-- Along each coordinate `j`, the derivative of `toBoundedContinuous u` is
represented by `i · coordDerivStep n j u`. -/
theorem coordinatePartial_toBoundedContinuous_succ (n : ℕ) (j : Fin d)
    (u : FourierRadon ((n + 1 : ℕ) : ℝ) (EuclideanSpace ℝ (Fin d))) :
    coordinatePartial j (fun x => toBoundedContinuous (Nat.cast_nonneg (n + 1)) u x) =
      fun x => Complex.I * toBoundedContinuous (Nat.cast_nonneg n) (coordDerivStep n j u) x := by
  funext x
  rw [coordinatePartial_apply, (hasFDerivAt_toBoundedContinuous_succ n u x).fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hbasis (i : Fin d) :
      EuclideanSpace.proj (𝕜 := ℝ) i (EuclideanSpace.basisFun (Fin d) ℝ j) =
        if i = j then 1 else 0 := by
    change (EuclideanSpace.basisFun (Fin d) ℝ j) i = if i = j then 1 else 0
    simp only [EuclideanSpace.basisFun_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp_rw [hbasis]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, one_smul]
  · intro i _ hij
    simp only [hij, ↓reduceIte, zero_smul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Iterated `coordDerivStep` along a fixed coordinate `j`, preserving
spectral Barron membership for `m ≥ 1`. -/
theorem coordDerivStep_mem_spectralBarron (n : ℕ) (j : Fin d)
    (u : SpectralBarron ((n + 1 : ℕ) : ℝ) (EuclideanSpace ℝ (Fin d))) :
    HasFourierDensity (n : ℝ) (coordDerivStep n j u.1).toDistribution := by
  apply (hasFourierDensity_iff_absolutelyContinuous _).mpr
  unfold coordDerivStep
  rw [fourierMeasure_multiindexDerivative_val, LocalComplexMeasure.variation_density]
  exact (MeasureTheory.withDensity_absolutelyContinuous _ _).trans
    (by
      rw [fourierMeasure_inclusion_val]
      exact (hasFourierDensity_iff_absolutelyContinuous u.1).mp u.2)

/-- Iterated coordinate derivative of a spectral Barron element of integer order `k`,
for any `m ≤ k`, giving an element of `SpectralBarron 0` when `m ≥ 1`. -/
theorem exists_spectralBarron_coordDeriv_pow (k : ℕ) (j : Fin d)
    (u : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d))) :
    ∀ (m : ℕ), m ≤ k →
      ∃ w : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)),
        ∀ x, ((coordinatePartial j)^[m] (fun z => toBoundedContinuous (Nat.cast_nonneg k) u.1 z)) x =
          Complex.I ^ m * toBoundedContinuous (le_refl 0) w.1 x := by
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    refine ⟨⟨inclusion (Nat.cast_nonneg 0) u.1,
      (hasFourierDensity_iff_absolutelyContinuous _).mpr (by
        rw [fourierMeasure_inclusion_val]
        exact (hasFourierDensity_iff_absolutelyContinuous u.1).mp u.2)⟩, fun x => ?_⟩
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    have heq : finiteFourierMeasure (le_refl 0) (inclusion (Nat.cast_nonneg 0) u.1) =
        finiteFourierMeasure (Nat.cast_nonneg 0) u.1 := by
      apply LocalComplexMeasure.ofComplexMeasure_injective
      rw [ofComplexMeasure_finiteFourierMeasure, ofComplexMeasure_finiteFourierMeasure,
        fourierMeasure_inclusion_val]
    rw [toBoundedContinuous_apply, toBoundedContinuous_apply, heq]
  | succ n ih =>
    intro m hm
    cases m with
    | zero =>
      refine ⟨⟨inclusion (by positivity) u.1,
        (hasFourierDensity_iff_absolutelyContinuous _).mpr (by
          rw [fourierMeasure_inclusion_val]
          exact (hasFourierDensity_iff_absolutelyContinuous u.1).mp u.2)⟩, fun x => ?_⟩
      simp only [Function.iterate_zero_apply, pow_zero, one_mul]
      have heq : finiteFourierMeasure (le_refl 0) (inclusion (by positivity) u.1) =
          finiteFourierMeasure (Nat.cast_nonneg (n + 1)) u.1 := by
        apply LocalComplexMeasure.ofComplexMeasure_injective
        rw [ofComplexMeasure_finiteFourierMeasure, ofComplexMeasure_finiteFourierMeasure,
          fourierMeasure_inclusion_val]
      rw [toBoundedContinuous_apply, toBoundedContinuous_apply, heq]
    | succ m =>
      have hm' : m ≤ n := Nat.succ_le_succ_iff.mp hm
      let u' : SpectralBarron (n : ℝ) (EuclideanSpace ℝ (Fin d)) :=
        ⟨coordDerivStep n j u.1, coordDerivStep_mem_spectralBarron n j u⟩
      obtain ⟨w, hw⟩ := ih u' m hm'
      refine ⟨w, fun x => ?_⟩
      rw [Function.iterate_succ_apply, coordinatePartial_toBoundedContinuous_succ n j u.1]
      have hsmul : ∀ (r : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ),
          ((coordinatePartial j)^[r] (fun z => Complex.I * f z)) =
            fun z => Complex.I * ((coordinatePartial j)^[r] f z) := by
        intro r f
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [Function.iterate_succ', Function.comp_apply, ihr]
          funext z
          rw [Function.comp_apply, coordinatePartial_apply, coordinatePartial_apply]
          have h1 : fderiv ℝ (fun y => Complex.I * ((coordinatePartial j)^[r] f y)) z =
              (ContinuousLinearMap.lsmul ℝ ℂ Complex.I).comp
                (fderiv ℝ ((coordinatePartial j)^[r] f) z) := by
            by_cases hd : DifferentiableAt ℝ ((coordinatePartial j)^[r] f) z
            · exact (hd.hasFDerivAt.const_mul Complex.I).fderiv
            · have hnd : ¬ DifferentiableAt ℝ (fun y => Complex.I * ((coordinatePartial j)^[r] f y)) z := by
                intro h
                have h2 := h.const_mul (-Complex.I)
                have h3 : (fun y => -Complex.I * (Complex.I * ((coordinatePartial j)^[r] f y))) =
                    ((coordinatePartial j)^[r] f) := by
                  funext y; simp [← mul_assoc]
                rw [h3] at h2
                exact hd h2
              rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
                ContinuousLinearMap.comp_zero]
          rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [hsmul m (fun z => toBoundedContinuous (Nat.cast_nonneg n) u'.1 z)]
      dsimp only
      rw [hw x]
      ring

/-! ### 1D slice derivatives and finite-`C^k` Leibniz rule along a coordinate -/

omit [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))] in
/-- The `m`-th iterated `coordinatePartial j` of a `C^m` function equals the
1D `iteratedDeriv m` along the line `t ↦ x + t • e_j`. -/
theorem iterate_coordinatePartial_eq_iteratedDeriv (j : Fin d) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ m f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((coordinatePartial j)^[m] f) x =
      iteratedDeriv m (fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin d) ℝ j)) 0 := by
  induction m generalizing f x with
  | zero =>
    simp only [Function.iterate_zero_apply, iteratedDeriv_zero, zero_smul, add_zero]
  | succ m ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast; omega)
    have hcoord_contDiff : ContDiff ℝ m (coordinatePartial j f) := by
      have hfd : ContDiff ℝ m (fderiv ℝ f) :=
        (contDiff_succ_iff_fderiv.mp (by rwa [Nat.cast_succ] at hf)).2.2
      exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.basisFun (Fin d) ℝ j)).contDiff.comp hfd
    rw [Function.iterate_succ_apply, ih hcoord_contDiff x, iteratedDeriv_succ']
    have hderiv_line : deriv (fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin d) ℝ j)) =
        fun t : ℝ => coordinatePartial j f (x + t • EuclideanSpace.basisFun (Fin d) ℝ j) := by
      funext t
      have hline : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.basisFun (Fin d) ℝ j)
          (EuclideanSpace.basisFun (Fin d) ℝ j) t := by
        simpa only [one_smul] using
          ((hasDerivAt_id t).smul_const (EuclideanSpace.basisFun (Fin d) ℝ j)).const_add x
      have hf_at : HasFDerivAt f (fderiv ℝ f (x + t • EuclideanSpace.basisFun (Fin d) ℝ j))
          (x + t • EuclideanSpace.basisFun (Fin d) ℝ j) :=
        (hf1.differentiable one_ne_zero _).hasFDerivAt
      exact (hf_at.comp_hasDerivAt t hline).deriv
    rw [hderiv_line]

omit [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))] in
/-- 1D Leibniz rule for iterated `coordinatePartial j` of a product of `C^m` functions. -/
theorem iterate_coordinatePartial_mul (j : Fin d) (m : ℕ)
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g)
    (x : EuclideanSpace ℝ (Fin d)) :
    ((coordinatePartial j)^[m] (fun z => f z * g z)) x =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) *
        (((coordinatePartial j)^[i] f) x * ((coordinatePartial j)^[m - i] g) x) := by
  have hline : ContDiff ℝ m
      (fun t : ℝ => x + t • EuclideanSpace.basisFun (Fin d) ℝ j) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf_line : ContDiff ℝ m
      (fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin d) ℝ j)) := hf.comp hline
  have hg_line : ContDiff ℝ m
      (fun t : ℝ => g (x + t • EuclideanSpace.basisFun (Fin d) ℝ j)) := hg.comp hline
  rw [iterate_coordinatePartial_eq_iteratedDeriv j m (hf.mul hg) x]
  have hmul := iteratedDeriv_mul (x := (0 : ℝ)) (n := m) hf_line.contDiffAt hg_line.contDiffAt
  change iteratedDeriv m ((fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin d) ℝ j)) *
      (fun t : ℝ => g (x + t • EuclideanSpace.basisFun (Fin d) ℝ j))) 0 = _
  rw [hmul]
  apply Finset.sum_congr rfl
  intro i hi
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iterate_coordinatePartial_eq_iteratedDeriv j i (hf.of_le (by exact_mod_cast him)) x,
    iterate_coordinatePartial_eq_iteratedDeriv j (m - i)
      (hg.of_le (by exact_mod_cast Nat.sub_le m i)) x, mul_assoc]

/-- If `f` is `C^m` and every `(coordinatePartial j)^r f` (`r ≤ m`) is
bounded continuous (`F r`), then the `m`-th normalized distributional
derivative along `e_j` equals `(-i)^m • toTemperedDistribution (F m)`. -/
theorem normalizedLineDerivCLM_pow_toTemperedDistribution (j : Fin d) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ m f)
    (F : ℕ → EuclideanSpace ℝ (Fin d) →ᵇ ℂ)
    (hF : ∀ r ≤ m, (F r : EuclideanSpace ℝ (Fin d) → ℂ) = (coordinatePartial j)^[r] f) :
    (normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ m)
        (Barron.BoundedContinuousFunction.toTemperedDistribution volume (F 0)) =
      (-Complex.I) ^ m • Barron.BoundedContinuousFunction.toTemperedDistribution volume (F m) := by
  induction m with
  | zero =>
    simp only [pow_zero, ContinuousLinearMap.one_apply, one_smul]
  | succ m ih =>
    have hf_m : ContDiff ℝ m f := hf.of_le (by norm_cast; omega)
    have hstep : normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j)
        (Barron.BoundedContinuousFunction.toTemperedDistribution volume (F m)) =
        (-Complex.I) • Barron.BoundedContinuousFunction.toTemperedDistribution volume (F (m + 1)) := by
      rw [normalizedLineDerivCLM_apply]
      apply congrArg ((-Complex.I) • ·)
      apply Barron.BoundedContinuousFunction.lineDeriv_toTemperedDistribution_of_fderiv
      · rw [hF m (Nat.le_succ m)]
        have hcm : ContDiff ℝ 1 ((coordinatePartial j)^[m] f) := by
          clear ih hf_m hF F
          induction m generalizing f with
          | zero => simpa only [Function.iterate_zero_apply] using hf
          | succ r ihr =>
            rw [Function.iterate_succ_apply]
            have hfd : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ f) :=
              (contDiff_succ_iff_fderiv.mp (by rwa [Nat.cast_succ] at hf)).2.2
            have hcf : ContDiff ℝ ((r + 1 : ℕ) : WithTop ℕ∞) (coordinatePartial j f) :=
              (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.basisFun (Fin d) ℝ j)).contDiff.comp hfd
            exact ihr hcf
        exact hcm.differentiable one_ne_zero
      · intro x
        rw [hF m (Nat.le_succ m), hF (m + 1) le_rfl, Function.iterate_succ', Function.comp_apply,
          coordinatePartial_apply]
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih hf_m (fun r hr => hF r (hr.trans (Nat.le_succ m))),
      map_smul, hstep, smul_smul, ← pow_succ]

/-! ### Lemma 4.4: inverse closure in `A_k = ℂ + B^k(ℝ^d)` -/

/-- Every `f ∈ A_0` has a bounded continuous representative; multiplying by an
element of `B^0` keeps it in `B^0`. -/
private theorem toBoundedContinuous_const_add (c : ℂ)
    (f : SpectralBarron 0 (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    toBoundedContinuous (le_refl 0) (constant 0 c + f.1) x =
      c + toBoundedContinuous (le_refl 0) f.1 x := by
  change (toBoundedContinuousCLM (le_refl 0) (constant 0 c + f.1)) x = _
  rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
    toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
  rfl

/-- Higher-order `SpectralBarron k` element embedded into `SpectralBarron 0`. -/
def spectralInclusionZero (k : ℕ)
    (f : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d))) :
    SpectralBarron 0 (EuclideanSpace ℝ (Fin d)) :=
  ⟨inclusion (Nat.cast_nonneg k) f.1,
    (hasFourierDensity_iff_absolutelyContinuous _).mpr (by
      rw [fourierMeasure_inclusion_val]
      exact (hasFourierDensity_iff_absolutelyContinuous f.1).mp f.2)⟩

theorem toBoundedContinuous_spectralInclusionZero (k : ℕ)
    (f : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    toBoundedContinuous (le_refl 0) (spectralInclusionZero k f).1 x =
      toBoundedContinuous (Nat.cast_nonneg k) f.1 x := by
  have heq : finiteFourierMeasure (le_refl 0) (spectralInclusionZero k f).1 =
      finiteFourierMeasure (Nat.cast_nonneg k) f.1 := by
    apply LocalComplexMeasure.ofComplexMeasure_injective
    rw [ofComplexMeasure_finiteFourierMeasure, ofComplexMeasure_finiteFourierMeasure,
      spectralInclusionZero, fourierMeasure_inclusion_val]
  rw [toBoundedContinuous_apply, toBoundedContinuous_apply, heq]

/-- Lemma 4.4 (p. 17). Let `k ∈ ℕ_0` and `h = c + f ∈ A_k = ℂ + B^k(ℝ^d)`.
If `h` is invertible in `A_0 = ℂ + B^0(ℝ^d)` with inverse `q = d' + g`
(`g ∈ B^0`), then `g ∈ B^k(ℝ^d)` and `q ∈ A_k` is the inverse of `h` in `R̂^k`. -/
theorem inverse_mem_unitizedSpectral (k : ℕ) (c d' : ℂ)
    (f : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
    (g : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)))
    (hinv : product (le_refl 0)
        (constant 0 c + (spectralInclusionZero k f).1) (constant 0 d' + g.1) =
      FourierRadon.constant 0 1) :
    ∃ g_k : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)),
      g_k.toDistribution = g.toDistribution ∧
      product (Nat.cast_nonneg k) (constant (k : ℝ) c + f.1) (constant (k : ℝ) d' + g_k.1) =
        FourierRadon.constant (k : ℝ) 1 := by
  let h0 : FourierRadon 0 (EuclideanSpace ℝ (Fin d)) :=
    FourierRadon.constant 0 c + (spectralInclusionZero k f).1
  let q0 : FourierRadon 0 (EuclideanSpace ℝ (Fin d)) := constant 0 d' + g.1
  let hfn : EuclideanSpace ℝ (Fin d) → ℂ := toBoundedContinuous (le_refl 0) h0
  let qfn : EuclideanSpace ℝ (Fin d) → ℂ := toBoundedContinuous (le_refl 0) q0
  have hmul_pt (x : EuclideanSpace ℝ (Fin d)) : hfn x * qfn x = 1 := by
    have h := congrArg (fun u => toBoundedContinuous (le_refl 0) u x) hinv
    dsimp only at h
    rw [toBoundedContinuous_product, _root_.BoundedContinuousFunction.mul_apply,
      toBoundedContinuous_constant] at h
    exact h
  have hne (x : EuclideanSpace ℝ (Fin d)) : hfn x ≠ 0 := by
    intro hz
    have h := hmul_pt x
    rw [hz, zero_mul] at h
    exact zero_ne_one h
  have hfn_eq : hfn = fun x => c + toBoundedContinuous (Nat.cast_nonneg k) f.1 x := by
    funext x
    change toBoundedContinuous (le_refl 0) (constant 0 c + (spectralInclusionZero k f).1) x = _
    rw [toBoundedContinuous_const_add, toBoundedContinuous_spectralInclusionZero]
  have hh_contDiff : ContDiff ℝ k hfn := by
    rw [hfn_eq]
    exact contDiff_const.add (contDiff_toBoundedContinuous_nat k f.1)
  have hqfn_eq : qfn = fun x => (hfn x)⁻¹ := by
    funext x
    exact eq_inv_of_mul_eq_one_right (hmul_pt x)
  have hq_contDiff : ContDiff ℝ k qfn := by
    rw [hqfn_eq]
    exact hh_contDiff.inv hne
  -- Along each coordinate `j`, every positive derivative `∂_j^m qfn` (`1 ≤ m ≤ k`) lies in `B^0`.
  have hq_coord_deriv (j : Fin d) :
      ∀ (m : ℕ), 1 ≤ m → m ≤ k →
        ∃ w : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)),
          (coordinatePartial j)^[m] qfn =
            fun x => toBoundedContinuous (le_refl 0) w.1 x := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hmk
      have hconst1 : (coordinatePartial j)^[m] (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) =
          fun _ => 0 := by
        cases m with
        | zero => omega
        | succ r =>
          rw [Function.iterate_succ_apply]
          have hc0 : coordinatePartial j (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) =
              fun _ => 0 := by
            funext x
            rw [coordinatePartial_apply, fderiv_const_apply]
            rfl
          rw [hc0]
          clear ih hm1 hmk
          induction r with
          | zero => rfl
          | succ r ihr =>
            rw [Function.iterate_succ', Function.comp_apply, ihr]
            funext x
            rw [coordinatePartial_apply, fderiv_const_apply]
            rfl
      -- Build B^0 witnesses for every `i ∈ {1, ..., m}` of `(m choose i) · (∂_j^i hfn) · (∂_j^{m-i} qfn)`.
      have hterm_mem (i : ℕ) (hi1 : 1 ≤ i) (him : i ≤ m) :
          ∃ t : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)),
            ∀ x, (m.choose i : ℂ) *
                (((coordinatePartial j)^[i] hfn) x * ((coordinatePartial j)^[m - i] qfn) x) =
              toBoundedContinuous (le_refl 0) t.1 x := by
        -- `∂_j^i hfn = ∂_j^i f ∈ B^0` because `i ≥ 1` kills the constant `c`.
        obtain ⟨wf, hwf⟩ := exists_spectralBarron_coordDeriv_pow k j f i (him.trans hmk)
        have hh_i (x : EuclideanSpace ℝ (Fin d)) :
            ((coordinatePartial j)^[i] hfn) x =
              toBoundedContinuous (le_refl 0) ((Complex.I ^ i • wf).1) x := by
          rw [hfn_eq]
          have hadd_const : (coordinatePartial j)^[i]
              (fun z => c + toBoundedContinuous (Nat.cast_nonneg k) f.1 z) =
              (coordinatePartial j)^[i] (fun z => toBoundedContinuous (Nat.cast_nonneg k) f.1 z) := by
            cases i with
            | zero => omega
            | succ r =>
              rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
              congr 1
              funext z
              rw [coordinatePartial_apply, coordinatePartial_apply, fderiv_const_add]
          rw [hadd_const, hwf x]
          change _ = (toBoundedContinuousCLM (le_refl 0) (Complex.I ^ i • wf.1)) x
          rw [map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
            toBoundedContinuousCLM_apply]
        by_cases hmi : m - i = 0
        · -- `∂_j^0 qfn = qfn` is represented by `q0 = constant 0 d' + g.1`.
          let prodFR := product (le_refl 0) q0 ((Complex.I ^ i • wf).1)
          have hprod_mem : HasFourierDensity 0 prodFR.toDistribution :=
            product_unitized_mem_spectralBarron d' g (Complex.I ^ i • wf)
          let term : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)) :=
            (m.choose i : ℂ) • ⟨prodFR, hprod_mem⟩
          refine ⟨term, fun x => ?_⟩
          rw [hmi, Function.iterate_zero_apply, hh_i x]
          change _ = (toBoundedContinuousCLM (le_refl 0) ((m.choose i : ℂ) • prodFR)) x
          rw [map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
            toBoundedContinuousCLM_apply, toBoundedContinuous_product,
            _root_.BoundedContinuousFunction.mul_apply]
          change _ = (m.choose i : ℂ) * (qfn x * _)
          ring
        · have hmi1 : 1 ≤ m - i := Nat.pos_of_ne_zero hmi
          have hmilt : m - i < m := Nat.sub_lt (by omega) (by omega)
          obtain ⟨wq, hwq⟩ := ih (m - i) hmilt hmi1 ((Nat.sub_le m i).trans hmk)
          let term : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)) :=
            (m.choose i : ℂ) • spectralProduct (Complex.I ^ i • wf) wq
          refine ⟨term, fun x => ?_⟩
          rw [hh_i x, hwq]
          change _ = (toBoundedContinuousCLM (le_refl 0)
            ((m.choose i : ℂ) • product (le_refl 0) (Complex.I ^ i • wf).1 wq.1)) x
          rw [map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
            toBoundedContinuousCLM_apply, toBoundedContinuous_product,
            _root_.BoundedContinuousFunction.mul_apply]
      choose T hT using fun i : Fin m =>
        hterm_mem (i.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
      let S : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)) := ∑ i : Fin m, T i
      have hS_rep (x : EuclideanSpace ℝ (Fin d)) :
          hfn x * ((coordinatePartial j)^[m] qfn) x +
            toBoundedContinuous (le_refl 0) S.1 x = 0 := by
        have hleib := iterate_coordinatePartial_mul j m
          (hh_contDiff.of_le (by exact_mod_cast hmk))
          (hq_contDiff.of_le (by exact_mod_cast hmk)) x
        have h1eq : (fun z => hfn z * qfn z) = fun _ => (1 : ℂ) := funext hmul_pt
        rw [h1eq, hconst1] at hleib
        rw [Finset.sum_range_succ'] at hleib
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero_apply,
          Nat.sub_zero] at hleib
        have hsumS : toBoundedContinuous (le_refl 0) S.1 x =
            ∑ i ∈ Finset.range m, (m.choose (i + 1) : ℂ) *
              (((coordinatePartial j)^[i + 1] hfn) x *
                ((coordinatePartial j)^[m - (i + 1)] qfn) x) := by
          have hfin : toBoundedContinuous (le_refl 0) S.1 x =
              ∑ i : Fin m, toBoundedContinuous (le_refl 0) (T i).1 x := by
            have hSval : S.1 = ∑ i : Fin m, (T i).1 :=
              AddSubmonoidClass.coe_finset_sum T Finset.univ
            rw [hSval]
            change (toBoundedContinuousCLM (le_refl 0) (∑ i : Fin m, (T i).1)) x = _
            rw [map_sum, _root_.BoundedContinuousFunction.coe_sum, Finset.sum_apply]
            rfl
          rw [hfin, ← Fin.sum_univ_eq_sum_range]
          apply Finset.sum_congr rfl
          intro i _
          exact (hT i x).symm
        rw [hsumS, add_comm]
        exact hleib.symm
      let prodW := product (le_refl 0) q0 (-S).1
      have hprodW_mem : HasFourierDensity 0 prodW.toDistribution :=
        product_unitized_mem_spectralBarron d' g (-S)
      refine ⟨⟨prodW, hprodW_mem⟩, ?_⟩
      funext x
      have hmulS : toBoundedContinuous (le_refl 0) prodW x =
          qfn x * (-toBoundedContinuous (le_refl 0) S.1 x) := by
        rw [toBoundedContinuous_product, _root_.BoundedContinuousFunction.mul_apply]
        congr 1
        change (toBoundedContinuousCLM (le_refl 0) (-S.1)) x = _
        rw [map_neg, _root_.BoundedContinuousFunction.neg_apply, toBoundedContinuousCLM_apply]
      rw [hmulS]
      have hbal : -toBoundedContinuous (le_refl 0) S.1 x =
          hfn x * ((coordinatePartial j)^[m] qfn) x := by
        have h0 := hS_rep x
        linear_combination -h0
      rw [hbal, ← mul_assoc, mul_comm (qfn x) (hfn x), hmul_pt x, one_mul]
  -- Now upgrade `g ∈ B^0` to `B^k` using pure coordinate derivatives `D_j^k g`.
  have hg_dens : HasFourierDensity (k : ℝ) g.toDistribution := by
    obtain ⟨gHat, hgHat_meas, hgHat_int, hgHat_spec⟩ := g.2
    refine ⟨gHat, hgHat_meas, ?_, hgHat_spec⟩
    have hgHat_L1 : Integrable gHat (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      simpa only [weight_zero, Complex.ofReal_one, one_mul] using
        (by
          have h0 : (fun x => (weight (0 : ℝ) x : ℂ) * gHat x) = gHat := by
            funext x; unfold weight; rw [Real.rpow_zero, Complex.ofReal_one, one_mul]
          rwa [h0] at hgHat_int)
    -- For each coordinate `j`, `ξ ↦ (ξ j)^k * gHat ξ` is integrable.
    have hcoord_int (j : Fin d) :
        Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖ξ j‖ ^ k * ‖gHat ξ‖)
          (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      by_cases hk0 : k = 0
      · subst hk0
        simpa only [pow_zero, one_mul] using hgHat_L1.norm
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        -- Build bounded continuous representatives `F r` for `r ≤ k`.
        have hF_exists (r : ℕ) (hr : r ≤ k) :
            ∃ u : EuclideanSpace ℝ (Fin d) →ᵇ ℂ,
              (u : EuclideanSpace ℝ (Fin d) → ℂ) = (coordinatePartial j)^[r] qfn := by
          by_cases hr0 : r = 0
          · subst hr0
            exact ⟨toBoundedContinuous (le_refl 0) q0, rfl⟩
          · obtain ⟨w, hw⟩ := hq_coord_deriv j r (Nat.pos_of_ne_zero hr0) hr
            exact ⟨toBoundedContinuous (le_refl 0) w.1, hw.symm⟩
        let F : ℕ → EuclideanSpace ℝ (Fin d) →ᵇ ℂ := fun r =>
          if hr : r ≤ k then (hF_exists r hr).choose else 0
        have hF_spec (r : ℕ) (hr : r ≤ k) :
            (F r : EuclideanSpace ℝ (Fin d) → ℂ) = (coordinatePartial j)^[r] qfn := by
          simp only [F, dif_pos hr]
          exact (hF_exists r hr).choose_spec
        have hF0 : F 0 = toBoundedContinuous (le_refl 0) q0 := by
          ext x
          have h := congrFun (hF_spec 0 (Nat.zero_le k)) x
          simpa only [Function.iterate_zero_apply] using h
        obtain ⟨wk, hwk⟩ := hq_coord_deriv j k hk1 le_rfl
        have hFk : F k = toBoundedContinuous (le_refl 0) wk.1 := by
          ext x
          have h := congrFun (hF_spec k le_rfl) x
          rw [h, hwk]
        have hdist_q := normalizedLineDerivCLM_pow_toTemperedDistribution j k hq_contDiff F hF_spec
        rw [hF0, hFk, toBoundedContinuous_represents, toBoundedContinuous_represents] at hdist_q
        -- Kill the constant part `constant 0 d'` using `k ≥ 1`.
        have hconst_kill :
            (normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ k)
              (constant (E := EuclideanSpace ℝ (Fin d)) 0 d').toDistribution = 0 := by
          apply (angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
          rw [map_zero, angularFourierDistribution_normalizedLineDerivCLM_pow]
          ext φ
          change (angularFourierDistribution (EuclideanSpace ℝ (Fin d))
            (constant (E := EuclideanSpace ℝ (Fin d)) 0 d').toDistribution)
              (SchwartzMap.smulLeftCLM ℂ (fun ξ => frequencyLinear
                (EuclideanSpace.basisFun (Fin d) ℝ j) ξ ^ k) φ) = 0
          rw [fourierMeasure_spec]
          -- `constant 0 d'` has Fourier measure `(2π)^d d' · δ_0`, and `frequencyLinear e_j 0 ^ k = 0`.
          have hfm : fourierMeasure (constant (E := EuclideanSpace ℝ (Fin d)) 0 d') =
              ((((2 * Real.pi) ^ d : ℝ) : ℂ) * d') • WeightedMeasure.dirac 0 0 := by
            unfold constant
            rw [fourierMeasure_smul, FourierRadon.fourierMeasure_planeWave,
              finrank_euclideanSpace_fin, smul_smul, mul_comm]
          rw [hfm, WeightedMeasure.toTemperedDistribution_smul,
            WeightedMeasure.toTemperedDistribution_dirac]
          simp only [UniformConvergenceCLM.smul_apply, smul_eq_mul,
            TemperedDistribution.delta_apply]
          have htg : Function.HasTemperateGrowth (fun ξ => frequencyLinear
              (EuclideanSpace.basisFun (Fin d) ℝ j) ξ ^ k) :=
            (frequencyLinear_hasTemperateGrowth _).pow k
          have hval : (SchwartzMap.smulLeftCLM ℂ (fun ξ => frequencyLinear
              (EuclideanSpace.basisFun (Fin d) ℝ j) ξ ^ k) φ) 0 = 0 := by
            rw [SchwartzMap.smulLeftCLM_apply_apply htg]
            simp only [frequencyLinear, inner_zero_left, Complex.ofReal_zero,
              zero_pow hk0, zero_smul]
          rw [hval, mul_zero]
        have hdist_g :
            (normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) ^ k) g.toDistribution =
              (-Complex.I) ^ k • wk.toDistribution := by
          have hq_split : q0.toDistribution =
              (constant (E := EuclideanSpace ℝ (Fin d)) 0 d').toDistribution + g.toDistribution :=
            toDistribution_add _ _
          rw [hq_split, map_add, hconst_kill, zero_add] at hdist_q
          exact hdist_q
        -- Compare angular Fourier densities of both sides via Schwartz testing.
        obtain ⟨wHat, hwHat_meas, hwHat_int, hwHat_spec⟩ := wk.2
        have hwHat_L1 : Integrable wHat (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
          have h0 : (fun x => (weight (0 : ℝ) x : ℂ) * wHat x) = wHat := by
            funext x; unfold weight; rw [Real.rpow_zero, Complex.ofReal_one, one_mul]
          rwa [h0] at hwHat_int
        have hpair (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
            (∫ ξ, φ ξ * (((ξ j : ℂ) ^ k) * gHat ξ)) =
              ∫ ξ, φ ξ * ((-Complex.I) ^ k * wHat ξ) := by
          have hLHS := congrArg (fun T => angularFourierDistribution (EuclideanSpace ℝ (Fin d)) T φ)
            hdist_g
          dsimp only at hLHS
          rw [angularFourierDistribution_normalizedLineDerivCLM_pow, map_smul] at hLHS
          change (angularFourierDistribution (EuclideanSpace ℝ (Fin d)) g.1.toDistribution)
              (SchwartzMap.smulLeftCLM ℂ (fun ξ => frequencyLinear
                (EuclideanSpace.basisFun (Fin d) ℝ j) ξ ^ k) φ) =
            (-Complex.I) ^ k * angularFourierDistribution (EuclideanSpace ℝ (Fin d))
              wk.1.toDistribution φ at hLHS
          rw [hgHat_spec, hwHat_spec, ← integral_const_mul] at hLHS
          calc
            (∫ ξ, φ ξ * (((ξ j : ℂ) ^ k) * gHat ξ))
              = ∫ ξ, (SchwartzMap.smulLeftCLM ℂ (fun ξ => frequencyLinear
                    (EuclideanSpace.basisFun (Fin d) ℝ j) ξ ^ k) φ) ξ * gHat ξ := by
                  apply integral_congr_ae
                  exact ae_of_all _ fun ξ => by
                    have htg : Function.HasTemperateGrowth (fun ξ => frequencyLinear
                        (EuclideanSpace.basisFun (Fin d) ℝ j) ξ ^ k) :=
                      (frequencyLinear_hasTemperateGrowth _).pow k
                    dsimp only
                    rw [SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]
                    have hfl : frequencyLinear (EuclideanSpace.basisFun (Fin d) ℝ j) ξ =
                        (ξ j : ℂ) := by
                      unfold frequencyLinear
                      congr 1
                      rw [EuclideanSpace.inner_eq_star_dotProduct]
                      simp only [dotProduct, star_trivial, EuclideanSpace.basisFun_apply]
                      rw [Finset.sum_eq_single j]
                      · simp
                      · intro i _ hij
                        simp [hij]
                      · intro hj; exact absurd (Finset.mem_univ j) hj
                    rw [hfl]
                    ring
            _ = ∫ ξ, (-Complex.I) ^ k * (φ ξ * wHat ξ) := hLHS
            _ = ∫ ξ, φ ξ * ((-Complex.I) ^ k * wHat ξ) := by
                  apply integral_congr_ae
                  exact ae_of_all _ fun ξ => by ring
        -- Deduce `(ξ j)^k * gHat ξ = (-i)^k * wHat ξ` a.e. using `ae_eq_of_schwartz_pairing` via
        -- `BoundedContinuousFunction` / compactly supported continuous tests or `L¹` local integrability.
        -- Even simpler: multiply `hpair` by `weight (-k)` in `φ`? Wait: for any Schwartz `ψ`,
        -- `φ(ξ) = (weight (-k) ξ) * ψ(ξ)` IS Schwartz (`weightSchwartzCLM (-k) ψ`)!
        -- Then `ξ ↦ (weight (-k) ξ) * ((ξ j)^k * gHat ξ)` IS in `L¹`!
        have hae_weighted :
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
                (weight (-(k : ℝ)) ξ : ℂ) * (((ξ j : ℂ) ^ k) * gHat ξ)) =ᵐ[volume]
              fun ξ : EuclideanSpace ℝ (Fin d) =>
                (weight (-(k : ℝ)) ξ : ℂ) * ((-Complex.I) ^ k * wHat ξ) := by
          have hintL : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (weight (-(k : ℝ)) ξ : ℂ) * (((ξ j : ℂ) ^ k) * gHat ξ)) volume := by
            refine hgHat_L1.norm.mono' ?_ ?_
            · exact ((Complex.continuous_ofReal.comp (continuous_weight _)).aestronglyMeasurable.mul
                (((Complex.continuous_ofReal.comp (EuclideanSpace.proj j).continuous).pow k).aestronglyMeasurable.mul
                  hgHat_meas.aestronglyMeasurable))
            · exact ae_of_all _ fun ξ => by
                rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (weight_nonneg _ _)]
                have hle : weight (-(k : ℝ)) ξ * ‖ξ j‖ ^ k ≤ 1 := by
                  have h1 : ‖ξ j‖ ^ k ≤ weight (k : ℝ) ξ := by
                    calc
                      ‖ξ j‖ ^ k ≤ ‖ξ‖ ^ k :=
                        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le ξ j) k
                      _ ≤ weight (1 : ℝ) ξ ^ k :=
                        pow_le_pow_left₀ (norm_nonneg _)
                          (by unfold weight; rw [Real.rpow_one]; exact norm_le_bracket ξ) k
                      _ = weight (k : ℝ) ξ := by
                        unfold weight; rw [Real.rpow_one, Real.rpow_natCast]
                  calc
                    weight (-(k : ℝ)) ξ * ‖ξ j‖ ^ k
                      ≤ weight (-(k : ℝ)) ξ * weight (k : ℝ) ξ :=
                          mul_le_mul_of_nonneg_left h1 (weight_nonneg _ _)
                    _ = 1 := by rw [mul_comm, weight_mul_neg]
                calc
                  weight (-(k : ℝ)) ξ * (‖ξ j‖ ^ k * ‖gHat ξ‖)
                    = (weight (-(k : ℝ)) ξ * ‖ξ j‖ ^ k) * ‖gHat ξ‖ := by ring
                  _ ≤ 1 * ‖gHat ξ‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
                  _ = ‖gHat ξ‖ := one_mul _
          have hintR : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (weight (-(k : ℝ)) ξ : ℂ) * ((-Complex.I) ^ k * wHat ξ)) volume := by
            refine hwHat_L1.norm.mono' ?_ ?_
            · exact ((Complex.continuous_ofReal.comp (continuous_weight _)).aestronglyMeasurable.mul
                (aestronglyMeasurable_const.mul hwHat_meas.aestronglyMeasurable))
            · exact ae_of_all _ fun ξ => by
                rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
                  Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
                have hle : weight (-(k : ℝ)) ξ ≤ 1 := by
                  simpa only [show weight (0 : ℝ) ξ = 1 by unfold weight; exact Real.rpow_zero _]
                    using weight_mono (neg_nonpos.mpr (Nat.cast_nonneg k)) ξ
                exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans (by rw [one_mul])
          have hw0 : ∀ ξ : EuclideanSpace ℝ (Fin d), ((weight (0 : ℝ) ξ : ℝ) : ℂ) = 1 :=
            fun ξ => by unfold weight; rw [Real.rpow_zero, Complex.ofReal_one]
          let μL := WeightedMeasure.ofWeightedDensity (volume : Measure (EuclideanSpace ℝ (Fin d)))
            0 (fun ξ => (weight (-(k : ℝ)) ξ : ℂ) * (((ξ j : ℂ) ^ k) * gHat ξ))
            (by simpa only [hw0, one_mul] using hintL)
          let μR := WeightedMeasure.ofWeightedDensity (volume : Measure (EuclideanSpace ℝ (Fin d)))
            0 (fun ξ => (weight (-(k : ℝ)) ξ : ℂ) * ((-Complex.I) ^ k * wHat ξ))
            (by simpa only [hw0, one_mul] using hintR)
          have hμ_eq : μL = μR := by
            apply WeightedMeasure.toTemperedDistribution_injective
            ext ψ
            rw [WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply,
              WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply]
            have hsw := hpair (weightSchwartzCLM (-(k : ℝ)) ψ)
            calc
              (∫ ξ, ψ ξ * ((weight (-(k : ℝ)) ξ : ℂ) * (((ξ j : ℂ) ^ k) * gHat ξ)))
                = ∫ ξ, (weightSchwartzCLM (-(k : ℝ)) ψ) ξ * (((ξ j : ℂ) ^ k) * gHat ξ) := by
                    apply integral_congr_ae
                    exact ae_of_all _ fun ξ => by
                      dsimp only
                      rw [weightSchwartzCLM_apply]
                      ring
              _ = ∫ ξ, (weightSchwartzCLM (-(k : ℝ)) ψ) ξ * ((-Complex.I) ^ k * wHat ξ) := hsw
              _ = ∫ ξ, ψ ξ * ((weight (-(k : ℝ)) ξ : ℂ) * ((-Complex.I) ^ k * wHat ξ)) := by
                    apply integral_congr_ae
                    exact ae_of_all _ fun ξ => by
                      dsimp only
                      rw [weightSchwartzCLM_apply]
                      ring
          have hfin := congrArg WeightedMeasure.toFinite hμ_eq
          simp only [μL, μR, WeightedMeasure.toFinite_ofWeightedDensity, hw0, one_mul] at hfin
          exact hintL.ae_eq_of_withDensityᵥ_eq hintR hfin
        have hae : (fun ξ : EuclideanSpace ℝ (Fin d) => ((ξ j : ℂ) ^ k) * gHat ξ) =ᵐ[volume]
            fun ξ => (-Complex.I) ^ k * wHat ξ := by
          filter_upwards [hae_weighted] with ξ hξ
          have hwne : (weight (-(k : ℝ)) ξ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne'
          exact mul_left_cancel₀ hwne hξ
        refine (hwHat_L1.norm).congr ?_
        filter_upwards [hae] with ξ hξ
        have hn := congrArg norm hξ
        simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
          Complex.norm_real] at hn
        exact hn.symm
    -- Combine all coordinate bounds with `weight_nat_le_coord_pow_sum`.
    have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        ((d + 1 : ℝ) ^ k) * (‖gHat ξ‖ + ∑ j : Fin d, ‖ξ j‖ ^ k * ‖gHat ξ‖))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (hgHat_L1.norm.add (integrable_finset_sum _ fun j _ => hcoord_int j)).const_mul _
    refine hdom.mono' ((Complex.continuous_ofReal.comp (continuous_weight _)).aestronglyMeasurable.mul
      hgHat_meas.aestronglyMeasurable) ?_
    exact ae_of_all _ fun ξ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
      calc
        weight (k : ℝ) ξ * ‖gHat ξ‖
          ≤ (((d + 1 : ℝ) ^ k) * (1 + ∑ j : Fin d, ‖ξ j‖ ^ k)) * ‖gHat ξ‖ :=
              mul_le_mul_of_nonneg_right (weight_nat_le_coord_pow_sum k ξ) (norm_nonneg _)
        _ = ((d + 1 : ℝ) ^ k) * (‖gHat ξ‖ + ∑ j : Fin d, ‖ξ j‖ ^ k * ‖gHat ξ‖) := by
              rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
  let gk : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)) :=
    ⟨fourierRadonOfDensity g.toDistribution hg_dens, by
      change HasFourierDensity (k : ℝ) (fourierRadonOfDensity g.toDistribution hg_dens).toDistribution
      rw [fourierRadonOfDensity_toDistribution]
      exact hg_dens⟩
  refine ⟨gk, fourierRadonOfDensity_toDistribution g.toDistribution hg_dens, ?_⟩
  apply toBoundedContinuous_injective (Nat.cast_nonneg k)
  ext x
  rw [toBoundedContinuous_product, _root_.BoundedContinuousFunction.mul_apply,
    toBoundedContinuous_constant]
  have hg_same (y : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous (Nat.cast_nonneg k) gk.1 y =
        toBoundedContinuous (le_refl 0) g.1 y := by
    have hinc : inclusion (Nat.cast_nonneg k) gk.1 = g.1 :=
      FourierRadon.ext (fourierRadonOfDensity_toDistribution g.toDistribution hg_dens)
    have hfm : finiteFourierMeasure (Nat.cast_nonneg k) gk.1 =
        finiteFourierMeasure (le_refl 0) g.1 := by
      apply LocalComplexMeasure.ofComplexMeasure_injective
      rw [ofComplexMeasure_finiteFourierMeasure, ofComplexMeasure_finiteFourierMeasure,
        ← hinc, fourierMeasure_inclusion_val]
    rw [toBoundedContinuous_apply, toBoundedContinuous_apply, hfm]
  have hL : toBoundedContinuous (Nat.cast_nonneg k) (constant (k : ℝ) c + f.1) x = hfn x := by
    change (toBoundedContinuousCLM (Nat.cast_nonneg k) (constant (k : ℝ) c + f.1)) x = _
    rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant, hfn_eq]
    rfl
  have hR : toBoundedContinuous (Nat.cast_nonneg k) (constant (k : ℝ) d' + gk.1) x = qfn x := by
    change (toBoundedContinuousCLM (Nat.cast_nonneg k) (constant (k : ℝ) d' + gk.1)) x = _
    rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant, hg_same x]
    change d' + toBoundedContinuous (le_refl 0) g.1 x = _
    exact (toBoundedContinuous_const_add d' g x).symm
  rw [hL, hR]
  exact hmul_pt x

/-! ### The unitized spectral algebra `A_k = ℂ + B^k(ℝ^d)` with its printed norm -/

/-- An element of `A_k = ℂ + B^k(ℝ^d)`, carrying its constant and
spectral-Barron components with the printed norm `‖c + f‖_{A_k} = |c| + ‖f‖_{B^k}`. -/
@[ext]
structure UnitizedSpectral (k : ℕ) (d : ℕ)
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    [BorelSpace (EuclideanSpace ℝ (Fin d))] where
  /-- Constant part `c ∈ ℂ`. -/
  constPart : ℂ
  /-- Spectral Barron part `f ∈ B^k(ℝ^d)`. -/
  spectralPart : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d))

namespace UnitizedSpectral

/-- The underlying element of `FourierRadon k (ℝ^d)`. -/
def toFourierRadon {k : ℕ} (a : UnitizedSpectral k d) :
    FourierRadon (k : ℝ) (EuclideanSpace ℝ (Fin d)) :=
  FourierRadon.constant (k : ℝ) a.constPart + a.spectralPart.1

/-- The exact norm `‖c + f‖_{A_k} = |c| + ‖f‖_{B^k}` displayed in Lemma 4.4. -/
def akNorm {k : ℕ} (a : UnitizedSpectral k d) : ℝ :=
  ‖a.constPart‖ + ‖a.spectralPart‖

/-- In positive dimension `d ≥ 1`, `ℂ ∩ B^k(ℝ^d) = {0}`, so `toFourierRadon`
is injective and the decomposition `c + f` (hence `‖c + f‖_{A_k}`) is unique. -/
theorem toFourierRadon_injective {k : ℕ} (hd : 0 < d) :
    Function.Injective (toFourierRadon (k := k) (d := d)) := by
  intro a b hab
  have hdiff : constant (k : ℝ) (a.constPart - b.constPart) =
      (b.spectralPart - a.spectralPart).1 := by
    have h1 : constant (k : ℝ) a.constPart - constant (k : ℝ) b.constPart =
        b.spectralPart.1 - a.spectralPart.1 := by
      unfold toFourierRadon at hab
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hab, add_comm])
    rw [Submodule.coe_sub, ← h1]
    apply toBoundedContinuous_injective (Nat.cast_nonneg k)
    ext x
    change (toBoundedContinuous (Nat.cast_nonneg k) (constant (k : ℝ) (a.constPart - b.constPart))) x =
      (toBoundedContinuousCLM (Nat.cast_nonneg k)
        (constant (k : ℝ) a.constPart - constant (k : ℝ) b.constPart)) x
    rw [map_sub, _root_.BoundedContinuousFunction.sub_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant, toBoundedContinuous_constant,
      toBoundedContinuous_constant]
    rfl
  have hc : a.constPart = b.constPart := by
    by_contra hne
    have hsub : a.constPart - b.constPart ≠ 0 := sub_ne_zero.mpr hne
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    haveI : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      ⟨⟨EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩, 0,
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.ne_zero ⟨0, hd⟩⟩⟩
    have hnot := FourierRadon.constant_not_hasFourierDensity
      (E := EuclideanSpace ℝ (Fin d)) (k : ℝ) (a.constPart - b.constPart) hsub
    rw [hdiff] at hnot
    exact hnot (b.spectralPart - a.spectralPart).2
  apply UnitizedSpectral.ext hc
  apply Subtype.ext
  unfold toFourierRadon at hab
  rw [hc] at hab
  exact add_left_cancel hab

/-- Lemma 4.4 in terms of `UnitizedSpectral k d`: if `a ∈ A_k` is invertible
in `A_0`, then its inverse lies in `A_k`. -/
theorem exists_inverse_of_zero_inverse {k : ℕ} (a : UnitizedSpectral k d)
    (b₀ : UnitizedSpectral 0 d)
    (hinv : product (Nat.cast_nonneg 0)
        (inclusion (Nat.cast_le.mpr (Nat.zero_le k)) a.toFourierRadon) b₀.toFourierRadon =
      FourierRadon.constant ((0 : ℕ) : ℝ) 1) :
    ∃ b : UnitizedSpectral k d,
      product (Nat.cast_nonneg k) a.toFourierRadon b.toFourierRadon = constant (k : ℝ) 1 ∧
      inclusion (Nat.cast_le.mpr (Nat.zero_le k)) b.toFourierRadon = b₀.toFourierRadon := by
  have hcast0 : ((0 : ℕ) : ℝ) = (0 : ℝ) := Nat.cast_zero
  have htoBC_add {s : ℝ} (hs : 0 ≤ s) (c : ℂ) (u : FourierRadon s (EuclideanSpace ℝ (Fin d)))
      (x : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous hs (constant s c + u) x = c + toBoundedContinuous hs u x := by
    have h1 : toBoundedContinuous hs (constant s c + u) =
        toBoundedContinuous hs (constant s c) + toBoundedContinuous hs u := by
      simpa only [toBoundedContinuousCLM_apply] using
        map_add (toBoundedContinuousCLM (E := EuclideanSpace ℝ (Fin d)) hs) (constant s c) u
    rw [h1, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuous_constant]
    rfl
  have htoBC_inc {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)
      (u : FourierRadon t (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous hs (inclusion hst u) x = toBoundedContinuous ht u x := by
    have hfm : finiteFourierMeasure hs (inclusion hst u) = finiteFourierMeasure ht u := by
      apply LocalComplexMeasure.ofComplexMeasure_injective
      rw [ofComplexMeasure_finiteFourierMeasure, ofComplexMeasure_finiteFourierMeasure,
        fourierMeasure_inclusion_val]
    rw [toBoundedContinuous_apply, toBoundedContinuous_apply, hfm]
  let g₀ : SpectralBarron 0 (EuclideanSpace ℝ (Fin d)) :=
    ⟨inclusion hcast0.ge b₀.spectralPart.1,
      (hasFourierDensity_iff_absolutelyContinuous _).mpr (by
        rw [fourierMeasure_inclusion_val]
        exact (hasFourierDensity_iff_absolutelyContinuous b₀.spectralPart.1).mp b₀.spectralPart.2)⟩
  have hinv0 : product (le_refl 0)
      (constant 0 a.constPart + (spectralInclusionZero k a.spectralPart).1)
      (constant 0 b₀.constPart + g₀.1) = constant 0 1 := by
    apply toBoundedContinuous_injective (le_refl 0)
    ext x
    have hpt := congrArg (fun u => toBoundedContinuous (Nat.cast_nonneg 0) u x) hinv
    dsimp only at hpt
    rw [toBoundedContinuous_product, _root_.BoundedContinuousFunction.mul_apply,
      toBoundedContinuous_constant] at hpt
    rw [toBoundedContinuous_product, _root_.BoundedContinuousFunction.mul_apply,
      toBoundedContinuous_constant]
    have hL : toBoundedContinuous (le_refl 0)
        (constant 0 a.constPart + (spectralInclusionZero k a.spectralPart).1) x =
        toBoundedContinuous (Nat.cast_nonneg 0)
          (inclusion (Nat.cast_le.mpr (Nat.zero_le k)) a.toFourierRadon) x := by
      rw [htoBC_add (le_refl 0), toBoundedContinuous_spectralInclusionZero,
        htoBC_inc (Nat.cast_nonneg 0) (Nat.cast_nonneg k)]
      exact (htoBC_add (Nat.cast_nonneg k) a.constPart a.spectralPart.1 x).symm
    have hR : toBoundedContinuous (le_refl 0) (constant 0 b₀.constPart + g₀.1) x =
        toBoundedContinuous (Nat.cast_nonneg 0) b₀.toFourierRadon x := by
      rw [htoBC_add (le_refl 0),
        htoBC_inc (le_refl 0) (Nat.cast_nonneg 0) hcast0.ge b₀.spectralPart.1 x]
      exact (htoBC_add (Nat.cast_nonneg 0) b₀.constPart b₀.spectralPart.1 x).symm
    rw [hL, hR]
    exact hpt
  obtain ⟨gk, hgk_dist, hgk_prod⟩ := inverse_mem_unitizedSpectral k a.constPart b₀.constPart
    a.spectralPart g₀ hinv0
  refine ⟨⟨b₀.constPart, gk⟩, hgk_prod, ?_⟩
  apply FourierRadon.ext
  have hgk_eq : gk.1.toDistribution = b₀.spectralPart.1.toDistribution :=
    hgk_dist.trans (inclusion_toDistribution hcast0.ge b₀.spectralPart.1)
  have hct : (inclusion (Nat.cast_le.mpr (Nat.zero_le k))
      (FourierRadon.constant (E := EuclideanSpace ℝ (Fin d)) (k : ℝ) b₀.constPart)) =
      FourierRadon.constant (E := EuclideanSpace ℝ (Fin d)) ((0 : ℕ) : ℝ) b₀.constPart := by
    apply toBoundedContinuous_injective (Nat.cast_nonneg 0)
    ext x
    rw [htoBC_inc (Nat.cast_nonneg 0) (Nat.cast_nonneg k),
      toBoundedContinuous_constant, toBoundedContinuous_constant]
  have hct_dist : (constant (E := EuclideanSpace ℝ (Fin d)) (k : ℝ) b₀.constPart).toDistribution =
      (constant (E := EuclideanSpace ℝ (Fin d)) ((0 : ℕ) : ℝ) b₀.constPart).toDistribution := by
    calc
      (constant (E := EuclideanSpace ℝ (Fin d)) (k : ℝ) b₀.constPart).toDistribution
        = (inclusion (Nat.cast_le.mpr (Nat.zero_le k))
            (constant (E := EuclideanSpace ℝ (Fin d)) (k : ℝ) b₀.constPart)).toDistribution :=
          (inclusion_toDistribution _ _).symm
      _ = (constant (E := EuclideanSpace ℝ (Fin d)) ((0 : ℕ) : ℝ) b₀.constPart).toDistribution :=
          congrArg FourierRadon.toDistribution hct
  rw [inclusion_toDistribution]
  unfold toFourierRadon
  rw [toDistribution_add, toDistribution_add, hgk_eq, hct_dist]

end UnitizedSpectral

end Barron.Wiener

end
