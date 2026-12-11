module

public import Barron.Wiener.HigherOrder
public import Barron.Parametrix.DifferentialEstimate
public import Barron.Operator.ClassicalPolynomial
public import Barron.Symbol.InverseCore

/-!
# Corollary 4.5 and Corollary 1.3: elliptic differential operators with Barron coefficients

For a second-order differential operator `L = ∑_{|α| ≤ 2} a_α(x) D^α` with
coefficients `a_α(x) = c_α + f_α(x)` where `c_α ∈ ℂ` and
`f_α ∈ B^k(ℝ^d) ∩ C_b^∞(ℝ^d)` (`k ≥ 2`), uniform ellipticity of the
principal symbol
`‖∑_{|α| = 2} a_α(x) ξ^α‖ ≥ c ‖ξ‖²` (`x ∈ ℝ^d`, `‖ξ‖ ≥ C`)
implies the uniform inverse condition of Definition 2.11 in `R̂^k(ℝ^d)` via:
1. Wiener's inverse theorem in `A_0 = ℂ + B^0(ℝ^d)` (`Barron.Wiener.Theorem`),
2. higher-order inverse closure in `A_k = ℂ + B^k(ℝ^d)` (Lemma 4.4),
3. compactness of the normalized coefficient parameter set and continuity of
   inversion in `R̂^k(ℝ^d)` (`Barron.Symbol.InverseCore`).

No uniform inverse hypothesis remains in the final statements of Corollary 4.5
and Corollary 1.3. Dimension `d = 0` is retained as well as `d ≥ 1`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction SchwartzMap

namespace Barron.Wiener

open Fourier FourierRadon FourierRadon.InverseMechanism Symbol Operator Parametrix Differential

variable {d : ℕ}

/-- Multiindices of exact order two (the principal symbol indices). -/
def principalMultiindices (d : ℕ) : Finset (Fin d → ℕ) :=
  (boundedDegreeMultiindices d 2).filter (fun α => multiindexOrder α = 2)

/-- Multiindices of order strictly less than two (lower-order terms). -/
def lowerOrderMultiindices (d : ℕ) : Finset (Fin d → ℕ) :=
  (boundedDegreeMultiindices d 2).filter (fun α => multiindexOrder α ≠ 2)

theorem boundedDegreeTwo_sum_split {M : Type*} [AddCommMonoid M] (g : (Fin d → ℕ) → M) :
    (∑ α ∈ boundedDegreeMultiindices d 2, g α) =
      (∑ α ∈ principalMultiindices d, g α) + (∑ α ∈ lowerOrderMultiindices d, g α) := by
  unfold principalMultiindices lowerOrderMultiindices
  exact (Finset.sum_filter_add_sum_filter_not (boundedDegreeMultiindices d 2)
    (fun α => multiindexOrder α = 2) g).symm

/-- Uniform ellipticity of the principal symbol of a second-order operator
with coefficients `a_α = c_α + f_α` (`f_α ∈ B^k(ℝ^d)`, `k ≥ 2`) implies the
uniform inverse condition of Definition 2.11 in `R̂^k(ℝ^d)`. -/
theorem hasUniformInverse_of_uniformlyElliptic
    (k : ℕ)
    (c : (Fin d → ℕ) → ℂ)
    (f : (Fin d → ℕ) → SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha_eq : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ x, a α x = c α + toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x)
    (hellip : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (x ξ : EuclideanSpace ℝ (Fin d)), C₀ ≤ ‖ξ‖ →
        c₀ * ‖ξ‖ ^ 2 ≤ ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖) :
    HasUniformInverse 2 (Nat.cast_nonneg k) (coefficientPolynomial 2 a) := by
  let I : Finset (Fin d → ℕ) := boundedDegreeMultiindices d 2
  -- Represent each coefficient `a α` in `FourierRadon k`.
  let coeffFR : (Fin d → ℕ) → FourierRadon (k : ℝ) (EuclideanSpace ℝ (Fin d)) :=
    fun α => constant (k : ℝ) (c α) + (f α).1
  have hcoeff_rep (α : Fin d → ℕ) (hα : multiindexOrder α ≤ 2) (x : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous (Nat.cast_nonneg k) (coeffFR α) x = a α x := by
    rw [ha_eq α hα x]
    change (toBoundedContinuousCLM (Nat.cast_nonneg k) (constant (k : ℝ) (c α) + (f α).1)) x = _
    rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
    rfl
  let A : EuclideanSpace ℝ (Fin d) → FourierRadon (k : ℝ) (EuclideanSpace ℝ (Fin d)) :=
    fun ξ => ∑ α ∈ I, monomial α ξ • coeffFR α
  have hA_rep (x ξ : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous (Nat.cast_nonneg k) (A ξ) x = coefficientPolynomial 2 a x ξ := by
    change (toBoundedContinuousCLM (Nat.cast_nonneg k)
      (∑ α ∈ I, monomial α ξ • coeffFR α)) x = _
    rw [map_sum, _root_.BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    unfold coefficientPolynomial
    apply Finset.sum_congr rfl
    intro α hα
    rw [map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
      toBoundedContinuousCLM_apply, hcoeff_rep α ((mem_boundedDegreeMultiindices 2 α).mp hα) x,
      mul_comm]
  -- Handle `d = 0` directly: `‖ξ‖ = 0 < 1` so `HasUniformInverseAt 2 _ 1` is vacuous.
  by_cases hd0 : d = 0
  · refine ⟨1, zero_lt_one, A, hA_rep, 0, fun ξ hξ => ?_⟩
    exfalso
    have hξ0 : ‖ξ‖ = 0 := by
      subst hd0
      simp only [Subsingleton.eq_zero ξ, norm_zero]
    linarith
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  obtain ⟨c₀, hc₀, C₀, hC₀, hellip_bound⟩ := hellip
  -- Bound the lower-order terms `|α| ≤ 1` uniformly in `x` by `Mlow * ⟨ξ⟩`.
  let Mlow : ℝ := ∑ α ∈ lowerOrderMultiindices d,
    ‖toBoundedContinuous (Nat.cast_nonneg k) (coeffFR α)‖
  have hMlow_nonneg : 0 ≤ Mlow := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlow_bound (x ξ : EuclideanSpace ℝ (Fin d)) :
      ‖∑ α ∈ lowerOrderMultiindices d, a α x * monomial α ξ‖ ≤ Mlow * weight 1 ξ := by
    calc
      ‖∑ α ∈ lowerOrderMultiindices d, a α x * monomial α ξ‖
        ≤ ∑ α ∈ lowerOrderMultiindices d, ‖a α x * monomial α ξ‖ := norm_sum_le _ _
      _ ≤ ∑ α ∈ lowerOrderMultiindices d,
            ‖toBoundedContinuous (Nat.cast_nonneg k) (coeffFR α)‖ * weight 1 ξ := by
          apply Finset.sum_le_sum
          intro α hα
          have hαmem := Finset.mem_filter.mp hα
          have hle2 : multiindexOrder α ≤ 2 := (mem_boundedDegreeMultiindices 2 α).mp hαmem.1
          have hle1 : multiindexOrder α ≤ 1 := by omega
          rw [norm_mul, ← hcoeff_rep α hle2 x]
          refine mul_le_mul ((toBoundedContinuous (Nat.cast_nonneg k) (coeffFR α)).norm_coe_le_norm x)
            ?_ (norm_nonneg _) (norm_nonneg _)
          exact (norm_monomial_le α ξ).trans (weight_mono (by exact_mod_cast hle1) ξ)
      _ = Mlow * weight 1 ξ := (Finset.sum_mul _ _ _).symm
  -- Choose radius `R > 0` and lower bound `δ = c₀ / 4 > 0`.
  let δ : ℝ := c₀ / 4
  have hδpos : 0 < δ := by positivity
  let R : ℝ := max (max C₀ 1) (4 * Mlow / c₀ + 1)
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right C₀ 1).trans (le_max_left _ _))
  have hpointwise_lb (x ξ : EuclideanSpace ℝ (Fin d)) (hξ : R ≤ ‖ξ‖) :
      δ ≤ ‖(weight (-2 : ℝ) ξ : ℂ) * coefficientPolynomial 2 a x ξ‖ := by
    have hξC₀ : C₀ ≤ ‖ξ‖ := ((le_max_left C₀ 1).trans (le_max_left _ _)).trans hξ
    have hξ1 : 1 ≤ ‖ξ‖ := ((le_max_right C₀ 1).trans (le_max_left _ _)).trans hξ
    have hξM : 4 * Mlow / c₀ + 1 ≤ ‖ξ‖ := (le_max_right _ _).trans hξ
    have hw2_eq : weight (2 : ℝ) ξ = 1 + ‖ξ‖ ^ 2 := by
      unfold weight bracket
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.sq_sqrt (by positivity)]
    have hw2_le : weight (2 : ℝ) ξ ≤ 2 * ‖ξ‖ ^ 2 := by
      rw [hw2_eq]
      nlinarith
    have hw2_pos : 0 < weight (2 : ℝ) ξ := weight_pos 2 ξ
    have hwneg2_eq : weight (-2 : ℝ) ξ = (weight (2 : ℝ) ξ)⁻¹ := by
      have h := weight_mul_neg (2 : ℝ) ξ
      exact eq_inv_of_mul_eq_one_right h
    have hprinc : c₀ / 2 ≤ weight (-2 : ℝ) ξ *
        ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖ := by
      have h1 := hellip_bound x ξ hξC₀
      have h2 : c₀ / 2 * weight (2 : ℝ) ξ ≤ c₀ * ‖ξ‖ ^ 2 := by nlinarith
      rw [hwneg2_eq]
      rw [inv_mul_eq_div, le_div_iff₀ hw2_pos]
      linarith
    have hlow : weight (-2 : ℝ) ξ *
        ‖∑ α ∈ lowerOrderMultiindices d, a α x * monomial α ξ‖ ≤ c₀ / 4 := by
      have h1 := hlow_bound x ξ
      have hwprod : weight (-2 : ℝ) ξ * weight 1 ξ = weight (-1 : ℝ) ξ := by
        rw [← weight_add]
        norm_num
      have hwneg1 : weight (-1 : ℝ) ξ ≤ ‖ξ‖⁻¹ := by
        have h1' : ‖ξ‖ ≤ weight (1 : ℝ) ξ := by
          unfold weight; rw [Real.rpow_one]; exact norm_le_bracket ξ
        have hinv : weight (-1 : ℝ) ξ = (weight (1 : ℝ) ξ)⁻¹ :=
          eq_inv_of_mul_eq_one_right (weight_mul_neg 1 ξ)
        rw [hinv]
        exact inv_anti₀ (by linarith) h1'
      have h2 : weight (-2 : ℝ) ξ *
          ‖∑ α ∈ lowerOrderMultiindices d, a α x * monomial α ξ‖ ≤ Mlow / ‖ξ‖ := by
        calc
          weight (-2 : ℝ) ξ * ‖∑ α ∈ lowerOrderMultiindices d, a α x * monomial α ξ‖
            ≤ weight (-2 : ℝ) ξ * (Mlow * weight 1 ξ) :=
                mul_le_mul_of_nonneg_left h1 (weight_nonneg _ _)
          _ = Mlow * (weight (-2 : ℝ) ξ * weight 1 ξ) := by ring
          _ = Mlow * weight (-1 : ℝ) ξ := by rw [hwprod]
          _ ≤ Mlow * ‖ξ‖⁻¹ := mul_le_mul_of_nonneg_left hwneg1 hMlow_nonneg
          _ = Mlow / ‖ξ‖ := div_eq_mul_inv Mlow ‖ξ‖ |>.symm
      have h3 : Mlow / ‖ξ‖ ≤ c₀ / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
        have h4 : 4 * Mlow ≤ c₀ * ‖ξ‖ := by
          have := (div_le_iff₀ hc₀).mp (by linarith : 4 * Mlow / c₀ ≤ ‖ξ‖)
          linarith
        linarith
      exact h2.trans h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    unfold coefficientPolynomial
    rw [boundedDegreeTwo_sum_split]
    have htri := norm_sub_norm_le
      (∑ α ∈ principalMultiindices d, a α x * monomial α ξ)
      (-(∑ α ∈ lowerOrderMultiindices d, a α x * monomial α ξ))
    rw [sub_neg_eq_add, norm_neg] at htri
    have hmul_tri := mul_le_mul_of_nonneg_left htri (weight_nonneg (-2 : ℝ) ξ)
    rw [mul_sub] at hmul_tri
    dsimp only [δ]
    linarith
  -- Compact parameter space `Kparam ⊆ (I → ℂ)` of bounded normalized coefficients.
  let Bparam : Set (I → ℂ) := Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1)
  have hBparam_compact : IsCompact Bparam :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  let Φ : (I → ℂ) → FourierRadon (k : ℝ) (EuclideanSpace ℝ (Fin d)) :=
    fun μ => ∑ α : I, μ α • coeffFR α.val
  have hΦ_cont : Continuous Φ :=
    continuous_finset_sum Finset.univ fun α _ => (continuous_apply α).smul continuous_const
  let Kparam : Set (I → ℂ) :=
    Bparam ∩ ⋂ x : EuclideanSpace ℝ (Fin d),
      {μ : I → ℂ | δ ≤ ‖toBoundedContinuous (Nat.cast_nonneg k) (Φ μ) x‖}
  have hKparam_compact : IsCompact Kparam := by
    refine hBparam_compact.inter_right ?_
    refine isClosed_iInter fun x => ?_
    have hev_cont : Continuous (fun μ : I → ℂ =>
        ‖toBoundedContinuous (Nat.cast_nonneg k) (Φ μ) x‖) := by
      let ev : FourierRadon (k : ℝ) (EuclideanSpace ℝ (Fin d)) →L[ℂ] ℂ :=
        (_root_.BoundedContinuousFunction.evalCLM ℂ x).comp
          (toBoundedContinuousCLM (Nat.cast_nonneg k))
      exact (ev.continuous.comp hΦ_cont).norm
    exact isClosed_le continuous_const hev_cont
  -- Every `μ ∈ Kparam` gives an invertible element `Φ μ ∈ R̂^k(ℝ^d)` via Wiener + Lemma 4.4.
  have hΦ_unit (μ : I → ℂ) (hμ : μ ∈ Kparam) :
      HasProductInverse (Nat.cast_nonneg k) (Φ μ) := by
    let cμ : ℂ := ∑ α : I, μ α * c α.val
    let fμ : SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)) :=
      ∑ α : I, μ α • f α.val
    have hΦ_split : Φ μ = constant (k : ℝ) cμ + fμ.1 := by
      apply toBoundedContinuous_injective (Nat.cast_nonneg k)
      ext x
      have hL : toBoundedContinuous (Nat.cast_nonneg k) (Φ μ) x =
          ∑ α : I, μ α * (c α.val + toBoundedContinuous (Nat.cast_nonneg k) (f α.val).1 x) := by
        change (toBoundedContinuousCLM (Nat.cast_nonneg k)
          (∑ α : I, μ α • (constant (k : ℝ) (c α.val) + (f α.val).1))) x = _
        rw [map_sum, _root_.BoundedContinuousFunction.coe_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro α _
        rw [map_smul, map_add, _root_.BoundedContinuousFunction.smul_apply,
          _root_.BoundedContinuousFunction.add_apply, smul_eq_mul,
          toBoundedContinuousCLM_apply, toBoundedContinuousCLM_apply,
          toBoundedContinuous_constant]
        rfl
      have hR : toBoundedContinuous (Nat.cast_nonneg k) (constant (k : ℝ) cμ + fμ.1) x =
          cμ + ∑ α : I, μ α * toBoundedContinuous (Nat.cast_nonneg k) (f α.val).1 x := by
        have hfμ_val : fμ.1 = ∑ α : I, μ α • (f α.val).1 := by
          simpa only [Submodule.coe_smul] using
            AddSubmonoidClass.coe_finset_sum (fun α : I => μ α • f α.val) Finset.univ
        rw [hfμ_val]
        change (toBoundedContinuousCLM (Nat.cast_nonneg k)
          (constant (k : ℝ) cμ + ∑ α : I, μ α • (f α.val).1)) x = _
        rw [map_add, map_sum, _root_.BoundedContinuousFunction.add_apply,
          _root_.BoundedContinuousFunction.coe_sum, Finset.sum_apply,
          toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
        congr 1
        apply Finset.sum_congr rfl
        intro α _
        rw [map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
          toBoundedContinuousCLM_apply]
      rw [hL, hR]
      simp only [cμ, mul_add, Finset.sum_add_distrib]
    have hlb (x : EuclideanSpace ℝ (Fin d)) :
        δ ≤ ‖cμ + toBoundedContinuous (le_refl 0) (spectralInclusionZero k fμ).1 x‖ := by
      have hx := (Set.mem_iInter.mp hμ.2) x
      rw [Set.mem_setOf_eq, hΦ_split] at hx
      rw [toBoundedContinuous_spectralInclusionZero]
      have hrep_split : toBoundedContinuous (Nat.cast_nonneg k) (constant (k : ℝ) cμ + fμ.1) x =
          cμ + toBoundedContinuous (Nat.cast_nonneg k) fμ.1 x := by
        change (toBoundedContinuousCLM (Nat.cast_nonneg k) (constant (k : ℝ) cμ + fμ.1)) x = _
        rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
          toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
        rfl
      rwa [hrep_split] at hx
    have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_euclideanSpace_fin]
      exact hd
    obtain ⟨d', g₀, hinv0⟩ := exists_unitized_inverse_of_lower_bound hpos cμ
      (spectralInclusionZero k fμ) hδpos hlb
    obtain ⟨gk, _, hinvk⟩ := inverse_mem_unitizedSpectral k cμ d' fμ g₀ hinv0
    refine ⟨constant (k : ℝ) d' + gk.1, ?_, ?_⟩
    · rwa [hΦ_split]
    · rw [product_comm, hΦ_split]
      exact hinvk
  -- Compact image `Φ '' Kparam` lies inside the domain of continuous inversion `algebraInverse`.
  have himg_compact : IsCompact (Φ '' Kparam) := hKparam_compact.image hΦ_cont
  have hinv_contOn : ContinuousOn (fun u => algebraInverse (Nat.cast_nonneg k) u) (Φ '' Kparam) := by
    have hsub : Φ '' Kparam ⊆ {u | HasProductInverse (Nat.cast_nonneg k) u} := by
      rintro _ ⟨μ, hμ, rfl⟩
      exact hΦ_unit μ hμ
    exact ((contDiffOn_algebraInverse (Nat.cast_nonneg k) 0).continuousOn).mono hsub
  obtain ⟨M, hM⟩ := himg_compact.exists_bound_of_continuousOn hinv_contOn
  refine ⟨R, hRpos, A, hA_rep, M, fun ξ hξ => ?_⟩
  let μξ : I → ℂ := fun α => (weight (-2 : ℝ) ξ : ℂ) * monomial α.val ξ
  have hΦξ : Φ μξ = (weight (-2 : ℝ) ξ : ℂ) • A ξ := by
    change (∑ α : I, ((weight (-2 : ℝ) ξ : ℂ) * monomial α.val ξ) • coeffFR α.val) =
      (weight (-2 : ℝ) ξ : ℂ) • (∑ α ∈ I, monomial α ξ • coeffFR α)
    rw [Finset.smul_sum, ← Finset.sum_coe_sort I (fun α => (weight (-2 : ℝ) ξ : ℂ) • (monomial α ξ • coeffFR α))]
    apply Finset.sum_congr rfl
    intro α _
    rw [smul_smul]
  have hμξ_mem : μξ ∈ Kparam := by
    refine ⟨fun α _ => ?_, Set.mem_iInter.mpr fun x => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      simp only [μξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
      have hle2 : multiindexOrder α.val ≤ 2 := (mem_boundedDegreeMultiindices 2 α.val).mp α.property
      have hmon : ‖monomial α.val ξ‖ ≤ weight (2 : ℝ) ξ :=
        (norm_monomial_le α.val ξ).trans (weight_mono (by exact_mod_cast hle2) ξ)
      calc
        weight (-2 : ℝ) ξ * ‖monomial α.val ξ‖
          ≤ weight (-2 : ℝ) ξ * weight (2 : ℝ) ξ :=
              mul_le_mul_of_nonneg_left hmon (weight_nonneg _ _)
        _ = 1 := by rw [mul_comm, weight_mul_neg]
    · rw [Set.mem_setOf_eq, hΦξ]
      have hrep_ξ : toBoundedContinuous (Nat.cast_nonneg k) ((weight (-2 : ℝ) ξ : ℂ) • A ξ) x =
          (weight (-2 : ℝ) ξ : ℂ) * coefficientPolynomial 2 a x ξ := by
        change (toBoundedContinuousCLM (Nat.cast_nonneg k) ((weight (-2 : ℝ) ξ : ℂ) • A ξ)) x = _
        rw [map_smul, _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul,
          toBoundedContinuousCLM_apply, hA_rep x ξ]
      rw [hrep_ξ]
      exact hpointwise_lb x ξ hξ
  have hunitξ : HasProductInverse (Nat.cast_nonneg k) ((weight (-2 : ℝ) ξ : ℂ) • A ξ) := by
    rw [← hΦξ]
    exact hΦ_unit μξ hμξ_mem
  refine ⟨algebraInverse (Nat.cast_nonneg k) ((weight (-2 : ℝ) ξ : ℂ) • A ξ),
    product_algebraInverse (Nat.cast_nonneg k) hunitξ,
    algebraInverse_product (Nat.cast_nonneg k) hunitξ, ?_⟩
  rw [← hΦξ]
  exact hM (Φ μξ) ⟨μξ, hμξ_mem, rfl⟩

/-- Corollary 4.5 / Corollary 1.3 (Fourier–Radon form).
Let `k ≥ 2` be an integer and let `a_α(x) = c_α + f_α(x)` with `c_α ∈ ℂ`
and `f_α ∈ B^k(ℝ^d) ∩ C_b^∞(ℝ^d)` for `|α| ≤ 2`. Assume the principal
symbol is uniformly elliptic: `‖∑_{|α|=2} a_α(x) ξ^α‖ ≥ c ‖ξ‖²` for
`‖ξ‖ ≥ C`. Then for `2 - k ≤ s ≤ k - 1`, there is `C_s > 0` such that
every `u ∈ R̂^s(ℝ^d)` with `L u ∈ R̂^s(ℝ^d)` belongs to `R̂^{s+2}(ℝ^d)`
and satisfies `‖u‖_{R̂^{s+2}} ≤ C_s (‖L u‖_{R̂^s} + ‖u‖_{R̂^s})`, where
`L = ∑_{|α| ≤ 2} a_α(x) D^α`. -/
theorem corollary_4_5_fourierRadon
    (k : ℕ) (hk : 2 ≤ k)
    (c : (Fin d → ℕ) → ℂ)
    (f : (Fin d → ℕ) → SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha_eq : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ x, a α x = c α + toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x)
    (hfsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ContDiff ℝ ∞ (fun x => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x))
    (hfbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖multiindexPartial γ
          (fun z => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 z) x‖ ≤ C)
    (hellip : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (x ξ : EuclideanSpace ℝ (Fin d)), C₀ ≤ ‖ξ‖ →
        c₀ * ‖ξ‖ ^ 2 ≤ ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖)
    (s : ℝ) (hlower : 2 - (k : ℝ) ≤ s) (hupper : s ≤ (k : ℝ) - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u g : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        (∑ α ∈ boundedDegreeMultiindices d 2,
          (TemperedDistribution.smulLeftCLM ℂ (a α)).comp (multiindexDerivCLM α))
            u.toDistribution = g.toDistribution →
          ∃ v : FourierRadon (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖g‖ + ‖u‖) := by
  have hk_ge : (3 / 2 : ℝ) ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∃ u : FourierRadon (k : ℝ) (EuclideanSpace ℝ (Fin d)),
        ∀ x, toBoundedContinuous (by linarith) u x = a α x := by
    intro α hα
    refine ⟨constant (k : ℝ) (c α) + (f α).1, fun x => ?_⟩
    rw [ha_eq α hα x]
    change (toBoundedContinuousCLM (Nat.cast_nonneg k) (constant (k : ℝ) (c α) + (f α).1)) x = _
    rw [map_add, _root_.BoundedContinuousFunction.add_apply, toBoundedContinuousCLM_apply,
      toBoundedContinuousCLM_apply, toBoundedContinuous_constant]
    rfl
  have hasmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 → ContDiff ℝ ∞ (a α) := by
    intro α hα
    have heq : a α = fun x => c α + toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x :=
      funext (ha_eq α hα)
    rw [heq]
    exact contDiff_const.add (hfsmooth α hα)
  have habound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (a α) x‖ ≤ C := by
    intro α hα γ
    have heq : a α = fun x => c α + toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x :=
      funext (ha_eq α hα)
    rw [heq]
    by_cases hγ0 : γ = 0
    · subst hγ0
      obtain ⟨C, hC, hCb⟩ := hfbound α hα 0
      refine ⟨‖c α‖ + C, add_nonneg (norm_nonneg _) hC, fun x => ?_⟩
      change ‖multiindexPartial (fun _ => 0) _ x‖ ≤ _
      rw [multiindexPartial_zero]
      have hx := hCb x
      change ‖multiindexPartial (fun _ => 0) _ x‖ ≤ C at hx
      rw [multiindexPartial_zero] at hx
      exact (norm_add_le _ _).trans (add_le_add le_rfl hx)
    · obtain ⟨C, hC, hCb⟩ := hfbound α hα γ
      refine ⟨C, hC, fun x => ?_⟩
      have hadd := multiindexPartial_add_functions γ
        (contDiff_const (c := c α)) (hfsmooth α hα)
      have hconst0 : multiindexPartial γ (fun _ : EuclideanSpace ℝ (Fin d) => c α) = 0 :=
        multiindexPartial_const_of_ne γ hγ0 (c α)
      have hpx := congrFun hadd x
      rw [hconst0, Pi.zero_apply, zero_add] at hpx
      rw [hpx]
      exact hCb x
  have hinv := hasUniformInverse_of_uniformlyElliptic k c f a ha_eq hellip
  obtain ⟨C, hC, hest⟩ := exists_secondOrder_ellipticEstimate (k : ℝ) hk_ge a
    hFR hasmooth habound hinv s hlower hupper
  have ha_sym := coefficientPolynomial_mem_fourierRadonSymbol (k : ℝ) (by linarith) 2 a
    hFR hasmooth habound
  have hL_eq : classicalQuantizationDistributionCLM ha_sym.1 =
      ∑ α ∈ boundedDegreeMultiindices d 2,
        (TemperedDistribution.smulLeftCLM ℂ (a α)).comp (multiindexDerivCLM α) :=
    classicalQuantizationDistributionCLM_coefficientPolynomial 2 a hasmooth habound ha_sym.1
  refine ⟨C + 1, by linarith, fun u g hLu => ?_⟩
  rw [← hL_eq] at hLu
  obtain ⟨v, hv, hnorm⟩ := hest u g hLu
  refine ⟨v, hv, hnorm.trans ?_⟩
  have hnn : 0 ≤ ‖g‖ + ‖u‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Corollary 4.5 / Corollary 1.3 (spectral Barron form), under the exact
same hypotheses. -/
theorem corollary_4_5_spectralBarron
    (k : ℕ) (hk : 2 ≤ k)
    (c : (Fin d → ℕ) → ℂ)
    (f : (Fin d → ℕ) → SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha_eq : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ x, a α x = c α + toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x)
    (hfsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ContDiff ℝ ∞ (fun x => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x))
    (hfbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖multiindexPartial γ
          (fun z => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 z) x‖ ≤ C)
    (hellip : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (x ξ : EuclideanSpace ℝ (Fin d)), C₀ ≤ ‖ξ‖ →
        c₀ * ‖ξ‖ ^ 2 ≤ ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖)
    (s : ℝ) (hlower : 2 - (k : ℝ) ≤ s) (hupper : s ≤ (k : ℝ) - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u g : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        (∑ α ∈ boundedDegreeMultiindices d 2,
          (TemperedDistribution.smulLeftCLM ℂ (a α)).comp (multiindexDerivCLM α))
            u.toDistribution = g.toDistribution →
          ∃ v : SpectralBarron (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖g‖ + ‖u‖) := by
  obtain ⟨C, hC, hest⟩ := corollary_4_5_fourierRadon k hk c f a ha_eq hfsmooth hfbound
    hellip s hlower hupper
  refine ⟨C, hC, fun u g hLu => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hest u.1 g.1 hLu
  exact ⟨⟨v, SpectralBarron.hasFourierDensity_of_toDistribution_eq u v hv.symm⟩, hv, hnorm⟩

end Barron.Wiener

end
