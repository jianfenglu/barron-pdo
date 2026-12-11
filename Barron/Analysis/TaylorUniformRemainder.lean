module

public import Barron.Analysis.TaylorRemainder
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameter-uniform finite Taylor remainder

The same finite `C^N` proof is used with derivative constants chosen before
an arbitrary auxiliary parameter. This is needed when the auxiliary parameter
is the spatial point in a classical symbol estimate. No topology or uniform
smoothness of the parameter family is assumed: only the explicit uniform
coordinate derivative bounds are used to select the final constant.

The native derivative expansion and all near/far geometry are the already
proved components of `TaylorRemainder`. Its original source statements and
proofs are unchanged. The exponent remains exactly `max {N,q,N-q}`.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron

open Differential

variable {d : ℕ} {Z F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform coordinate constants give one native derivative constant before
the auxiliary parameter and the frequency point. -/
theorem exists_norm_iteratedFDeriv_bound_uniform {N : ℕ}
    {A : Z → EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hA : ∀ z, ContDiff ℝ N (A z))
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α = N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
        ‖multiindexPartial α (A z) ξ‖ ≤ C * weight (q - N) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
      ‖iteratedFDeriv ℝ N (A z) ξ‖ ≤ C * weight (q - N) ξ := by
  have htuple (p : Fin N → Fin d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
      ‖multiindexPartial (fun j => (List.ofFn p).count j) (A z) ξ‖ ≤
        C * weight (q - N) ξ := by
    apply hgrowth
    exact sum_count_coordinateTuple p
  choose C hC hbound using htuple
  refine ⟨∑ p : Fin N → Fin d, C p, Finset.sum_nonneg (fun p _ => hC p), ?_⟩
  intro z ξ
  calc
    ‖iteratedFDeriv ℝ N (A z) ξ‖ ≤ ∑ p : Fin N → Fin d,
        ‖multiindexPartial (fun j => (List.ofFn p).count j) (A z) ξ‖ :=
      norm_iteratedFDeriv_le_sum_multiindexPartial_of_contDiff (hA z) ξ
    _ ≤ ∑ p : Fin N → Fin d, C p * weight (q - N) ξ :=
      Finset.sum_le_sum fun p _ => hbound p z ξ
    _ = _ := by rw [Finset.sum_mul]

/-- The near-region estimate uses a highest-derivative constant chosen
before the auxiliary parameter. Only the finite source regularity is used. -/
theorem exists_near_taylorRemainder_bound_uniform {n : ℕ}
    {A : Z → EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hA : ∀ z, ContDiff ℝ (n + 1 : ℕ) (A z))
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α = n + 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
        ‖multiindexPartial α (A z) ξ‖ ≤ C * weight (q - (n + 1 : ℕ)) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ξ θ,
      ‖θ‖ ≤ (1 / 2 : ℝ) * bracket ξ →
      ‖taylorRemainder (n + 1) (A z) ξ θ‖ ≤
        K * weight (q - (n + 1 : ℕ)) ξ *
          weight (taylorMomentExponent (n + 1) q) θ := by
  obtain ⟨C, hC, hderivative⟩ := exists_norm_iteratedFDeriv_bound_uniform hA hgrowth
  let M : ℝ := max ((1 / 2 : ℝ) ^ (q - (n + 1 : ℕ)))
    ((3 / 2 : ℝ) ^ (q - (n + 1 : ℕ)))
  have hM : 0 ≤ M :=
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans (le_max_left _ _)
  refine ⟨C * M, mul_nonneg hC hM, ?_⟩
  intro z ξ θ hnear
  have hline : ContDiff ℝ (n + 1 : ℕ) (fun t : ℝ => A z (ξ + t • θ)) :=
    (hA z).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinebound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (n + 1) (fun s : ℝ => A z (ξ + s • θ)) (Set.Icc 0 1) t‖ ≤
        (C * M) * weight (q - (n + 1 : ℕ)) ξ * ‖θ‖ ^ (n + 1) := by
    rw [iteratedDerivWithin_affineLine_of_contDiff (hA z) le_rfl ξ θ t ht]
    calc
      ‖iteratedFDeriv ℝ (n + 1) (A z) (ξ + t • θ) (fun _ : Fin (n + 1) => θ)‖ ≤
          ‖iteratedFDeriv ℝ (n + 1) (A z) (ξ + t • θ)‖ * ‖θ‖ ^ (n + 1) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ (n + 1) (A z) (ξ + t • θ)).le_opNorm
            (fun _ : Fin (n + 1) => θ)
      _ ≤ (C * weight (q - (n + 1 : ℕ)) (ξ + t • θ)) * ‖θ‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hderivative z _) (pow_nonneg (norm_nonneg θ) _)
      _ ≤ (C * (M * weight (q - (n + 1 : ℕ)) ξ)) * ‖θ‖ ^ (n + 1) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg θ) _)
        exact mul_le_mul_of_nonneg_left (weight_near_segment_le _ ξ θ t hnear ht) hC
      _ = _ := by ring
  have htaylor := taylor_mean_remainder_bound (by norm_num : (0 : ℝ) ≤ 1)
    hline.contDiffOn (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hlinebound
  rw [taylorWithinEval_affineLine_eq_taylorPolynomial (hA z) ξ θ] at htaylor
  have hbefore : ‖taylorRemainder (n + 1) (A z) ξ θ‖ ≤
      ((C * M) * weight (q - (n + 1 : ℕ)) ξ * ‖θ‖ ^ (n + 1)) /
        (n.factorial : ℝ) := by
    simpa only [one_smul, sub_zero, one_pow, mul_one, taylorRemainder] using htaylor
  have hnonneg : 0 ≤ (C * M) * weight (q - (n + 1 : ℕ)) ξ * ‖θ‖ ^ (n + 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hM) (weight_nonneg _ _))
      (pow_nonneg (norm_nonneg θ) _)
  have hfactorial : 1 ≤ (n.factorial : ℝ) :=
    Nat.one_le_cast.mpr (Nat.succ_le_iff.mpr (Nat.factorial_pos n))
  have hpower : ‖θ‖ ^ (n + 1) ≤ weight (taylorMomentExponent (n + 1) q) θ := by
    calc
      ‖θ‖ ^ (n + 1) ≤ bracket θ ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg θ) (norm_le_bracket θ) _
      _ = weight (n + 1 : ℕ) θ := (Real.rpow_natCast _ _).symm
      _ ≤ _ := weight_mono (natCast_le_taylorMomentExponent (n + 1) q) θ
  exact (hbefore.trans (div_le_self hnonneg hfactorial)).trans
    (mul_le_mul_of_nonneg_left hpower
      (mul_nonneg (mul_nonneg hC hM) (weight_nonneg _ _)))

/-- The full lower polynomial has one far-region constant before the
auxiliary parameter as well as both frequency variables. -/
theorem exists_far_taylorPolynomial_bound_uniform (N : ℕ)
    {A : Z → EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
        ‖multiindexPartial α (A z) ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ξ θ, bracket ξ ≤ 2 * ‖θ‖ →
      ‖taylorPolynomial N (A z) ξ θ‖ ≤ K * weight (q - N) ξ *
        weight (taylorMomentExponent N q) θ := by
  have hchoose (α : Fin d → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (multiindexOrder α ≤ N → ∀ z ξ,
        ‖multiindexPartial α (A z) ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) := by
    by_cases hα : multiindexOrder α ≤ N
    · obtain ⟨C, hC, hbound⟩ := hgrowth α hα
      exact ⟨C, hC, fun _ => hbound⟩
    · exact ⟨0, le_rfl, fun h => False.elim (hα h)⟩
  choose C hC hbound using hchoose
  let K : ℝ := ∑ k ∈ Finset.range N, ∑ α ∈ Finset.piAntidiag Finset.univ k,
    C α * (2 : ℝ) ^ ((N : ℝ) - (k : ℝ))
  have hK : 0 ≤ K := by
    apply Finset.sum_nonneg
    intro k _
    apply Finset.sum_nonneg
    intro α _
    exact mul_nonneg (hC α) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨K, hK, ?_⟩
  intro z ξ θ hfar
  have hterm (k : ℕ) (hk : k ∈ Finset.range N)
      (α : Fin d → ℕ) (hα : α ∈ Finset.piAntidiag Finset.univ k) :
      ‖taylorMultiindexCoefficient α θ • multiindexPartial α (A z) ξ‖ ≤
        (C α * (2 : ℝ) ^ ((N : ℝ) - (k : ℝ))) * weight (q - N) ξ *
          weight (taylorMomentExponent N q) θ := by
    have hdegree : multiindexOrder α = k := (mem_taylorPolynomial_degree α k).mp hα
    have hkN : k ≤ N := (Finset.mem_range.mp hk).le
    have hαN : multiindexOrder α ≤ N := by rw [hdegree]; exact hkN
    have hc : ‖taylorMultiindexCoefficient α θ‖ ≤ weight (k : ℝ) θ := by
      simpa only [hdegree] using norm_taylorMultiindexCoefficient_le α θ
    have hd : ‖multiindexPartial α (A z) ξ‖ ≤ C α * weight (q - (k : ℝ)) ξ := by
      simpa only [hdegree] using hbound α hαN z ξ
    rw [norm_smul]
    calc
      ‖taylorMultiindexCoefficient α θ‖ * ‖multiindexPartial α (A z) ξ‖ ≤
          weight (k : ℝ) θ * (C α * weight (q - (k : ℝ)) ξ) :=
        mul_le_mul hc hd (norm_nonneg _) (weight_nonneg _ _)
      _ = C α * (weight (k : ℝ) θ * weight (q - (k : ℝ)) ξ) := by ring
      _ ≤ C α * ((2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - N) ξ *
          weight (taylorMomentExponent N q) θ) :=
        mul_le_mul_of_nonneg_left
          (weight_taylor_monomial_far_bound N k q ξ θ hkN hfar) (hC α)
      _ = _ := by ring
  calc
    ‖taylorPolynomial N (A z) ξ θ‖ ≤
        ∑ k ∈ Finset.range N,
          ‖∑ α ∈ Finset.piAntidiag Finset.univ k,
            taylorMultiindexCoefficient α θ • multiindexPartial α (A z) ξ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ∑ α ∈ Finset.piAntidiag Finset.univ k,
        ‖taylorMultiindexCoefficient α θ • multiindexPartial α (A z) ξ‖ :=
      Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (C α * (2 : ℝ) ^ ((N : ℝ) - (k : ℝ))) * weight (q - N) ξ *
          weight (taylorMomentExponent N q) θ :=
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun α hα => hterm k hk α hα
    _ = K * weight (q - N) ξ * weight (taylorMomentExponent N q) θ := by
      dsimp only [K]
      simp only [Finset.sum_mul]

/-- The actual full far-region remainder is controlled uniformly in the
auxiliary parameter, for every real symbol order. -/
theorem exists_far_taylorRemainder_bound_uniform (N : ℕ)
    {A : Z → EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
        ‖multiindexPartial α (A z) ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ξ θ, bracket ξ ≤ 2 * ‖θ‖ →
      ‖taylorRemainder N (A z) ξ θ‖ ≤ K * weight (q - N) ξ *
        weight (taylorMomentExponent N q) θ := by
  obtain ⟨P, hP, hpoly⟩ := exists_far_taylorPolynomial_bound_uniform N hgrowth
  obtain ⟨C, hC, hzero⟩ := hgrowth (fun _ => 0) (by
    rw [multiindexOrder_zero]
    exact Nat.zero_le N)
  have hpoint (z : Z) (ξ : EuclideanSpace ℝ (Fin d)) : ‖A z ξ‖ ≤ C * weight q ξ := by
    simpa only [multiindexPartial_zero, multiindexOrder_zero, Nat.cast_zero, sub_zero] using
      hzero z ξ
  let B : ℝ := (3 : ℝ) ^ max q 0 * (2 : ℝ) ^ max ((N : ℝ) - q) 0
  have hB : 0 ≤ B :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C * B + P, add_nonneg (mul_nonneg hC hB) hP, ?_⟩
  intro z ξ θ hfar
  calc
    ‖taylorRemainder N (A z) ξ θ‖ ≤ ‖A z (ξ + θ)‖ + ‖taylorPolynomial N (A z) ξ θ‖ :=
      norm_sub_le _ _
    _ ≤ C * weight q (ξ + θ) +
        P * weight (q - N) ξ * weight (taylorMomentExponent N q) θ :=
      add_le_add (hpoint z _) (hpoly z ξ θ hfar)
    _ ≤ C * (B * weight (q - N) ξ * weight (taylorMomentExponent N q) θ) +
        P * weight (q - N) ξ * weight (taylorMomentExponent N q) θ :=
      add_le_add
        (mul_le_mul_of_nonneg_left (weight_add_le_taylor_far N q ξ θ hfar) hC) le_rfl
    _ = _ := by ring

/-- Uniform finite source jets give one exact Taylor remainder constant
before every auxiliary parameter, base point, and displacement. This includes
`N=0`, all real orders, and zero-dimensional domains. -/
theorem exists_taylorRemainder_bound_uniform (N : ℕ)
    {A : Z → EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hA : ∀ z, ContDiff ℝ N (A z))
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
        ‖multiindexPartial α (A z) ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ξ θ,
      ‖taylorRemainder N (A z) ξ θ‖ ≤ K * weight (q - N) ξ *
        weight (taylorMomentExponent N q) θ := by
  cases N with
  | zero =>
    obtain ⟨C, hC, hzero⟩ := hgrowth (fun _ => 0) (by
      simpa only [multiindexOrder_zero] using (Nat.le_refl 0))
    have hpoint (z : Z) (ξ : EuclideanSpace ℝ (Fin d)) : ‖A z ξ‖ ≤ C * weight q ξ := by
      simpa only [multiindexPartial_zero, multiindexOrder_zero, Nat.cast_zero, sub_zero] using
        hzero z ξ
    refine ⟨C * Real.sqrt 2 ^ |q|,
      mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
    exact fun z => norm_taylorRemainder_zero_le hC (hpoint z)
  | succ n =>
    have htop (α : Fin d → ℕ) (hα : multiindexOrder α = n + 1) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ z ξ,
          ‖multiindexPartial α (A z) ξ‖ ≤ C * weight (q - (n + 1 : ℕ)) ξ := by
      simpa only [hα] using hgrowth α hα.le
    obtain ⟨K₁, hK₁, hnear⟩ := exists_near_taylorRemainder_bound_uniform hA htop
    obtain ⟨K₂, hK₂, hfar⟩ := exists_far_taylorRemainder_bound_uniform (n + 1) hgrowth
    refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
    intro z ξ θ
    have hw : 0 ≤ weight (q - (n + 1 : ℕ)) ξ *
        weight (taylorMomentExponent (n + 1) q) θ :=
      mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
    by_cases h : ‖θ‖ ≤ (1 / 2 : ℝ) * bracket ξ
    · exact (hnear z ξ θ h).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hw)
    · have hf : bracket ξ ≤ 2 * ‖θ‖ := by linarith only [lt_of_not_ge h]
      exact (hfar z ξ θ hf).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hw)

end Barron

end
