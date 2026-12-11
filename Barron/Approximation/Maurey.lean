module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Maurey's empirical approximation lemma in a real Hilbert space

For any probability measure `P` on a measurable space `Θ` and any
`P`-measurable map `ψ : Θ → H` into a real Hilbert space `H` with uniform
norm bound `‖ψ θ‖ ≤ B`, the Bochner mean `u = ∫ θ, ψ θ ∂P` can be
approximated by an `n`-term empirical average with error at most
`B / √n` for every `n ≥ 1`.

The proof proceeds by induction on `n` using only a single `P`-integral at
each step (Jones–Barron incremental averaging), avoiding product measures.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set

namespace Barron.Approximation

/-- On a probability space, an integrable real function attains a value at
most its integral. -/
theorem exists_le_of_integral_le {Θ : Type*} [MeasurableSpace Θ]
    (P : Measure Θ) [IsProbabilityMeasure P]
    {f : Θ → ℝ} (hf : Integrable f P) {c : ℝ} (h : ∫ θ, f θ ∂P ≤ c) :
    ∃ θ : Θ, f θ ≤ c := by
  by_contra hcontra
  push_neg at hcontra
  have hsub_int : Integrable (fun θ => f θ - c) P := hf.sub (integrable_const c)
  have hpos : ∀ θ, 0 ≤ f θ - c := fun θ => le_of_lt (sub_pos.mpr (hcontra θ))
  have hsupp : Function.support (fun θ => f θ - c) = Set.univ := by
    ext θ
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (sub_pos.mpr (hcontra θ)).ne'
  have hint_pos : 0 < ∫ θ, (f θ - c) ∂P := by
    rw [integral_pos_iff_support_of_nonneg hpos hsub_int, hsupp, measure_univ]
    exact zero_lt_one
  have hint_val : ∫ θ, (f θ - c) ∂P = (∫ θ, f θ ∂P) - c := by
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul]
  linarith

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Θ : Type*} [MeasurableSpace Θ]

/-- Variance bound in a real Hilbert space: `∫ ‖ψ θ - u‖² dP ≤ B²` when
`u = ∫ ψ dP` and `‖ψ θ‖ ≤ B`. -/
theorem integral_norm_sub_mean_sq_le (P : Measure Θ) [IsProbabilityMeasure P]
    {ψ : Θ → H} (hmeas : AEStronglyMeasurable ψ P) {B : ℝ}
    (hbound : ∀ θ, ‖ψ θ‖ ≤ B) :
    ∫ θ, ‖ψ θ - ∫ x, ψ x ∂P‖ ^ 2 ∂P ≤ B ^ 2 := by
  let u : H := ∫ x, ψ x ∂P
  have hψ_int : Integrable ψ P :=
    (integrable_const B).mono' hmeas (ae_of_all _ hbound)
  have hnorm_sq_int : Integrable (fun θ => ‖ψ θ‖ ^ 2) P := by
    refine (integrable_const (B ^ 2)).mono' (hmeas.norm.pow 2) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound θ) 2
  have hinner_int : Integrable (fun θ => inner ℝ (ψ θ) u) P := by
    let L : H →L[ℝ] ℝ := (innerSL ℝ u).comp (ContinuousLinearMap.id ℝ H)
    have hL : Integrable (fun θ => L (ψ θ)) P := L.integrable_comp hψ_int
    refine hL.congr (ae_of_all _ fun θ => ?_)
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_comm]
  have hinner_eq : ∫ θ, inner ℝ (ψ θ) u ∂P = ‖u‖ ^ 2 := by
    have h1 : ∫ θ, inner ℝ (ψ θ) u ∂P = ∫ θ, innerSL ℝ u (ψ θ) ∂P := by
      apply integral_congr_ae
      exact ae_of_all _ fun θ => by
        dsimp only
        rw [innerSL_apply_apply, real_inner_comm]
    rw [h1, (innerSL ℝ u).integral_comp_comm hψ_int, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hexpand : ∀ θ, ‖ψ θ - u‖ ^ 2 = ‖ψ θ‖ ^ 2 - 2 * inner ℝ (ψ θ) u + ‖u‖ ^ 2 :=
    fun θ => norm_sub_sq_real (ψ θ) u
  change ∫ θ, ‖ψ θ - u‖ ^ 2 ∂P ≤ B ^ 2
  simp_rw [hexpand]
  have h12 : Integrable (fun θ => ‖ψ θ‖ ^ 2 - 2 * inner ℝ (ψ θ) u) P :=
    hnorm_sq_int.sub (hinner_int.const_mul 2)
  rw [integral_add h12 (integrable_const (‖u‖ ^ 2)),
    integral_sub hnorm_sq_int (hinner_int.const_mul 2), integral_const_mul,
    hinner_eq, integral_const, probReal_univ, one_smul]
  have hle : ∫ θ, ‖ψ θ‖ ^ 2 ∂P ≤ B ^ 2 := by
    calc
      ∫ θ, ‖ψ θ‖ ^ 2 ∂P ≤ ∫ _ : Θ, B ^ 2 ∂P :=
        integral_mono hnorm_sq_int (integrable_const (B ^ 2))
          (fun θ => pow_le_pow_left₀ (norm_nonneg _) (hbound θ) 2)
      _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg ‖u‖]

/-- Incremental Maurey sum bound: for every `n : ℕ`, there exist `n` atoms
whose sum deviates from `n • u` by at most `n * B²` in squared norm. -/
theorem exists_maurey_sum_sq_le (P : Measure Θ) [IsProbabilityMeasure P]
    {ψ : Θ → H} (hmeas : AEStronglyMeasurable ψ P) {B : ℝ}
    (hbound : ∀ θ, ‖ψ θ‖ ≤ B) (n : ℕ) :
    ∃ ω : Fin n → Θ,
      ‖(∑ j : Fin n, ψ (ω j)) - (n : ℝ) • (∫ x, ψ x ∂P)‖ ^ 2 ≤ (n : ℝ) * B ^ 2 := by
  let u : H := ∫ x, ψ x ∂P
  have hψ_int : Integrable ψ P :=
    (integrable_const B).mono' hmeas (ae_of_all _ hbound)
  have hφ_meas : AEStronglyMeasurable (fun θ => ψ θ - u) P := hmeas.sub aestronglyMeasurable_const
  have hφ_int : Integrable (fun θ => ψ θ - u) P := hψ_int.sub (integrable_const u)
  have hφ_mean : ∫ θ, (ψ θ - u) ∂P = 0 := by
    rw [integral_sub hψ_int (integrable_const u), integral_const, probReal_univ, one_smul, sub_self]
  have hφ_bound (θ : Θ) : ‖ψ θ - u‖ ≤ B + ‖u‖ := by
    linarith [norm_sub_le (ψ θ) u, hbound θ]
  have hφ_sq_int : Integrable (fun θ => ‖ψ θ - u‖ ^ 2) P := by
    refine (integrable_const ((B + ‖u‖) ^ 2)).mono' (hφ_meas.norm.pow 2) (ae_of_all _ fun θ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hφ_bound θ) 2
  have hvar : ∫ θ, ‖ψ θ - u‖ ^ 2 ∂P ≤ B ^ 2 := integral_norm_sub_mean_sq_le P hmeas hbound
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_smul, sub_self,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, le_rfl]
  | succ n ih =>
    obtain ⟨ω₀, hω₀⟩ := ih
    let v : H := (∑ j : Fin n, ψ (ω₀ j)) - (n : ℝ) • u
    have hv_sq : ‖v‖ ^ 2 ≤ (n : ℝ) * B ^ 2 := hω₀
    have hcross_int : Integrable (fun θ => inner ℝ v (ψ θ - u)) P :=
      (innerSL ℝ v).integrable_comp hφ_int
    have hcross_zero : ∫ θ, inner ℝ v (ψ θ - u) ∂P = 0 := by
      have h1 : ∫ θ, inner ℝ v (ψ θ - u) ∂P = ∫ θ, innerSL ℝ v (ψ θ - u) ∂P := rfl
      rw [h1, (innerSL ℝ v).integral_comp_comm hφ_int, hφ_mean, map_zero]
    have hf_int : Integrable (fun θ => ‖v + (ψ θ - u)‖ ^ 2) P := by
      have hexp : (fun θ => ‖v + (ψ θ - u)‖ ^ 2) =
          fun θ => ‖v‖ ^ 2 + 2 * inner ℝ v (ψ θ - u) + ‖ψ θ - u‖ ^ 2 :=
        funext fun θ => norm_add_sq_real v (ψ θ - u)
      rw [hexp]
      exact ((integrable_const _).add (hcross_int.const_mul 2)).add hφ_sq_int
    have hf_le : ∫ θ, ‖v + (ψ θ - u)‖ ^ 2 ∂P ≤ ((n + 1 : ℕ) : ℝ) * B ^ 2 := by
      have hexp : ∀ θ, ‖v + (ψ θ - u)‖ ^ 2 =
          (‖v‖ ^ 2 + 2 * inner ℝ v (ψ θ - u)) + ‖ψ θ - u‖ ^ 2 :=
        fun θ => norm_add_sq_real v (ψ θ - u)
      simp_rw [hexp]
      have h12 : Integrable (fun θ => ‖v‖ ^ 2 + 2 * inner ℝ v (ψ θ - u)) P :=
        (integrable_const (‖v‖ ^ 2)).add (hcross_int.const_mul 2)
      rw [integral_add h12 hφ_sq_int,
        integral_add (integrable_const (‖v‖ ^ 2)) (hcross_int.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul, hcross_zero, mul_zero,
        add_zero]
      push_cast
      linarith
    obtain ⟨θ₀, hθ₀⟩ := exists_le_of_integral_le P hf_int hf_le
    refine ⟨Fin.snoc (α := fun _ => Θ) ω₀ θ₀, ?_⟩
    have hsum_snoc : (∑ j : Fin (n + 1), ψ (Fin.snoc (α := fun _ => Θ) ω₀ θ₀ j)) =
        (∑ j : Fin n, ψ (ω₀ j)) + ψ θ₀ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hvec : (∑ j : Fin (n + 1), ψ (Fin.snoc (α := fun _ => Θ) ω₀ θ₀ j)) -
        ((n + 1 : ℕ) : ℝ) • u = v + (ψ θ₀ - u) := by
      rw [hsum_snoc]
      simp only [v, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
    rwa [hvec]

/-- Maurey's empirical approximation theorem: for every `n ≥ 1`, there exists
an `n`-term empirical average within `B / √n` of the Bochner mean `∫ ψ dP`. -/
theorem exists_maurey_average (P : Measure Θ) [IsProbabilityMeasure P]
    {ψ : Θ → H} (hmeas : AEStronglyMeasurable ψ P) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ θ, ‖ψ θ‖ ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ω : Fin n → Θ,
      ‖(∫ x, ψ x ∂P) - (n : ℝ)⁻¹ • ∑ j : Fin n, ψ (ω j)‖ ≤ B / Real.sqrt (n : ℝ) := by
  obtain ⟨ω, hω⟩ := exists_maurey_sum_sq_le P hmeas hbound n
  refine ⟨ω, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdiff : (∫ x, ψ x ∂P) - (n : ℝ)⁻¹ • ∑ j : Fin n, ψ (ω j) =
      -((n : ℝ)⁻¹ • ((∑ j : Fin n, ψ (ω j)) - (n : ℝ) • (∫ x, ψ x ∂P))) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul, neg_sub]
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  have hsq_le : ((n : ℝ)⁻¹ * ‖(∑ j : Fin n, ψ (ω j)) - (n : ℝ) • (∫ x, ψ x ∂P)‖) ^ 2 ≤
      (B / Real.sqrt (n : ℝ)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hn_pos.le, inv_pow]
    have hmul := mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr (sq_nonneg (n : ℝ)))
    calc
      ((n : ℝ) ^ 2)⁻¹ * ‖(∑ j : Fin n, ψ (ω j)) - (n : ℝ) • (∫ x, ψ x ∂P)‖ ^ 2
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * B ^ 2) := hmul
      _ = B ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hn_pos.le) (norm_nonneg _)),
    Real.sqrt_sq (div_nonneg hB hsqrt_pos.le)] at hsqrt

end Hilbert

end Barron.Approximation

end
