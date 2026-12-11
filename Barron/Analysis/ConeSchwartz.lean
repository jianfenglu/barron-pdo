module

public import Barron.Analysis.ConeGeometry
public import Barron.Analysis.WeightSchwartz

/-!
# Schwartz decay between separated cones

The estimate here is the actual two-weight pointwise estimate used in the
off-cone part of Lemma A.3. Its constants precede both frequency variables.
The distributional convolution and localization conclusions are separate work.
-/

@[expose] public noncomputable section

open Set Metric NormedSpace
open scoped SchwartzMap

namespace Barron.ConeGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every real-order weighted modulus of a Schwartz function is uniformly
bounded, by an actual continuous Schwartz seminorm. -/
theorem weight_mul_norm_le (q : ℝ) (φ : 𝓢(E, ℂ)) (x : E) :
    weight q x * ‖φ x‖ ≤ SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM q φ) := by
  have h := SchwartzMap.norm_le_seminorm ℂ (weightSchwartzCLM q φ) x
  simpa only [weightSchwartzCLM_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (weight_nonneg q x)] using h

/-- Independent decay of arbitrary nonnegative real orders in both variables
follows from the genuine closed-spherical-section separation. -/
theorem exists_schwartz_separated_bound {Γ' Γ : Set E}
    (hΓ' : IsPositiveCone Γ') (hΓ : IsPositiveCone Γ) (ho : IsOpen Γ)
    (hc : IsCompact (closure (sphericalSection Γ')))
    (hsub : closure (sphericalSection Γ') ⊆ Γ)
    (φ : 𝓢(E, ℂ)) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ A > 0, ∀ x ∈ Γ', ∀ y ∉ Γ,
      ‖φ (x - y)‖ ≤ A * weight (-L) x * weight (-M) y := by
  obtain ⟨C, hC, hb⟩ := exists_bracket_separation hΓ' hΓ ho hc hsub
  let B := SchwartzMap.seminorm ℂ 0 0 (weightSchwartzCLM (L + M) φ)
  have hB : 0 ≤ B := apply_nonneg _ _
  have hCp : 0 < C ^ (L + M) := Real.rpow_pos_of_pos hC _
  refine ⟨C ^ (L + M) * (B + 1), mul_pos hCp (by linarith), ?_⟩
  intro x hx y hy
  have hsep := hb x hx y hy
  have hxw : weight L x ≤ C ^ L * weight L (x - y) := by
    have hbx : bracket x ≤ C * bracket (x - y) := by
      linarith [bracket_nonneg y]
    have h := Real.rpow_le_rpow (bracket_nonneg x) hbx hL
    simpa only [weight, Real.mul_rpow hC.le (bracket_nonneg (x - y))] using h
  have hyw : weight M y ≤ C ^ M * weight M (x - y) := by
    have hby : bracket y ≤ C * bracket (x - y) := by
      linarith [bracket_nonneg x]
    have h := Real.rpow_le_rpow (bracket_nonneg y) hby hM
    simpa only [weight, Real.mul_rpow hC.le (bracket_nonneg (x - y))] using h
  have hp : weight L x * weight M y ≤ C ^ (L + M) * weight (L + M) (x - y) := by
    calc
      _ ≤ (C ^ L * weight L (x - y)) * (C ^ M * weight M (x - y)) :=
        mul_le_mul hxw hyw (weight_nonneg M y)
          (mul_nonneg (Real.rpow_nonneg hC.le _) (weight_nonneg L (x - y)))
      _ = _ := by rw [Real.rpow_add hC, weight_add]; ring
  have hnorm : (weight L x * weight M y) * ‖φ (x - y)‖ ≤
      C ^ (L + M) * (B + 1) := by
    calc
      _ ≤ (C ^ (L + M) * weight (L + M) (x - y)) * ‖φ (x - y)‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = C ^ (L + M) * (weight (L + M) (x - y) * ‖φ (x - y)‖) := by ring
      _ ≤ C ^ (L + M) * B := mul_le_mul_of_nonneg_left
        (weight_mul_norm_le (L + M) φ (x - y)) hCp.le
      _ ≤ C ^ (L + M) * (B + 1) := by gcongr; linarith
  calc
    ‖φ (x - y)‖ =
        (weight (-L) x * weight (-M) y) *
          ((weight L x * weight M y) * ‖φ (x - y)‖) := by
      calc
        _ = (weight L x * weight (-L) x) *
            (weight M y * weight (-M) y) * ‖φ (x - y)‖ := by
          rw [weight_mul_neg, weight_mul_neg, one_mul, one_mul]
        _ = _ := by ring
    _ ≤ (weight (-L) x * weight (-M) y) * (C ^ (L + M) * (B + 1)) :=
      mul_le_mul_of_nonneg_left hnorm
        (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
    _ = _ := by ring

theorem exists_schwartz_separated_bound_of_proper [ProperSpace E] {Γ' Γ : Set E}
    (hΓ' : IsPositiveCone Γ') (hΓ : IsPositiveCone Γ) (ho : IsOpen Γ)
    (hsub : closure (sphericalSection Γ') ⊆ Γ)
    (φ : 𝓢(E, ℂ)) {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ A > 0, ∀ x ∈ Γ', ∀ y ∉ Γ,
      ‖φ (x - y)‖ ≤ A * weight (-L) x * weight (-M) y := by
  apply exists_schwartz_separated_bound hΓ' hΓ ho _ hsub φ hL hM
  exact (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_right isClosed_sphere)

end Barron.ConeGeometry
