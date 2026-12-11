module

public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Arithmetic of the Taylor loss and the parametrix regularity window

The Taylor estimate of Lemma 3.4 in Lu–Yang defines
`π_N(q) = max {N, q, N - q}`. This file records that literal exponent and its
elementary bounds. It also checks the regularity indices in Theorem 3.7:
if `N - ρ ≤ s ≤ ρ - 1`, then each successive output order `s - N + k`,
for `1 ≤ k ≤ N`, lies in `[1 - ρ, ρ - 1]`.

These are arithmetic components only. They do not prove the Banach-valued
Taylor estimate or any Fourier–Radon mapping property.
-/

public section

namespace Barron

/-- The exponent `π_N(q)` in the Taylor remainder estimate of Lemma 3.4. -/
@[expose] noncomputable def taylorMomentExponent (N : ℕ) (q : ℝ) : ℝ :=
  max (max (N : ℝ) q) ((N : ℝ) - q)

theorem natCast_le_taylorMomentExponent (N : ℕ) (q : ℝ) :
    (N : ℝ) ≤ taylorMomentExponent N q :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem le_taylorMomentExponent (N : ℕ) (q : ℝ) :
    q ≤ taylorMomentExponent N q :=
  (le_max_right _ _).trans (le_max_left _ _)

theorem sub_le_taylorMomentExponent (N : ℕ) (q : ℝ) :
    (N : ℝ) - q ≤ taylorMomentExponent N q :=
  le_max_right _ _

theorem taylorMomentExponent_nonneg (N : ℕ) (q : ℝ) :
    0 ≤ taylorMomentExponent N q :=
  (Nat.cast_nonneg N).trans (natCast_le_taylorMomentExponent N q)

@[simp]
theorem taylorMomentExponent_zero (q : ℝ) : taylorMomentExponent 0 q = |q| := by
  by_cases hq : 0 ≤ q
  · have hneg : -q ≤ q := (neg_nonpos.mpr hq).trans hq
    simp only [taylorMomentExponent, Nat.cast_zero, zero_sub, max_eq_right hq,
      max_eq_left hneg, abs_of_nonneg hq]
  · have hq' : q ≤ 0 := (lt_of_not_ge hq).le
    simp only [taylorMomentExponent, Nat.cast_zero, zero_sub, max_eq_left hq',
      max_eq_right (neg_nonneg.mpr hq'), abs_of_nonpos hq']

@[simp]
theorem taylorMomentExponent_zero_order (N : ℕ) :
    taylorMomentExponent N 0 = N := by
  simp only [taylorMomentExponent, sub_zero, max_eq_left (Nat.cast_nonneg N), max_self]

/-- A nonempty regularity window forces `N + 1 ≤ 2ρ`. -/
theorem natCast_add_one_le_two_mul_of_regularity_window {N : ℕ} {s ρ : ℝ}
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    (N : ℝ) + 1 ≤ 2 * ρ := by
  linarith only [hlower, hupper]

/-- A positive number of correction steps requires at least one Fourier moment. -/
theorem one_le_rho_of_regularity_window {N : ℕ} {s ρ : ℝ} (hN : 1 ≤ N)
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) : 1 ≤ ρ := by
  have hN' : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  linarith only [hN', hlower, hupper]

/-- The final order is within the order-zero mapping range. -/
theorem abs_le_of_regularity_window {N : ℕ} {s ρ : ℝ}
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) : |s| ≤ ρ := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  apply abs_le.mpr
  constructor
  · linarith only [hN, hlower]
  · linarith only [hupper]

/-- Every output index in the `N` successive one-order gains is admissible. -/
theorem regularity_window_step {N k : ℕ} {s ρ : ℝ}
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1)
    (hk : 1 ≤ k) (hkN : k ≤ N) :
    1 - ρ ≤ s - (N : ℝ) + k ∧ s - (N : ℝ) + k ≤ ρ - 1 := by
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
  constructor
  · linarith only [hlower, hk']
  · linarith only [hupper, hkN']

/-- The same step range in the absolute-value form used in Proposition 3.6. -/
theorem abs_step_le_of_regularity_window {N k : ℕ} {s ρ : ℝ}
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1)
    (hk : 1 ≤ k) (hkN : k ≤ N) :
    |s - (N : ℝ) + k| ≤ ρ - 1 := by
  obtain ⟨hleft, hright⟩ := regularity_window_step hlower hupper hk hkN
  apply abs_le.mpr
  constructor
  · linarith only [hleft]
  · exact hright

end Barron

end
