module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Japanese brackets and real-order weights

The paper uses `⟨x⟩ = sqrt (1 + ‖x‖²)` and `⟨x⟩^s` for every real `s`.
This file proves the pointwise estimates underlying (2.4), (2.8), and the
weighted kernel estimate in Theorem 3.2. These estimates do not construct the
Fourier–Radon spaces or the pseudodifferential operators.
-/

@[expose] public section

noncomputable section

namespace Barron

variable {E : Type*} [NormedAddCommGroup E]

/-- The Japanese bracket used in the paper. -/
def bracket (x : E) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

/-- The positive weight of arbitrary real order. -/
def weight (s : ℝ) (x : E) : ℝ := bracket x ^ s

theorem bracket_nonneg (x : E) : 0 ≤ bracket x := Real.sqrt_nonneg _

theorem one_le_bracket (x : E) : 1 ≤ bracket x := by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_nonneg ‖x‖]

theorem bracket_pos (x : E) : 0 < bracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_bracket x)

theorem norm_le_bracket (x : E) : ‖x‖ ≤ bracket x := by
  apply Real.le_sqrt_of_sq_le
  linarith

@[simp] theorem bracket_zero : bracket (0 : E) = 1 := by
  simp only [bracket, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Real.sqrt_one]

@[simp] theorem bracket_neg (x : E) : bracket (-x) = bracket x := by
  simp only [bracket, norm_neg]

theorem bracket_sq (x : E) : bracket x ^ 2 = 1 + ‖x‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

theorem bracket_le_one_add_norm (x : E) : bracket x ≤ 1 + ‖x‖ :=
  sqrt_one_add_norm_sq_le x

/-- A dimension-independent multiplicative estimate for the bracket. -/
theorem bracket_add_le (x y : E) :
    bracket (x + y) ≤ Real.sqrt 2 * bracket x * bracket y := by
  change Real.sqrt (1 + ‖x + y‖ ^ 2) ≤ _
  rw [Real.sqrt_le_left (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (bracket_nonneg x)) (bracket_nonneg y))]
  have hnorm : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    nlinarith only [norm_add_le x y, norm_nonneg (x + y), norm_nonneg x,
      norm_nonneg y]
  calc
    1 + ‖x + y‖ ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
      nlinarith only [hnorm, sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ * ‖y‖)]
    _ = (Real.sqrt 2 * bracket x * bracket y) ^ 2 := by
      rw [mul_pow, mul_pow, bracket_sq, bracket_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem weight_pos (s : ℝ) (x : E) : 0 < weight s x :=
  Real.rpow_pos_of_pos (bracket_pos x) s

theorem weight_nonneg (s : ℝ) (x : E) : 0 ≤ weight s x := (weight_pos s x).le

@[simp] theorem weight_zero_order (x : E) : weight 0 x = 1 := Real.rpow_zero _

@[simp] theorem weight_one_order (x : E) : weight 1 x = bracket x := Real.rpow_one _

@[simp] theorem weight_zero (s : ℝ) : weight s (0 : E) = 1 := by
  rw [weight, bracket_zero, Real.one_rpow]

@[simp] theorem weight_neg_arg (s : ℝ) (x : E) : weight s (-x) = weight s x := by
  rw [weight, bracket_neg, weight]

theorem weight_add (s t : ℝ) (x : E) : weight (s + t) x = weight s x * weight t x :=
  Real.rpow_add (bracket_pos x) s t

theorem weight_neg (s : ℝ) (x : E) : weight (-s) x = (weight s x)⁻¹ :=
  Real.rpow_neg (bracket_nonneg x) s

theorem weight_mul_neg (s : ℝ) (x : E) : weight s x * weight (-s) x = 1 := by
  rw [← weight_add, add_neg_cancel, weight_zero_order]

/-- Monotonicity in the order, including negative orders. -/
theorem weight_mono {s t : ℝ} (h : s ≤ t) (x : E) : weight s x ≤ weight t x :=
  Real.rpow_le_rpow_of_exponent_le (one_le_bracket x) h

theorem one_le_weight {s : ℝ} (hs : 0 ≤ s) (x : E) : 1 ≤ weight s x := by
  exact Real.one_le_rpow (one_le_bracket x) hs

/-- Peetre's inequality for nonnegative orders, with an explicit constant. -/
theorem weight_add_le_of_nonneg {s : ℝ} (hs : 0 ≤ s) (x y : E) :
    weight s (x + y) ≤ Real.sqrt 2 ^ s * weight s x * weight s y := by
  calc
    weight s (x + y) ≤ (Real.sqrt 2 * bracket x * bracket y) ^ s :=
      Real.rpow_le_rpow (bracket_nonneg _) (bracket_add_le x y) hs
    _ = Real.sqrt 2 ^ s * weight s x * weight s y := by
      rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) (bracket_nonneg x))
        (bracket_nonneg y), Real.mul_rpow (Real.sqrt_nonneg _) (bracket_nonneg x)]
      rfl

/-- Peetre's inequality for every real order, as needed by Theorem 3.2. -/
theorem weight_add_le (s : ℝ) (x y : E) :
    weight s (x + y) ≤ Real.sqrt 2 ^ |s| * weight s x * weight |s| y := by
  by_cases hs : 0 ≤ s
  · simpa only [abs_of_nonneg hs] using weight_add_le_of_nonneg hs x y
  · have hs' : s ≤ 0 := (lt_of_not_ge hs).le
    rw [abs_of_nonpos hs']
    have h := weight_add_le_of_nonneg (neg_nonneg.mpr hs') (x + y) (-y)
    rw [add_neg_cancel_right, weight_neg_arg] at h
    calc
      weight s (x + y) = (weight s (x + y) * weight s x) * weight (-s) x := by
        rw [mul_assoc, weight_mul_neg, mul_one]
      _ ≤ (weight s (x + y) * weight s x) *
          (Real.sqrt 2 ^ (-s) * weight (-s) (x + y) * weight (-s) y) :=
        mul_le_mul_of_nonneg_left h
          (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
      _ = (Real.sqrt 2 ^ (-s) * weight s x * weight (-s) y) *
          (weight s (x + y) * weight (-s) (x + y)) := by ring
      _ = Real.sqrt 2 ^ (-s) * weight s x * weight (-s) y := by
        rw [weight_mul_neg, mul_one]

/-- The pointwise weighted estimate in the mapping theorem. -/
theorem weight_kernel_bound {r ρ : ℝ} (h : |r| ≤ ρ) (m : ℝ) (η θ : E) :
    weight r (η + θ) * weight m η ≤
      Real.sqrt 2 ^ |r| * weight (r + m) η * weight ρ θ := by
  have hc : 0 ≤ Real.sqrt 2 ^ |r| := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  calc
    weight r (η + θ) * weight m η ≤
        (Real.sqrt 2 ^ |r| * weight r η * weight |r| θ) * weight m η :=
      mul_le_mul_of_nonneg_right (weight_add_le r η θ) (weight_nonneg _ _)
    _ ≤ (Real.sqrt 2 ^ |r| * weight r η * weight ρ θ) * weight m η := by
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
      exact mul_le_mul_of_nonneg_left (weight_mono h θ)
        (mul_nonneg hc (weight_nonneg _ _))
    _ = Real.sqrt 2 ^ |r| * weight (r + m) η * weight ρ θ := by
      rw [weight_add]
      ring

theorem continuous_bracket : Continuous (bracket : E → ℝ) := by
  unfold bracket
  fun_prop

theorem continuous_weight (s : ℝ) : Continuous (weight s : E → ℝ) := by
  exact continuous_bracket.rpow_const (fun x => Or.inl (ne_of_gt (bracket_pos x)))

end Barron
