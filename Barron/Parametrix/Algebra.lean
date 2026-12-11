module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Algebraic identities for a finite parametrix

This file proves the algebraic identities used in Theorem 3.7 of Lu–Yang,
*Pseudodifferential Operators on Generalized Barron Spaces and Applications to
Elliptic PDEs*, pp. 15–16, equation (3.15). The identities hold in any unital ring,
without commutativity or an invertibility assumption.

For an operator `P` and an initial approximate inverse `B`, define
`leftError B P = 1 - B * P` and `rightError B P = 1 - P * B`. The finite sum
`finiteParametrix B P N` satisfies both parametrix identities. The final lemmas
apply these identities to linear endomorphisms.

This is only the algebraic component of Theorem 3.7. The construction of the
paper's pseudodifferential operators and their Fourier–Radon mapping estimates
are separate analytic obligations.
-/

public section

namespace Barron.Parametrix

open Finset

section Ring

variable {R : Type*} [Ring R]

/-- Error of the initial left approximate inverse `B` for `P`. -/
@[expose] def leftError (B P : R) : R := 1 - B * P

/-- Error of the initial right approximate inverse `B` for `P`. -/
@[expose] def rightError (B P : R) : R := 1 - P * B

/-- The finite geometric correction of an initial approximate inverse. -/
@[expose] def finiteParametrix (B P : R) (N : ℕ) : R :=
  ∑ j ∈ range N, leftError B P ^ j * B

@[simp]
theorem one_sub_leftError (B P : R) : 1 - leftError B P = B * P :=
  sub_sub_cancel 1 (B * P)

@[simp]
theorem one_sub_rightError (B P : R) : 1 - rightError B P = P * B :=
  sub_sub_cancel 1 (P * B)

@[simp]
theorem finiteParametrix_zero (B P : R) : finiteParametrix B P 0 = 0 := by
  simp only [finiteParametrix, range_zero, sum_empty]

@[simp]
theorem finiteParametrix_one (B P : R) : finiteParametrix B P 1 = B := by
  simp only [finiteParametrix, sum_range_one, pow_zero, one_mul]

/-- The two errors intertwine with the initial approximate inverse. -/
theorem leftError_mul (B P : R) : leftError B P * B = B * rightError B P := by
  simp only [leftError, rightError, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]

/-- The intertwining identity persists under every natural power. -/
theorem leftError_pow_mul (B P : R) (j : ℕ) :
    leftError B P ^ j * B = B * rightError B P ^ j := by
  have h : SemiconjBy B (rightError B P) (leftError B P) :=
    (leftError_mul B P).symm
  exact (h.pow_right j).eq.symm

/-- The two finite sums in equation (3.15) agree. -/
theorem finiteParametrix_eq_sum_right (B P : R) (N : ℕ) :
    finiteParametrix B P N = ∑ j ∈ range N, B * rightError B P ^ j := by
  unfold finiteParametrix
  exact sum_congr rfl fun j _ => leftError_pow_mul B P j

/-- The left parametrix identity, valid even for `N = 0`. -/
theorem finiteParametrix_mul (B P : R) (N : ℕ) :
    finiteParametrix B P N * P = 1 - leftError B P ^ N := by
  calc
    finiteParametrix B P N * P =
        (∑ j ∈ range N, leftError B P ^ j) * (B * P) := by
      rw [finiteParametrix, ← sum_mul, mul_assoc]
    _ = (∑ j ∈ range N, leftError B P ^ j) * (1 - leftError B P) := by
      rw [one_sub_leftError]
    _ = 1 - leftError B P ^ N := geom_sum_mul_neg (leftError B P) N

/-- The right parametrix identity, without commuting `B` and `P`. -/
theorem mul_finiteParametrix (B P : R) (N : ℕ) :
    P * finiteParametrix B P N = 1 - rightError B P ^ N := by
  calc
    P * finiteParametrix B P N =
        (P * B) * ∑ j ∈ range N, rightError B P ^ j := by
      rw [finiteParametrix_eq_sum_right, ← mul_sum, mul_assoc]
    _ = (1 - rightError B P) * ∑ j ∈ range N, rightError B P ^ j := by
      rw [one_sub_rightError]
    _ = 1 - rightError B P ^ N := mul_neg_geom_sum (rightError B P) N

theorem finiteParametrix_mul_add (B P : R) (N : ℕ) :
    finiteParametrix B P N * P + leftError B P ^ N = 1 := by
  rw [finiteParametrix_mul, sub_add_cancel]

theorem mul_finiteParametrix_add (B P : R) (N : ℕ) :
    P * finiteParametrix B P N + rightError B P ^ N = 1 := by
  rw [mul_finiteParametrix, sub_add_cancel]

end Ring

section LinearMap

variable {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]

/-- Algebraic recovery of an input from the left parametrix and its error. -/
theorem eq_finiteParametrix_apply_add (B P : Module.End K V) (N : ℕ) (v : V) :
    v = finiteParametrix B P N (P v) + (leftError B P ^ N) v := by
  have h := congrArg (fun f : Module.End K V => f v)
    (finiteParametrix_mul_add B P N).symm
  exact h

/-- Algebraic recovery of an input from the right parametrix and its error. -/
theorem eq_apply_finiteParametrix_add (B P : Module.End K V) (N : ℕ) (v : V) :
    v = P (finiteParametrix B P N v) + (rightError B P ^ N) v := by
  have h := congrArg (fun f : Module.End K V => f v)
    (mul_finiteParametrix_add B P N).symm
  exact h

end LinearMap

end Barron.Parametrix

end
