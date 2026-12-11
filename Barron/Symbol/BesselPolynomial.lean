module

public import Barron.Symbol.Bessel
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The literal finite polynomial of an even integer Bessel weight

The list retains multiplicities, so every coefficient is represented without
discarding repeated monomials. It expands `(1 + |ξ|²)^K` in every dimension,
including dimension zero, and every listed derivative has order at most `2K`.
-/

@[expose] public noncomputable section

namespace Barron.Differential

variable {d : ℕ}

theorem multiindexOrder_add (α β : Fin d → ℕ) :
    multiindexOrder (α + β) = multiindexOrder α + multiindexOrder β := by
  simp only [multiindexOrder, Pi.add_apply, Finset.sum_add_distrib]

theorem monomial_add (α β : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    monomial (α + β) ξ = monomial α ξ * monomial β ξ := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- The monomials of `(1 + ∑ j, ξ_j²)^K`, retaining every multiplicity. -/
def besselDerivativeIndices (d : ℕ) : ℕ → List (Fin d → ℕ)
  | 0 => [0]
  | K + 1 => besselDerivativeIndices d K ++
      (List.finRange d).flatMap (fun j =>
        (besselDerivativeIndices d K).map (fun α => Pi.single j 2 + α))

/-- Only derivatives through order `2K` occur in the genuine finite expansion. -/
theorem besselDerivativeIndices_order (K : ℕ) (α : Fin d → ℕ)
    (hα : α ∈ besselDerivativeIndices d K) : multiindexOrder α ≤ 2 * K := by
  classical
  induction K generalizing α with
  | zero =>
    simp only [besselDerivativeIndices, List.mem_singleton] at hα
    subst α
    simp [multiindexOrder]
  | succ K ih =>
    simp only [besselDerivativeIndices, List.mem_append, List.mem_flatMap,
      List.mem_map] at hα
    rcases hα with hα | ⟨j, _, β, hβ, rfl⟩
    · exact (ih α hα).trans (by omega)
    · rw [multiindexOrder_add]
      have hj : multiindexOrder (Pi.single j 2) = 2 := by
        simp [multiindexOrder, Pi.single_apply]
      rw [hj]
      have h := ih β hβ
      omega

private theorem sum_shifted_monomials (L : List (Fin d → ℕ))
    (l : List (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    ((l.flatMap (fun j => L.map (fun α => Pi.single j 2 + α))).map
      (fun α => monomial α ξ)).sum =
        (l.map (fun j => (ξ j : ℂ) ^ 2)).sum *
          (L.map (fun α => monomial α ξ)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, monomial_add, monomial_single,
      List.sum_map_mul_left, List.map_cons, List.sum_cons, add_mul, ih]

/-- Exact scalar expansion with all binomial and multinomial multiplicities. -/
theorem sum_besselDerivativeIndices_monomial (K : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ((besselDerivativeIndices d K).map (fun α => monomial α ξ)).sum =
      (1 + ∑ j : Fin d, (ξ j : ℂ) ^ 2) ^ K := by
  induction K with
  | zero => simp [besselDerivativeIndices, monomial]
  | succ K ih =>
    rw [besselDerivativeIndices, List.map_append, List.sum_append,
      sum_shifted_monomials, ← Fin.sum_univ_def, ih, pow_succ]
    ring

/-- The actual Bessel weight of order `2K` is this literal finite polynomial. -/
theorem weight_even_eq_sum_monomial (K : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (weight (2 * (K : ℝ)) ξ : ℂ) =
      ((besselDerivativeIndices d K).map (fun α => monomial α ξ)).sum := by
  rw [sum_besselDerivativeIndices_monomial, weight_eq_one_add_norm_sq_rpow,
    show 2 * (K : ℝ) / 2 = (K : ℝ) by ring, Real.rpow_natCast,
    Complex.ofReal_pow]
  congr 1
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum,
    Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]

end Barron.Differential

end
