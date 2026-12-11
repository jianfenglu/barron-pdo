module

public import Barron.Symbol.Polynomial
public import Barron.Analysis.MultiindexFiniteSum

/-!
Exact vanishing of the higher frequency derivatives in the proof of
Proposition 2.10. This independent proof packet uses the actual ordinary
coordinate derivatives and the full Leibniz formula. It adds no derivative
hypothesis to the coefficient-polynomial source theorem.
-/

@[expose] public noncomputable section
open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem polynomial_linear_word
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) (l : List (Fin d)) :
    ((l.map (coordinatePartial (F := F))).prod)
        (L : EuclideanSpace ℝ (Fin d) → F) =
      match l with
      | [] => L
      | [j] => fun _ => L (EuclideanSpace.basisFun (Fin d) ℝ j)
      | _ :: _ :: _ => 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    change coordinatePartial j
      (((l.map (coordinatePartial (F := F))).prod) (L : EuclideanSpace ℝ (Fin d) → F)) = _
    rw [ih]
    cases l with
    | nil => exact coordinatePartial_linear L j
    | cons k l =>
      cases l with
      | nil => exact coordinatePartial_const j _
      | cons i l => exact coordinatePartial_zero j

/-- A continuous linear function has no partial of total order above one. -/
theorem multiindexPartial_linear_eq_zero
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) (β : Fin d → ℕ)
    (hβ : 1 < multiindexOrder β) :
    multiindexPartial β (L : EuclideanSpace ℝ (Fin d) → F) = 0 := by
  have hlen := length_multiindexCoordinateWord β
  rw [multiindexPartial_eq_coordinateWord β L.contDiff, polynomial_linear_word]
  cases hw : multiindexCoordinateWord β with
  | nil => simp only [hw, List.length_nil] at hlen; omega
  | cons j l =>
    cases l with
    | nil => simp only [hw, List.length_cons, List.length_nil] at hlen; omega
    | cons k l => rfl

/-- The full Leibniz expansion adds the exact two finite derivative degrees. -/
theorem multiindexPartial_bilinear_eq_zero_of_degree
    (B : F →L[ℝ] G →L[ℝ] H) {f : EuclideanSpace ℝ (Fin d) → F}
    {g : EuclideanSpace ℝ (Fin d) → G} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {m n : ℕ}
    (hfm : ∀ α, m < multiindexOrder α → multiindexPartial α f = 0)
    (hgn : ∀ α, n < multiindexOrder α → multiindexPartial α g = 0)
    (β : Fin d → ℕ) (hβ : m + n < multiindexOrder β) :
    multiindexPartial β (fun ξ => B (f ξ) (g ξ)) = 0 := by
  rw [multiindexPartial_bilinear B β hf hg]
  funext ξ
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  have horder : multiindexOrder p.1 + multiindexOrder p.2 = multiindexOrder β := by
    simpa only [multiindexOrder, Pi.add_apply, Finset.sum_add_distrib] using
      congrArg multiindexOrder (multiindexLeibnizTerms_add β p hp)
  by_cases hm : m < multiindexOrder p.1
  · rw [hfm p.1 hm]
    simp only [Pi.zero_apply, map_zero, ContinuousLinearMap.zero_apply]
  · have hn : n < multiindexOrder p.2 := by omega
    rw [hgn p.2 hn]
    simp only [Pi.zero_apply, map_zero]

/-- Raising a complex linear frequency function to its natural power has that degree. -/
theorem multiindexPartial_linear_pow_eq_zero
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) (n : ℕ)
    (β : Fin d → ℕ) (hβ : n < multiindexOrder β) :
    multiindexPartial β (fun ξ => L ξ ^ n) = 0 := by
  induction n generalizing β with
  | zero =>
    have hb : β ≠ 0 := by
      intro h
      simp only [h, multiindexOrder, Pi.zero_apply, Finset.sum_const_zero] at hβ
      omega
    simpa only [pow_zero] using multiindexPartial_const_of_ne β hb (1 : ℂ)
  | succ n ih =>
    have h := multiindexPartial_bilinear_eq_zero_of_degree
      (ContinuousLinearMap.mul ℝ ℂ) (L.contDiff.pow n) L.contDiff
      ih (multiindexPartial_linear_eq_zero L) β hβ
    simpa only [ContinuousLinearMap.mul_apply', pow_succ] using h

/-- Products of finite-degree smooth functions have the sum of their finite degrees. -/
theorem multiindexPartial_prod_eq_zero_of_degree {I : Type*} (s : Finset I)
    (degree : I → ℕ) (f : I → EuclideanSpace ℝ (Fin d) → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (hdegree : ∀ i ∈ s, ∀ α, degree i < multiindexOrder α → multiindexPartial α (f i) = 0)
    (β : Fin d → ℕ) (hβ : (∑ i ∈ s, degree i) < multiindexOrder β) :
    multiindexPartial β (fun ξ => ∏ i ∈ s, f i ξ) = 0 := by
  classical
  induction s using Finset.induction_on generalizing β with
  | empty =>
    have hb : β ≠ 0 := by
      intro h
      simp only [h, multiindexOrder, Pi.zero_apply, Finset.sum_const_zero,
        Finset.sum_empty, lt_self_iff_false] at hβ
    simpa only [Finset.prod_empty] using multiindexPartial_const_of_ne β hb (1 : ℂ)
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, ContDiff ℝ ∞ (f j) :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hds : ∀ j ∈ s, ∀ α, degree j < multiindexOrder α → multiindexPartial α (f j) = 0 :=
      fun j hj => hdegree j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi] at hβ
    have h := multiindexPartial_bilinear_eq_zero_of_degree
      (ContinuousLinearMap.mul ℝ ℂ) (hf i (Finset.mem_insert_self ..))
      (contDiff_prod hs) (hdegree i (Finset.mem_insert_self ..)) (ih hs hds) β hβ
    simpa only [Finset.prod_insert hi, ContinuousLinearMap.mul_apply'] using h

/-- The actual monomial has no ordinary frequency derivative above its total degree. -/
theorem multiindexPartial_monomial_eq_zero (α β : Fin d → ℕ)
    (hβ : multiindexOrder α < multiindexOrder β) :
    multiindexPartial β (monomial α) = 0 := by
  have h := multiindexPartial_prod_eq_zero_of_degree Finset.univ α
    (fun j (ξ : EuclideanSpace ℝ (Fin d)) => (ξ j : ℂ) ^ α j)
    (fun j _ => (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).contDiff.pow (α j))
    (fun j _ => multiindexPartial_linear_pow_eq_zero
      (Complex.ofRealCLM.comp (EuclideanSpace.proj j)) (α j)) β hβ
  simpa only [monomial, multiindexOrder] using h

/-- The literal complex coordinate monomial is smooth over the real domain. -/
theorem contDiff_frequency_monomial (α : Fin d → ℕ) :
    ContDiff ℝ ∞ (monomial α) := by
  exact contDiff_prod (fun j _ =>
    (Complex.ofRealCLM.comp (EuclideanSpace.proj j)).contDiff.pow (α j))

/-- The scalar monomial derivative retains exactly degree minus derivative order. -/
theorem exists_norm_multiindexPartial_monomial_bound (α β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖multiindexPartial β (monomial α) ξ‖ ≤
        C * weight ((multiindexOrder α : ℝ) - multiindexOrder β) ξ := by
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := borel _
  letI : BorelSpace (EuclideanSpace ℝ (Fin d)) := ⟨rfl⟩
  have hclassical :=
    (Symbol.isFourierRadonSymbol_frequency_monomial (ρ := 0) (by rfl) α).1
  obtain ⟨C, hC, hbound⟩ := hclassical.2 0 β
  refine ⟨C, hC, fun ξ => ?_⟩
  simpa only [Symbol.mixedPartial, Pi.zero_def, multiindexPartial_zero] using hbound 0 ξ

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

/-- Fixed Banach coefficients preserve the literal high-order vanishing. -/
theorem multiindexPartial_monomial_smul_eq_zero (α β : Fin d → ℕ) (v : F)
    (hβ : multiindexOrder α < multiindexOrder β) :
    multiindexPartial β (fun ξ => monomial α ξ • v) = 0 := by
  let L : ℂ →L[ℝ] F := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ
  change multiindexPartial β (L ∘ monomial α) = 0
  rw [multiindexPartial_clm L β (contDiff_frequency_monomial α),
    multiindexPartial_monomial_eq_zero α β hβ]
  funext ξ
  exact map_zero L

/-- Every derivative above q of the actual full Banach coefficient polynomial vanishes. -/
theorem multiindexPartial_banach_polynomial_eq_zero (q : ℕ)
    (c : (Fin d → ℕ) → F) (β : Fin d → ℕ) (hβ : q < multiindexOrder β) :
    multiindexPartial β (fun ξ =>
      ∑ α ∈ Symbol.boundedDegreeMultiindices d q, monomial α ξ • c α) = 0 := by
  classical
  have hsmooth (α : Fin d → ℕ) : ContDiff ℝ ∞ (fun ξ => monomial α ξ • c α) :=
    (contDiff_frequency_monomial α).smul contDiff_const
  rw [multiindexPartial_finset_sum _ _ (fun α _ => hsmooth α)]
  funext ξ
  apply Finset.sum_eq_zero
  intro α hα
  have ha : multiindexOrder α < multiindexOrder β :=
    ((Symbol.mem_boundedDegreeMultiindices q α).mp hα).trans_lt hβ
  rw [multiindexPartial_monomial_smul_eq_zero α β (c α) ha]
  rfl

end Barron.Differential

namespace Barron.Symbol

open Differential
variable {d : ℕ}

/-- The full coefficient polynomial in the PDF has no frequency derivative above q. -/
theorem multiindexPartial_coefficientPolynomial_eq_zero (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) (β : Fin d → ℕ)
    (hβ : q < multiindexOrder β) :
    multiindexPartial β (coefficientPolynomial q c x) = 0 := by
  simpa only [coefficientPolynomial, smul_eq_mul, mul_comm] using
    multiindexPartial_banach_polynomial_eq_zero q (fun α => c α x) β hβ

end Barron.Symbol

end
