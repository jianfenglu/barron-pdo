module

public import Barron.Symbol.Product
public import Barron.Symbol.Linear
public import Barron.Fourier.Multiindex.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Symbols with Fourier–Radon coefficients and polynomial frequency dependence

The coefficient assumptions are literal Fourier–Radon representatives and
ordinary smooth functions whose every spatial partial is bounded. Constants
and continuous linear functions are differentiated directly. The product
calculus then constructs frequency monomials at their exact integer degree,
and a finite total-degree sum has the order stated in Proposition 2.10.

The normed Fourier–Radon carrier and its angular Fourier normalization are
unchanged. No estimate on a polynomial or on its derivatives is assumed.
-/

@[expose] public noncomputable section

open scoped ContDiff BoundedContinuousFunction

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The ordered coordinate word containing each coordinate with its multiindex multiplicity. -/
def multiindexCoordinateWord (α : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun j => List.replicate (α j) j)

@[simp]
theorem count_multiindexCoordinateWord (α : Fin d → ℕ) (j : Fin d) :
    (multiindexCoordinateWord α).count j = α j := by
  unfold multiindexCoordinateWord
  rw [List.count_flatMap,
    List.sum_map_eq_nsmul_single j _ (fun k hk _ => by
      simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, hk, if_false])]
  simp only [Function.comp_apply, List.count_replicate_self, List.count_finRange, one_nsmul]

@[simp]
theorem length_multiindexCoordinateWord (α : Fin d → ℕ) :
    (multiindexCoordinateWord α).length = multiindexOrder α := by
  simp only [multiindexCoordinateWord, List.length_flatMap, List.length_replicate,
    ← Fin.sum_univ_def, multiindexOrder]

@[simp]
theorem multiindexCoordinateWord_eq_nil_iff (α : Fin d → ℕ) :
    multiindexCoordinateWord α = [] ↔ α = 0 := by
  constructor
  · intro h
    funext j
    simpa only [h, List.count_nil, Pi.zero_apply] using
      (count_multiindexCoordinateWord α j).symm
  · rintro rfl
    simp [multiindexCoordinateWord]

/-- The approved ordinary derivative is the literal coordinate word of its multiplicities. -/
theorem multiindexPartial_eq_coordinateWord (α : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) :
    multiindexPartial α f =
      (((multiindexCoordinateWord α).map (coordinatePartial (F := F))).prod) f := by
  rw [coordinatePartial_word_eq_multiindexPartial _ hf]
  simp only [count_multiindexCoordinateWord]

@[simp]
theorem coordinatePartial_const (j : Fin d) (c : F) :
    coordinatePartial j (fun _ : EuclideanSpace ℝ (Fin d) => c) = 0 := by
  funext x
  simp [coordinatePartial]

private theorem coordinatePartial_word_const (l : List (Fin d)) (c : F) :
    ((l.map (coordinatePartial (F := F))).prod)
        (fun _ : EuclideanSpace ℝ (Fin d) => c) =
      if l = [] then (fun _ : EuclideanSpace ℝ (Fin d) => c)
        else (0 : EuclideanSpace ℝ (Fin d) → F) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, List.cons_ne_nil, if_false]
    change coordinatePartial j
      (((l.map (coordinatePartial (F := F))).prod) (fun _ => c)) = 0
    rw [ih]
    split_ifs <;> simp only [coordinatePartial_const, coordinatePartial_zero]

/-- All positive-order ordinary partials of an actual constant vanish. -/
theorem multiindexPartial_const (α : Fin d → ℕ) (c : F) :
    multiindexPartial α (fun _ : EuclideanSpace ℝ (Fin d) => c) =
      if α = 0 then (fun _ : EuclideanSpace ℝ (Fin d) => c)
        else (0 : EuclideanSpace ℝ (Fin d) → F) := by
  rw [multiindexPartial_eq_coordinateWord α contDiff_const,
    coordinatePartial_word_const]
  simp only [multiindexCoordinateWord_eq_nil_iff]

theorem multiindexPartial_const_of_ne (α : Fin d → ℕ) (hα : α ≠ 0) (c : F) :
    multiindexPartial α (fun _ : EuclideanSpace ℝ (Fin d) => c) = 0 := by
  rw [multiindexPartial_const, if_neg hα]

/-- The first ordinary coordinate derivative of a continuous linear map is its basis value. -/
theorem coordinatePartial_linear (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) (j : Fin d) :
    coordinatePartial j (L : EuclideanSpace ℝ (Fin d) → F) =
      fun _ => L (EuclideanSpace.basisFun (Fin d) ℝ j) := by
  funext x
  rw [coordinatePartial_apply, L.fderiv]

private theorem coordinatePartial_word_linear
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

/-- Every genuine partial of a linear function has the exact order-one symbol bound. -/
theorem norm_multiindexPartial_linear_le (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F)
    (α : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖multiindexPartial α (L : EuclideanSpace ℝ (Fin d) → F) ξ‖ ≤
      ‖L‖ * weight (1 - (multiindexOrder α : ℝ)) ξ := by
  have hlen := length_multiindexCoordinateWord α
  rw [multiindexPartial_eq_coordinateWord α L.contDiff, coordinatePartial_word_linear]
  cases hw : multiindexCoordinateWord α with
  | nil =>
    have horder : multiindexOrder α = 0 := by simpa only [hw, List.length_nil] using hlen.symm
    simp only [horder, Nat.cast_zero, sub_zero, weight_one_order]
    exact (L.le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_left (norm_le_bracket ξ) (norm_nonneg L))
  | cons j l =>
    cases l with
    | nil =>
      have horder : multiindexOrder α = 1 := by
        simpa only [hw, List.length_cons, List.length_nil] using hlen.symm
      simp only [horder, Nat.cast_one, sub_self, weight_zero_order, mul_one]
      simpa only [OrthonormalBasis.norm_eq_one, mul_one] using
        L.le_opNorm (EuclideanSpace.basisFun (Fin d) ℝ j)
    | cons k l =>
      simp only [Pi.zero_apply, norm_zero]
      exact mul_nonneg (norm_nonneg L) (weight_nonneg _ ξ)

end Barron.Differential

namespace Barron.FourierRadon

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Complex constants as a continuous linear map into the original Fourier–Radon carrier. -/
def constantCLM (ρ : ℝ) : ℂ →L[ℂ] FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (planeWave ρ 0)

@[simp]
theorem constantCLM_apply (ρ : ℝ) (c : ℂ) :
    constantCLM (d := d) ρ c = constant ρ c := rfl

/-- The continuous constant map keeps the literal angular Fourier normalization. -/
theorem norm_constantCLM_le (ρ : ℝ) :
    ‖constantCLM (d := d) ρ‖ ≤
      (2 * Real.pi) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (by positivity) _)
  intro c
  rw [constantCLM_apply, norm_constant]

end Barron.FourierRadon

namespace Barron.Symbol

open Differential

variable {d : ℕ}

/-- A smooth coefficient with all partials bounded is a genuine order-zero spatial symbol. -/
theorem isClassicalSymbol_spatial_independent
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ α : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial α f x‖ ≤ C) :
    IsClassicalSymbol 0 (fun x _ => f x) := by
  refine ⟨hf.comp contDiff_fst, fun α β => ?_⟩
  by_cases hβ : β = 0
  · subst β
    obtain ⟨C, hC, hCbound⟩ := hbound α
    refine ⟨C, hC, fun x ξ => ?_⟩
    simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero, Finset.sum_const_zero,
      Nat.cast_zero, sub_zero, weight_zero_order, mul_one] using hCbound x
  · refine ⟨0, le_rfl, fun x ξ => ?_⟩
    simp only [mixedPartial, multiindexPartial_const_of_ne β hβ, Pi.zero_apply]
    change ‖multiindexPartial α (0 : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ 0 * _
    rw [multiindexPartial_zero_function]
    simp only [Pi.zero_apply, norm_zero, zero_mul, le_refl]

/-- A constant is a classical symbol of order zero in every dimension. -/
theorem isClassicalSymbol_constant (c : ℂ) :
    IsClassicalSymbol (d := d) 0 (fun _ _ => c) := by
  apply isClassicalSymbol_spatial_independent contDiff_const
  intro α
  refine ⟨‖c‖, norm_nonneg _, fun x => ?_⟩
  by_cases hα : α = 0
  · subst α
    simp only [Pi.zero_def, multiindexPartial_zero, le_refl]
  · rw [multiindexPartial_const_of_ne α hα]
    simpa only [Pi.zero_apply, norm_zero] using norm_nonneg c

/-- A literal continuous linear frequency function has classical symbol order one. -/
theorem isClassicalSymbol_frequencyLinear (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :
    IsClassicalSymbol 1 (fun _ ξ => L ξ) := by
  refine ⟨L.contDiff.comp contDiff_snd, fun α β => ?_⟩
  by_cases hα : α = 0
  · subst α
    refine ⟨‖L‖, norm_nonneg _, fun x ξ => ?_⟩
    simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero, multiindexOrder] using
      norm_multiindexPartial_linear_le L β ξ
  · refine ⟨0, le_rfl, fun x ξ => ?_⟩
    simp only [mixedPartial, multiindexPartial_const_of_ne α hα, Pi.zero_apply,
      norm_zero, zero_mul, le_refl]

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] {ρ : ℝ}

/-- An actual Fourier–Radon coefficient with bounded smooth spatial partials gives order zero. -/
theorem isFourierRadonSymbol_spatial_independent (hρ : 0 ≤ ρ)
    (u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hrep : ∀ x, FourierRadon.toBoundedContinuous hρ u x = f x)
    (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ α : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial α f x‖ ≤ C) :
    IsFourierRadonSymbol 0 ρ (fun x _ => f x) := by
  refine ⟨isClassicalSymbol_spatial_independent hf hbound,
    hρ, fun _ => u, contDiff_const, fun x _ => hrep x, fun β => ?_⟩
  by_cases hβ : β = 0
  · subst β
    refine ⟨‖u‖, norm_nonneg _, fun ξ => ?_⟩
    simp only [Pi.zero_def, multiindexPartial_zero, Finset.sum_const_zero, Nat.cast_zero,
      sub_zero, weight_zero_order, mul_one, le_refl]
  · refine ⟨0, le_rfl, fun ξ => ?_⟩
    rw [multiindexPartial_const_of_ne β hβ]
    simp only [Pi.zero_apply, norm_zero, zero_mul, le_refl]

/-- A constant is an actual Fourier–Radon symbol of order zero at the original nonnegative order. -/
theorem isFourierRadonSymbol_constant (hρ : 0 ≤ ρ) (c : ℂ) :
    IsFourierRadonSymbol (d := d) 0 ρ (fun _ _ => c) := by
  apply isFourierRadonSymbol_spatial_independent hρ (FourierRadon.constant ρ c)
  · intro x
    rw [FourierRadon.toBoundedContinuous_constant]
    rfl
  · exact contDiff_const
  · intro α
    refine ⟨‖c‖, norm_nonneg _, fun x => ?_⟩
    by_cases hα : α = 0
    · subst α
      simp only [Pi.zero_def, multiindexPartial_zero, le_refl]
    · rw [multiindexPartial_const_of_ne α hα]
      simpa only [Pi.zero_apply, norm_zero] using norm_nonneg c

/-- Frequency-linear symbols use the literal constant-distribution family, with its original norm. -/
theorem isFourierRadonSymbol_frequencyLinear (hρ : 0 ≤ ρ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :
    IsFourierRadonSymbol 1 ρ (fun _ ξ => L ξ) := by
  let M : EuclideanSpace ℝ (Fin d) →L[ℝ] FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    ((FourierRadon.constantCLM ρ).restrictScalars ℝ).comp L
  refine ⟨isClassicalSymbol_frequencyLinear L, hρ, M, M.contDiff, ?_, fun β => ?_⟩
  · intro x ξ
    change FourierRadon.toBoundedContinuous hρ (FourierRadon.constant ρ (L ξ)) x = L ξ
    rw [FourierRadon.toBoundedContinuous_constant]
    rfl
  · refine ⟨‖M‖, norm_nonneg _, fun ξ => ?_⟩
    simpa only [multiindexOrder] using norm_multiindexPartial_linear_le M β ξ

/-- Each real coordinate, viewed as a complex frequency function, has exact symbol order one. -/
theorem isFourierRadonSymbol_frequency_coordinate (hρ : 0 ≤ ρ) (j : Fin d) :
    IsFourierRadonSymbol 1 ρ
      (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => (ξ j : ℂ)) :=
  isFourierRadonSymbol_frequencyLinear hρ (Complex.ofRealCLM.comp (EuclideanSpace.proj j))

/-- An actual pointwise power has the integer multiple of the original real symbol order. -/
theorem IsFourierRadonSymbol.pow {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (n : ℕ) :
    IsFourierRadonSymbol ((n : ℝ) * m) ρ (fun x ξ => a x ξ ^ n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using
      isFourierRadonSymbol_constant (d := d) ha.nonneg 1
  | succ n ih =>
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, pow_succ] using ih.mul ha

/-- A finite pointwise product adds the literal real orders of all factors. -/
theorem IsFourierRadonSymbol.prod {I : Type*} (hρ : 0 ≤ ρ)
    (s : Finset I) (orders : I → ℝ)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ s, IsFourierRadonSymbol (orders i) ρ (a i)) :
    IsFourierRadonSymbol (∑ i ∈ s, orders i) ρ (fun x ξ => ∏ i ∈ s, a i x ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using
      isFourierRadonSymbol_constant (d := d) hρ 1
  | @insert i s hi ih =>
    have hs := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using
      (ha i (Finset.mem_insert_self ..)).mul hs

/-- A frequency monomial has precisely its total integer degree as symbol order. -/
theorem isFourierRadonSymbol_frequency_monomial (hρ : 0 ≤ ρ) (α : Fin d → ℕ) :
    IsFourierRadonSymbol (multiindexOrder α : ℝ) ρ
      (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => monomial α ξ) := by
  have h := IsFourierRadonSymbol.prod hρ Finset.univ (fun j => (α j : ℝ))
    (fun j (_ : EuclideanSpace ℝ (Fin d)) ξ => (ξ j : ℂ) ^ α j)
    (fun j _ => by simpa only [mul_one] using
      (isFourierRadonSymbol_frequency_coordinate hρ j).pow (α j))
  simpa only [multiindexOrder, Nat.cast_sum, monomial] using h

/-- All coordinate multiindices of total order at most `q`, with no dimension restriction. -/
def boundedDegreeMultiindices (d q : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.range (q + 1))).filter
    (fun α => multiindexOrder α ≤ q)

omit [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] in
@[simp]
theorem mem_boundedDegreeMultiindices (q : ℕ) (α : Fin d → ℕ) :
    α ∈ boundedDegreeMultiindices d q ↔ multiindexOrder α ≤ q := by
  classical
  simp only [boundedDegreeMultiindices, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact And.right
  · intro hα
    refine ⟨fun j => ?_, hα⟩
    have hj : α j ≤ multiindexOrder α :=
      Finset.single_le_sum (fun k _ => Nat.zero_le (α k)) (Finset.mem_univ j)
    exact Nat.lt_succ_of_le (hj.trans hα)

/-- The literal finite coefficient polynomial from Proposition 2.10. -/
def coefficientPolynomial (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ α ∈ boundedDegreeMultiindices d q, c α x * monomial α ξ

/-- Every coefficient in the original Fourier–Radon carrier with all bounded smooth partials
gives the exact integer symbol order of the finite total-degree polynomial. -/
theorem isFourierRadonSymbol_coefficientPolynomial (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C) :
    IsFourierRadonSymbol (q : ℝ) ρ (coefficientPolynomial q c) := by
  apply IsFourierRadonSymbol.sum_mono hρ (boundedDegreeMultiindices d q)
    (fun α => (multiindexOrder α : ℝ)) (fun α x ξ => c α x * monomial α ξ)
  · intro α hα
    have hdegree := (mem_boundedDegreeMultiindices q α).mp hα
    obtain ⟨u, hrep⟩ := hFR α hdegree
    simpa only [zero_add] using
      (isFourierRadonSymbol_spatial_independent hρ u hrep
        (hsmooth α hdegree) (hbound α hdegree)).mul
          (isFourierRadonSymbol_frequency_monomial hρ α)
  · intro α hα
    exact_mod_cast (mem_boundedDegreeMultiindices q α).mp hα

end Barron.Symbol

end
