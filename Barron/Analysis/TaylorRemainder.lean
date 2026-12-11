module

public import Barron.Analysis.MultiindexFrechet
public import Barron.Analysis.Order
public import Barron.Fourier.Multiindex.Basic
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# Finite regularity and the literal Taylor remainder

The Taylor remainder in Lemma 3.4 uses the actual ordinary coordinate
partials of a Banach-valued function with only `C^N` regularity. The finite
regularity lemmas below keep this derivative budget explicitly. They do
not replace it by infinite smoothness.

The polynomial is the full sum over all multiindices of total order
strictly smaller than `N`, with the literal real coefficient `θ^α / α!`.
The outer finite sum groups those indices by their total order; the
antidiagonal membership theorem verifies this indexing directly. The
zero-order remainder and its all-real-order weighted bound are included.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One actual coordinate derivative consumes precisely one finite derivative. -/
theorem contDiff_coordinatePartial_of_succ (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    ContDiff ℝ n (coordinatePartial j f) := by
  have hdf : ContDiff ℝ n (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp hf).2.2
  exact hdf.clm_apply contDiff_const

/-- A finite derivative word retains exactly the unused derivative budget. -/
theorem contDiff_coordinatePartial_word_of_add (l : List (Fin d)) (n : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ (l.length + n : ℕ) f) :
    ContDiff ℝ n (((l.map (coordinatePartial (F := F))).prod) f) := by
  induction l generalizing n with
  | nil => simpa only [List.length_nil, zero_add] using hf
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    apply contDiff_coordinatePartial_of_succ j
    apply ih (n + 1)
    have hlen : (j :: l).length + n = l.length + (n + 1) := by
      simp only [List.length_cons]
      omega
    simpa only [hlen] using hf

/-- The two coordinate derivatives commute under the exact finite `C²` hypothesis. -/
theorem coordinatePartial_comm_of_two (i j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ 2 f) :
    coordinatePartial i (coordinatePartial j f) =
      coordinatePartial j (coordinatePartial i f) := by
  have hdf₁ : ContDiff ℝ (1 : WithTop ℕ∞) (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := (1 : WithTop ℕ∞))).mp hf).2.2
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    hdf₁.differentiable (by norm_num)
  funext x
  calc
    coordinatePartial i (coordinatePartial j f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin d) ℝ i)
          (EuclideanSpace.basisFun (Fin d) ℝ j) :=
      congrFun (coordinatePartial_clm
        (ContinuousLinearMap.apply ℝ F (EuclideanSpace.basisFun (Fin d) ℝ j)) i hdf) x
    _ = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.basisFun (Fin d) ℝ j)
        (EuclideanSpace.basisFun (Fin d) ℝ i) :=
      (hf.contDiffAt.isSymmSndFDerivAt (by
        rw [minSmoothness_of_isRCLikeNormedField])).eq _ _
    _ = coordinatePartial j (coordinatePartial i f) x :=
      (congrFun (coordinatePartial_clm
        (ContinuousLinearMap.apply ℝ F (EuclideanSpace.basisFun (Fin d) ℝ i)) j hdf) x).symm

/-- Reordering a word of length `N` requires only `C^N` regularity. -/
theorem coordinatePartial_word_perm_of_contDiff {l₁ l₂ : List (Fin d)} (h : l₁.Perm l₂)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ l₁.length f) :
    ((l₁.map (coordinatePartial (F := F))).prod) f =
      ((l₂.map (coordinatePartial (F := F))).prod) f := by
  induction h generalizing f with
  | nil => rfl
  | @cons j l₁ l₂ h ih =>
    simp only [List.map_cons, List.prod_cons]
    apply congrArg (coordinatePartial j)
    apply ih
    exact hf.of_le (by exact_mod_cast Nat.le_succ l₁.length)
  | swap i j l =>
    simp only [List.map_cons, List.prod_cons]
    apply coordinatePartial_comm_of_two j i
    apply contDiff_coordinatePartial_word_of_add l 2
    simpa only [List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc] using hf
  | @trans l₁ l₂ l₃ h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hf).trans (ih₂ (by simpa only [← h₁.length_eq] using hf))

/-- Finite regularity suffices to identify every coordinate word with its literal counts. -/
theorem coordinatePartial_word_eq_multiindexPartial_of_contDiff (l : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ l.length f) :
    ((l.map (coordinatePartial (F := F))).prod) f =
      multiindexPartial (fun j => l.count j) f := by
  have hcount (j : Fin d) :
      ((List.finRange d).flatMap (fun k => List.replicate (l.count k) k)).count j =
        l.count j := by
    rw [List.count_flatMap,
      List.sum_map_eq_nsmul_single j _ (fun k hk _ => by
        simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, hk, if_false])]
    simp only [Function.comp_apply, List.count_replicate_self, List.count_finRange, one_nsmul]
  have hperm : l.Perm
      ((List.finRange d).flatMap (fun j => List.replicate (l.count j) j)) :=
    List.perm_iff_count.mpr fun j => (hcount j).symm
  have hprod (k : List (Fin d)) :
      (((k.flatMap (fun j => List.replicate (l.count j) j)).map
        (coordinatePartial (F := F))).prod) =
      (k.map (fun j => coordinatePartial (F := F) j ^ l.count j)).prod := by
    induction k with
    | nil => rfl
    | cons j k ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons, ih]
  rw [coordinatePartial_word_perm_of_contDiff hperm hf, hprod]
  rfl

/-- Evaluation of the native `n`th derivative needs only the source's finite `C^n` hypothesis. -/
theorem iteratedFDeriv_basisFun_eq_coordinatePartial_word_of_contDiff
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ n f)
    (p : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i)) =
      (((List.ofFn p).map (coordinatePartial (F := F))).prod) f x := by
  induction n generalizing f x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, List.ofFn_zero, List.map_nil, List.prod_nil]
    rfl
  | succ n ih =>
    have hdf : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
      hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)
    have hf₀ : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hword :
        (fun y => iteratedFDeriv ℝ n f y
          (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i.succ))) =
          (((List.ofFn (fun i => p i.succ)).map (coordinatePartial (F := F))).prod) f := by
      funext y
      exact ih hf₀ (fun i => p i.succ) y
    rw [iteratedFDeriv_succ_apply_left]
    rw [← fderiv_continuousMultilinear_apply_const_apply (hdf x)]
    change fderiv ℝ (fun y => iteratedFDeriv ℝ n f y
      (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i.succ))) x
      (EuclideanSpace.basisFun (Fin d) ℝ (p 0)) = _
    rw [hword, List.ofFn_succ, List.map_cons, List.prod_cons]
    rfl

/-- Native coordinate evaluation is the source multiindex partial with no extra smoothness. -/
theorem iteratedFDeriv_basisFun_eq_multiindexPartial_of_contDiff
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ n f)
    (p : Fin n → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i)) =
      multiindexPartial (fun j => (List.ofFn p).count j) f x := by
  rw [iteratedFDeriv_basisFun_eq_coordinatePartial_word_of_contDiff hf p x,
    coordinatePartial_word_eq_multiindexPartial_of_contDiff (List.ofFn p)
      (by simpa only [List.length_ofFn] using hf)]

/-- The finite-order coordinate bounds control the genuine native operator norm. -/
theorem norm_iteratedFDeriv_le_sum_multiindexPartial_of_contDiff
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ n f)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ ∑ p : Fin n → Fin d,
      ‖multiindexPartial (fun j => (List.ofFn p).count j) f x‖ := by
  simpa only [iteratedFDeriv_basisFun_eq_multiindexPartial_of_contDiff hf] using
    norm_multilinear_le_sum_basisFun (iteratedFDeriv ℝ n f x)

end Barron.Differential

namespace Barron.Differential

variable {d n : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]

private def jetEvaluation (v : (Fin d → ℕ) → F) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] F :=
  Finsupp.linearCombination ℝ (fun a : Fin d →₀ ℕ => v a)

private theorem jetEvaluation_monomial (v : (Fin d → ℕ) → F)
    (a : Fin d →₀ ℕ) (c : ℝ) :
    jetEvaluation v (MvPolynomial.monomial a c) = c • v a := by
  exact Finsupp.linearCombination_single ℝ c a

private theorem coordinateTuple_sum_single (p : Fin n → Fin d) :
    (fun j => (∑ i : Fin n, Finsupp.single (p i) (1 : ℕ)) j) =
      fun j => (List.ofFn p).count j := by
  induction n with
  | zero =>
    funext j
    simp only [Fin.sum_univ_zero, Finsupp.zero_apply, List.ofFn_zero, List.count_nil]
  | succ n ih =>
    funext j
    simp only [Fin.sum_univ_succ, Finsupp.add_apply, List.ofFn_succ, List.count_cons]
    rw [congrFun (ih (fun i => p i.succ)) j]
    simp only [Finsupp.single_apply, beq_iff_eq]
    by_cases h : p 0 = j
    · simp only [h, ↓reduceIte, add_comm]
    · simp only [h, ↓reduceIte, zero_add, add_zero]

private theorem prod_coordinate_X (p : Fin n → Fin d) :
    (∏ i : Fin n, MvPolynomial.X (p i) : MvPolynomial (Fin d) ℝ) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (p i) 1) 1 := by
  change (∏ i : Fin n, MvPolynomial.monomial (Finsupp.single (p i) 1) (1 : ℝ)) = _
  exact (MvPolynomial.monomial_sum_one Finset.univ (fun i => Finsupp.single (p i) 1)).symm

private theorem prod_coordinate_X_pow (α : Fin d → ℕ) :
    (∏ j : Fin d, MvPolynomial.X j ^ α j : MvPolynomial (Fin d) ℝ) =
      MvPolynomial.monomial (∑ j : Fin d, Finsupp.single j (α j)) 1 := by
  simp only [MvPolynomial.X_pow_eq_monomial]
  exact (MvPolynomial.monomial_sum_one Finset.univ (fun j => Finsupp.single j (α j))).symm

/-- Regrouping all coordinate tuples keeps the exact native multinomial coefficient,
including the empty tuple and dimension zero. -/
theorem sum_coordinateTuples_eq_multiindices (θ : Fin d → ℝ)
    (v : (Fin d → ℕ) → F) (n : ℕ) :
    (∑ p : Fin n → Fin d,
      (∏ i : Fin n, θ (p i)) • v (fun j => (List.ofFn p).count j)) =
      ∑ α ∈ Finset.piAntidiag Finset.univ n,
        ((Nat.multinomial Finset.univ α : ℝ) * ∏ j, θ j ^ α j) • v α := by
  classical
  let P : MvPolynomial (Fin d) ℝ := ∑ j : Fin d, θ j • MvPolynomial.X j
  have hp : P ^ n = ∑ p : Fin n → Fin d,
      ∏ i : Fin n, θ (p i) • (MvPolynomial.X (p i) : MvPolynomial (Fin d) ℝ) := by
    calc
      P ^ n = ∏ _i : Fin n, P := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := Fintype.prod_sum
        (fun (_i : Fin n) (j : Fin d) => θ j • (MvPolynomial.X j : MvPolynomial (Fin d) ℝ))
  have htuple (p : Fin n → Fin d) :
      jetEvaluation v
          (∏ i : Fin n, θ (p i) • (MvPolynomial.X (p i) : MvPolynomial (Fin d) ℝ)) =
        (∏ i : Fin n, θ (p i)) • v (fun j => (List.ofFn p).count j) := by
    rw [Finset.prod_smul, map_smul, prod_coordinate_X, jetEvaluation_monomial, one_smul]
    congr 2
    exact coordinateTuple_sum_single p
  have hmulti (α : Fin d → ℕ) :
      jetEvaluation v
          ((Nat.multinomial Finset.univ α : MvPolynomial (Fin d) ℝ) *
            ∏ j : Fin d, (θ j • (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)) ^ α j) =
        ((Nat.multinomial Finset.univ α : ℝ) * ∏ j, θ j ^ α j) • v α := by
    rw [← MvPolynomial.C_eq_coe_nat, MvPolynomial.C_mul', map_smul]
    simp only [smul_pow]
    rw [Finset.prod_smul, map_smul, prod_coordinate_X_pow,
      jetEvaluation_monomial, one_smul, Finsupp.coe_univ_sum_single, smul_smul]
  have hleft : jetEvaluation v (P ^ n) =
      ∑ p : Fin n → Fin d,
        (∏ i : Fin n, θ (p i)) • v (fun j => (List.ofFn p).count j) := by
    rw [hp, map_sum]
    exact Finset.sum_congr rfl fun p _ => htuple p
  have hright : jetEvaluation v (P ^ n) =
      ∑ α ∈ Finset.piAntidiag Finset.univ n,
        ((Nat.multinomial Finset.univ α : ℝ) * ∏ j, θ j ^ α j) • v α := by
    change jetEvaluation v ((∑ j : Fin d,
      θ j • (MvPolynomial.X j : MvPolynomial (Fin d) ℝ)) ^ n) = _
    rw [Finset.sum_pow_eq_sum_piAntidiag, map_sum]
    exact Finset.sum_congr rfl fun α _ => hmulti α
  exact hleft.symm.trans hright

end Barron.Differential


namespace Barron.Differential

variable {d n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section AffineLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {N : ℕ} {A : E → F}

/-- The finite-order derivative along the actual affine line evaluates the
native multilinear derivative on the displacement in every argument. -/
theorem iteratedDeriv_affineLine_of_contDiff (hA : ContDiff ℝ N A)
    (hn : n ≤ N) (ξ θ : E) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => A (ξ + s • θ)) t =
      iteratedFDeriv ℝ n A (ξ + t • θ) (fun _ : Fin n => θ) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight θ
  have hshift : ContDiff ℝ N (fun y : E => A (ξ + y)) :=
    hA.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ n ((fun y : E => A (ξ + y)) ∘ L) t
    (fun _ : Fin n => (1 : ℝ)) = _
  rw [L.iteratedFDeriv_comp_right hshift t (by exact_mod_cast hn),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left]
  change iteratedFDeriv ℝ n A (ξ + t • θ)
    (fun _ : Fin n => (1 : ℝ) • θ) = _
  simp only [one_smul]

/-- On the closed unit segment, the same identity holds for the native
within derivative under exactly the available finite regularity. -/
theorem iteratedDerivWithin_affineLine_of_contDiff (hA : ContDiff ℝ N A)
    (hn : n ≤ N) (ξ θ : E) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iteratedDerivWithin n (fun s : ℝ => A (ξ + s • θ)) (Set.Icc 0 1) t =
      iteratedFDeriv ℝ n A (ξ + t • θ) (fun _ : Fin n => θ) := by
  have hline : ContDiff ℝ N (fun s : ℝ => A (ξ + s • θ)) :=
    hA.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  rw [iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1))
    ((hline.of_le (by exact_mod_cast hn)).contDiffAt) ht]
  exact iteratedDeriv_affineLine_of_contDiff hA hn ξ θ t

end AffineLine

/-- Expanding the actual native derivative and regrouping coordinate tuples
gives every multiindex of total order `n` with its exact multinomial coefficient. -/
theorem iteratedFDeriv_diagonal_eq_multiindex_sum
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ n A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n A ξ (fun _ : Fin n => θ) =
      ∑ α ∈ Finset.piAntidiag Finset.univ n,
        ((Nat.multinomial Finset.univ α : ℝ) * ∏ j, θ j ^ α j) •
          multiindexPartial α A ξ := by
  let L := iteratedFDeriv ℝ n A ξ
  have hexpand : L (fun _ : Fin n => θ) =
      ∑ p : Fin n → Fin d,
        (∏ i : Fin n, θ (p i)) •
          L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i)) := by
    calc
      L (fun _ : Fin n => θ) =
          L (fun _ : Fin n => ∑ j : Fin d,
            θ j • EuclideanSpace.basisFun (Fin d) ℝ j) := by
        apply congrArg L
        funext i
        simpa only [EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr θ).symm
      _ = ∑ p : Fin n → Fin d,
          L (fun i => θ (p i) • EuclideanSpace.basisFun (Fin d) ℝ (p i)) :=
        L.map_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        exact L.map_smul_univ (fun i => θ (p i))
          (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i))
  change L (fun _ : Fin n => θ) = _
  rw [hexpand]
  have hcoordinate (p : Fin n → Fin d) :
      L (fun i => EuclideanSpace.basisFun (Fin d) ℝ (p i)) =
        multiindexPartial (fun j => (List.ofFn p).count j) A ξ :=
    iteratedFDeriv_basisFun_eq_multiindexPartial_of_contDiff hA p ξ
  simp_rw [hcoordinate]
  exact sum_coordinateTuples_eq_multiindices θ (fun α => multiindexPartial α A ξ) n


end Barron.Differential

namespace Barron

open Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal real multiindex coefficient `θ^α / α!` of Lemma 3.4. -/
def taylorMultiindexCoefficient (α : Fin d → ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ j, θ j ^ α j) / ∏ j, ((α j).factorial : ℝ)

/-- The full polynomial of orders strictly smaller than `N`, grouped by total order. -/
def taylorPolynomial (N : ℕ) (A : EuclideanSpace ℝ (Fin d) → F)
    (ξ θ : EuclideanSpace ℝ (Fin d)) : F :=
  ∑ n ∈ Finset.range N, ∑ α ∈ Finset.piAntidiag Finset.univ n,
    taylorMultiindexCoefficient α θ • multiindexPartial α A ξ

/-- The actual Taylor remainder in the source, including the empty polynomial at `N=0`. -/
def taylorRemainder (N : ℕ) (A : EuclideanSpace ℝ (Fin d) → F)
    (ξ θ : EuclideanSpace ℝ (Fin d)) : F :=
  A (ξ + θ) - taylorPolynomial N A ξ θ

/-- The inner finite sum contains precisely every multiindex of the asserted total order. -/
theorem mem_taylorPolynomial_degree (α : Fin d → ℕ) (n : ℕ) :
    α ∈ Finset.piAntidiag Finset.univ n ↔ multiindexOrder α = n := by
  simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, multiindexOrder]

/-- The actual finite set of every multiindex of total order strictly below `N`. -/
def taylorIndexSet (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range N).biUnion (fun n => Finset.piAntidiag Finset.univ n)

/-- Membership is exactly the paper's full `|α| < N` condition. -/
theorem mem_taylorIndexSet (N : ℕ) (α : Fin d → ℕ) :
    α ∈ taylorIndexSet d N ↔ multiindexOrder α < N := by
  rw [taylorIndexSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨n, hn, hα⟩
    rw [(mem_taylorPolynomial_degree α n).mp hα]
    exact Finset.mem_range.mp hn
  · intro hα
    exact ⟨multiindexOrder α, Finset.mem_range.mpr hα,
      (mem_taylorPolynomial_degree α (multiindexOrder α)).mpr rfl⟩

/-- The grouped polynomial is the single full multiindex sum in the paper;
different degrees are proved disjoint, so no term is omitted or repeated. -/
theorem taylorPolynomial_eq_sum_taylorIndexSet (N : ℕ)
    (A : EuclideanSpace ℝ (Fin d) → F) (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorPolynomial N A ξ θ = ∑ α ∈ taylorIndexSet d N,
      taylorMultiindexCoefficient α θ • multiindexPartial α A ξ := by
  have hdisjoint : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
      (fun n => Finset.piAntidiag (Finset.univ : Finset (Fin d)) n) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro α hαi hαj
    exact hij (((mem_taylorPolynomial_degree α i).mp hαi).symm.trans
      ((mem_taylorPolynomial_degree α j).mp hαj))
  exact (Finset.sum_biUnion hdisjoint).symm


@[simp]
theorem taylorPolynomial_zero (A : EuclideanSpace ℝ (Fin d) → F)
    (ξ θ : EuclideanSpace ℝ (Fin d)) : taylorPolynomial 0 A ξ θ = 0 := by
  simp only [taylorPolynomial, Finset.range_zero, Finset.sum_empty]

@[simp]
theorem taylorRemainder_zero (A : EuclideanSpace ℝ (Fin d) → F)
    (ξ θ : EuclideanSpace ℝ (Fin d)) : taylorRemainder 0 A ξ θ = A (ξ + θ) := by
  simp only [taylorRemainder, taylorPolynomial_zero, sub_zero]

@[simp]
theorem taylorPolynomial_one (A : EuclideanSpace ℝ (Fin d) → F)
    (ξ θ : EuclideanSpace ℝ (Fin d)) : taylorPolynomial 1 A ξ θ = A ξ := by
  simp only [taylorPolynomial, Finset.range_one, Finset.sum_singleton,
    Finset.piAntidiag_zero, taylorMultiindexCoefficient, Pi.zero_apply, pow_zero,
    Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, div_one,
    one_smul]
  exact congrFun (multiindexPartial_zero A) ξ

/-- The native multinomial coefficient divided by the total factorial is
exactly the reciprocal of the product of the coordinate factorials. -/
theorem inv_factorial_mul_multinomial {n : ℕ} {α : Fin d → ℕ}
    (hα : multiindexOrder α = n) :
    ((n.factorial : ℝ)⁻¹ * (Nat.multinomial Finset.univ α : ℝ)) =
      (∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ := by
  have hsum : ∑ j : Fin d, α j = n := hα
  have hspec : (∏ j : Fin d, ((α j).factorial : ℝ)) *
      (Nat.multinomial Finset.univ α : ℝ) = (n.factorial : ℝ) := by
    have h := Nat.multinomial_spec Finset.univ α
    rw [hsum] at h
    exact_mod_cast h
  have hprod : (∏ j : Fin d, ((α j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α j))
  have hfact : (n.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_right_cancel₀ hprod
  calc
    ((n.factorial : ℝ)⁻¹ * (Nat.multinomial Finset.univ α : ℝ)) *
        (∏ j : Fin d, ((α j).factorial : ℝ)) =
      (n.factorial : ℝ)⁻¹ * ((∏ j : Fin d, ((α j).factorial : ℝ)) *
        (Nat.multinomial Finset.univ α : ℝ)) := by ring
    _ = 1 := by rw [hspec, inv_mul_cancel₀ hfact]
    _ = (∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ *
        (∏ j : Fin d, ((α j).factorial : ℝ)) := (inv_mul_cancel₀ hprod).symm

/-- A homogeneous native Taylor term is exactly the full coordinate term
with the source's literal factorial coefficients. -/
theorem inv_factorial_smul_iteratedFDeriv_diagonal {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ n A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n A ξ (fun _ : Fin n => θ) =
      ∑ α ∈ Finset.piAntidiag Finset.univ n,
        taylorMultiindexCoefficient α θ • multiindexPartial α A ξ := by
  rw [iteratedFDeriv_diagonal_eq_multiindex_sum hA, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [smul_smul]
  apply congrArg (fun c : ℝ => c • multiindexPartial α A ξ)
  rw [← mul_assoc, inv_factorial_mul_multinomial
    ((mem_taylorPolynomial_degree α n).mp hα)]
  change (∏ j : Fin d, ((α j).factorial : ℝ))⁻¹ *
      (∏ j : Fin d, θ j ^ α j) = _
  simp only [taylorMultiindexCoefficient, div_eq_mul_inv, mul_comm]

/-- The source's actual full multiindex polynomial is the native Taylor
polynomial of the affine line, using only the stated finite regularity. -/
theorem taylorWithinEval_affineLine_eq_taylorPolynomial {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    taylorWithinEval (fun t : ℝ => A (ξ + t • θ)) n (Set.Icc 0 1) 0 1 =
      taylorPolynomial (n + 1) A ξ θ := by
  rw [taylor_within_apply]
  simp only [sub_zero, one_pow, mul_one]
  unfold taylorPolynomial
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ n + 1 := (Finset.mem_range.mp hk).le
  rw [iteratedDerivWithin_affineLine_of_contDiff hA hkN ξ θ 0
    (by constructor <;> norm_num), zero_smul, add_zero]
  exact inv_factorial_smul_iteratedFDeriv_diagonal
    (hA.of_le (by exact_mod_cast hkN)) ξ θ

/-- The source coordinate estimates of total order `N` imply a uniform
bound on the actual `N`th native derivative. The constant is selected before
the base point, including zero arguments and zero-dimensional domains. -/
theorem exists_norm_iteratedFDeriv_bound {N : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ} (hA : ContDiff ℝ N A)
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α = N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - N) ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖iteratedFDeriv ℝ N A ξ‖ ≤ C * weight (q - N) ξ := by
  have htuple (p : Fin N → Fin d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial (fun j => (List.ofFn p).count j) A ξ‖ ≤
        C * weight (q - N) ξ := by
    apply hgrowth
    exact sum_count_coordinateTuple p
  choose C hC hbound using htuple
  refine ⟨∑ p : Fin N → Fin d, C p, Finset.sum_nonneg (fun p _ => hC p), ?_⟩
  intro ξ
  calc
    ‖iteratedFDeriv ℝ N A ξ‖ ≤ ∑ p : Fin N → Fin d,
        ‖multiindexPartial (fun j => (List.ofFn p).count j) A ξ‖ :=
      norm_iteratedFDeriv_le_sum_multiindexPartial_of_contDiff hA ξ
    _ ≤ ∑ p : Fin N → Fin d, C p * weight (q - N) ξ :=
      Finset.sum_le_sum fun p _ => hbound p ξ
    _ = _ := by rw [Finset.sum_mul]


/-- The exact `N=0` case follows from all-real-order Peetre, with a uniform explicit constant. -/
theorem norm_taylorRemainder_zero_le {A : EuclideanSpace ℝ (Fin d) → F} {q C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ ξ, ‖A ξ‖ ≤ C * weight q ξ)
    (ξ θ : EuclideanSpace ℝ (Fin d)) :
    ‖taylorRemainder 0 A ξ θ‖ ≤
      (C * Real.sqrt 2 ^ |q|) * weight (q - (0 : ℕ)) ξ *
        weight (taylorMomentExponent 0 q) θ := by
  rw [taylorRemainder_zero, taylorMomentExponent_zero, Nat.cast_zero, sub_zero]
  calc
    ‖A (ξ + θ)‖ ≤ C * weight q (ξ + θ) := hA (ξ + θ)
    _ ≤ C * (Real.sqrt 2 ^ |q| * weight q ξ * weight |q| θ) :=
      mul_le_mul_of_nonneg_left (weight_add_le q ξ θ) hC
    _ = _ := by ring

/-- The original maximum is also the sum of two nonnegative parts. This is an
identity, not an increase of the source's Taylor loss. -/
theorem taylorMomentExponent_eq_nonnegative_parts (N : ℕ) (q : ℝ) :
    taylorMomentExponent N q = max q 0 + max ((N : ℝ) - q) 0 := by
  unfold taylorMomentExponent
  by_cases hq : 0 ≤ q
  · by_cases hqN : q ≤ N
    · rw [max_eq_left hqN, max_eq_left (sub_le_self (N : ℝ) hq),
        max_eq_left hq, max_eq_left (sub_nonneg.mpr hqN)]
      ring
    · have hNq : (N : ℝ) ≤ q := (lt_of_not_ge hqN).le
      have hs : (N : ℝ) - q ≤ 0 := sub_nonpos.mpr hNq
      rw [max_eq_right hNq, max_eq_left (hs.trans hq),
        max_eq_left hq, max_eq_right hs, add_zero]
  · have hq₀ : q ≤ 0 := (lt_of_not_ge hq).le
    have hqN : q ≤ N := hq₀.trans (Nat.cast_nonneg N)
    have hNq : (N : ℝ) ≤ N - q := by linarith only [hq₀]
    rw [max_eq_left hqN, max_eq_right hNq, max_eq_right hq₀,
      max_eq_left ((Nat.cast_nonneg N).trans hNq), zero_add]

section Geometry

variable {E : Type*} [NormedAddCommGroup E]

/-- The Japanese bracket increases by at most the norm of an added vector. -/
theorem bracket_add_le_add_norm (x y : E) :
    bracket (x + y) ≤ bracket x + ‖y‖ := by
  change Real.sqrt (1 + ‖x + y‖ ^ 2) ≤ _
  rw [Real.sqrt_le_left (add_nonneg (bracket_nonneg x) (norm_nonneg y))]
  have hnorm : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := by
    nlinarith only [norm_add_le x y, norm_nonneg (x + y), norm_nonneg x, norm_nonneg y]
  have hprod : ‖x‖ * ‖y‖ ≤ bracket x * ‖y‖ :=
    mul_le_mul_of_nonneg_right (norm_le_bracket x) (norm_nonneg y)
  nlinarith only [hnorm, hprod, bracket_sq x]

/-- The reverse bracket bound follows from the same actual translation inequality. -/
theorem bracket_sub_norm_le_add (x y : E) :
    bracket x - ‖y‖ ≤ bracket (x + y) := by
  have h := bracket_add_le_add_norm (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at h
  linarith only [h]

/-- A bracket comparison gives the corresponding nonnegative real-order weight comparison. -/
theorem weight_le_mul_rpow_of_bracket_le {x y : E} {c q : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (h : bracket x ≤ c * bracket y) :
    weight q x ≤ c ^ q * weight q y := by
  calc
    weight q x ≤ (c * bracket y) ^ q :=
      Real.rpow_le_rpow (bracket_nonneg x) h hq
    _ = c ^ q * weight q y := by
      rw [Real.mul_rpow hc (bracket_nonneg y)]
      rfl

/-- The far-region weight estimate retains exactly `π_N(q)` for every real `q`.
The nonnegative-part identity combines all three source ranges of `q`. -/
theorem weight_add_le_taylor_far (N : ℕ) (q : ℝ) (ξ θ : E)
    (hfar : bracket ξ ≤ 2 * ‖θ‖) :
    weight q (ξ + θ) ≤
      (3 ^ max q 0 * 2 ^ max ((N : ℝ) - q) 0) *
        weight (q - N) ξ * weight (taylorMomentExponent N q) θ := by
  have hξ : bracket ξ ≤ 2 * bracket θ :=
    hfar.trans (mul_le_mul_of_nonneg_left (norm_le_bracket θ) (by norm_num))
  have hsum : bracket (ξ + θ) ≤ 3 * bracket θ := by
    have h := bracket_add_le_add_norm ξ θ
    nlinarith only [h, hξ, norm_le_bracket θ]
  have hq : weight q (ξ + θ) ≤ 3 ^ max q 0 * weight (max q 0) θ :=
    (weight_mono (le_max_left q 0) (ξ + θ)).trans
      (weight_le_mul_rpow_of_bracket_le (by norm_num) (le_max_right q 0) hsum)
  have hNq : weight ((N : ℝ) - q) ξ ≤
      2 ^ max ((N : ℝ) - q) 0 * weight (max ((N : ℝ) - q) 0) θ :=
    (weight_mono (le_max_left ((N : ℝ) - q) 0) ξ).trans
      (weight_le_mul_rpow_of_bracket_le (by norm_num)
        (le_max_right ((N : ℝ) - q) 0) hξ)
  have hcancel : weight (q - N) ξ * weight ((N : ℝ) - q) ξ = 1 := by
    rw [← weight_add]
    rw [show q - (N : ℝ) + ((N : ℝ) - q) = 0 by ring, weight_zero_order]
  calc
    weight q (ξ + θ) = weight (q - N) ξ *
        (weight ((N : ℝ) - q) ξ * weight q (ξ + θ)) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ weight (q - N) ξ *
        ((2 ^ max ((N : ℝ) - q) 0 * weight (max ((N : ℝ) - q) 0) θ) *
          (3 ^ max q 0 * weight (max q 0) θ)) := by
      apply mul_le_mul_of_nonneg_left _ (weight_nonneg _ _)
      exact mul_le_mul hNq hq (weight_nonneg _ _)
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (weight_nonneg _ _))
    _ = _ := by
      rw [taylorMomentExponent_eq_nonnegative_parts, weight_add]
      ring

variable [NormedSpace ℝ E]

/-- The source's two bracket bounds hold along the entire near-region segment. -/
theorem bracket_near_segment (ξ θ : E) (t : ℝ)
    (hnear : ‖θ‖ ≤ (1 / 2 : ℝ) * bracket ξ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * bracket ξ ≤ bracket (ξ + t • θ) ∧
      bracket (ξ + t • θ) ≤ (3 / 2 : ℝ) * bracket ξ := by
  have hnorm : ‖t • θ‖ ≤ ‖θ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg θ)
  have hlo := bracket_sub_norm_le_add ξ (t • θ)
  have hhi := bracket_add_le_add_norm ξ (t • θ)
  constructor <;> linarith only [hnear, hnorm, hlo, hhi]

/-- Along the near segment every real-order weight is comparable by one constant
chosen before the base point, displacement, and segment parameter. -/
theorem weight_near_segment_le (q : ℝ) (ξ θ : E) (t : ℝ)
    (hnear : ‖θ‖ ≤ (1 / 2 : ℝ) * bracket ξ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    weight q (ξ + t • θ) ≤
      max ((1 / 2 : ℝ) ^ q) ((3 / 2 : ℝ) ^ q) * weight q ξ := by
  obtain ⟨hlo, hhi⟩ := bracket_near_segment ξ θ t hnear ht
  by_cases hq : 0 ≤ q
  · exact (weight_le_mul_rpow_of_bracket_le (by norm_num) hq hhi).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg _ _))
  · have hq₀ : q ≤ 0 := (lt_of_not_ge hq).le
    calc
      weight q (ξ + t • θ) ≤ ((1 / 2 : ℝ) * bracket ξ) ^ q :=
        Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (bracket_pos ξ)) hlo hq₀
      _ = (1 / 2 : ℝ) ^ q * weight q ξ := by
        rw [Real.mul_rpow (by norm_num) (bracket_nonneg ξ)]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_nonneg _ _)

end Geometry

section FarPolynomialGeometry

variable {E : Type*} [NormedAddCommGroup E]

/-- Every lower Taylor degree obeys the exact source far-region order loss. -/
theorem weight_taylor_monomial_far_bound (N k : ℕ) (q : ℝ) (ξ θ : E)
    (hk : k ≤ N) (hfar : bracket ξ ≤ 2 * ‖θ‖) :
    weight (k : ℝ) θ * weight (q - (k : ℝ)) ξ ≤
      (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - (N : ℝ)) ξ *
        weight (taylorMomentExponent N q) θ := by
  have hNk : (0 : ℝ) ≤ (N : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  have hb : bracket ξ ≤ 2 * bracket θ :=
    hfar.trans (mul_le_mul_of_nonneg_left (norm_le_bracket θ) (by norm_num))
  have hw : weight ((N : ℝ) - (k : ℝ)) ξ ≤
      (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight ((N : ℝ) - (k : ℝ)) θ := by
    calc
      weight ((N : ℝ) - (k : ℝ)) ξ ≤
          (2 * bracket θ) ^ ((N : ℝ) - (k : ℝ)) :=
        Real.rpow_le_rpow (bracket_nonneg ξ) hb hNk
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (bracket_nonneg θ)]
        rfl
  have hsplit : q - (k : ℝ) = (q - (N : ℝ)) + ((N : ℝ) - (k : ℝ)) := by ring
  have hsum : (k : ℝ) + ((N : ℝ) - (k : ℝ)) = (N : ℝ) := by ring
  have hprod : weight (k : ℝ) θ * weight ((N : ℝ) - (k : ℝ)) θ =
      weight (N : ℝ) θ := by rw [← weight_add, hsum]
  calc
    weight (k : ℝ) θ * weight (q - (k : ℝ)) ξ =
        weight (q - (N : ℝ)) ξ *
          (weight (k : ℝ) θ * weight ((N : ℝ) - (k : ℝ)) ξ) := by
      rw [hsplit, weight_add]
      ring
    _ ≤ weight (q - (N : ℝ)) ξ *
        (weight (k : ℝ) θ *
          ((2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight ((N : ℝ) - (k : ℝ)) θ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw (weight_nonneg _ _)) (weight_nonneg _ _)
    _ = (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - (N : ℝ)) ξ *
        (weight (k : ℝ) θ * weight ((N : ℝ) - (k : ℝ)) θ) := by ring
    _ = (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - (N : ℝ)) ξ *
        weight (N : ℝ) θ := by rw [hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (weight_mono (natCast_le_taylorMomentExponent N q) θ)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (weight_nonneg _ _))

/-- The norm power in a Taylor monomial is bounded with the same exact loss. -/
theorem norm_pow_taylor_monomial_far_bound (N k : ℕ) (q : ℝ) (ξ θ : E)
    (hk : k ≤ N) (hfar : bracket ξ ≤ 2 * ‖θ‖) :
    ‖θ‖ ^ k * weight (q - (k : ℝ)) ξ ≤
      (2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - (N : ℝ)) ξ *
        weight (taylorMomentExponent N q) θ := by
  have hp : ‖θ‖ ^ k ≤ weight (k : ℝ) θ := by
    simpa only [weight, Real.rpow_natCast] using
      pow_le_pow_left₀ (norm_nonneg θ) (norm_le_bracket θ) k
  exact (mul_le_mul_of_nonneg_right hp (weight_nonneg _ _)).trans
    (weight_taylor_monomial_far_bound N k q ξ θ hk hfar)

end FarPolynomialGeometry

/-- Every actual Taylor coefficient has the polynomial weight of its exact
total degree. The factorial denominator is retained in the definition. -/
theorem norm_taylorMultiindexCoefficient_le (α : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖taylorMultiindexCoefficient α θ‖ ≤ weight (multiindexOrder α : ℝ) θ := by
  have hfactorial : 1 ≤ ∏ j : Fin d, ((α j).factorial : ℝ) := by
    calc
      (1 : ℝ) = ∏ _j : Fin d, (1 : ℝ) := by simp only [Finset.prod_const_one]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun j _ =>
        Nat.one_le_cast.mpr (Nat.succ_le_iff.mpr (Nat.factorial_pos (α j))))
  have hnumerator : ‖∏ j : Fin d, θ j ^ α j‖ ≤ weight (multiindexOrder α : ℝ) θ := by
    rw [norm_prod]
    simp only [norm_pow]
    calc
      (∏ j : Fin d, ‖θ j‖ ^ α j) ≤ ∏ j : Fin d, bracket θ ^ α j := by
        apply Finset.prod_le_prod
        · intro j _
          exact pow_nonneg (norm_nonneg _) _
        · intro j _
          exact pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le θ j).trans
            (norm_le_bracket θ)) _
      _ = bracket θ ^ multiindexOrder α := Finset.prod_pow_eq_pow_sum _ _ _
      _ = weight (multiindexOrder α : ℝ) θ := (Real.rpow_natCast _ _).symm
  unfold taylorMultiindexCoefficient
  rw [norm_div, Real.norm_of_nonneg (zero_le_one.trans hfactorial)]
  exact (div_le_self (norm_nonneg _) hfactorial).trans hnumerator

/-- The actual finite `C^(n+1)` Taylor remainder has the source's near-region
bound. The uniform derivative estimate is derived from the source coordinate
estimates, and the polynomial identity is proved above. -/
theorem exists_near_taylorRemainder_bound {n : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hA : ContDiff ℝ (n + 1 : ℕ) A)
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α = n + 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - (n + 1 : ℕ)) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ θ,
      ‖θ‖ ≤ (1 / 2 : ℝ) * bracket ξ →
      ‖taylorRemainder (n + 1) A ξ θ‖ ≤
        K * weight (q - (n + 1 : ℕ)) ξ *
          weight (taylorMomentExponent (n + 1) q) θ := by
  obtain ⟨C, hC, hderivative⟩ := exists_norm_iteratedFDeriv_bound hA hgrowth
  let M : ℝ := max ((1 / 2 : ℝ) ^ (q - (n + 1 : ℕ)))
    ((3 / 2 : ℝ) ^ (q - (n + 1 : ℕ)))
  have hM : 0 ≤ M :=
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans (le_max_left _ _)
  refine ⟨C * M, mul_nonneg hC hM, ?_⟩
  intro ξ θ hnear
  have hline : ContDiff ℝ (n + 1 : ℕ) (fun t : ℝ => A (ξ + t • θ)) :=
    hA.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlinebound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖iteratedDerivWithin (n + 1) (fun s : ℝ => A (ξ + s • θ)) (Set.Icc 0 1) t‖ ≤
        (C * M) * weight (q - (n + 1 : ℕ)) ξ * ‖θ‖ ^ (n + 1) := by
    rw [iteratedDerivWithin_affineLine_of_contDiff hA le_rfl ξ θ t ht]
    calc
      ‖iteratedFDeriv ℝ (n + 1) A (ξ + t • θ) (fun _ : Fin (n + 1) => θ)‖ ≤
          ‖iteratedFDeriv ℝ (n + 1) A (ξ + t • θ)‖ * ‖θ‖ ^ (n + 1) := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ (n + 1) A (ξ + t • θ)).le_opNorm
            (fun _ : Fin (n + 1) => θ)
      _ ≤ (C * weight (q - (n + 1 : ℕ)) (ξ + t • θ)) * ‖θ‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (hderivative _) (pow_nonneg (norm_nonneg θ) _)
      _ ≤ (C * (M * weight (q - (n + 1 : ℕ)) ξ)) * ‖θ‖ ^ (n + 1) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg θ) _)
        exact mul_le_mul_of_nonneg_left (weight_near_segment_le _ ξ θ t hnear ht) hC
      _ = _ := by ring
  have htaylor := taylor_mean_remainder_bound (by norm_num : (0 : ℝ) ≤ 1)
    hline.contDiffOn (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hlinebound
  rw [taylorWithinEval_affineLine_eq_taylorPolynomial hA ξ θ] at htaylor
  have hbefore : ‖taylorRemainder (n + 1) A ξ θ‖ ≤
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

/-- The full lower polynomial has one far-region constant selected before
both variables, and retains exactly the source Taylor loss. -/
theorem exists_far_taylorPolynomial_bound (N : ℕ)
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ θ, bracket ξ ≤ 2 * ‖θ‖ →
      ‖taylorPolynomial N A ξ θ‖ ≤ K * weight (q - N) ξ *
        weight (taylorMomentExponent N q) θ := by
  have hchoose (α : Fin d → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (multiindexOrder α ≤ N → ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) := by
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
  intro ξ θ hfar
  have hterm (k : ℕ) (hk : k ∈ Finset.range N)
      (α : Fin d → ℕ) (hα : α ∈ Finset.piAntidiag Finset.univ k) :
      ‖taylorMultiindexCoefficient α θ • multiindexPartial α A ξ‖ ≤
        (C α * (2 : ℝ) ^ ((N : ℝ) - (k : ℝ))) * weight (q - N) ξ *
          weight (taylorMomentExponent N q) θ := by
    have hdegree : multiindexOrder α = k := (mem_taylorPolynomial_degree α k).mp hα
    have hkN : k ≤ N := (Finset.mem_range.mp hk).le
    have hαN : multiindexOrder α ≤ N := by
      rw [hdegree]
      exact hkN
    have hc : ‖taylorMultiindexCoefficient α θ‖ ≤ weight (k : ℝ) θ := by
      simpa only [hdegree] using norm_taylorMultiindexCoefficient_le α θ
    have hd : ‖multiindexPartial α A ξ‖ ≤ C α * weight (q - (k : ℝ)) ξ := by
      simpa only [hdegree] using hbound α hαN ξ
    rw [norm_smul]
    calc
      ‖taylorMultiindexCoefficient α θ‖ * ‖multiindexPartial α A ξ‖ ≤
          weight (k : ℝ) θ * (C α * weight (q - (k : ℝ)) ξ) :=
        mul_le_mul hc hd (norm_nonneg _) (weight_nonneg _ _)
      _ = C α * (weight (k : ℝ) θ * weight (q - (k : ℝ)) ξ) := by ring
      _ ≤ C α * ((2 : ℝ) ^ ((N : ℝ) - (k : ℝ)) * weight (q - N) ξ *
          weight (taylorMomentExponent N q) θ) :=
        mul_le_mul_of_nonneg_left
          (weight_taylor_monomial_far_bound N k q ξ θ hkN hfar) (hC α)
      _ = _ := by ring
  calc
    ‖taylorPolynomial N A ξ θ‖ ≤
        ∑ k ∈ Finset.range N,
          ‖∑ α ∈ Finset.piAntidiag Finset.univ k,
            taylorMultiindexCoefficient α θ • multiindexPartial α A ξ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ∑ α ∈ Finset.piAntidiag Finset.univ k,
        ‖taylorMultiindexCoefficient α θ • multiindexPartial α A ξ‖ :=
      Finset.sum_le_sum fun k _ => norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (C α * (2 : ℝ) ^ ((N : ℝ) - (k : ℝ))) * weight (q - N) ξ *
          weight (taylorMomentExponent N q) θ :=
      Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun α hα => hterm k hk α hα
    _ = K * weight (q - N) ξ * weight (taylorMomentExponent N q) θ := by
      dsimp only [K]
      simp only [Finset.sum_mul]

/-- The actual full remainder has the exact far-region bound for all real
orders, using the source estimates also at the zero multiindex. -/
theorem exists_far_taylorRemainder_bound (N : ℕ)
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ}
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ θ, bracket ξ ≤ 2 * ‖θ‖ →
      ‖taylorRemainder N A ξ θ‖ ≤ K * weight (q - N) ξ *
        weight (taylorMomentExponent N q) θ := by
  obtain ⟨P, hP, hpoly⟩ := exists_far_taylorPolynomial_bound N hgrowth
  obtain ⟨C, hC, hzero⟩ := hgrowth (fun _ => 0) (by
    rw [multiindexOrder_zero]
    exact Nat.zero_le N)
  have hpoint (ξ : EuclideanSpace ℝ (Fin d)) : ‖A ξ‖ ≤ C * weight q ξ := by
    simpa only [multiindexPartial_zero, multiindexOrder_zero, Nat.cast_zero, sub_zero] using
      hzero ξ
  let B : ℝ := (3 : ℝ) ^ max q 0 * (2 : ℝ) ^ max ((N : ℝ) - q) 0
  have hB : 0 ≤ B :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C * B + P, add_nonneg (mul_nonneg hC hB) hP, ?_⟩
  intro ξ θ hfar
  calc
    ‖taylorRemainder N A ξ θ‖ ≤ ‖A (ξ + θ)‖ + ‖taylorPolynomial N A ξ θ‖ :=
      norm_sub_le _ _
    _ ≤ C * weight q (ξ + θ) +
        P * weight (q - N) ξ * weight (taylorMomentExponent N q) θ :=
      add_le_add (hpoint _) (hpoly ξ θ hfar)
    _ ≤ C * (B * weight (q - N) ξ * weight (taylorMomentExponent N q) θ) +
        P * weight (q - N) ξ * weight (taylorMomentExponent N q) θ :=
      add_le_add
        (mul_le_mul_of_nonneg_left (weight_add_le_taylor_far N q ξ θ hfar) hC) le_rfl
    _ = _ := by ring

/-- Lemma 3.4's exact Banach-valued Taylor estimate from finite `C^N`
regularity and the literal coordinate growth assumptions. This includes
`N = 0`, arbitrary real `q`, every multiindex of order below `N`, and
the unchanged source exponent `π_N(q)`. -/
theorem exists_taylorRemainder_bound (N : ℕ)
    {A : EuclideanSpace ℝ (Fin d) → F} {q : ℝ} (hA : ContDiff ℝ N A)
    (hgrowth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ N →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
        ‖multiindexPartial α A ξ‖ ≤ C * weight (q - multiindexOrder α) ξ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ θ,
      ‖taylorRemainder N A ξ θ‖ ≤ K * weight (q - N) ξ *
        weight (taylorMomentExponent N q) θ := by
  cases N with
  | zero =>
    obtain ⟨C, hC, hzero⟩ := hgrowth (fun _ => 0) (by
      simpa only [multiindexOrder_zero] using (Nat.le_refl 0))
    have hpoint (ξ : EuclideanSpace ℝ (Fin d)) : ‖A ξ‖ ≤ C * weight q ξ := by
      simpa only [multiindexPartial_zero, multiindexOrder_zero, Nat.cast_zero, sub_zero] using
        hzero ξ
    refine ⟨C * Real.sqrt 2 ^ |q|,
      mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _), ?_⟩
    exact norm_taylorRemainder_zero_le hC hpoint
  | succ n =>
    have htop (α : Fin d → ℕ) (hα : multiindexOrder α = n + 1) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
          ‖multiindexPartial α A ξ‖ ≤ C * weight (q - (n + 1 : ℕ)) ξ := by
      simpa only [hα] using hgrowth α hα.le
    obtain ⟨K₁, hK₁, hnear⟩ := exists_near_taylorRemainder_bound hA htop
    obtain ⟨K₂, hK₂, hfar⟩ := exists_far_taylorRemainder_bound (n + 1) hgrowth
    refine ⟨max K₁ K₂, hK₁.trans (le_max_left _ _), ?_⟩
    intro ξ θ
    have hw : 0 ≤ weight (q - (n + 1 : ℕ)) ξ *
        weight (taylorMomentExponent (n + 1) q) θ :=
      mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
    by_cases h : ‖θ‖ ≤ (1 / 2 : ℝ) * bracket ξ
    · exact (hnear ξ θ h).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hw)
    · have hf : bracket ξ ≤ 2 * ‖θ‖ := by linarith only [lt_of_not_ge h]
      exact (hfar ξ θ hf).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hw)


end Barron

end
