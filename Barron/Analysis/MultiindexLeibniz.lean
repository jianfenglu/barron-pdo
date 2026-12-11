module

public import Barron.Analysis.MultiindexComposition
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Leibniz expansion for ordinary multiindex derivatives

Each coordinate derivative chooses one of the two factors of a continuous
bilinear map. The finite list below retains repeated terms, so all Leibniz
multiplicities are present without changing the ordinary derivative operators.
The resulting identity applies to arbitrary normed real target spaces.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Differential

variable {d : ℕ} {F G H : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The two allocations of each derivative, with repetitions retained. -/
def leibnizWordTerms : List (Fin d) → List ((Fin d → ℕ) × (Fin d → ℕ))
  | [] => [(0, 0)]
  | j :: l =>
    (leibnizWordTerms l).map (fun p => (Pi.single j 1 + p.1, p.2)) ++
      (leibnizWordTerms l).map (fun p => (p.1, Pi.single j 1 + p.2))

/-- Every term allocates exactly the original derivative multiplicities. -/
theorem leibnizWordTerms_add (l : List (Fin d))
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ leibnizWordTerms l) :
    p.1 + p.2 = fun j => l.count j := by
  classical
  induction l generalizing p with
  | nil =>
    simp only [leibnizWordTerms, List.mem_singleton] at hp
    subst p
    rfl
  | cons j l ih =>
    simp only [leibnizWordTerms, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · funext k
      have hk := congrFun (ih q hq) k
      by_cases hjk : j = k
      · subst k
        simp only [Pi.add_apply, Pi.single_eq_same, List.count_cons_self]
        simp only [Pi.add_apply] at hk
        omega
      · simpa only [Pi.add_apply, Pi.single_apply, if_neg (Ne.symm hjk), zero_add,
          List.count_cons_of_ne hjk] using hk
    · funext k
      have hk := congrFun (ih q hq) k
      by_cases hjk : j = k
      · subst k
        simp only [Pi.add_apply, Pi.single_eq_same, List.count_cons_self]
        simp only [Pi.add_apply] at hk
        omega
      · simpa only [Pi.add_apply, Pi.single_apply, if_neg (Ne.symm hjk), zero_add,
          List.count_cons_of_ne hjk] using hk

private theorem sum_fin_get {I F : Type*} [AddCommMonoid F] (l : List I) (f : I → F) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn, List.ofFn_comp' l.get f, List.ofFn_get]

/-- Coordinate differentiation distributes over a finite list of smooth summands. -/
theorem coordinatePartial_list_sum {I : Type*} (l : List I)
    (f : I → EuclideanSpace ℝ (Fin d) → F)
    (hf : ∀ i ∈ l, ContDiff ℝ ∞ (f i)) (j : Fin d) :
    coordinatePartial j (fun x => (l.map (fun i => f i x)).sum) =
      fun x => (l.map (fun i => coordinatePartial j (f i) x)).sum := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using coordinatePartial_zero j
  | cons i l ih =>
    have hi := hf i (List.mem_cons_self ..)
    have hl : ∀ k ∈ l, ContDiff ℝ ∞ (f k) := fun k hk => hf k (List.mem_cons_of_mem _ hk)
    have hs : ContDiff ℝ ∞ (fun x => (l.map (fun k => f k x)).sum) := by
      have ht : ContDiff ℝ ∞ (fun x => ∑ k : Fin l.length, f (l.get k) x) :=
        ContDiff.sum (fun k _ => hl _ (List.get_mem ..))
      convert ht using 1
      funext x
      exact (sum_fin_get l (fun k => f k x)).symm
    funext x
    simp only [List.map_cons, List.sum_cons]
    change fderiv ℝ (fun y => f i y + (l.map (fun k => f k y)).sum) x _ = _
    rw [fderiv_fun_add (hi.differentiable (by simp) x) (hs.differentiable (by simp) x)]
    change coordinatePartial j (f i) x +
      coordinatePartial j (fun y => (l.map (fun k => f k y)).sum) x = _
    rw [ih hl]

/-- Any ordinary multiindex derivative distributes over a finite smooth sum. -/
theorem multiindexPartial_list_sum {I : Type*} (l : List I)
    (f : I → EuclideanSpace ℝ (Fin d) → F)
    (hf : ∀ i ∈ l, ContDiff ℝ ∞ (f i)) (α : Fin d → ℕ) :
    multiindexPartial α (fun x => (l.map (fun i => f i x)).sum) =
      fun x => (l.map (fun i => multiindexPartial α (f i) x)).sum := by
  let L : ((i : Fin l.length) → F) →L[ℝ] F :=
    ∑ i, ContinuousLinearMap.proj i
  have hvec : ContDiff ℝ ∞ (fun x (i : Fin l.length) => f (l.get i) x) :=
    contDiff_pi.mpr fun i => hf _ (List.get_mem ..)
  have hsum (x : EuclideanSpace ℝ (Fin d)) :
      L (fun i => f (l.get i) x) = (l.map (fun i => f i x)).sum := by
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply]
    exact sum_fin_get l (fun i => f i x)
  have hderiv (i : Fin l.length) :
      (fun x => multiindexPartial α (fun y (k : Fin l.length) => f (l.get k) y) x i) =
        multiindexPartial α (f (l.get i)) := by
    exact (multiindexPartial_clm (ContinuousLinearMap.proj i) α hvec).symm
  calc
    multiindexPartial α (fun x => (l.map (fun i => f i x)).sum) =
        multiindexPartial α (L ∘ fun x (i : Fin l.length) => f (l.get i) x) := by
      congr 1
      funext x
      exact (hsum x).symm
    _ = L ∘ multiindexPartial α (fun x (i : Fin l.length) => f (l.get i) x) :=
      multiindexPartial_clm L α hvec
    _ = fun x => (l.map (fun i => multiindexPartial α (f i) x)).sum := by
      funext x
      simp only [Function.comp_apply, L, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.proj_apply]
      simp_rw [show ∀ i : Fin l.length,
          multiindexPartial α (fun y (k : Fin l.length) => f (l.get k) y) x i =
            multiindexPartial α (f (l.get i)) x from fun i => congrFun (hderiv i) x]
      exact sum_fin_get l (fun i => multiindexPartial α (f i) x)

/-- The first Leibniz rule for a continuous real-bilinear operation. -/
theorem coordinatePartial_bilinear (B : F →L[ℝ] G →L[ℝ] H) (j : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    coordinatePartial j (fun x => B (f x) (g x)) =
      fun x => B (coordinatePartial j f x) (g x) + B (f x) (coordinatePartial j g x) := by
  funext x
  rw [coordinatePartial_apply,
    B.fderiv_of_bilinear (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  change B (f x) (coordinatePartial j g x) + B (coordinatePartial j f x) (g x) = _
  exact add_comm _ _

/-- A derivative word of a bilinear expression is its full finite Leibniz expansion. -/
theorem coordinatePartial_word_bilinear (B : F →L[ℝ] G →L[ℝ] H) (l : List (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (((l.map (coordinatePartial (F := H))).prod) (fun x => B (f x) (g x))) =
      fun x => ((leibnizWordTerms l).map (fun p =>
        B (multiindexPartial p.1 f x) (multiindexPartial p.2 g x))).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, leibnizWordTerms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (fun x => B (f x) (g x)) = _
    simp only [show (0 : Fin d → ℕ) = fun _ => 0 from rfl, multiindexPartial_zero]
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    change coordinatePartial j
      ((((l.map (coordinatePartial (F := H))).prod) (fun x => B (f x) (g x)))) = _
    rw [ih, coordinatePartial_list_sum _ _ (fun p _ =>
      (B.contDiff.comp (contDiff_multiindexPartial p.1 hf)).clm_apply
        (contDiff_multiindexPartial p.2 hg))]
    funext x
    simp only [leibnizWordTerms, List.map_append, List.sum_append, List.map_map]
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_apply]
    rw [coordinatePartial_bilinear B j
      (contDiff_multiindexPartial p.1 hf) (contDiff_multiindexPartial p.2 hg)]
    dsimp only
    rw [multiindexPartial_add _ _ hf, multiindexPartial_add _ _ hg]
    simp only [multiindexPartial_single, pow_one]

/-- The exact finite Leibniz terms for an ordinary multiindex. -/
def multiindexLeibnizTerms (α : Fin d → ℕ) : List ((Fin d → ℕ) × (Fin d → ℕ)) :=
  leibnizWordTerms ((List.finRange d).flatMap (fun j => List.replicate (α j) j))

private theorem count_multiindex_word (α : Fin d → ℕ) (j : Fin d) :
    ((List.finRange d).flatMap (fun k => List.replicate (α k) k)).count j = α j := by
  rw [List.count_flatMap,
    List.sum_map_eq_nsmul_single j _ (fun k hk _ => by
      simp only [Function.comp_apply, List.count_replicate, beq_iff_eq, hk, if_false])]
  simp only [Function.comp_apply, List.count_replicate_self, List.count_finRange, one_nsmul]

/-- Every Leibniz term splits the original multiindex exactly, including all zero cases. -/
theorem multiindexLeibnizTerms_add (α : Fin d → ℕ)
    (p : (Fin d → ℕ) × (Fin d → ℕ)) (hp : p ∈ multiindexLeibnizTerms α) :
    p.1 + p.2 = α := by
  have h := leibnizWordTerms_add _ p hp
  exact h.trans (funext (count_multiindex_word α))

/-- The full ordinary multiindex Leibniz identity for any continuous bilinear operation. -/
theorem multiindexPartial_bilinear (B : F →L[ℝ] G →L[ℝ] H) (α : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} {g : EuclideanSpace ℝ (Fin d) → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    multiindexPartial α (fun x => B (f x) (g x)) =
      fun x => ((multiindexLeibnizTerms α).map (fun p =>
        B (multiindexPartial p.1 f x) (multiindexPartial p.2 g x))).sum := by
  have h := coordinatePartial_word_bilinear B
    ((List.finRange d).flatMap (fun j => List.replicate (α j) j)) hf hg
  have hfg : ContDiff ℝ ∞ (fun x => B (f x) (g x)) :=
    (B.contDiff.comp hf).clm_apply hg
  rw [coordinatePartial_word_eq_multiindexPartial _ hfg,
    show (fun j => ((List.finRange d).flatMap (fun k => List.replicate (α k) k)).count j) =
      α from funext (count_multiindex_word α)] at h
  exact h

end Barron.Differential

end
