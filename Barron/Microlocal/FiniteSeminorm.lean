module

public import Barron.Microlocal.Elliptic
public import Barron.Source.Section3
public import Barron.Analysis.MixedParameterIntegral
public import Barron.Analysis.PartialNativeBounds
public import Barron.Analysis.MultiindexTranslation
public import Barron.Analysis.TaylorRemainder

/-!
# Explicit finite-seminorm dependence for Appendix A.4 (Lemma A.13 & foundations for Theorem A.14)

This module establishes the explicit finite-seminorm dependence asserted in Lemma A.13
and Theorem A.14 of Lu & Yang (pp. 23–24):
1. Finite-order classical symbol bounds (`HasFiniteSymbolBoundOn`, `HasFiniteGlobalSymbolBound`,
   `HasFiniteConeSymbolBound`) and uniform closure under cutoff localization, linear operations,
   multiplication, mixed differentiation, reciprocal on elliptic regions, recursive parametrix
   terms `b_j`, and `parametrixHighPart`.
2. Explicit finite-order spatial-Fourier decay `(A.6)` (Lemma A.9), uniform `R̂^{r+m} → R̂^r`
   mapping bounds for compactly supported symbols, and uniform Lemma A.10 conic / `order_le`
   bounds via `conic_classicalPDO_estimate_of_bounds`.
3. Exact spatial-Fourier integral formula `(3.10)` for `classicalCompositionRemainder N m₁ q a`
   when `a` has compact spatial support, yielding explicit finite-seminorm bounds for every
   mixed derivative of `classicalCompositionRemainder N m₁ q a`.
4. **Lemma A.13 (`lemma_A_13_finite_seminorm`)**: for fixed geometry `(X, m, x₀, ξ₀, U, Γ, c, R)`
   and every `N ≥ 1`, `(α, β)`, there exists a finite derivative order `J(d, m, N, α, β)` such that
   every bound `B ≥ 0` on local symbol seminorms of `a` up to order `J` on a fixed compact
   `K_sym ⊆ U` determines a SINGLE constant `C > 0` (uniform across ALL `A : ProperPDO X m`
   satisfying ellipticity `(A.9)` and the order-`J` bound `B`) controlling both `Q_N` and `E_N`!
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry Barron.Symbol Barron.Operator
  Barron.Differential Barron.Fourier Barron.FourierRadon

variable {d : ℕ}

/-! ### Part 1: Finite-order symbol seminorm predicates and algebraic closure -/

/-- Finite-order local classical symbol seminorm bound on a set `K`: every mixed derivative
`∂_x^α ∂_ξ^β a` with `|α| + |β| ≤ J` satisfies `‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ B ⟨ξ⟩^{m - |β|}`
for all `x ∈ K` and `ξ ∈ ℝ^d`. -/
def HasFiniteSymbolBoundOn (m : ℝ) (K : Set (EuclideanSpace ℝ (Fin d))) (J : ℕ) (B : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
    ∀ x ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖mixedPartial α β a x ξ‖ ≤ B * weight (m - (multiindexOrder β : ℝ)) ξ

/-- Global finite-order classical symbol seminorm bound (`K = Set.univ`). -/
def HasFiniteGlobalSymbolBound (m : ℝ) (J : ℕ) (B : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
    ∀ x ξ : EuclideanSpace ℝ (Fin d),
      ‖mixedPartial α β a x ξ‖ ≤ B * weight (m - (multiindexOrder β : ℝ)) ξ

/-- Conic finite-order classical symbol seminorm bound on `ℝ^d × Γ`. -/
def HasFiniteConeSymbolBound (m : ℝ) (Γ : Set (EuclideanSpace ℝ (Fin d))) (J : ℕ) (B : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
    ∀ x : EuclideanSpace ℝ (Fin d), ∀ ξ ∈ Γ,
      ‖mixedPartial α β a x ξ‖ ≤ B * weight (m - (multiindexOrder β : ℝ)) ξ

theorem HasFiniteGlobalSymbolBound.toCone {m : ℝ} {J : ℕ} {B : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : HasFiniteGlobalSymbolBound m J B a) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    HasFiniteConeSymbolBound m Γ J B a :=
  fun α β hle x ξ _ => h α β hle x ξ

theorem HasFiniteGlobalSymbolBound.mono_order {m₁ m₂ : ℝ} (hmn : m₁ ≤ m₂) {J : ℕ} {B : ℝ}
    (hB : 0 ≤ B) {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : HasFiniteGlobalSymbolBound m₁ J B a) :
    HasFiniteGlobalSymbolBound m₂ J B a := fun α β hle x ξ =>
  (ha α β hle x ξ).trans (mul_le_mul_of_nonneg_left (weight_mono (by linarith) ξ) hB)

theorem HasFiniteGlobalSymbolBound.mono_J {m : ℝ} {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) {B : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : HasFiniteGlobalSymbolBound m J₂ B a) :
    HasFiniteGlobalSymbolBound m J₁ B a :=
  fun α β hle => ha α β (hle.trans hJ)

theorem HasFiniteGlobalSymbolBound.mono_B {m : ℝ} {J : ℕ} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : HasFiniteGlobalSymbolBound m J B₁ a) :
    HasFiniteGlobalSymbolBound m J B₂ a := fun α β hle x ξ =>
  (ha α β hle x ξ).trans (mul_le_mul_of_nonneg_right hB (weight_nonneg _ _))

theorem HasFiniteSymbolBoundOn.mono_K {m : ℝ} {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K₁ ⊆ K₂) {J : ℕ} {B : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : HasFiniteSymbolBoundOn m K₂ J B a) :
    HasFiniteSymbolBoundOn m K₁ J B a :=
  fun α β hle x hx => ha α β hle x (hK hx)

theorem HasFiniteSymbolBoundOn.mono_J {m : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {J₁ J₂ : ℕ} (hJ : J₁ ≤ J₂) {B : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : HasFiniteSymbolBoundOn m K J₂ B a) :
    HasFiniteSymbolBoundOn m K J₁ B a :=
  fun α β hle => ha α β (hle.trans hJ)

/-- Helper: triangle inequality for a finite list sum against a common weight. -/
private theorem norm_list_sum_le_mul {ι : Type*} (l : List ι) (f : ι → ℂ) (g : ι → ℝ) (w : ℝ)
    (h : ∀ q ∈ l, ‖f q‖ ≤ g q * w) :
    ‖(l.map f).sum‖ ≤ (l.map g).sum * w := by
  induction l with
  | nil => simp
  | cons q l' ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      exact (norm_add_le _ _).trans
        (add_le_add (h q List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem q hr)))

/-- Helper: `multiindexOrder (α + β) = multiindexOrder α + multiindexOrder β`. -/
theorem multiindexOrder_add (α β : Fin d → ℕ) :
    multiindexOrder (α + β) = multiindexOrder α + multiindexOrder β := by
  unfold multiindexOrder
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-- Iterating `mixedPartial` on a smooth symbol adds the spatial and frequency multi-indices. -/
theorem mixedPartial_mixedPartial
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (α₁ β₁ α₂ β₂ : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α₁ β₁ (mixedPartial α₂ β₂ a) x ξ =
      mixedPartial (α₁ + α₂) (β₁ + β₂) a x ξ := by
  unfold mixedPartial
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      multiindexPartial β₁ (fun η => multiindexPartial α₂ (fun z => multiindexPartial β₂ (a z) η) y) ξ =
        multiindexPartial α₂ (fun z => multiindexPartial (β₁ + β₂) (a z) ξ) y := by
    intro y
    have hsm_β₂ : ContDiff ℝ ∞ (Function.uncurry fun z η => multiindexPartial β₂ (a z) η) :=
      contDiff_multiindexPartial_snd β₂ ha
    rw [← multiindexPartial_fst_snd_comm hsm_β₂ α₂ β₁ y ξ]
    congr 1; funext z
    have hsm_z : ContDiff ℝ ∞ (a z) := ha.comp (contDiff_const.prodMk contDiff_id)
    exact (congrFun (multiindexPartial_add β₁ β₂ hsm_z) ξ).symm
  simp_rw [hinner]
  have hsm_x : ContDiff ℝ ∞ (fun z => multiindexPartial (β₁ + β₂) (a z) ξ) :=
    (contDiff_multiindexPartial_snd (β₁ + β₂) ha).comp (contDiff_id.prodMk (contDiff_const (c := ξ)))
  exact (congrFun (multiindexPartial_add α₁ α₂ hsm_x) x).symm

/-- `mixedPartial` preserves finite global symbol bounds with shifted derivative budget `J + |γ| + |δ|`. -/
theorem HasFiniteGlobalSymbolBound.mixedPartial {m : ℝ} {J : ℕ} {B : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_sm : ContDiff ℝ ∞ (Function.uncurry a)) (γ δ : Fin d → ℕ)
    (ha : HasFiniteGlobalSymbolBound m (J + multiindexOrder γ + multiindexOrder δ) B a) :
    HasFiniteGlobalSymbolBound (m - (multiindexOrder δ : ℝ)) J B (Symbol.mixedPartial γ δ a) := by
  intro α β hle x ξ
  rw [mixedPartial_mixedPartial ha_sm α β γ δ x ξ]
  have hord : multiindexOrder (α + γ) + multiindexOrder (β + δ) ≤
      J + multiindexOrder γ + multiindexOrder δ := by
    rw [multiindexOrder_add, multiindexOrder_add]; omega
  have h := ha (α + γ) (β + δ) hord x ξ
  have hcast : (multiindexOrder (β + δ) : ℝ) = (multiindexOrder β : ℝ) + (multiindexOrder δ : ℝ) := by
    rw [multiindexOrder_add]; push_cast; ring
  rw [hcast] at h
  simpa only [sub_sub, add_comm (multiindexOrder δ : ℝ)] using h

theorem HasFiniteGlobalSymbolBound.zero (m : ℝ) (J : ℕ) :
    HasFiniteGlobalSymbolBound (d := d) m J 0 (fun _ _ => (0 : ℂ)) := by
  intro α β _ x ξ
  have h0 : Symbol.mixedPartial α β (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) x ξ = 0 := by
    rw [Symbol.mixedPartial]
    have hf0 : (fun _ : EuclideanSpace ℝ (Fin d) =>
        multiindexPartial β (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) ξ) = fun _ => 0 := by
      funext _; exact congrFun (multiindexPartial_zero_function β) ξ
    rw [hf0]; exact congrFun (multiindexPartial_zero_function α) x
  rw [h0, norm_zero, zero_mul]

theorem HasFiniteGlobalSymbolBound.add {m : ℝ} {J : ℕ} {B₁ B₂ : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_sm : ContDiff ℝ ∞ (Function.uncurry a)) (hb_sm : ContDiff ℝ ∞ (Function.uncurry b))
    (ha : HasFiniteGlobalSymbolBound m J B₁ a) (hb : HasFiniteGlobalSymbolBound m J B₂ b) :
    HasFiniteGlobalSymbolBound m J (B₁ + B₂) (fun x ξ => a x ξ + b x ξ) := by
  intro α β hle x ξ
  have hfun : Symbol.mixedPartial α β (fun y η => a y η + b y η) x ξ =
      Symbol.mixedPartial α β a x ξ + Symbol.mixedPartial α β b x ξ := by
    unfold Symbol.mixedPartial
    have h1 : (fun y => multiindexPartial β (fun η => a y η + b y η) ξ) =
        fun y => multiindexPartial β (a y) ξ + multiindexPartial β (b y) ξ := by
      funext y
      exact congrFun (multiindexPartial_add_functions β
        (ha_sm.comp (contDiff_const.prodMk contDiff_id))
        (hb_sm.comp (contDiff_const.prodMk contDiff_id))) ξ
    rw [h1]
    have hsm_a : ContDiff ℝ ∞ (fun y => multiindexPartial β (a y) ξ) :=
      (contDiff_multiindexPartial_snd β ha_sm).comp (contDiff_id.prodMk (contDiff_const (c := ξ)))
    have hsm_b : ContDiff ℝ ∞ (fun y => multiindexPartial β (b y) ξ) :=
      (contDiff_multiindexPartial_snd β hb_sm).comp (contDiff_id.prodMk (contDiff_const (c := ξ)))
    exact congrFun (multiindexPartial_add_functions α hsm_a hsm_b) x
  rw [hfun, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha α β hle x ξ) (hb α β hle x ξ))

theorem HasFiniteGlobalSymbolBound.smul {m : ℝ} {J : ℕ} {B : ℝ} (c : ℂ)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_sm : ContDiff ℝ ∞ (Function.uncurry a))
    (ha : HasFiniteGlobalSymbolBound m J B a) :
    HasFiniteGlobalSymbolBound m J (‖c‖ * B) (fun x ξ => c * a x ξ) := by
  intro α β hle x ξ
  rw [mixedPartial_smul c ha_sm α β x ξ, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha α β hle x ξ) (norm_nonneg c)

theorem HasFiniteGlobalSymbolBound.neg {m : ℝ} {J : ℕ} {B : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_sm : ContDiff ℝ ∞ (Function.uncurry a))
    (ha : HasFiniteGlobalSymbolBound m J B a) :
    HasFiniteGlobalSymbolBound m J B (fun x ξ => -a x ξ) := by
  have h := ha.smul (-1 : ℂ) ha_sm
  have heq : (fun x ξ => (-1 : ℂ) * a x ξ) = fun x ξ => -a x ξ := by funext x ξ; ring
  rw [heq, norm_neg, norm_one, one_mul] at h
  exact h

theorem HasFiniteGlobalSymbolBound.sub {m : ℝ} {J : ℕ} {B₁ B₂ : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_sm : ContDiff ℝ ∞ (Function.uncurry a)) (hb_sm : ContDiff ℝ ∞ (Function.uncurry b))
    (ha : HasFiniteGlobalSymbolBound m J B₁ a) (hb : HasFiniteGlobalSymbolBound m J B₂ b) :
    HasFiniteGlobalSymbolBound m J (B₁ + B₂) (fun x ξ => a x ξ - b x ξ) := by
  have hneg_sm : ContDiff ℝ ∞ (Function.uncurry fun x ξ => -b x ξ) := hb_sm.neg
  have h := ha.add ha_sm hneg_sm (hb.neg hb_sm)
  have heq : (fun x ξ => a x ξ + -b x ξ) = fun x ξ => a x ξ - b x ξ := by funext x ξ; ring
  rwa [heq] at h

theorem HasFiniteGlobalSymbolBound.finset_sum {ι : Type*} (s : Finset ι) {m : ℝ} {J : ℕ}
    (B : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hsm : ∀ i ∈ s, ContDiff ℝ ∞ (Function.uncurry (f i)))
    (hbd : ∀ i ∈ s, HasFiniteGlobalSymbolBound m J (B i) (f i)) :
    HasFiniteGlobalSymbolBound m J (∑ i ∈ s, B i) (fun x ξ => ∑ i ∈ s, f i x ξ) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact HasFiniteGlobalSymbolBound.zero m J
  | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      have hsm_i := hsm i (Finset.mem_insert_self i t)
      have hsm_t : ContDiff ℝ ∞ (Function.uncurry fun x ξ => ∑ j ∈ t, f j x ξ) := by
        have h : Function.uncurry (fun x ξ => ∑ j ∈ t, f j x ξ) =
            fun p => ∑ j ∈ t, Function.uncurry (f j) p := rfl
        rw [h]
        exact ContDiff.sum fun j hj => hsm j (Finset.mem_insert_of_mem hj)
      exact (hbd i (Finset.mem_insert_self i t)).add hsm_i hsm_t
        (ih (fun j hj => hsm j (Finset.mem_insert_of_mem hj))
          (fun j hj => hbd j (Finset.mem_insert_of_mem hj)))

/-- Uniform product constant `C_mul(d, J)` depending ONLY on `d` and `J`:
if `a` has order-`m` bound `B₁` and `b` has order-`n` bound `B₂` up to derivative order `J`,
then `a * b` has order-`(m + n)` bound `C_mul * B₁ * B₂` up to derivative order `J`. -/
theorem exists_mul_finite_bound_const (d J : ℕ) :
    ∃ C_mul ≥ 0, ∀ {m n B₁ B₂ : ℝ} (_hB₁ : 0 ≤ B₁) (_hB₂ : 0 ≤ B₂)
      {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
      ContDiff ℝ ∞ (Function.uncurry a) → ContDiff ℝ ∞ (Function.uncurry b) →
      HasFiniteGlobalSymbolBound m J B₁ a → HasFiniteGlobalSymbolBound n J B₂ b →
      HasFiniteGlobalSymbolBound (m + n) J (C_mul * B₁ * B₂) (fun x ξ => a x ξ * b x ξ) := by
  let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    (taylorIndexSet d (J + 1)) ×ˢ (taylorIndexSet d (J + 1))
  let C_mul : ℝ := S.sup' (by
    refine ⟨(0, 0), Finset.mem_product.mpr ⟨?_, ?_⟩⟩ <;>
      exact (mem_taylorIndexSet (J + 1) 0).mpr (by simp [multiindexOrder]))
    (fun pq => ((multiindexLeibnizTerms pq.2).length * (multiindexLeibnizTerms pq.1).length : ℝ))
  have hC0 : 0 ≤ C_mul := by
    have h0 := Finset.le_sup'
      (f := fun pq : (Fin d → ℕ) × (Fin d → ℕ) =>
        ((multiindexLeibnizTerms pq.2).length * (multiindexLeibnizTerms pq.1).length : ℝ))
      (show ((0 : Fin d → ℕ), (0 : Fin d → ℕ)) ∈ S from
        Finset.mem_product.mpr ⟨(mem_taylorIndexSet (J + 1) 0).mpr (by simp [multiindexOrder]),
          (mem_taylorIndexSet (J + 1) 0).mpr (by simp [multiindexOrder])⟩)
    exact le_trans (by positivity) h0
  refine ⟨C_mul, hC0, fun {m n B₁ B₂} hB₁ hB₂ {a b} ha_sm hb_sm ha hb α β hle x ξ => ?_⟩
  rw [mixedPartial_mul_of_contDiff ha_sm hb_sm α β x ξ]
  have hmemS : (α, β) ∈ S := Finset.mem_product.mpr
    ⟨(mem_taylorIndexSet (J + 1) α).mpr (by omega),
     (mem_taylorIndexSet (J + 1) β).mpr (by omega)⟩
  have hlen_le : ((multiindexLeibnizTerms β).length * (multiindexLeibnizTerms α).length : ℝ) ≤ C_mul :=
    Finset.le_sup' (f := fun pq : (Fin d → ℕ) × (Fin d → ℕ) =>
      ((multiindexLeibnizTerms pq.2).length * (multiindexLeibnizTerms pq.1).length : ℝ)) hmemS
  have houter := norm_list_sum_le_mul (multiindexLeibnizTerms β)
    (fun q => ((multiindexLeibnizTerms α).map fun p =>
      mixedPartial p.1 q.1 a x ξ * mixedPartial p.2 q.2 b x ξ).sum)
    (fun _ => ((multiindexLeibnizTerms α).length : ℝ) * (B₁ * B₂))
    (weight (m + n - (multiindexOrder β : ℝ)) ξ) (fun q hq => by
      have hq_sum : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
        unfold multiindexOrder; rw [← Finset.sum_add_distrib]
        exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add β q hq)
      have hinner := norm_list_sum_le_mul (multiindexLeibnizTerms α)
        (fun p => mixedPartial p.1 q.1 a x ξ * mixedPartial p.2 q.2 b x ξ)
        (fun _ => B₁ * B₂)
        (weight (m + n - (multiindexOrder β : ℝ)) ξ) (fun p hp => by
          have hp_sum : multiindexOrder p.1 + multiindexOrder p.2 = multiindexOrder α := by
            unfold multiindexOrder; rw [← Finset.sum_add_distrib]
            exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add α p hp)
          rw [norm_mul]
          have h1 := ha p.1 q.1 (by omega) x ξ
          have h2 := hb p.2 q.2 (by omega) x ξ
          have hq_cast : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) =
              (multiindexOrder β : ℝ) := by exact_mod_cast hq_sum
          calc
            ‖mixedPartial p.1 q.1 a x ξ‖ * ‖mixedPartial p.2 q.2 b x ξ‖
                ≤ (B₁ * weight (m - (multiindexOrder q.1 : ℝ)) ξ) *
                    (B₂ * weight (n - (multiindexOrder q.2 : ℝ)) ξ) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hB₁ (weight_nonneg _ _))
            _ = (B₁ * B₂) * (weight (m - (multiindexOrder q.1 : ℝ)) ξ *
                  weight (n - (multiindexOrder q.2 : ℝ)) ξ) := by ring
            _ = (B₁ * B₂) * weight (m + n - (multiindexOrder β : ℝ)) ξ := by
                  rw [← weight_add]; congr 2; linarith)
      simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using hinner)
  refine houter.trans ?_
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
  have hnn : 0 ≤ B₁ * B₂ * weight (m + n - (multiindexOrder β : ℝ)) ξ :=
    mul_nonneg (mul_nonneg hB₁ hB₂) (weight_nonneg _ _)
  calc
    (multiindexLeibnizTerms β).length * ((multiindexLeibnizTerms α).length * (B₁ * B₂)) *
        weight (m + n - (multiindexOrder β : ℝ)) ξ
        = ((multiindexLeibnizTerms β).length * (multiindexLeibnizTerms α).length : ℝ) *
            (B₁ * B₂ * weight (m + n - (multiindexOrder β : ℝ)) ξ) := by ring
    _ ≤ C_mul * (B₁ * B₂ * weight (m + n - (multiindexOrder β : ℝ)) ξ) :=
          mul_le_mul_of_nonneg_right hlen_le hnn
    _ = C_mul * B₁ * B₂ * weight (m + n - (multiindexOrder β : ℝ)) ξ := by ring

/-! ### Part 2: Cutoff localization, uniform reciprocal, and finite parametrix bounds -/

/-- Uniform finite-seminorm bound for spatial cutoff localization `cutoffSymbol ρ a`:
the multiplier `C_ρ ≥ 0` depends ONLY on `ρ` and `J`, NOT on `m` or `a`! -/
theorem exists_cutoffSymbol_finite_bound {X : Opens (EuclideanSpace ℝ (Fin d))}
    (ρ : 𝓓(X, ℂ)) (J : ℕ) :
    ∃ C_ρ ≥ 0, ∀ {m B : ℝ}, 0 ≤ B →
      ∀ {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsLocalClassicalSymbol X m a →
        HasFiniteSymbolBoundOn m (tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ)) J B a →
        HasFiniteGlobalSymbolBound m J (C_ρ * B) (cutoffSymbol ρ a) := by
  have hρ_bd : ∀ γ : Fin d → ℕ, ∃ M ≥ 0,
      ∀ x, ‖multiindexPartial γ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ M := by
    intro γ
    obtain ⟨M, hM⟩ := ρ.hasCompactSupport.exists_bound_of_continuousOn
      (contDiff_multiindexPartial γ ρ.contDiff).continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ)
    · exact (hM x hx).trans (le_max_left _ _)
    · have hz : multiindexPartial γ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm =>
          hx (tsupport_multiindexPartial_subset γ (ρ : EuclideanSpace ℝ (Fin d) → ℂ) hm)
      rw [hz, norm_zero]; exact le_max_right _ _
  choose Mρ hMρ0 hMρ using hρ_bd
  let Sα := taylorIndexSet d (J + 1)
  let C_ρ : ℝ := Sα.sup' ⟨0, (mem_taylorIndexSet (J + 1) 0).mpr (by simp [multiindexOrder])⟩
    (fun α => ((multiindexLeibnizTerms α).map fun p => Mρ p.1).sum)
  have hCρ0 : 0 ≤ C_ρ := by
    have h0 := Finset.le_sup' (f := fun α : Fin d → ℕ => ((multiindexLeibnizTerms α).map fun p => Mρ p.1).sum)
      (show (0 : Fin d → ℕ) ∈ Sα from (mem_taylorIndexSet (J + 1) 0).mpr (by simp [multiindexOrder]))
    exact le_trans (List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, _, rfl⟩; exact hMρ0 p.1) h0
  refine ⟨C_ρ, hCρ0, fun {m B} hB {a} ha ha_bd α β hle x ξ => ?_⟩
  let K := tsupport (ρ : EuclideanSpace ℝ (Fin d) → ℂ)
  by_cases hx : x ∈ K
  · have hxX : x ∈ X := ρ.tsupport_subset hx
    obtain ⟨η, _, W, hW_open, hKW, _, hη1⟩ := exists_cutoff_eq_one_on_compact ρ.hasCompactSupport ρ.tsupport_subset
    have hcl_η := isClassicalSymbol_cutoffSymbol ha η
    let g_η : EuclideanSpace ℝ (Fin d) → ℂ := fun y => multiindexPartial β (cutoffSymbol η a y) ξ
    have hg_η_sm : ContDiff ℝ ∞ g_η := (hcl_η.multiindexPartial_frequency β).contDiff_spatial ξ
    have hloc : (fun y => multiindexPartial β (cutoffSymbol ρ a y) ξ) =ᶠ[𝓝 x]
        fun y => ρ y * g_η y := by
      refine Filter.eventually_of_mem ((hW_open.inter X.isOpen).mem_nhds ⟨hKW hx, hxX⟩) fun y hy => ?_
      dsimp only [g_η]
      rw [multiindexPartial_frequency_cutoffSymbol ha ρ β y ξ,
        cutoffSymbol_eq_mul_of_mem ρ _ hy.2,
        multiindexPartial_frequency_cutoffSymbol ha η β y ξ,
        cutoffSymbol_eq_mul_of_mem η _ hy.2, hη1 y hy.1, one_mul]
    have hg_deriv : ∀ γ : Fin d → ℕ, multiindexPartial γ g_η x = mixedPartial γ β a x ξ := by
      intro γ
      have hloc' : g_η =ᶠ[𝓝 x] fun y => multiindexPartial β (a y) ξ := by
        refine Filter.eventually_of_mem ((hW_open.inter X.isOpen).mem_nhds ⟨hKW hx, hxX⟩) fun y hy => ?_
        dsimp only [g_η]
        rw [multiindexPartial_frequency_cutoffSymbol ha η β y ξ,
          cutoffSymbol_eq_mul_of_mem η _ hy.2, hη1 y hy.1, one_mul]
      exact multiindexPartial_eq_of_eventuallyEq hloc' γ
    rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
    have hbi := congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) α ρ.contDiff hg_η_sm) x
    change multiindexPartial α (fun y => ContinuousLinearMap.mul ℝ ℂ (ρ y) (g_η y)) x = _ at hbi
    change ‖multiindexPartial α (fun y => ContinuousLinearMap.mul ℝ ℂ (ρ y) (g_η y)) x‖ ≤ _
    rw [hbi]
    have hsum_le := norm_list_sum_le_mul (multiindexLeibnizTerms α)
      (fun p => ContinuousLinearMap.mul ℝ ℂ (multiindexPartial p.1 (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x)
        (multiindexPartial p.2 g_η x))
      (fun p => Mρ p.1 * B) (weight (m - (multiindexOrder β : ℝ)) ξ) (fun p hp => by
        have hp_sum : multiindexOrder p.1 + multiindexOrder p.2 = multiindexOrder α := by
          unfold multiindexOrder; rw [← Finset.sum_add_distrib]
          exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add α p hp)
        change ‖multiindexPartial p.1 (ρ : EuclideanSpace ℝ (Fin d) → ℂ) x * multiindexPartial p.2 g_η x‖ ≤ _
        rw [norm_mul, hg_deriv p.2, mul_assoc]
        exact mul_le_mul (hMρ p.1 x) (ha_bd p.2 β (by omega) x hx ξ) (norm_nonneg _) (hMρ0 p.1))
    refine hsum_le.trans ?_
    have hmap_mul : ((multiindexLeibnizTerms α).map fun p => Mρ p.1 * B).sum =
        ((multiindexLeibnizTerms α).map fun p => Mρ p.1).sum * B := by
      clear hsum_le hbi hloc hg_deriv
      induction multiindexLeibnizTerms α with
      | nil => simp
      | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
    rw [hmap_mul]
    have hα_le : ((multiindexLeibnizTerms α).map fun p => Mρ p.1).sum ≤ C_ρ :=
      Finset.le_sup' (f := fun γ : Fin d → ℕ => ((multiindexLeibnizTerms γ).map fun p => Mρ p.1).sum)
        (show α ∈ Sα from (mem_taylorIndexSet (J + 1) α).mpr (by omega))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le hB) (weight_nonneg _ _)
  · have hzero : mixedPartial α β (cutoffSymbol ρ a) x ξ = 0 := by
      have hloc : (fun y => multiindexPartial β (cutoffSymbol ρ a y) ξ) =ᶠ[𝓝 x] fun _ => 0 := by
        refine Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy => ?_
        dsimp only
        rw [multiindexPartial_frequency_cutoffSymbol ha ρ β y ξ,
          cutoffSymbol_eq_zero_of_notMem_tsupport ρ _ hy]
      rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
      exact congrFun (multiindexPartial_zero_function α) x
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg hCρ0 hB) (weight_nonneg _ _)

/-- **Uniform finite-seminorm bound for the reciprocal `a⁻¹` on an elliptic region**. -/
theorem exists_mixedPartial_inv_bound_uniform {m c : ℝ} (hc : 0 < c)
    {W S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hSW : S ⊆ W) (J : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C_inv ≥ 0, ∀ {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
      ContDiffOn ℝ ∞ (Function.uncurry a) W →
      HasFiniteGlobalSymbolBound m J B a →
      (∀ p ∈ W, c * weight m p.2 ≤ ‖a p.1 p.2‖) →
      ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
        ∀ p ∈ S, ‖mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖ ≤
          C_inv * weight (-m - (multiindexOrder β : ℝ)) p.2 := by
  have hmain : ∀ n : ℕ, n ≤ J → ∃ C_n ≥ 0,
      ∀ {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        ContDiffOn ℝ ∞ (Function.uncurry a) W →
        HasFiniteGlobalSymbolBound m J B a →
        (∀ p ∈ W, c * weight m p.2 ≤ ‖a p.1 p.2‖) →
        ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ n →
          ∀ p ∈ S, ‖mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖ ≤
            C_n * weight (-m - (multiindexOrder β : ℝ)) p.2 := by
    intro n
    induction n with
    | zero =>
        intro _
        refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun {a} _ _ ha_ell α β hle p hp => ?_⟩
        have hα0 : α = 0 := by
          ext j
          have h := Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
          change α j ≤ multiindexOrder α at h; show α j = 0; omega
        have hβ0 : β = 0 := by
          ext j
          have h := Finset.single_le_sum (fun i _ => Nat.zero_le (β i)) (Finset.mem_univ j)
          change β j ≤ multiindexOrder β at h; show β j = 0; omega
        subst hα0; subst hβ0
        simp only [mixedPartial, Pi.zero_def, multiindexPartial_zero, multiindexOrder_zero,
          Nat.cast_zero, sub_zero, norm_inv]
        have hpos : 0 < c * weight m p.2 := mul_pos hc (weight_pos m p.2)
        calc
          ‖a p.1 p.2‖⁻¹ ≤ (c * weight m p.2)⁻¹ := inv_anti₀ hpos (ha_ell p (hSW hp))
          _ = c⁻¹ * weight (-m) p.2 := by rw [mul_inv, weight_neg]
    | succ n ih =>
        intro hnJ
        obtain ⟨C_n, hCn0, hCn⟩ := ih (Nat.le_of_succ_le hnJ)
        let f_len : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun pq =>
          (((multiindexLeibnizTerms pq.2).flatMap fun q =>
            (multiindexLeibnizTerms pq.1).map fun p_i => (p_i, q)).length : ℝ)
        let Sidx := (taylorIndexSet d (n + 2)) ×ˢ (taylorIndexSet d (n + 2))
        let Lmax : ℝ := ∑ pq ∈ Sidx, f_len pq
        have hLmax0 : 0 ≤ Lmax := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        let C_next : ℝ := max C_n (c⁻¹ * (Lmax * (B * C_n)))
        have hCnext0 : 0 ≤ C_next := le_trans hCn0 (le_max_left _ _)
        refine ⟨C_next, hCnext0, fun {a} ha_sm ha_bd ha_ell α β hle p hp => ?_⟩
        by_cases hlt : multiindexOrder α + multiindexOrder β ≤ n
        · exact (hCn ha_sm ha_bd ha_ell α β hlt p hp).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_nonneg _ _))
        · have heq : multiindexOrder α + multiindexOrder β = n + 1 := by omega
          have ha_nz : ∀ q ∈ W, a q.1 q.2 ≠ 0 := fun q hq =>
            norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc (weight_pos m q.2)) (ha_ell q hq))
          have hne_ord : multiindexOrder α + multiindexOrder β ≠ 0 := by rw [heq]; exact Nat.succ_ne_zero n
          have hsolve := mixedPartial_inv_eq_neg_inv_mul_sum hW ha_sm ha_nz hne_ord (hSW hp)
          let pairs := ((multiindexLeibnizTerms β).flatMap fun q =>
            (multiindexLeibnizTerms α).map fun p_i => (p_i, q)).filter
              (fun pq => ¬ (pq.1.1 = 0 ∧ pq.2.1 = 0))
          have hsum_le := norm_list_sum_le_mul pairs
            (fun pq => mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
              mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2)
            (fun _ => B * C_n) (weight (-(multiindexOrder β : ℝ)) p.2) (fun pq hpq => by
              rcases List.mem_filter.mp hpq with ⟨hmem, hne⟩
              rcases List.mem_flatMap.mp hmem with ⟨q, hq, hmem'⟩
              rcases List.mem_map.mp hmem' with ⟨p_idx, hp_idx, rfl⟩
              have hp_sum : multiindexOrder p_idx.1 + multiindexOrder p_idx.2 = multiindexOrder α := by
                unfold multiindexOrder; rw [← Finset.sum_add_distrib]
                exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add α p_idx hp_idx)
              have hq_sum : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
                unfold multiindexOrder; rw [← Finset.sum_add_distrib]
                exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add β q hq)
              have hpos_left : 0 < multiindexOrder p_idx.1 + multiindexOrder q.1 := by
                by_contra h0; push_neg at h0
                have hp1 : p_idx.1 = 0 := by
                  ext j
                  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (p_idx.1 i)) (Finset.mem_univ j)
                  change p_idx.1 j ≤ multiindexOrder p_idx.1 at h; show p_idx.1 j = 0; omega
                have hq1 : q.1 = 0 := by
                  ext j
                  have h := Finset.single_le_sum (fun i _ => Nat.zero_le (q.1 i)) (Finset.mem_univ j)
                  change q.1 j ≤ multiindexOrder q.1 at h; show q.1 j = 0; omega
                exact (of_decide_eq_true hne) ⟨hp1, hq1⟩
              rw [norm_mul]
              have h1 := ha_bd p_idx.1 q.1 (by omega) p.1 p.2
              have h2 := hCn ha_sm ha_bd ha_ell p_idx.2 q.2 (by omega) p hp
              have hq_cast : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) =
                  (multiindexOrder β : ℝ) := by exact_mod_cast hq_sum
              calc
                ‖mixedPartial p_idx.1 q.1 a p.1 p.2‖ *
                    ‖mixedPartial p_idx.2 q.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖
                    ≤ (B * weight (m - (multiindexOrder q.1 : ℝ)) p.2) *
                        (C_n * weight (-m - (multiindexOrder q.2 : ℝ)) p.2) :=
                      mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hB (weight_nonneg _ _))
                _ = (B * C_n) * (weight (m - (multiindexOrder q.1 : ℝ)) p.2 *
                      weight (-m - (multiindexOrder q.2 : ℝ)) p.2) := by ring
                _ = (B * C_n) * weight (-(multiindexOrder β : ℝ)) p.2 := by
                      rw [← weight_add]; congr 2; linarith)
          simp only [List.map_const', List.sum_replicate, nsmul_eq_mul] at hsum_le
          have hplen : (pairs.length : ℝ) ≤ Lmax := by
            have h1 : pairs.length ≤ ((multiindexLeibnizTerms β).flatMap fun q =>
                (multiindexLeibnizTerms α).map fun p_i => (p_i, q)).length :=
              List.length_filter_le _ _
            have hmem_αβ : (α, β) ∈ Sidx :=
              Finset.mem_product.mpr ⟨(mem_taylorIndexSet (n + 2) α).mpr (by omega),
                (mem_taylorIndexSet (n + 2) β).mpr (by omega)⟩
            have h2 : f_len (α, β) ≤ Lmax :=
              Finset.single_le_sum (f := f_len) (fun _ _ => Nat.cast_nonneg _) hmem_αβ
            exact le_trans (Nat.cast_le.mpr h1) h2
          have hinv_le : ‖a p.1 p.2‖⁻¹ ≤ c⁻¹ * weight (-m) p.2 := by
            have hpos : 0 < c * weight m p.2 := mul_pos hc (weight_pos m p.2)
            calc
              ‖a p.1 p.2‖⁻¹ ≤ (c * weight m p.2)⁻¹ := inv_anti₀ hpos (ha_ell p (hSW hp))
              _ = c⁻¹ * weight (-m) p.2 := by rw [mul_inv, weight_neg]
          rw [hsolve, norm_mul, norm_neg, norm_inv]
          have hstep1 : ‖a p.1 p.2‖⁻¹ * ‖(pairs.map fun pq =>
                mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
                mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2).sum‖ ≤
              (c⁻¹ * weight (-m) p.2) *
                (((pairs.length : ℝ) * (B * C_n)) * weight (-(multiindexOrder β : ℝ)) p.2) :=
            mul_le_mul hinv_le hsum_le (norm_nonneg _)
              (mul_nonneg (inv_nonneg.mpr hc.le) (weight_nonneg _ _))
          have hstep2 : (c⁻¹ * weight (-m) p.2) *
                (((pairs.length : ℝ) * (B * C_n)) * weight (-(multiindexOrder β : ℝ)) p.2) ≤
              (c⁻¹ * weight (-m) p.2) *
                ((Lmax * (B * C_n)) * weight (-(multiindexOrder β : ℝ)) p.2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hplen (mul_nonneg hB hCn0)) (weight_nonneg _ _))
              (mul_nonneg (inv_nonneg.mpr hc.le) (weight_nonneg _ _))
          have hstep3 : (c⁻¹ * weight (-m) p.2) *
                ((Lmax * (B * C_n)) * weight (-(multiindexOrder β : ℝ)) p.2) =
              (c⁻¹ * (Lmax * (B * C_n))) * weight (-m - (multiindexOrder β : ℝ)) p.2 := by
            rw [show (c⁻¹ * weight (-m) p.2) *
                  ((Lmax * (B * C_n)) * weight (-(multiindexOrder β : ℝ)) p.2) =
                (c⁻¹ * (Lmax * (B * C_n))) * (weight (-m) p.2 * weight (-(multiindexOrder β : ℝ)) p.2) by ring,
              ← weight_add, sub_eq_add_neg]
          exact (hstep1.trans (hstep2.trans_eq hstep3)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg _ _))
  exact hmain J le_rfl

/-- Uniform finite-seminorm bound for the cutoff reciprocal `b₀ = ψ_cut * a_loc⁻¹`. -/
theorem exists_cutoff_inv_finite_bound {m c : ℝ} (hc : 0 < c)
    {ψ_cut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hψ : IsClassicalSymbol 0 ψ_cut)
    {W S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hS_closed : IsClosed S) (hSW : S ⊆ W)
    (hψ_zero : ∀ p ∉ S, ψ_cut p.1 p.2 = 0) (J : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C₀ ≥ 0, ∀ {a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
      IsClassicalSymbol m a_loc →
      HasFiniteGlobalSymbolBound m J B a_loc →
      (∀ p ∈ W, c * weight m p.2 ≤ ‖a_loc p.1 p.2‖) →
      HasFiniteGlobalSymbolBound (-m) J C₀ (fun x ξ => ψ_cut x ξ * (a_loc x ξ)⁻¹) := by
  obtain ⟨C_inv, hCinv0, hCinv⟩ := exists_mixedPartial_inv_bound_uniform hc hW hSW J hB
  choose Cψ hCψ0 hCψ using hψ.2
  let f_c0 : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun pq =>
    ((multiindexLeibnizTerms pq.2).map fun q =>
      ((multiindexLeibnizTerms pq.1).map fun p_i => Cψ p_i.1 q.1 * C_inv).sum).sum
  let Sidx := (taylorIndexSet d (J + 1)) ×ˢ (taylorIndexSet d (J + 1))
  let C₀ : ℝ := ∑ pq ∈ Sidx, f_c0 pq
  have hfc0_nn : ∀ pq : (Fin d → ℕ) × (Fin d → ℕ), 0 ≤ f_c0 pq := fun pq =>
    List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      exact List.sum_nonneg fun z hz => by
        rcases List.mem_map.mp hz with ⟨p_i, _, rfl⟩
        exact mul_nonneg (hCψ0 p_i.1 q.1) hCinv0
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun pq _ => hfc0_nn pq
  refine ⟨C₀, hC₀0, fun {a_loc} ha_cl ha_bd ha_ell α β hle x ξ => ?_⟩
  by_cases hp : (x, ξ) ∈ S
  · have ha_nz : ∀ p ∈ W, a_loc p.1 p.2 ≠ 0 := fun p hpW =>
      norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc (weight_pos m p.2)) (ha_ell p hpW))
    have hinv_smW : ContDiffOn ℝ ∞ (Function.uncurry fun y η => (a_loc y η)⁻¹) W :=
      ha_cl.1.contDiffOn.inv ha_nz
    rw [mixedPartial_mul_on hW hψ.1.contDiffOn hinv_smW (hSW hp) α β]
    have hbd := norm_list_sum_le_mul (multiindexLeibnizTerms β)
      (fun q => ((multiindexLeibnizTerms α).map fun p_i =>
        mixedPartial p_i.1 q.1 ψ_cut x ξ *
          mixedPartial p_i.2 q.2 (fun y η => (a_loc y η)⁻¹) x ξ).sum)
      (fun q => ((multiindexLeibnizTerms α).map fun p_i => Cψ p_i.1 q.1 * C_inv).sum)
      (weight (-m - (multiindexOrder β : ℝ)) ξ) (fun q hq => by
        have hq_sum : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
          unfold multiindexOrder; rw [← Finset.sum_add_distrib]
          exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add β q hq)
        exact norm_list_sum_le_mul (multiindexLeibnizTerms α)
          (fun p_i => mixedPartial p_i.1 q.1 ψ_cut x ξ *
            mixedPartial p_i.2 q.2 (fun y η => (a_loc y η)⁻¹) x ξ)
          (fun p_i => Cψ p_i.1 q.1 * C_inv)
          (weight (-m - (multiindexOrder β : ℝ)) ξ) (fun p_i hp_i => by
            have hp_sum : multiindexOrder p_i.1 + multiindexOrder p_i.2 = multiindexOrder α := by
              unfold multiindexOrder; rw [← Finset.sum_add_distrib]
              exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add α p_i hp_i)
            rw [norm_mul]
            have hq_cast : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) =
                (multiindexOrder β : ℝ) := by exact_mod_cast hq_sum
            calc
              ‖mixedPartial p_i.1 q.1 ψ_cut x ξ‖ *
                  ‖mixedPartial p_i.2 q.2 (fun y η => (a_loc y η)⁻¹) x ξ‖
                  ≤ (Cψ p_i.1 q.1 * weight (0 - (multiindexOrder q.1 : ℝ)) ξ) *
                      (C_inv * weight (-m - (multiindexOrder q.2 : ℝ)) ξ) :=
                    mul_le_mul (hCψ p_i.1 q.1 x ξ)
                      (hCinv ha_cl.1.contDiffOn ha_bd ha_ell p_i.2 q.2 (by omega) (x, ξ) hp)
                      (norm_nonneg _) (mul_nonneg (hCψ0 p_i.1 q.1) (weight_nonneg _ _))
              _ = (Cψ p_i.1 q.1 * C_inv) *
                    (weight (0 - (multiindexOrder q.1 : ℝ)) ξ *
                      weight (-m - (multiindexOrder q.2 : ℝ)) ξ) := by ring
              _ = (Cψ p_i.1 q.1 * C_inv) * weight (-m - (multiindexOrder β : ℝ)) ξ := by
                    rw [← weight_add]; congr 2; linarith))
    refine hbd.trans ?_
    have hmem_αβ : (α, β) ∈ Sidx :=
      Finset.mem_product.mpr ⟨(mem_taylorIndexSet (J + 1) α).mpr (by omega),
        (mem_taylorIndexSet (J + 1) β).mpr (by omega)⟩
    have hleC : f_c0 (α, β) ≤ C₀ :=
      Finset.single_le_sum (f := f_c0) (fun pq _ => hfc0_nn pq) hmem_αβ
    exact mul_le_mul_of_nonneg_right hleC (weight_nonneg _ _)
  · have hev : Function.uncurry (fun y η => ψ_cut y η * (a_loc y η)⁻¹) =ᶠ[𝓝 (x, ξ)]
        Function.uncurry (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) :=
      Filter.eventually_of_mem (hS_closed.isOpen_compl.mem_nhds hp) fun z hz => by
        dsimp only [Function.uncurry]; rw [hψ_zero z hz, zero_mul]
    rw [mixedPartial_eq_of_eventuallyEq hev α β]
    have h0 : mixedPartial α β (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) x ξ = 0 := by
      rw [mixedPartial]
      have hf0 : (fun _ : EuclideanSpace ℝ (Fin d) =>
          multiindexPartial β (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) ξ) = fun _ => 0 := by
        funext _; exact congrFun (multiindexPartial_zero_function β) ξ
      rw [hf0]; exact congrFun (multiindexPartial_zero_function α) x
    rw [h0, norm_zero]
    exact mul_nonneg hC₀0 (weight_nonneg _ _)

/-- Helper: smoothness of `parametrixTerm b₀ a_loc j` without needing compact support. -/
private theorem contDiff_parametrixTerm {m : ℝ}
    {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb₀ : IsClassicalSymbol (-m) b₀) (ha_loc : IsClassicalSymbol m a_loc) (j : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (parametrixTerm b₀ a_loc j)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
      cases j with
      | zero =>
          simpa only [parametrixTerm_zero] using hb₀.1
      | succ j =>
          have heq : Function.uncurry (parametrixTerm b₀ a_loc (j + 1)) =
              fun p => -Function.uncurry b₀ p *
                ∑ k : Fin (j + 1), ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val),
                  (taylorFactorialCoefficient α *
                    (Function.uncurry (mixedPartial 0 α (parametrixTerm b₀ a_loc k.val)) p *
                      ((-Complex.I) ^ multiindexOrder α *
                        Function.uncurry (mixedPartial α 0 a_loc) p))) := by
            funext ⟨x, ξ⟩
            simp only [Function.uncurry, parametrixTerm_succ, Symbol.normalizedSpatialPartial,
              mixedPartial, Pi.zero_def, multiindexPartial_zero]
          rw [heq]
          refine hb₀.1.neg.mul (ContDiff.sum fun k _ => ContDiff.sum fun α _ => ?_)
          have hsm_k : ContDiff ℝ ∞ (Function.uncurry (parametrixTerm b₀ a_loc k.val)) :=
            ih k.val k.isLt
          have h1 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) hsm_k.contDiffOn 0 α
          have h2 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha_loc.1.contDiffOn α 0
          rw [Set.univ_prod_univ, contDiffOn_univ] at h1 h2
          exact contDiff_const.mul (h1.mul (contDiff_const.mul h2))

/-- Helper: one inductive step of `exists_parametrixTerm_finite_bound`. -/
private theorem exists_parametrixTerm_finite_bound_step (d : ℕ) (m : ℝ) (j J : ℕ)
    {B₀ B_a : ℝ} (hB₀ : 0 ≤ B₀) (hBa : 0 ≤ B_a)
    (ih : ∀ m_1 < j + 1, ∀ (J' : ℕ),
      ∃ C ≥ 0, ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
        HasFiniteGlobalSymbolBound (-m) (J' + m_1) B₀ b₀ →
        HasFiniteGlobalSymbolBound m (J' + m_1) B_a a_loc →
        HasFiniteGlobalSymbolBound (-m - (m_1 : ℝ)) J' C (parametrixTerm b₀ a_loc m_1)) :
    ∃ C ≥ 0, ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
      IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
      HasFiniteGlobalSymbolBound (-m) (J + (j + 1)) B₀ b₀ →
      HasFiniteGlobalSymbolBound m (J + (j + 1)) B_a a_loc →
      HasFiniteGlobalSymbolBound (-m - ((j + 1 : ℕ) : ℝ)) J C (parametrixTerm b₀ a_loc (j + 1)) := by
  obtain ⟨C_mul, hCmul0, hCmul⟩ := exists_mul_finite_bound_const d J
  have hterm : ∀ (k : Fin (j + 1)) (γ : Fin d → ℕ),
      multiindexOrder γ = j + 1 - k.val →
      ∃ C_kg ≥ 0, ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
        HasFiniteGlobalSymbolBound (-m) (J + (j + 1)) B₀ b₀ →
        HasFiniteGlobalSymbolBound m (J + (j + 1)) B_a a_loc →
        HasFiniteGlobalSymbolBound (-(j + 1 : ℕ)) J C_kg
          (fun x ξ => taylorFactorialCoefficient γ *
            (mixedPartial 0 γ (parametrixTerm b₀ a_loc k.val) x ξ *
              ((-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a_loc x ξ))) := by
    intro k γ hγ
    obtain ⟨C_k, hCk0, hCk⟩ := ih k.val k.isLt (J + multiindexOrder γ)
    let C_kg : ℝ := ‖taylorFactorialCoefficient γ‖ * (C_mul * C_k * B_a)
    have hCkg0 : 0 ≤ C_kg := mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hCmul0 hCk0) hBa)
    refine ⟨C_kg, hCkg0, fun {b₀ a_loc} hb₀_cl ha_cl hb₀_bd ha_bd => ?_⟩
    have hord_k : J + multiindexOrder γ + k.val = J + (j + 1) := by omega
    have hbk := hCk hb₀_cl ha_cl (hord_k ▸ hb₀_bd) (hord_k ▸ ha_bd)
    have hsm_k := contDiff_parametrixTerm hb₀_cl ha_cl k.val
    have h0 : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
    have h1_mp : HasFiniteGlobalSymbolBound (-m - (k.val : ℝ) - (multiindexOrder γ : ℝ)) J C_k
        (mixedPartial 0 γ (parametrixTerm b₀ a_loc k.val)) :=
      (hbk.mono_J (J₁ := J + multiindexOrder (0 : Fin d → ℕ) + multiindexOrder γ) (by omega)).mixedPartial hsm_k 0 γ
    have hsm1 : ContDiff ℝ ∞ (Function.uncurry (mixedPartial 0 γ (parametrixTerm b₀ a_loc k.val))) := by
      have h := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) hsm_k.contDiffOn 0 γ
      rwa [Set.univ_prod_univ, contDiffOn_univ] at h
    have h2_bd : HasFiniteGlobalSymbolBound m J B_a
        (fun x ξ => (-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a_loc x ξ) := by
      have ha_mono : HasFiniteGlobalSymbolBound m (J + multiindexOrder γ + multiindexOrder (0 : Fin d → ℕ)) B_a a_loc :=
        ha_bd.mono_J (by omega)
      have hmp := ha_mono.mixedPartial ha_cl.1 γ 0
      have h0r : (multiindexOrder (0 : Fin d → ℕ) : ℝ) = 0 := by exact_mod_cast h0
      rw [h0r, sub_zero] at hmp
      have hsm_mp : ContDiff ℝ ∞ (Function.uncurry (mixedPartial γ 0 a_loc)) := by
        have h := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha_cl.1.contDiffOn γ 0
        rwa [Set.univ_prod_univ, contDiffOn_univ] at h
      have hsmul := hmp.smul ((-Complex.I) ^ multiindexOrder γ) hsm_mp
      have hnormI : ‖(-Complex.I) ^ multiindexOrder γ‖ = 1 := by simp
      rwa [hnormI, one_mul] at hsmul
    have hsm2 : ContDiff ℝ ∞ (Function.uncurry fun x ξ =>
        (-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a_loc x ξ) := by
      have h := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha_cl.1.contDiffOn γ 0
      rw [Set.univ_prod_univ, contDiffOn_univ] at h
      exact contDiff_const.mul h
    have hprod := (hCmul hCk0 hBa hsm1 hsm2 h1_mp h2_bd).smul (taylorFactorialCoefficient γ) (hsm1.mul hsm2)
    have hord_eq : (-m - (k.val : ℝ) - (multiindexOrder γ : ℝ)) + m = -((j + 1 : ℕ) : ℝ) := by
      have hkγ : (k.val : ℝ) + (multiindexOrder γ : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k.val + multiindexOrder γ = j + 1 by omega)
      linarith
    rwa [hord_eq] at hprod
  have hchoose : ∀ (k : Fin (j + 1)) (γ : Fin d → ℕ),
      ∃ C_kg ≥ 0, multiindexOrder γ = j + 1 - k.val →
        ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
          IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
          HasFiniteGlobalSymbolBound (-m) (J + (j + 1)) B₀ b₀ →
          HasFiniteGlobalSymbolBound m (J + (j + 1)) B_a a_loc →
          HasFiniteGlobalSymbolBound (-(j + 1 : ℕ)) J C_kg
            (fun x ξ => taylorFactorialCoefficient γ *
              (mixedPartial 0 γ (parametrixTerm b₀ a_loc k.val) x ξ *
                ((-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a_loc x ξ))) := by
    intro k γ
    by_cases hγ : multiindexOrder γ = j + 1 - k.val
    · obtain ⟨C_kg, h0, hb⟩ := hterm k γ hγ
      exact ⟨C_kg, h0, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h => False.elim (hγ h)⟩
  choose C_kg hCkg0 hCkg using hchoose
  let B_row : Fin (j + 1) → ℝ := fun k =>
    ∑ γ ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), C_kg k γ
  let B_sum : ℝ := ∑ k ∈ (Finset.univ : Finset (Fin (j + 1))), B_row k
  have hBsum0 : 0 ≤ B_sum := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun γ _ => hCkg0 k γ
  refine ⟨C_mul * B₀ * B_sum, mul_nonneg (mul_nonneg hCmul0 hB₀) hBsum0,
    fun {b₀ a_loc} hb₀_cl ha_cl hb₀_bd ha_bd => ?_⟩
  let termF : Fin (j + 1) → (Fin d → ℕ) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun k γ x ξ => taylorFactorialCoefficient γ *
      (mixedPartial 0 γ (parametrixTerm b₀ a_loc k.val) x ξ *
        ((-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a_loc x ξ))
  have htermF_sm : ∀ (k : Fin (j + 1)) (γ : Fin d → ℕ),
      ContDiff ℝ ∞ (Function.uncurry (termF k γ)) := fun k γ => by
    have hsm_k := contDiff_parametrixTerm hb₀_cl ha_cl k.val
    have h1 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) hsm_k.contDiffOn 0 γ
    have h2 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha_cl.1.contDiffOn γ 0
    rw [Set.univ_prod_univ, contDiffOn_univ] at h1 h2
    exact contDiff_const.mul (h1.mul (contDiff_const.mul h2))
  let rowF : Fin (j + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun k x ξ => ∑ γ ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), termF k γ x ξ
  have hrow_sm : ∀ k : Fin (j + 1), ContDiff ℝ ∞ (Function.uncurry (rowF k)) := fun k => by
    change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ∑ γ ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), Function.uncurry (termF k γ) p
    exact ContDiff.sum fun γ _ => htermF_sm k γ
  have hrow_bd : ∀ k : Fin (j + 1),
      HasFiniteGlobalSymbolBound (-(j + 1 : ℕ)) J (B_row k) (rowF k) := fun k =>
    HasFiniteGlobalSymbolBound.finset_sum
      (Finset.piAntidiag Finset.univ (j + 1 - k.val)) (fun γ => C_kg k γ) (termF k)
      (fun γ _ => htermF_sm k γ)
      (fun γ hγ => hCkg k γ (Finset.mem_piAntidiag.mp hγ).1 hb₀_cl ha_cl hb₀_bd ha_bd)
  have hsum_bd : HasFiniteGlobalSymbolBound (-(j + 1 : ℕ)) J B_sum
      (fun x ξ => ∑ k ∈ (Finset.univ : Finset (Fin (j + 1))), rowF k x ξ) :=
    HasFiniteGlobalSymbolBound.finset_sum (Finset.univ : Finset (Fin (j + 1))) B_row rowF
      (fun k _ => hrow_sm k) (fun k _ => hrow_bd k)
  have hsm_sum : ContDiff ℝ ∞ (Function.uncurry fun x ξ => ∑ k ∈ (Finset.univ : Finset (Fin (j + 1))), rowF k x ξ) := by
    change ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ∑ k : Fin (j + 1), Function.uncurry (rowF k) p
    exact ContDiff.sum fun k _ => hrow_sm k
  have hneg_b₀ := (hb₀_bd.mono_J (Nat.le_add_right J (j + 1))).neg hb₀_cl.1
  have hneg_sm : ContDiff ℝ ∞ (Function.uncurry fun x ξ => -b₀ x ξ) := hb₀_cl.1.neg
  have hprod := hCmul hB₀ hBsum0 hneg_sm hsm_sum hneg_b₀ hsum_bd
  have heq_fn : (fun x ξ => -b₀ x ξ * ∑ k ∈ (Finset.univ : Finset (Fin (j + 1))), rowF k x ξ) =
      parametrixTerm b₀ a_loc (j + 1) := by
    funext x ξ
    dsimp only [rowF, termF]
    simp only [parametrixTerm_succ, Symbol.normalizedSpatialPartial,
      mixedPartial, Pi.zero_def, multiindexPartial_zero]
  have hord_eq : -m + -((j + 1 : ℕ) : ℝ) = -m - ((j + 1 : ℕ) : ℝ) := by ring
  rw [heq_fn, hord_eq] at hprod
  exact hprod

/-- Uniform finite-seminorm bound for each recursive parametrix term `parametrixTerm b₀ a_loc j`:
only derivatives up to order `J + j` of `b₀` and `a_loc` enter the order-`J` seminorms of `b_j`! -/
theorem exists_parametrixTerm_finite_bound (d : ℕ) (m : ℝ) :
    ∀ (j J : ℕ) {B₀ B_a : ℝ}, 0 ≤ B₀ → 0 ≤ B_a →
      ∃ C ≥ 0, ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
        HasFiniteGlobalSymbolBound (-m) (J + j) B₀ b₀ →
        HasFiniteGlobalSymbolBound m (J + j) B_a a_loc →
        HasFiniteGlobalSymbolBound (-m - (j : ℝ)) J C (parametrixTerm b₀ a_loc j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      cases j with
      | zero =>
          intro J B₀ _ hB₀ _
          refine ⟨B₀, hB₀, fun {b₀ a_loc} _ _ hb₀ _ => ?_⟩
          simpa only [parametrixTerm_zero, Nat.cast_zero, sub_zero, add_zero] using hb₀
      | succ j =>
          intro J B₀ B_a hB₀ hBa
          exact exists_parametrixTerm_finite_bound_step d m j J hB₀ hBa
            (fun m_1 hm J' => ih m_1 hm J' hB₀ hBa)

/-- Uniform finite-seminorm bound for `q_N = ∑_{j < N} parametrixTerm b₀ a_loc j` (order `-m`,
using derivatives up to `J + N` of `b₀` and `a_loc`). -/
theorem exists_parametrixSum_finite_bound (d : ℕ) (m : ℝ) (N J : ℕ) {B₀ B_a : ℝ}
    (hB₀ : 0 ≤ B₀) (hBa : 0 ≤ B_a) :
    ∃ C ≥ 0, ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
      IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
      HasFiniteGlobalSymbolBound (-m) (J + N) B₀ b₀ →
      HasFiniteGlobalSymbolBound m (J + N) B_a a_loc →
      HasFiniteGlobalSymbolBound (-m) J C (fun x ξ => ∑ j ∈ Finset.range N, parametrixTerm b₀ a_loc j x ξ) := by
  choose Cj hCj0 hCj using fun j : ℕ => exists_parametrixTerm_finite_bound d m j J hB₀ hBa
  refine ⟨∑ j ∈ Finset.range N, Cj j, Finset.sum_nonneg fun j _ => hCj0 j,
    fun {b₀ a_loc} hb₀_cl ha_cl hb₀_bd ha_bd => ?_⟩
  refine HasFiniteGlobalSymbolBound.finset_sum (Finset.range N) Cj
    (fun j => parametrixTerm b₀ a_loc j) (fun j _ => contDiff_parametrixTerm hb₀_cl ha_cl j)
    (fun j hj => ?_)
  have hjN : j ≤ N := (Finset.mem_range.mp hj).le
  exact (hCj j hb₀_cl ha_cl (hb₀_bd.mono_J (by omega)) (ha_bd.mono_J (by omega))).mono_order
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hCj0 j)

/-- Uniform finite-seminorm bound for `parametrixHighPart N b₀ a_loc` (order `-N`,
using derivatives up to `J + 2 * N` of `b₀` and `a_loc`). -/
theorem exists_parametrixHighPart_finite_bound (d : ℕ) (m : ℝ) (N J : ℕ) {B₀ B_a : ℝ}
    (hB₀ : 0 ≤ B₀) (hBa : 0 ≤ B_a) :
    ∃ C ≥ 0, ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
      IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
      HasFiniteGlobalSymbolBound (-m) (J + 2 * N) B₀ b₀ →
      HasFiniteGlobalSymbolBound m (J + 2 * N) B_a a_loc →
      HasFiniteGlobalSymbolBound (-(N : ℝ)) J C (parametrixHighPart N b₀ a_loc) := by
  obtain ⟨C_mul, hCmul0, hCmul⟩ := exists_mul_finite_bound_const d J
  let idx := (Finset.range N ×ˢ taylorIndexSet d N).filter fun p => N ≤ p.1 + multiindexOrder p.2
  have hterm : ∀ p : ℕ × (Fin d → ℕ), p ∈ idx →
      ∃ Cp ≥ 0, ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
        HasFiniteGlobalSymbolBound (-m) (J + 2 * N) B₀ b₀ →
        HasFiniteGlobalSymbolBound m (J + 2 * N) B_a a_loc →
        HasFiniteGlobalSymbolBound (-(N : ℝ)) J Cp
          (fun x ξ => taylorFactorialCoefficient p.2 *
            (mixedPartial 0 p.2 (parametrixTerm b₀ a_loc p.1) x ξ *
              ((-Complex.I) ^ multiindexOrder p.2 * mixedPartial p.2 0 a_loc x ξ))) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hge⟩
    rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
    have hp1_lt : p.1 < N := Finset.mem_range.mp hp1
    have hp2_lt : multiindexOrder p.2 < N := (mem_taylorIndexSet N p.2).mp hp2
    obtain ⟨C_k, hCk0, hCk⟩ := exists_parametrixTerm_finite_bound d m p.1 (J + multiindexOrder p.2) hB₀ hBa
    let Cp : ℝ := ‖taylorFactorialCoefficient p.2‖ * (C_mul * C_k * B_a)
    have hCp0 : 0 ≤ Cp := mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hCmul0 hCk0) hBa)
    refine ⟨Cp, hCp0, fun {b₀ a_loc} hb₀_cl ha_cl hb₀_bd ha_bd => ?_⟩
    have hbk := hCk hb₀_cl ha_cl (hb₀_bd.mono_J (by omega)) (ha_bd.mono_J (by omega))
    have hsm_k := contDiff_parametrixTerm hb₀_cl ha_cl p.1
    have h1_mp : HasFiniteGlobalSymbolBound (-m - (p.1 : ℝ) - (multiindexOrder p.2 : ℝ)) J C_k
        (mixedPartial 0 p.2 (parametrixTerm b₀ a_loc p.1)) :=
      (hbk.mono_J (by simp [multiindexOrder])).mixedPartial hsm_k 0 p.2
    have hsm1_raw : ContDiff ℝ ∞ (Function.uncurry (mixedPartial 0 p.2 (parametrixTerm b₀ a_loc p.1))) := by
      have h := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) hsm_k.contDiffOn 0 p.2
      rwa [Set.univ_prod_univ, contDiffOn_univ] at h
    have h0 : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
    have ha_mono : HasFiniteGlobalSymbolBound m (J + multiindexOrder p.2 + multiindexOrder (0 : Fin d → ℕ)) B_a a_loc :=
      ha_bd.mono_J (by omega)
    have h2_mp := ha_mono.mixedPartial ha_cl.1 p.2 0
    have h0r : (multiindexOrder (0 : Fin d → ℕ) : ℝ) = 0 := by exact_mod_cast h0
    rw [h0r, sub_zero] at h2_mp
    have hsm2_raw : ContDiff ℝ ∞ (Function.uncurry (mixedPartial p.2 0 a_loc)) := by
      have h := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha_cl.1.contDiffOn p.2 0
      rwa [Set.univ_prod_univ, contDiffOn_univ] at h
    have h2_bd := h2_mp.smul ((-Complex.I) ^ multiindexOrder p.2) hsm2_raw
    have hnormI : ‖(-Complex.I) ^ multiindexOrder p.2‖ = 1 := by simp
    rw [hnormI, one_mul] at h2_bd
    have hsm2 : ContDiff ℝ ∞ (Function.uncurry fun x ξ =>
        (-Complex.I) ^ multiindexOrder p.2 * mixedPartial p.2 0 a_loc x ξ) :=
      contDiff_const.mul hsm2_raw
    have hprod := (hCmul hCk0 hBa hsm1_raw hsm2 h1_mp h2_bd).smul (taylorFactorialCoefficient p.2)
      (hsm1_raw.mul hsm2)
    have hord_le : (-m - (p.1 : ℝ) - (multiindexOrder p.2 : ℝ)) + m ≤ -(N : ℝ) := by
      have : (N : ℝ) ≤ (p.1 : ℝ) + (multiindexOrder p.2 : ℝ) := by exact_mod_cast hge
      linarith
    exact hprod.mono_order hord_le hCp0
  have hchoose : ∀ p : ℕ × (Fin d → ℕ), ∃ Cp ≥ 0, p ∈ idx →
      ∀ {b₀ a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol (-m) b₀ → IsClassicalSymbol m a_loc →
        HasFiniteGlobalSymbolBound (-m) (J + 2 * N) B₀ b₀ →
        HasFiniteGlobalSymbolBound m (J + 2 * N) B_a a_loc →
        HasFiniteGlobalSymbolBound (-(N : ℝ)) J Cp
          (fun x ξ => taylorFactorialCoefficient p.2 *
            (mixedPartial 0 p.2 (parametrixTerm b₀ a_loc p.1) x ξ *
              ((-Complex.I) ^ multiindexOrder p.2 * mixedPartial p.2 0 a_loc x ξ))) := by
    intro p
    by_cases hp : p ∈ idx
    · obtain ⟨Cp, h0, hb⟩ := hterm p hp
      exact ⟨Cp, h0, fun _ => hb⟩
    · exact ⟨0, le_rfl, fun h => False.elim (hp h)⟩
  choose Cp hCp0 hCp using hchoose
  refine ⟨∑ p ∈ idx, Cp p, Finset.sum_nonneg fun p _ => hCp0 p,
    fun {b₀ a_loc} hb₀_cl ha_cl hb₀_bd ha_bd => ?_⟩
  have hsum := HasFiniteGlobalSymbolBound.finset_sum idx Cp _
    (fun p _ => by
      have hsm_k := contDiff_parametrixTerm hb₀_cl ha_cl p.1
      have h1 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) hsm_k.contDiffOn 0 p.2
      have h2 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha_cl.1.contDiffOn p.2 0
      rw [Set.univ_prod_univ, contDiffOn_univ] at h1 h2
      exact contDiff_const.mul (h1.mul (contDiff_const.mul h2)))
    (fun p hp => hCp p hp hb₀_cl ha_cl hb₀_bd ha_bd)
  have heq : (fun x ξ => ∑ p ∈ idx,
      (taylorFactorialCoefficient p.2 *
        (mixedPartial 0 p.2 (parametrixTerm b₀ a_loc p.1) x ξ *
          ((-Complex.I) ^ multiindexOrder p.2 * mixedPartial p.2 0 a_loc x ξ)))) =
      parametrixHighPart N b₀ a_loc := by
    funext x ξ
    unfold parametrixHighPart
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Symbol.normalizedSpatialPartial, mixedPartial, Pi.zero_def, multiindexPartial_zero]
  rwa [heq] at hsum

/-! ### Part 3: Uniform Bessel spatial-Fourier decay, mapping bounds, and Lemma A.10 -/

/-- Uniform spatial-Fourier decay `(A.6)` with explicit finite derivative order `2 * ⌈L / 2⌉₊ + |β|`
and multiplier depending ONLY on `(d, K, L)`, completely independent of `b`! -/
theorem exists_spatialFourier_decay_finite {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (L : ℝ) (β : Fin d → ℕ) :
    let k : ℕ := ⌈L / 2⌉₊
    ∃ C_sf > 0, ∀ {m B : ℝ}, 0 ≤ B →
      ∀ {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol m b → HasCompactSpatialSupport b K →
        HasFiniteGlobalSymbolBound m (2 * k + multiindexOrder β) B b →
        ∀ θ η : EuclideanSpace ℝ (Fin d),
          ‖spatialFourier (fun x => multiindexPartial β (b x)) θ η‖ ≤
            (C_sf * B) * weight (-L) θ * weight (m - (multiindexOrder β : ℝ)) η := by
  intro k
  let V : ℝ := (volume K).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  let C_sf : ℝ := ((besselDerivativeIndices d k).length : ℝ) * V + 1
  have hCsf_pos : 0 < C_sf := by positivity
  refine ⟨C_sf, hCsf_pos, fun {m B} hB {b} hb hKb hb_bd θ η => ?_⟩
  let bβ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x => multiindexPartial β (b x)
  have hbβ : IsClassicalSymbol (m - (multiindexOrder β : ℝ)) bβ := hb.multiindexPartial_frequency β
  have hKβ : HasCompactSpatialSupport bβ K := ⟨hK, fun x hx ξ => by
    have hfun : b x = 0 := funext (hKb.2 x hx)
    change multiindexPartial β (b x) ξ = 0
    rw [hfun, multiindexPartial_zero_function]; rfl⟩
  have hL_le : L ≤ 2 * (k : ℝ) := by
    have h1 : L / 2 ≤ (k : ℝ) := Nat.le_ceil (L / 2)
    linarith
  have hbJ := hbβ.besselSpatialSymbol k
  have hKJ := hasCompactSpatialSupport_besselSpatialSymbol hKβ k
  have hpt : ∀ x ∈ K, ‖Symbol.besselSpatialSymbol k bβ x η‖ ≤
      ((besselDerivativeIndices d k).length : ℝ) * B * weight (m - (multiindexOrder β : ℝ)) η := by
    intro x _
    unfold Symbol.besselSpatialSymbol
    have hsum := norm_list_sum_le_mul (besselDerivativeIndices d k)
      (fun α => Symbol.normalizedSpatialPartial α bβ x η)
      (fun _ => B) (weight (m - (multiindexOrder β : ℝ)) η) (fun α hα => by
        unfold Symbol.normalizedSpatialPartial
        rw [norm_mul, show ‖(-Complex.I) ^ multiindexOrder α‖ = 1 by simp, one_mul]
        have hord : multiindexOrder α ≤ 2 * k := besselDerivativeIndices_order k α hα
        exact hb_bd α β (by omega) x η)
    simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using hsum
  have hid := spatialFourier_besselSpatialSymbol hbβ hKβ k θ η
  have hsp_eq : spatialFourier bβ θ η =
      (weight (-(2 * (k : ℝ))) θ : ℂ) * spatialFourier (Symbol.besselSpatialSymbol k bβ) θ η := by
    rw [hid, ← mul_assoc, ← Complex.ofReal_mul, ← weight_add, neg_add_cancel,
      weight_zero_order, Complex.ofReal_one, one_mul]
  have hint_bound : ‖spatialFourier (Symbol.besselSpatialSymbol k bβ) θ η‖ ≤
      (((besselDerivativeIndices d k).length : ℝ) * B * V) * weight (m - (multiindexOrder β : ℝ)) η := by
    unfold spatialFourier
    have hset : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol k bβ x η) =
        ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
          Symbol.besselSpatialSymbol k bβ x η := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx; rw [hKJ.2 x hx η, mul_zero]
    rw [hset]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol k bβ x η) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        (hbJ.contDiff_spatial η).continuous
    have hconst_bd : ∀ x ∈ K, ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
        Symbol.besselSpatialSymbol k bβ x η‖ ≤
        ((besselDerivativeIndices d k).length : ℝ) * B * weight (m - (multiindexOrder β : ℝ)) η := by
      intro x hx
      rw [norm_mul, show -Complex.I * (inner ℝ x θ : ℂ) = (-(inner ℝ x θ) : ℝ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hpt x hx
    have hmeas : MeasurableSet K := hK.isClosed.measurableSet
    have hK_fin : (volume K) < ⊤ := hK.measure_lt_top
    calc
      ‖∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol k bβ x η‖
          ≤ ∫ x in K, ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
              Symbol.besselSpatialSymbol k bβ x η‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, ((besselDerivativeIndices d k).length : ℝ) * B *
            weight (m - (multiindexOrder β : ℝ)) η :=
            setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hK).norm
              (integrableOn_const hK_fin.ne) hmeas hconst_bd
      _ = (((besselDerivativeIndices d k).length : ℝ) * B * V) * weight (m - (multiindexOrder β : ℝ)) η := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul]; ring
  rw [hsp_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  have hw_le : weight (-(2 * (k : ℝ))) θ ≤ weight (-L) θ := weight_mono (by linarith) θ
  calc
    weight (-(2 * (k : ℝ))) θ * ‖spatialFourier (Symbol.besselSpatialSymbol k bβ) θ η‖
        ≤ weight (-L) θ * ((((besselDerivativeIndices d k).length : ℝ) * B * V) *
            weight (m - (multiindexOrder β : ℝ)) η) :=
          mul_le_mul hw_le hint_bound (norm_nonneg _) (weight_nonneg _ _)
    _ = ((((besselDerivativeIndices d k).length : ℝ) * V) * B) * weight (-L) θ *
          weight (m - (multiindexOrder β : ℝ)) η := by ring
    _ ≤ (C_sf * B) * weight (-L) θ * weight (m - (multiindexOrder β : ℝ)) η := by
          have h1 : (((besselDerivativeIndices d k).length : ℝ) * V) * B ≤ C_sf * B :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_sf]; linarith) hB
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (weight_nonneg _ _))
            (weight_nonneg _ _)

/-- Conic version of `exists_spatialFourier_decay_finite`: uses only conic order-`r` bounds
up to spatial order `2 * ⌈L / 2⌉₊` on `Γ`! -/
theorem exists_spatialFourier_decay_cone_finite {K Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (L : ℝ) :
    let k : ℕ := ⌈L / 2⌉₊
    ∃ C_sf > 0, ∀ {m r B : ℝ}, 0 ≤ B →
      ∀ {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol m b → HasCompactSpatialSupport b K →
        HasFiniteConeSymbolBound r Γ (2 * k) B b →
        ∀ θ η : EuclideanSpace ℝ (Fin d), η ∈ Γ →
          ‖spatialFourier b θ η‖ ≤ (C_sf * B) * weight (-L) θ * weight r η := by
  intro k
  let V : ℝ := (volume K).toReal
  let C_sf : ℝ := ((besselDerivativeIndices d k).length : ℝ) * V + 1
  have hCsf_pos : 0 < C_sf := by positivity
  refine ⟨C_sf, hCsf_pos, fun {m r B} hB {b} hb hKb hb_bd θ η hηΓ => ?_⟩
  have hL_le : L ≤ 2 * (k : ℝ) := by
    have h1 : L / 2 ≤ (k : ℝ) := Nat.le_ceil (L / 2); linarith
  have hbJ := hb.besselSpatialSymbol k
  have hKJ := hasCompactSpatialSupport_besselSpatialSymbol hKb k
  have hpt : ∀ x ∈ K, ‖Symbol.besselSpatialSymbol k b x η‖ ≤
      ((besselDerivativeIndices d k).length : ℝ) * B * weight r η := by
    intro x _
    unfold Symbol.besselSpatialSymbol
    have hsum := norm_list_sum_le_mul (besselDerivativeIndices d k)
      (fun α => Symbol.normalizedSpatialPartial α b x η)
      (fun _ => B) (weight r η) (fun α hα => by
        unfold Symbol.normalizedSpatialPartial
        rw [norm_mul, show ‖(-Complex.I) ^ multiindexOrder α‖ = 1 by simp, one_mul]
        have hord : multiindexOrder α ≤ 2 * k := besselDerivativeIndices_order k α hα
        have h0 : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
        have h := hb_bd α 0 (by omega) x η hηΓ
        rw [h0, Nat.cast_zero, sub_zero] at h
        simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero] using h)
    simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using hsum
  have hid := spatialFourier_besselSpatialSymbol hb hKb k θ η
  have hsp_eq : spatialFourier b θ η =
      (weight (-(2 * (k : ℝ))) θ : ℂ) * spatialFourier (Symbol.besselSpatialSymbol k b) θ η := by
    rw [hid, ← mul_assoc, ← Complex.ofReal_mul, ← weight_add, neg_add_cancel,
      weight_zero_order, Complex.ofReal_one, one_mul]
  have hint_bound : ‖spatialFourier (Symbol.besselSpatialSymbol k b) θ η‖ ≤
      (((besselDerivativeIndices d k).length : ℝ) * B * V) * weight r η := by
    unfold spatialFourier
    have hset : (∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol k b x η) =
        ∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
          Symbol.besselSpatialSymbol k b x η := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx; rw [hKJ.2 x hx η, mul_zero]
    rw [hset]
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol k b x η) :=
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
        (hbJ.contDiff_spatial η).continuous
    have hK_fin : (volume K) < ⊤ := hK.measure_lt_top
    calc
      ‖∫ x in K, Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) * Symbol.besselSpatialSymbol k b x η‖
          ≤ ∫ x in K, ‖Complex.exp (-Complex.I * (inner ℝ x θ : ℂ)) *
              Symbol.besselSpatialSymbol k b x η‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in K, ((besselDerivativeIndices d k).length : ℝ) * B * weight r η :=
            setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hK).norm
              (integrableOn_const hK_fin.ne) hK.isClosed.measurableSet (fun x hx => by
                rw [norm_mul, show -Complex.I * (inner ℝ x θ : ℂ) = (-(inner ℝ x θ) : ℝ) * Complex.I by
                  push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
                exact hpt x hx)
      _ = (((besselDerivativeIndices d k).length : ℝ) * B * V) * weight r η := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul]; ring
  rw [hsp_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  calc
    weight (-(2 * (k : ℝ))) θ * ‖spatialFourier (Symbol.besselSpatialSymbol k b) θ η‖
        ≤ weight (-L) θ * ((((besselDerivativeIndices d k).length : ℝ) * B * V) * weight r η) :=
          mul_le_mul (weight_mono (by linarith) θ) hint_bound (norm_nonneg _) (weight_nonneg _ _)
    _ = ((((besselDerivativeIndices d k).length : ℝ) * V) * B) * weight (-L) θ * weight r η := by ring
    _ ≤ (C_sf * B) * weight (-L) θ * weight r η := by
          have h1 : (((besselDerivativeIndices d k).length : ℝ) * V) * B ≤ C_sf * B :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_sf]; linarith) hB
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (weight_nonneg _ _))
            (weight_nonneg _ _)

/-- **Uniform Fourier–Radon mapping bound for compactly supported classical symbols**:
given fixed compact `K`, orders `m, r : ℝ`, there exist explicit finite order `J_map := 2 * ⌈(|r| + d + 1) / 2⌉₊`
and constant `C_map > 0` (depending ONLY on `d, K, r`, independent of `b`!) such that for every
`b ∈ S^m_{1,0}` supported in `K` with `HasFiniteGlobalSymbolBound m J_map B b` (`0 ≤ B`),
`Op(b)` maps `R̂^{r + m}` into `R̂^r` with norm `≤ C_map * B`! -/
theorem exists_fourierRadon_bound_finite {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (m r : ℝ) :
    let L : ℝ := |r| + (d : ℝ) + 1
    let J_map : ℕ := 2 * ⌈L / 2⌉₊
    ∃ C_map > 0, ∀ {B : ℝ}, 0 ≤ B →
      ∀ {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
        (hb : IsClassicalSymbol m b), HasCompactSpatialSupport b K →
        HasFiniteGlobalSymbolBound m J_map B b →
        ∀ u : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)),
          ∃ v : FourierRadon r (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = classicalQuantizationDistributionCLM hb u.toDistribution ∧
            ‖v‖ ≤ (C_map * B) * ‖u‖ := by
  intro L J_map
  obtain ⟨C_r, hCr_pos, hmap_r⟩ := Operator.fourierRadonSymbol_mapping (d := d) r
  obtain ⟨C_sf, hCsf_pos, hsf⟩ := exists_spatialFourier_decay_finite hK L 0
  have hint_d : Integrable (fun θ : EuclideanSpace ℝ (Fin d) => weight (-((d : ℝ) + 1)) θ) volume :=
    integrable_weight_neg (d := d) (by linarith)
  let I_d : ℝ := ∫ θ : EuclideanSpace ℝ (Fin d), weight (-((d : ℝ) + 1)) θ
  have hId0 : 0 ≤ I_d := integral_nonneg fun _ => weight_nonneg _ _
  let C_map : ℝ := C_r * (C_sf * I_d + 1)
  have hCmap_pos : 0 < C_map := by positivity
  refine ⟨C_map, hCmap_pos, fun {B} hB {b} hb hKb hb_bd u => ?_⟩
  have hfr : IsFourierRadonSymbol m |r| b := isFourierRadonSymbol_of_compactSupport (abs_nonneg r) hb hKb
  obtain ⟨Q, hQ_dist, hQ_norm⟩ := hmap_r hfr le_rfl
  obtain ⟨_, A, _, hA_rep, _⟩ := hfr.2
  have h0ord : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
  have hb_bd0 : HasFiniteGlobalSymbolBound m (2 * ⌈L / 2⌉₊ + multiindexOrder (0 : Fin d → ℕ)) B b :=
    hb_bd.mono_J (by omega)
  have hsf_pt : ∀ θ ξ : EuclideanSpace ℝ (Fin d),
      ‖spatialFourier b θ ξ‖ ≤ (C_sf * B) * weight (-L) θ * weight m ξ := fun θ ξ => by
    have h1 := hsf hB hb hKb hb_bd0 θ ξ
    have hfun : (fun x => multiindexPartial (0 : Fin d → ℕ) (b x)) = b := by
      funext x ζ; exact congrFun (multiindexPartial_zero (b x)) ζ
    rw [hfun, h0ord, Nat.cast_zero, sub_zero] at h1
    exact h1
  have hA_bound : ∀ ξ : EuclideanSpace ℝ (Fin d),
      weight (-m) ξ * ‖A ξ‖ ≤ C_sf * B * I_d := by
    intro ξ
    have hsp_int : Integrable (fun θ => (weight |r| θ : ℂ) * spatialFourier b θ ξ) volume := by
      have hcont : Continuous (fun θ => (weight |r| θ : ℂ) * spatialFourier b θ ξ) := by
        simp_rw [spatialFourier_eq_angularFourier hb hKb]
        exact (Complex.continuous_ofReal.comp (continuous_weight |r|)).mul
          (angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hb hKb ξ)).continuous
      refine (hint_d.const_mul (C_sf * B * weight m ξ)).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun θ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
      calc
        weight |r| θ * ‖spatialFourier b θ ξ‖
            ≤ weight |r| θ * ((C_sf * B) * weight (-L) θ * weight m ξ) :=
              mul_le_mul_of_nonneg_left (hsf_pt θ ξ) (weight_nonneg _ _)
        _ = C_sf * B * weight m ξ * (weight |r| θ * weight (-L) θ) := by ring
        _ = C_sf * B * weight m ξ * weight (-((d : ℝ) + 1)) θ := by
              rw [← weight_add]; congr 2; dsimp only [L]; ring
    let A₀ : FourierRadon |r| (EuclideanSpace ℝ (Fin d)) :=
      ofWeightedMeasure (WeightedMeasure.ofWeightedDensity volume |r| (fun θ => spatialFourier b θ ξ) hsp_int)
    have hA_eq : A ξ = A₀ := by
      apply FourierRadon.toBoundedContinuous_injective (abs_nonneg r)
      ext x
      rw [hA_rep x ξ]
      have hdist : A₀.toDistribution = (spatialSliceSchwartz hb hKb ξ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
        apply (angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
        ext φ
        rw [fourierMeasure_spec, fourierMeasure_ofWeightedMeasure,
          WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply,
          angularFourierDistribution_coe, SchwartzMap.coe_apply]
        apply integral_congr_ae
        exact ae_of_all _ fun θ => by
          change φ θ * spatialFourier b θ ξ =
            φ θ • (angularFourier (EuclideanSpace ℝ (Fin d)) (spatialSliceSchwartz hb hKb ξ)) θ
          rw [spatialFourier_eq_angularFourier hb hKb θ ξ, smul_eq_mul]
      have hbc : toBoundedContinuous (abs_nonneg r) A₀ = hb.spatialPartialBCF 0 ξ := by
        apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
        rw [toBoundedContinuous_represents, hdist]
        ext φ
        rw [Barron.BoundedContinuousFunction.toTemperedDistribution_apply, SchwartzMap.coe_apply]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero,
            spatialSliceSchwartz_apply, smul_eq_mul, mul_comm]
      rw [hbc]; simp [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero]
    rw [hA_eq, FourierRadon.norm_eq_fourierMeasure, fourierMeasure_ofWeightedMeasure,
      WeightedMeasure.norm_ofWeightedDensity]
    have hnorm_le : (∫ θ, weight |r| θ * ‖spatialFourier b θ ξ‖) ≤ C_sf * B * weight m ξ * I_d := by
      have hreal_int : Integrable (fun θ => weight |r| θ * ‖spatialFourier b θ ξ‖) volume :=
        WeightedMeasure.integrable_weight_mul_norm volume |r| _ hsp_int
      calc
        (∫ θ, weight |r| θ * ‖spatialFourier b θ ξ‖)
            ≤ ∫ θ, (C_sf * B * weight m ξ) * weight (-((d : ℝ) + 1)) θ := by
              refine integral_mono hreal_int (hint_d.const_mul _) fun θ => ?_
              calc
                weight |r| θ * ‖spatialFourier b θ ξ‖
                    ≤ weight |r| θ * ((C_sf * B) * weight (-L) θ * weight m ξ) :=
                      mul_le_mul_of_nonneg_left (hsf_pt θ ξ) (weight_nonneg _ _)
                _ = C_sf * B * weight m ξ * (weight |r| θ * weight (-L) θ) := by ring
                _ = C_sf * B * weight m ξ * weight (-((d : ℝ) + 1)) θ := by
                      rw [← weight_add]; congr 2; dsimp only [L]; ring
        _ = C_sf * B * weight m ξ * I_d := integral_const_mul _ _
    calc
      weight (-m) ξ * ∫ θ, weight |r| θ * ‖spatialFourier b θ ξ‖
          ≤ weight (-m) ξ * (C_sf * B * weight m ξ * I_d) :=
            mul_le_mul_of_nonneg_left hnorm_le (weight_nonneg _ _)
      _ = C_sf * B * (weight (-m) ξ * weight m ξ) * I_d := by ring
      _ = C_sf * B * I_d := by rw [← weight_add, neg_add_cancel, weight_zero_order, mul_one]
  have hsup_le : sSup (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖) ≤ C_sf * B * I_d := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨ξ, rfl⟩
    exact hA_bound ξ
  refine ⟨Q u, hQ_dist u, (hQ_norm A hA_rep u).trans ?_⟩
  have h1 : C_r * sSup (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖) ≤ C_map * B := by
    calc
      C_r * sSup (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖)
          ≤ C_r * (C_sf * B * I_d) := mul_le_mul_of_nonneg_left hsup_le hCr_pos.le
      _ ≤ C_r * ((C_sf * I_d + 1) * B) := by
            have : C_sf * B * I_d ≤ (C_sf * I_d + 1) * B := by nlinarith
            exact mul_le_mul_of_nonneg_left this hCr_pos.le
      _ = C_map * B := by dsimp only [C_map]; ring
  exact mul_le_mul_of_nonneg_right h1 (norm_nonneg u)

/-- **Uniform Lemma A.10 (core conic + order_le estimate with explicit finite-seminorm constant)**:
for fixed compact `K`, proper subcone `Γ' ⋐ Γ`, orders `m, r, s, M` (`M ≥ 0`), there exist
a fixed finite derivative order `J_c : ℕ` (depending ONLY on `d, m, s, M`) and a constant
`C_0 > 0` (depending ONLY on `d, K, Γ', Γ, m, s, M`, independent of `a` and `B`!) such that
for EVERY `B ≥ 0` and EVERY `a ∈ S^m_{1,0}` supported in `K` with `HasFiniteGlobalSymbolBound m J_c B a`
and `HasFiniteConeSymbolBound r Γ J_c B a`, the conic estimate holds with constant `C_0 * (B + 1)`! -/
theorem exists_conic_classicalPDO_finite_bound
    {K Γ' Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (hsub : IsProperSubcone Γ' Γ)
    (m r s M : ℝ) (hM : 0 ≤ M) :
    let L₁ : ℝ := |s| + (d : ℝ) + 1
    let L₂ : ℝ := (max s 0 + (d : ℝ) + 1) + max (M + m) 0
    let J_c : ℕ := max (2 * ⌈L₁ / 2⌉₊) (2 * ⌈L₂ / 2⌉₊)
    ∃ C_0 > 0, ∀ {B : ℝ}, 0 ≤ B →
      ∀ {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
        (ha : IsClassicalSymbol m a) (hKa : HasCompactSpatialSupport a K),
        HasFiniteGlobalSymbolBound m J_c B a →
        HasFiniteConeSymbolBound r Γ J_c B a →
        ∀ (v : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))))
          (hv : IsCompactlySupportedDist v)
          (wM : FourierRadon (-M) (EuclideanSpace ℝ (Fin d))),
          wM.toDistribution = compactExtend v hv →
          IsConicRadonFinite (s + r) Γ (compactFourierValue v hv) →
          let T_out : ComplexDistribution (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
            restrictTempered ⊤ (classicalQuantizationDistributionCLM ha (compactExtend v hv))
          have h_out : IsCompactlySupportedDist T_out :=
            ⟨K, hasCompactDistSupport_classicalPDO_of_compactSupport ha hKa (compactExtend v hv)⟩
          IsConicRadonFinite s Γ' (compactFourierValue T_out h_out) ∧
          conicRadonSeminorm s Γ' (compactFourierValue T_out h_out) ≤
            (C_0 * (B + 1)) * (conicRadonSeminorm (s + r) Γ (compactFourierValue v hv) + ‖wM‖) := by
  intro L₁ L₂ J_c
  obtain ⟨C_sf1, hCsf1_pos, hsf1⟩ := exists_spatialFourier_decay_cone_finite (Γ := Γ) hK L₁
  obtain ⟨C_sf2, hCsf2_pos, hsf2⟩ := exists_spatialFourier_decay_finite hK L₂ 0
  obtain ⟨C_sep, hCsep_pos, hsep⟩ :=
    exists_bracket_separation_of_proper hsub.1 hsub.2.2.1 hsub.2.2.2.1 hsub.2.2.2.2
  let T_off : ℝ := max s 0 + (d : ℝ) + 1
  let R_off : ℝ := max (M + m) 0
  let c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let I_d : ℝ := ∫ θ : EuclideanSpace ℝ (Fin d), weight (-((d : ℝ) + 1)) θ
  let I_T : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), weight (-(T_off - s)) ξ
  have hId0 : 0 ≤ I_d := integral_nonneg fun _ => weight_nonneg _ _
  have hIT0 : 0 ≤ I_T := integral_nonneg fun _ => weight_nonneg _ _
  let K₁ : ℝ := c₀ * C_sf1 * Real.sqrt 2 ^ |s| * I_d
  let K₂ : ℝ := c₀ * (C_sf2 * C_sep ^ (T_off + R_off)) * I_T
  let C_0 : ℝ := max K₁ K₂ + 1
  have hC0_pos : 0 < C_0 := by
    have hK1 : 0 ≤ K₁ := by positivity
    dsimp only [C_0]; linarith [le_max_left K₁ K₂]
  refine ⟨C_0, hC0_pos, fun {B} hB {a} ha hKa ha_glob ha_cone v hv wM hwM hvΓ => ?_⟩
  have hA₁_pos : 0 < C_sf1 * (B + 1) := by positivity
  have hA₂_pos : 0 < C_sf2 * (B + 1) := by positivity
  have h0ord : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
  have hA₁ : ∀ θ η : EuclideanSpace ℝ (Fin d), η ∈ Γ →
      ‖spatialFourier a θ η‖ ≤ (C_sf1 * (B + 1)) * weight (-L₁) θ * weight r η := by
    intro θ η hη
    have h1 := hsf1 hB ha hKa (fun α β hle => ha_cone α β (hle.trans (le_max_left _ _))) θ η hη
    have hB1 : C_sf1 * B ≤ C_sf1 * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hCsf1_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1 (weight_nonneg _ _))
      (weight_nonneg _ _))
  have hA₂ : ∀ θ η : EuclideanSpace ℝ (Fin d),
      ‖spatialFourier a θ η‖ ≤ (C_sf2 * (B + 1)) * weight (-L₂) θ * weight m η := by
    intro θ η
    have h1 := hsf2 hB ha hKa (ha_glob.mono_J (by have := le_max_right (2 * ⌈L₁ / 2⌉₊) (2 * ⌈L₂ / 2⌉₊); omega)) θ η
    have hfun : (fun x => multiindexPartial (0 : Fin d → ℕ) (a x)) = a := by
      funext x ζ; exact congrFun (multiindexPartial_zero (a x)) ζ
    rw [hfun, h0ord, Nat.cast_zero, sub_zero] at h1
    have hB1 : C_sf2 * B ≤ C_sf2 * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hCsf2_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1 (weight_nonneg _ _))
      (weight_nonneg _ _))
  obtain ⟨_, hbd⟩ := conic_classicalPDO_estimate_of_bounds ha hKa hsub s M hM
    hA₁_pos hA₂_pos hCsep_pos hA₁ hA₂ hsep
  obtain ⟨hfin, hle⟩ := hbd v hv wM hwM hvΓ
  refine ⟨hfin, hle.trans ?_⟩
  have hC_le : max (c₀ * (C_sf1 * (B + 1)) * Real.sqrt 2 ^ |s| * I_d)
      (c₀ * ((C_sf2 * (B + 1)) * C_sep ^ (T_off + R_off)) * I_T) + 1 ≤ C_0 * (B + 1) := by
    have h1 : c₀ * (C_sf1 * (B + 1)) * Real.sqrt 2 ^ |s| * I_d = K₁ * (B + 1) := by
      dsimp only [K₁]; ring
    have h2 : c₀ * ((C_sf2 * (B + 1)) * C_sep ^ (T_off + R_off)) * I_T = K₂ * (B + 1) := by
      dsimp only [K₂]; ring
    rw [h1, h2, ← max_mul_of_nonneg K₁ K₂ (by linarith : 0 ≤ B + 1)]
    dsimp only [C_0]
    nlinarith
  exact mul_le_mul_of_nonneg_right hC_le
    (add_nonneg (conicRadonSeminorm_nonneg _ _ _) (norm_nonneg _))

/-! ### Part 4: Uniform Taylor remainder and `classicalCompositionRemainder` via `(3.10)` -/

/-- Helper: `multiindexOrder (fun j => List.count j (List.ofFn t)) = n`. -/
private theorem multiindexOrder_list_count_ofFn {n : ℕ} (t : Fin n → Fin d) :
    multiindexOrder (fun j => List.count j (List.ofFn t)) = n := by
  have hcnt : ∀ (k : ℕ) (f : Fin k → Fin d) (j : Fin d),
      List.count j (List.ofFn f) = (Finset.univ.filter fun i : Fin k => f i = j).card := by
    intro k
    induction k with
    | zero => intro f j; simp
    | succ k ihk =>
        intro f j
        rw [List.ofFn_succ, List.count_cons, ihk (fun i => f i.succ) j]
        conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
        by_cases h : f 0 = j <;> simp [h, Nat.add_comm]
  unfold multiindexOrder
  simp_rw [hcnt n t]
  have h := Finset.card_eq_sum_card_fiberwise (f := t) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => by simp)
  simpa [Fintype.card_fin] using h.symm

/-- **Uniform Lemma 3.4 (explicit constant linear in `B`)**: for fixed `d, N, q`, there exists ONE
constant `C_T ≥ 0` (independent of `A` and `B`!) such that every `A ∈ C^N(ℝ^d; ℂ)` satisfying
`‖multiindexPartial γ A ξ‖ ≤ B * weight (q - |γ|) ξ` for all `|γ| ≤ N` satisfies
`‖taylorRemainder N A ξ θ‖ ≤ (C_T * B) * weight (q - N) ξ * weight (taylorMomentExponent N q) θ`! -/
theorem exists_taylorRemainder_uniform_const (d N : ℕ) (q : ℝ) :
    ∃ C_T ≥ 0, ∀ {B : ℝ}, 0 ≤ B →
      ∀ {A : EuclideanSpace ℝ (Fin d) → ℂ},
        ContDiff ℝ (N : ℕ) A →
        (∀ γ : Fin d → ℕ, multiindexOrder γ ≤ N → ∀ ξ,
          ‖multiindexPartial γ A ξ‖ ≤ B * weight (q - (multiindexOrder γ : ℝ)) ξ) →
        ∀ ξ θ : EuclideanSpace ℝ (Fin d),
          ‖taylorRemainder N A ξ θ‖ ≤
            (C_T * B) * weight (q - (N : ℝ)) ξ * weight (taylorMomentExponent N q) θ := by
  cases N with
  | zero =>
      refine ⟨Real.sqrt 2 ^ |q|, Real.rpow_nonneg (Real.sqrt_nonneg _) _,
        fun {B} hB {A} _ hgrowth ξ θ => ?_⟩
      have h0 : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
      have hpt : ∀ ζ, ‖A ζ‖ ≤ B * weight q ζ := fun ζ => by
        have h := hgrowth 0 (by omega) ζ
        rw [h0, Nat.cast_zero, sub_zero] at h
        simpa only [show (0 : Fin d → ℕ) = fun _ => 0 from rfl, multiindexPartial_zero] using h
      have h := norm_taylorRemainder_zero_le hB hpt ξ θ
      simpa only [Nat.cast_zero, sub_zero, mul_comm (Real.sqrt 2 ^ |q|) B] using h
  | succ n =>
      let M_near : ℝ := max ((1 / 2 : ℝ) ^ (q - ((n + 1 : ℕ) : ℝ)))
        ((3 / 2 : ℝ) ^ (q - ((n + 1 : ℕ) : ℝ)))
      have hMn0 : 0 ≤ M_near :=
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _).trans (le_max_left _ _)
      let K₁_unit : ℝ := ((d : ℝ) ^ (n + 1)) * M_near
      have hK1_0 : 0 ≤ K₁_unit := by positivity
      let B_far : ℝ := (3 : ℝ) ^ max q 0 * (2 : ℝ) ^ max (((n + 1 : ℕ) : ℝ) - q) 0
      let P_unit : ℝ := ∑ k ∈ Finset.range (n + 1), ∑ _α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k,
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - (k : ℝ))
      let K₂_unit : ℝ := B_far + P_unit
      have hK2_0 : 0 ≤ K₂_unit := add_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _)
      let C_T : ℝ := max K₁_unit K₂_unit
      have hCT0 : 0 ≤ C_T := hK1_0.trans (le_max_left _ _)
      refine ⟨C_T, hCT0, fun {B} hB {A} hA hgrowth ξ θ => ?_⟩
      have hw : 0 ≤ weight (q - ((n + 1 : ℕ) : ℝ)) ξ *
          weight (taylorMomentExponent (n + 1) q) θ :=
        mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)
      by_cases hnear : ‖θ‖ ≤ (1 / 2 : ℝ) * bracket ξ
      · have hderiv : ∀ ζ, ‖iteratedFDeriv ℝ (n + 1) A ζ‖ ≤
            (((d : ℝ) ^ (n + 1)) * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ζ := by
          intro ζ
          have hsum := norm_iteratedFDeriv_le_sum_multiindexPartial_of_contDiff hA ζ
          refine hsum.trans ?_
          have hcard : (Finset.univ : Finset (Fin (n + 1) → Fin d)).card = d ^ (n + 1) := by
            simp [Fintype.card_pi, Fintype.card_fin]
          calc
            (∑ t : Fin (n + 1) → Fin d,
                ‖multiindexPartial (fun j => List.count j (List.ofFn t)) A ζ‖)
                ≤ ∑ _t : Fin (n + 1) → Fin d, B * weight (q - ((n + 1 : ℕ) : ℝ)) ζ := by
                  refine Finset.sum_le_sum fun t _ => ?_
                  have hord : multiindexOrder (fun j => List.count j (List.ofFn t)) = n + 1 :=
                    multiindexOrder_list_count_ofFn t
                  simpa only [hord] using hgrowth _ hord.le ζ
            _ = (((d : ℝ) ^ (n + 1)) * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ζ := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
        have hline : ContDiff ℝ (n + 1 : ℕ) (fun t : ℝ => A (ξ + t • θ)) :=
          hA.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        have hlinebound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖iteratedDerivWithin (n + 1) (fun s : ℝ => A (ξ + s • θ)) (Set.Icc 0 1) t‖ ≤
              (K₁_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * ‖θ‖ ^ (n + 1) := by
          intro t ht
          rw [iteratedDerivWithin_affineLine_of_contDiff hA le_rfl ξ θ t ht]
          calc
            ‖iteratedFDeriv ℝ (n + 1) A (ξ + t • θ) (fun _ : Fin (n + 1) => θ)‖
                ≤ ‖iteratedFDeriv ℝ (n + 1) A (ξ + t • θ)‖ * ‖θ‖ ^ (n + 1) := by
                  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
                    (iteratedFDeriv ℝ (n + 1) A (ξ + t • θ)).le_opNorm (fun _ => θ)
            _ ≤ ((((d : ℝ) ^ (n + 1)) * B) * weight (q - ((n + 1 : ℕ) : ℝ)) (ξ + t • θ)) * ‖θ‖ ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right (hderiv _) (pow_nonneg (norm_nonneg θ) _)
            _ ≤ ((((d : ℝ) ^ (n + 1)) * B) * (M_near * weight (q - ((n + 1 : ℕ) : ℝ)) ξ)) * ‖θ‖ ^ (n + 1) := by
                  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg θ) _)
                  exact mul_le_mul_of_nonneg_left (weight_near_segment_le _ ξ θ t hnear ht) (by positivity)
            _ = (K₁_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * ‖θ‖ ^ (n + 1) := by
                  dsimp only [K₁_unit]; ring
        have htaylor := taylor_mean_remainder_bound (by norm_num : (0 : ℝ) ≤ 1)
          hline.contDiffOn (by constructor <;> norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hlinebound
        rw [taylorWithinEval_affineLine_eq_taylorPolynomial hA ξ θ] at htaylor
        have hbefore : ‖taylorRemainder (n + 1) A ξ θ‖ ≤
            ((K₁_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * ‖θ‖ ^ (n + 1)) / (n.factorial : ℝ) := by
          simpa only [one_smul, sub_zero, one_pow, mul_one, taylorRemainder] using htaylor
        have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_iff.mpr (Nat.factorial_pos n))
        have hpow : ‖θ‖ ^ (n + 1) ≤ weight (taylorMomentExponent (n + 1) q) θ := by
          calc
            ‖θ‖ ^ (n + 1) ≤ bracket θ ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg θ) (norm_le_bracket θ) _
            _ = weight ((n + 1 : ℕ) : ℝ) θ := (Real.rpow_natCast _ _).symm
            _ ≤ _ := weight_mono (natCast_le_taylorMomentExponent (n + 1) q) θ
        have hnum_nn : 0 ≤ (K₁_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * ‖θ‖ ^ (n + 1) :=
          mul_nonneg (mul_nonneg (mul_nonneg hK1_0 hB) (weight_nonneg _ _)) (pow_nonneg (norm_nonneg θ) _)
        calc
          ‖taylorRemainder (n + 1) A ξ θ‖
              ≤ (K₁_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * ‖θ‖ ^ (n + 1) :=
                hbefore.trans (div_le_self hnum_nn hfac)
          _ ≤ (K₁_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ :=
                mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hK1_0 hB) (weight_nonneg _ _))
          _ ≤ (C_T * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ := by
                have h1 : K₁_unit * B ≤ C_T * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hw
      · have hfar : bracket ξ ≤ 2 * ‖θ‖ := by linarith only [lt_of_not_ge hnear]
        have h0 : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
        have hpt0 : ‖A (ξ + θ)‖ ≤ B * weight q (ξ + θ) := by
          have h := hgrowth 0 (by omega) (ξ + θ)
          rw [h0, Nat.cast_zero, sub_zero] at h
          simpa only [show (0 : Fin d → ℕ) = fun _ => 0 from rfl, multiindexPartial_zero] using h
        have hpoly : ‖taylorPolynomial (n + 1) A ξ θ‖ ≤
            (P_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ := by
          calc
            ‖taylorPolynomial (n + 1) A ξ θ‖
                ≤ ∑ k ∈ Finset.range (n + 1), ∑ α ∈ Finset.piAntidiag Finset.univ k,
                    ‖taylorMultiindexCoefficient α θ • multiindexPartial α A ξ‖ :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
            _ ≤ ∑ k ∈ Finset.range (n + 1), ∑ _α ∈ Finset.piAntidiag Finset.univ k,
                    (B * (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - (k : ℝ))) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ *
                      weight (taylorMomentExponent (n + 1) q) θ := by
                  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun α hα => ?_
                  have hdeg : multiindexOrder α = k := (mem_taylorPolynomial_degree α k).mp hα
                  have hkN : k ≤ n + 1 := (Finset.mem_range.mp hk).le
                  rw [norm_smul]
                  calc
                    ‖taylorMultiindexCoefficient α θ‖ * ‖multiindexPartial α A ξ‖
                        ≤ weight (k : ℝ) θ * (B * weight (q - (k : ℝ)) ξ) :=
                          mul_le_mul (by simpa only [hdeg] using norm_taylorMultiindexCoefficient_le α θ)
                            (by simpa only [hdeg] using hgrowth α (by omega) ξ)
                            (norm_nonneg _) (weight_nonneg _ _)
                    _ = B * (weight (k : ℝ) θ * weight (q - (k : ℝ)) ξ) := by ring
                    _ ≤ B * ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) - (k : ℝ)) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ *
                          weight (taylorMomentExponent (n + 1) q) θ) :=
                          mul_le_mul_of_nonneg_left
                            (weight_taylor_monomial_far_bound (n + 1) k q ξ θ hkN hfar) hB
                    _ = _ := by ring
            _ = (P_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ := by
                  dsimp only [P_unit]
                  simp only [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun α _ => ?_
                  ring
        calc
          ‖taylorRemainder (n + 1) A ξ θ‖
              ≤ ‖A (ξ + θ)‖ + ‖taylorPolynomial (n + 1) A ξ θ‖ := norm_sub_le _ _
          _ ≤ B * (B_far * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ) +
                (P_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ :=
                add_le_add (hpt0.trans (mul_le_mul_of_nonneg_left
                  (weight_add_le_taylor_far (n + 1) q ξ θ hfar) hB)) hpoly
          _ = (K₂_unit * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ := by
                dsimp only [K₂_unit]; ring
          _ ≤ (C_T * B) * weight (q - ((n + 1 : ℕ) : ℝ)) ξ * weight (taylorMomentExponent (n + 1) q) θ := by
                have h1 : K₂_unit * B ≤ C_T * B := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hw

/-- Exact spatial-Fourier integral formula `(3.10)` for `classicalCompositionRemainder N m₁ q a`
whenever `a` has compact spatial support `K`. -/
theorem classicalCompositionRemainder_eq_spatialFourier_integral
    {m₁ m₂ : ℝ} {q a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hq : IsClassicalSymbol m₁ q) (ha : IsClassicalSymbol m₂ a)
    (hK : HasCompactSpatialSupport a K) (N : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    classicalCompositionRemainder N m₁ q a x ξ =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ, Fourier.planeWave θ x * taylorRemainder N (q x) ξ θ * spatialFourier a θ ξ := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := spatialSliceSchwartz ha hK ξ
  have hφ_toDist : Barron.BoundedContinuousFunction.toTemperedDistribution volume
      (ha.spatialPartialBCF 0 ξ) = (φ : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) := by
    ext ψ
    rw [Barron.BoundedContinuousFunction.toTemperedDistribution_apply, SchwartzMap.coe_apply]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero,
        φ, spatialSliceSchwartz_apply, smul_eq_mul, mul_comm]
  -- Step 1: `(q # a)(x, ξ) = (2π)^{-d} ∫ e^{i x·θ} q(x, ξ + θ) (spatialFourier a θ ξ) dθ`
  have hcomp_eq : classicalCompositionSymbol m₁ q a x ξ =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ, Fourier.planeWave θ x * q x (ξ + θ) * spatialFourier a θ ξ := by
    have hdist := classicalCompositionSymbol_slice_toDistribution hq ha ξ
    rw [hφ_toDist, classicalQuantizationDistributionCLM_coe] at hdist
    have hbcf : (isClassicalSymbol_classicalCompositionSymbol hq ha).spatialPartialBCF 0 ξ =
        classicalQuantizationBCF (hq.frequency_translate ξ) φ := by
      apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
      rw [hdist]
      ext ψ
      rw [SchwartzMap.coe_apply, Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [classicalQuantizationSchwartzCLM_apply, classicalQuantizationBCF_apply,
          smul_eq_mul]
    have hpt := congrArg (fun f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ => f x) hbcf
    simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero,
      classicalQuantizationBCF_apply] at hpt
    rw [hpt, classicalQuantization_eq_integral (hq.frequency_translate ξ) φ x]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      dsimp only [φ]
      rw [← spatialFourier_eq_angularFourier ha hK θ ξ]
      rfl
  -- Step 2: `D_x^γ a(x, ξ) = (2π)^{-d} ∫ e^{i x·θ} θ^γ (spatialFourier a θ ξ) dθ`
  have hderiv_eq : ∀ γ : Fin d → ℕ,
      Symbol.normalizedSpatialPartial γ a x ξ =
        ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
          ∫ θ, Fourier.planeWave θ x * monomial γ θ * spatialFourier a θ ξ := by
    intro γ
    have hmon_cl : IsClassicalSymbol (multiindexOrder γ : ℝ)
        (fun (_ : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℝ (Fin d)) => monomial γ η) :=
      (isFourierRadonSymbol_frequency_monomial (ρ := 0) le_rfl γ).1
    have hdist := ha.multiindexDeriv_spatialPartialBCF γ ξ
    rw [hφ_toDist, ← classicalQuantizationDistributionCLM_frequency_monomial γ,
      classicalQuantizationDistributionCLM_coe] at hdist
    have hbcf : (-Complex.I) ^ multiindexOrder γ • ha.spatialPartialBCF γ ξ =
        classicalQuantizationBCF hmon_cl φ := by
      apply Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume
      rw [← hdist]
      ext ψ
      rw [SchwartzMap.coe_apply, Barron.BoundedContinuousFunction.toTemperedDistribution_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [classicalQuantizationSchwartzCLM_apply, classicalQuantizationBCF_apply,
          smul_eq_mul]
    have hpt := congrArg (fun f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ => f x) hbcf
    change Symbol.normalizedSpatialPartial γ a x ξ = classicalQuantization hmon_cl φ x at hpt
    rw [hpt, classicalQuantization_eq_integral hmon_cl φ x]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      dsimp only [φ]
      rw [← spatialFourier_eq_angularFourier ha hK θ ξ]; rfl
  -- Step 3: Subtract `taylorSymbolPolynomial N q a x ξ` inside the integral!
  have hint_comp : Integrable (fun θ => Fourier.planeWave θ x * q x (ξ + θ) * spatialFourier a θ ξ) volume := by
    have h := integrable_classicalQuantization_integrand (hq.frequency_translate ξ) φ x
    refine h.congr (ae_of_all _ fun θ => ?_)
    dsimp only [φ]
    rw [← spatialFourier_eq_angularFourier ha hK θ ξ]
  have hint_term : ∀ γ : Fin d → ℕ,
      Integrable (fun θ => (taylorFactorialCoefficient γ * multiindexPartial γ (q x) ξ) *
        (Fourier.planeWave θ x * monomial γ θ * spatialFourier a θ ξ)) volume := by
    intro γ
    have hmon_cl : IsClassicalSymbol (multiindexOrder γ : ℝ)
        (fun (_ : EuclideanSpace ℝ (Fin d)) (η : EuclideanSpace ℝ (Fin d)) => monomial γ η) :=
      (isFourierRadonSymbol_frequency_monomial (ρ := 0) le_rfl γ).1
    have h := integrable_classicalQuantization_integrand hmon_cl φ x
    refine (h.congr (ae_of_all _ fun θ => ?_)).const_mul _
    dsimp only [φ]
    rw [← spatialFourier_eq_angularFourier ha hK θ ξ]
  have hpoly_eq : taylorSymbolPolynomial N q a x ξ =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ, Fourier.planeWave θ x * taylorPolynomial N (q x) ξ θ * spatialFourier a θ ξ := by
    unfold taylorSymbolPolynomial
    simp_rw [hderiv_eq]
    have hpull : (∑ γ : taylorIndexSet d N,
        taylorFactorialCoefficient γ.val *
          (multiindexPartial γ.val (q x) ξ *
            (((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
              ∫ θ, Fourier.planeWave θ x * monomial γ.val θ * spatialFourier a θ ξ))) =
        ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
          ∑ γ : taylorIndexSet d N,
            ∫ θ, (taylorFactorialCoefficient γ.val * multiindexPartial γ.val (q x) ξ) *
              (Fourier.planeWave θ x * monomial γ.val θ * spatialFourier a θ ξ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [integral_const_mul]; ring
    rw [hpull, ← integral_finset_sum _ (fun γ _ => hint_term γ.val)]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun θ => ?_
    dsimp only
    rw [taylorPolynomial_eq_sum_taylorIndexSet N (q x) ξ θ, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_attach (taylorIndexSet d N)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Complex.real_smul, show (taylorMultiindexCoefficient γ.val θ : ℂ) =
      taylorFactorialCoefficient γ.val * monomial γ.val θ by
        simp only [taylorMultiindexCoefficient, taylorFactorialCoefficient, monomial, div_eq_mul_inv]
        push_cast; ring]
    ring
  rw [classicalCompositionRemainder, hcomp_eq, hpoly_eq, ← mul_sub]
  have hint_poly : Integrable (fun θ => Fourier.planeWave θ x * taylorPolynomial N (q x) ξ θ *
      spatialFourier a θ ξ) volume := by
    refine (integrable_finset_sum Finset.univ (fun (γ : taylorIndexSet d N) _ => hint_term γ.val)).congr
      (ae_of_all _ fun θ => ?_)
    dsimp only
    rw [taylorPolynomial_eq_sum_taylorIndexSet N (q x) ξ θ, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_attach (taylorIndexSet d N)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Complex.real_smul, show (taylorMultiindexCoefficient γ.val θ : ℂ) =
      taylorFactorialCoefficient γ.val * monomial γ.val θ by
        simp only [taylorMultiindexCoefficient, taylorFactorialCoefficient, monomial, div_eq_mul_inv]
        push_cast; ring]
    ring
  rw [← integral_sub hint_comp hint_poly]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun θ => by unfold taylorRemainder; ring

/-- Helper: complex scalar multiplication commutes with `multiindexPartial`. -/
private theorem multiindexPartial_smul (c : ℂ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) {α : Fin d → ℕ} :
    multiindexPartial α (fun x => c * f x) = fun x => c * multiindexPartial α f x := by
  let L : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  exact multiindexPartial_clm L α hf

/-- Helper: real scalar multiplication commutes with `multiindexPartial`. -/
private theorem multiindexPartial_smul_real (r : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ f) {α : Fin d → ℕ} :
    multiindexPartial α (fun x => r • f x) = fun x => r • multiindexPartial α f x := by
  simpa only [Complex.real_smul] using multiindexPartial_smul (r : ℂ) hf (α := α)

/-- Helper: `‖monomial α θ‖ ≤ ⟨θ⟩^{|α|}`. -/
private theorem norm_monomial_le_weight (α : Fin d → ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    ‖monomial α θ‖ ≤ weight (multiindexOrder α : ℝ) θ := by
  unfold monomial multiindexOrder
  rw [norm_prod]
  calc
    ∏ j : Fin d, ‖(θ j : ℂ) ^ α j‖
        ≤ ∏ j : Fin d, bracket θ ^ α j := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          rw [norm_pow, Complex.norm_real]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((PiLp.norm_apply_le θ j).trans (norm_le_bracket θ)) _
    _ = bracket θ ^ (∑ j : Fin d, α j) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = weight ((∑ j : Fin d, α j : ℕ) : ℝ) θ := by
          rw [weight, Real.rpow_natCast]

/-- Helper: any word of `productCoordinatePartial` on a smooth function equals the corresponding
`mixedPartial` counted by occurrences of `.inl j` and `.inr j`. -/
private theorem productCoordinate_word_eq_mixedPartial
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (l : List (Fin d ⊕ Fin d))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    (((l.map (productCoordinatePartial (F := ℂ))).prod) f) x ξ =
      mixedPartial (fun j => (l.filter fun e => decide (e = Sum.inl j)).length)
        (fun j => (l.filter fun e => decide (e = Sum.inr j)).length) f x ξ := by
  induction l generalizing x ξ with
  | nil =>
      change f x ξ = mixedPartial 0 0 f x ξ
      simp only [mixedPartial, show (0 : Fin d → ℕ) = fun _ => 0 from rfl, multiindexPartial_zero]
  | cons e l ih =>
      simp only [List.map_cons, List.prod_cons]
      have hprev : (((l.map (productCoordinatePartial (F := ℂ))).prod) f) =
          mixedPartial (fun j => (l.filter fun e => decide (e = Sum.inl j)).length)
            (fun j => (l.filter fun e => decide (e = Sum.inr j)).length) f := by
        funext y η; exact ih y η
      change productCoordinatePartial e (((l.map (productCoordinatePartial (F := ℂ))).prod) f) x ξ = _
      rw [hprev]
      cases e with
      | inl j =>
          change coordinatePartial j
            (fun z => mixedPartial (fun i => (l.filter fun e => decide (e = Sum.inl i)).length)
              (fun i => (l.filter fun e => decide (e = Sum.inr i)).length) f z ξ) x = _
          have h1 : coordinatePartial j
              (fun z => mixedPartial (fun i => (l.filter fun e => decide (e = Sum.inl i)).length)
                (fun i => (l.filter fun e => decide (e = Sum.inr i)).length) f z ξ) x =
              mixedPartial (Pi.single j 1) 0
                (mixedPartial (fun i => (l.filter fun e => decide (e = Sum.inl i)).length)
                  (fun i => (l.filter fun e => decide (e = Sum.inr i)).length) f) x ξ := by
            simp only [mixedPartial, show (0 : Fin d → ℕ) = fun _ => 0 from rfl,
              multiindexPartial_zero, multiindexPartial_single_one]
            rfl
          rw [h1, mixedPartial_mixedPartial hf]
          congr 1
          · funext i
            simp only [Pi.add_apply, List.filter_cons, decide_eq_true_eq, Sum.inl.injEq, Pi.single_apply]
            by_cases h : i = j
            · subst h; simp [Nat.add_comm]
            · have hne : j ≠ i := Ne.symm h; simp [h, hne]
          · funext i
            simp only [Pi.add_apply, Pi.zero_apply, zero_add, List.filter_cons, decide_eq_true_eq,
              reduceCtorEq, ↓reduceIte]
      | inr j =>
          change coordinatePartial j
            (mixedPartial (fun i => (l.filter fun e => decide (e = Sum.inl i)).length)
              (fun i => (l.filter fun e => decide (e = Sum.inr i)).length) f x) ξ = _
          have h1 : coordinatePartial j
              (mixedPartial (fun i => (l.filter fun e => decide (e = Sum.inl i)).length)
                (fun i => (l.filter fun e => decide (e = Sum.inr i)).length) f x) ξ =
              mixedPartial 0 (Pi.single j 1)
                (mixedPartial (fun i => (l.filter fun e => decide (e = Sum.inl i)).length)
                  (fun i => (l.filter fun e => decide (e = Sum.inr i)).length) f) x ξ := by
            simp only [mixedPartial, show (0 : Fin d → ℕ) = fun _ => 0 from rfl,
              multiindexPartial_zero, multiindexPartial_single_one]
            rfl
          rw [h1, mixedPartial_mixedPartial hf]
          congr 1
          · funext i
            simp only [Pi.add_apply, Pi.zero_apply, zero_add, List.filter_cons, decide_eq_true_eq,
              reduceCtorEq, ↓reduceIte]
          · funext i
            simp only [Pi.add_apply, List.filter_cons, decide_eq_true_eq, Sum.inr.injEq, Pi.single_apply]
            by_cases h : i = j
            · subst h; simp [Nat.add_comm]
            · have hne : j ≠ i := Ne.symm h; simp [h, hne]

/-- Helper: `((List.ofFn t).filter (fun x => decide (x = e))).length = (Finset.univ.filter fun i => t i = e).card`. -/
private theorem list_filter_ofFn_length {n : ℕ} {α : Type*} (t : Fin n → α) (e : α) :
    ((List.ofFn t).filter fun x => decide (x = e)).length =
      (Finset.univ.filter fun i : Fin n => t i = e).card := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, List.filter_cons]
      conv_rhs => rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
      by_cases h : t 0 = e
      · simp [h, ih (fun i => t i.succ), Nat.add_comm]
      · simp [h, ih (fun i => t i.succ)]

/-- Helper: canonical product-coordinate word realizing `mixedPartial α β`. -/
private theorem productCoordinate_word_eq_mixedPartial_std
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (α β : Fin d → ℕ)
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    ((((((List.finRange d).flatMap fun j => List.replicate (α j) j).map Sum.inl ++
        ((List.finRange d).flatMap fun j => List.replicate (β j) j).map Sum.inr).map
        (productCoordinatePartial (F := ℂ))).prod) f) x ξ =
      mixedPartial α β f x ξ := by
  rw [productCoordinate_word_eq_mixedPartial hf]
  have hfilt_flat : ∀ (γ : Fin d → ℕ) (l : List (Fin d)) (j : Fin d),
      l.Nodup → ((l.flatMap fun i => List.replicate (γ i) i).filter fun i => decide (i = j)).length =
        if j ∈ l then γ j else 0 := by
    intro γ l j
    induction l with
    | nil => intro _; simp
    | cons a l' ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.filter_append, List.length_append, ih hnd.2]
        have hrep : ((List.replicate (γ a) a).filter fun i => decide (i = j)).length =
            if a = j then γ a else 0 := by
          by_cases haj : a = j
          · subst haj; simp
          · simp [haj]
        rw [hrep]
        by_cases hja : j = a
        · subst hja; simp [hnd.1]
        · have haj : a ≠ j := Ne.symm hja
          simp [hja, haj]
  have hfilt_inl : ∀ (l : List (Fin d)) (j : Fin d),
      ((l.map (Sum.inl (β := Fin d))).filter fun e => decide (e = Sum.inl j)).length =
        (l.filter fun i => decide (i = j)).length := by
    intro l j
    induction l with
    | nil => simp
    | cons a l' ih =>
        simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, Sum.inl.injEq]
        by_cases h : a = j <;> simp [h, ih]
  have hfilt_inr : ∀ (l : List (Fin d)) (j : Fin d),
      ((l.map (Sum.inr (α := Fin d))).filter fun e => decide (e = Sum.inr j)).length =
        (l.filter fun i => decide (i = j)).length := by
    intro l j
    induction l with
    | nil => simp
    | cons a l' ih =>
        simp only [List.map_cons, List.filter_cons, decide_eq_true_eq, Sum.inr.injEq]
        by_cases h : a = j <;> simp [h, ih]
  have hfilt_inl_inr : ∀ (l : List (Fin d)) (j : Fin d),
      ((l.map (Sum.inr (α := Fin d))).filter fun e => decide (e = Sum.inl j)).length = 0 := by
    intro l j; induction l with
    | nil => simp
    | cons a l' ih => simp [List.map_cons, ih]
  have hfilt_inr_inl : ∀ (l : List (Fin d)) (j : Fin d),
      ((l.map (Sum.inl (β := Fin d))).filter fun e => decide (e = Sum.inr j)).length = 0 := by
    intro l j; induction l with
    | nil => simp
    | cons a l' ih => simp [List.map_cons, ih]
  congr 1
  · funext j
    rw [List.filter_append, List.length_append, hfilt_inl, hfilt_inl_inr, add_zero,
      hfilt_flat α (List.finRange d) j (List.nodup_finRange d), if_pos (List.mem_finRange j)]
  · funext j
    rw [List.filter_append, List.length_append, hfilt_inr_inl, zero_add, hfilt_inr,
      hfilt_flat β (List.finRange d) j (List.nodup_finRange d), if_pos (List.mem_finRange j)]

/-- Helper: restricting to the first variable cannot increase the native derivative norm. -/
private theorem norm_iteratedFDeriv_slice_fst_le
    {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X × Y → F} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : X) (y : Y) :
    ‖iteratedFDeriv ℝ n (fun z => f (z, y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (x, y)‖ := by
  rw [iteratedFDeriv_slice_fst hf]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ X Y)

/-- Helper: joint smoothness of `(θ, ξ) ↦ spatialFourier a θ ξ` for compactly supported `a`. -/
private theorem contDiff_spatialFourier_joint {m₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m₂ a) (hK : HasCompactSpatialSupport a K) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      spatialFourier a p.1 p.2) := by
  have hK_fin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
  let E := EuclideanSpace ℝ (Fin d)
  let body : (E × E) × E → ℂ :=
    fun q => Complex.exp (-Complex.I * (inner ℝ q.2 q.1.1 : ℂ)) * a q.2 q.1.2
  have hrew : (fun p : E × E => spatialFourier a p.1 p.2) =
      fun p => ∫ y, body (p, y) ∂(volume.restrict K) := by
    funext p; unfold spatialFourier
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy; dsimp only [body]; rw [hK.2 y hy p.2, mul_zero]
  rw [hrew]
  have hinner : ContDiff ℝ ∞ (fun q : (E × E) × E => inner ℝ q.2 q.1.1) :=
    (contDiff_snd (E := E × E) (F := E)).inner ℝ
      ((contDiff_fst (E := E) (F := E)).comp (contDiff_fst (E := E × E) (F := E)))
  have hphase : ContDiff ℝ ∞ (fun q : (E × E) × E => Complex.exp (-Complex.I * (inner ℝ q.2 q.1.1 : ℂ))) :=
    Complex.contDiff_exp.comp ((contDiff_const (c := -Complex.I)).mul
      (Complex.ofRealCLM.contDiff.comp hinner))
  have ha_comp : ContDiff ℝ ∞ (fun q : (E × E) × E => a q.2 q.1.2) :=
    ha.1.comp ((contDiff_snd (E := E × E) (F := E)).prodMk
      ((contDiff_snd (E := E) (F := E)).comp (contDiff_fst (E := E × E) (F := E))))
  have hbody : ContDiff ℝ ∞ body := hphase.mul ha_comp
  refine ParameterIntegral.contDiff_integral (F := fun p y => body (p, y))
    (fun y => hbody.comp (contDiff_id.prodMk (contDiff_const (c := y))))
    (fun k p => ?_) (fun k p₀ => ?_)
  · have h1 : Continuous (iteratedFDeriv ℝ k body) :=
      hbody.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    let R := ContinuousMultilinearMap.compContinuousLinearMapL (G := ℂ)
      (fun _ : Fin k => ContinuousLinearMap.inl ℝ (E × E) E)
    have hcont : Continuous (fun y => R (iteratedFDeriv ℝ k body (p, y))) :=
      R.continuous.comp (h1.comp ((continuous_const (y := p)).prodMk continuous_id))
    exact (hcont.congr fun y => (iteratedFDeriv_slice_fst hbody k p y).symm).aestronglyMeasurable
  · refine ⟨closedBall p₀ 1, closedBall_mem_nhds p₀ zero_lt_one, ?_⟩
    have h1 : Continuous (iteratedFDeriv ℝ k body) :=
      hbody.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    obtain ⟨M_k, hMk⟩ := ((isCompact_closedBall p₀ 1).prod hK.1).exists_bound_of_continuousOn
      h1.continuousOn
    refine ⟨fun _ => max M_k 0, integrable_const _, (ae_restrict_mem hK.1.isClosed.measurableSet).mono
      fun y hy z hz => ?_⟩
    exact (norm_iteratedFDeriv_slice_fst_le hbody k z y).trans
      ((hMk (z, y) ⟨hz, hy⟩).trans (le_max_left _ _))

/-- Helper: smoothness of `η ↦ spatialFourier a θ η` for compactly supported `a ∈ S^{m₂}_{1,0}`. -/
private theorem contDiff_spatialFourier_compact {m₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m₂ a) (hK : HasCompactSpatialSupport a K)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun η => spatialFourier a θ η) := by
  have h1 : ContDiff ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => (θ, η)) :=
    (contDiff_const (c := θ)).prodMk contDiff_id
  have h2 := (contDiff_spatialFourier_joint ha hK).comp h1
  exact h2

/-- Helper: `multiindexPartial β (fun η => spatialFourier a θ η) ξ = spatialFourier (fun x => multiindexPartial β (a x)) θ ξ`
for compactly supported `a ∈ S^{m₂}_{1,0}`. -/
private theorem multiindexPartial_spatialFourier {m₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (ha : IsClassicalSymbol m₂ a) (hK : HasCompactSpatialSupport a K)
    (β : Fin d → ℕ) (θ ξ : EuclideanSpace ℝ (Fin d)) :
    multiindexPartial β (fun η => spatialFourier a θ η) ξ =
      spatialFourier (fun x => multiindexPartial β (a x)) θ ξ := by
  have hK_fin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.1.measure_lt_top⟩
  have hrew : (fun η => spatialFourier a θ η) = fun η =>
      ∫ y, Complex.exp (-Complex.I * (inner ℝ y θ : ℂ)) * a y η ∂(volume.restrict K) := by
    funext η; unfold spatialFourier
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy; rw [hK.2 y hy η, mul_zero]
  have hrew2 : spatialFourier (fun x => multiindexPartial β (a x)) θ ξ =
      ∫ y, Complex.exp (-Complex.I * (inner ℝ y θ : ℂ)) * multiindexPartial β (a y) ξ
        ∂(volume.restrict K) := by
    unfold spatialFourier
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro y hy
    have hfun : a y = 0 := funext (hK.2 y hy)
    rw [hfun, multiindexPartial_zero_function]; simp
  rw [hrew, hrew2]
  let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p y => Complex.exp (-Complex.I * (inner ℝ y θ : ℂ)) * a y p.2
  have hF_sm : ∀ y, ContDiff ℝ ∞ (fun p => F p y) := fun y =>
    (contDiff_const.mul (ha.contDiff_frequency y)).comp contDiff_snd
  let body : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℂ :=
    fun q => F q.1 q.2
  have hjoint : ContDiff ℝ ∞ body :=
    (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)))).mul
      (ha.1.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
  have hF_meas : ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable (fun y => iteratedFDeriv ℝ n (fun z => F z y) p) (volume.restrict K) := by
    intro n p
    have h1 : Continuous (iteratedFDeriv ℝ n body) :=
      hjoint.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    let R := ContinuousMultilinearMap.compContinuousLinearMapL (G := ℂ)
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    have hcont : Continuous (fun y => R (iteratedFDeriv ℝ n body (p, y))) :=
      R.continuous.comp (h1.comp (continuous_const.prodMk continuous_id))
    exact (hcont.congr fun y => (iteratedFDeriv_slice_fst hjoint n p y).symm).aestronglyMeasurable
  have hF_dom : ∀ (n : ℕ) (p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ∃ s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), s ∈ 𝓝 p₀ ∧
        ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b (volume.restrict K) ∧
          ∀ᵐ y ∂(volume.restrict K), ∀ p ∈ s,
            ‖iteratedFDeriv ℝ n (fun z => F z y) p‖ ≤ b y := by
    intro n p₀
    refine ⟨closedBall p₀ 1, closedBall_mem_nhds p₀ zero_lt_one, ?_⟩
    have h1 : Continuous (iteratedFDeriv ℝ n body) :=
      hjoint.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    obtain ⟨M_k, hMk⟩ := ((isCompact_closedBall p₀ 1).prod hK.1).exists_bound_of_continuousOn
      h1.continuousOn
    refine ⟨fun _ => max M_k 0, integrable_const _, (ae_restrict_mem hK.1.isClosed.measurableSet).mono
      fun y hy p hp => ?_⟩
    exact (norm_iteratedFDeriv_slice_fst_le hjoint n p y).trans
      ((hMk (p, y) ⟨hp, hy⟩).trans (le_max_left _ _))
  have hmp := mixedPartial_parameterIntegral hF_sm hF_meas hF_dom 0 β 0 ξ
  simp only [mixedPartial, Pi.zero_def, multiindexPartial_zero, F] at hmp
  rw [hmp]
  apply integral_congr_ae
  exact ae_of_all _ fun y => congrFun (multiindexPartial_smul
    (Complex.exp (-Complex.I * (inner ℝ y θ : ℂ))) (ha.contDiff_frequency y)) ξ

/-- Helper: `mixedPartial γ δ` commutes with `taylorRemainder N (q ·) · θ`. -/
private theorem mixedPartial_taylorRemainder {m₁ : ℝ}
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hq : IsClassicalSymbol m₁ q) (N : ℕ)
    (γ δ : Fin d → ℕ) (z η θ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial γ δ (fun y ζ => taylorRemainder N (q y) ζ θ) z η =
      taylorRemainder N (fun ζ => mixedPartial γ δ q z ζ) η θ := by
  unfold mixedPartial
  have h1 : ∀ y : EuclideanSpace ℝ (Fin d),
      multiindexPartial δ (fun ζ => taylorRemainder N (q y) ζ θ) η =
        taylorRemainder N (fun ζ => multiindexPartial δ (q y) ζ) η θ := by
    intro y
    unfold taylorRemainder
    have hsm_y := hq.contDiff_frequency y
    have hsm_p : ContDiff ℝ ∞ (fun ζ => taylorPolynomial N (q y) ζ θ) := by
      have hrew : (fun ζ => taylorPolynomial N (q y) ζ θ) =
          fun ζ => ∑ κ ∈ taylorIndexSet d N, taylorMultiindexCoefficient κ θ • multiindexPartial κ (q y) ζ := by
        funext ζ; exact taylorPolynomial_eq_sum_taylorIndexSet N (q y) ζ θ
      rw [hrew]
      exact ContDiff.sum fun κ _ =>
        (contDiff_const (c := taylorMultiindexCoefficient κ θ)).smul (contDiff_multiindexPartial κ hsm_y)
    have hsm_t : ContDiff ℝ ∞ (fun ζ => q y (ζ + θ)) :=
      hsm_y.comp (contDiff_id.add contDiff_const)
    have hsub : (fun ζ => q y (ζ + θ) - taylorPolynomial N (q y) ζ θ) =
        fun ζ => q y (ζ + θ) + (-1 : ℂ) * taylorPolynomial N (q y) ζ θ := by funext ζ; ring
    rw [hsub, congrFun (multiindexPartial_add_functions δ hsm_t (contDiff_const.mul hsm_p)) η,
      congrFun (multiindexPartial_comp_add_right δ θ (q y)) η,
      congrFun (multiindexPartial_smul (-1 : ℂ) hsm_p) η]
    have hpoly_d : multiindexPartial δ (fun ζ => taylorPolynomial N (q y) ζ θ) η =
        taylorPolynomial N (fun ζ => multiindexPartial δ (q y) ζ) η θ := by
      have hrew : (fun ζ => taylorPolynomial N (q y) ζ θ) =
          fun ζ => ∑ κ ∈ taylorIndexSet d N, taylorMultiindexCoefficient κ θ • multiindexPartial κ (q y) ζ := by
        funext ζ; exact taylorPolynomial_eq_sum_taylorIndexSet N (q y) ζ θ
      rw [hrew, taylorPolynomial_eq_sum_taylorIndexSet N _ η θ,
        congrFun (multiindexPartial_finset_sum (taylorIndexSet d N)
          (fun κ ζ => taylorMultiindexCoefficient κ θ • multiindexPartial κ (q y) ζ)
          (fun κ _ => (contDiff_const (c := taylorMultiindexCoefficient κ θ)).smul
            (contDiff_multiindexPartial κ hsm_y)) δ) η]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [congrFun (multiindexPartial_smul_real (taylorMultiindexCoefficient κ θ)
          (contDiff_multiindexPartial κ hsm_y)) η,
        ← congrFun (multiindexPartial_add δ κ hsm_y) η, add_comm δ κ,
        congrFun (multiindexPartial_add κ δ hsm_y) η]
    rw [hpoly_d]; ring
  simp_rw [h1]
  unfold taylorRemainder
  have hsm_qδ : ContDiff ℝ ∞ (Function.uncurry fun y ζ => multiindexPartial δ (q y) ζ) :=
    contDiff_multiindexPartial_snd δ hq.1
  have hsm_1 : ContDiff ℝ ∞ (fun y => multiindexPartial δ (q y) (η + θ)) :=
    hsm_qδ.comp (contDiff_id.prodMk (contDiff_const (c := η + θ)))
  have hsm_2 : ContDiff ℝ ∞ (fun y => taylorPolynomial N (fun ζ => multiindexPartial δ (q y) ζ) η θ) := by
    have hrew : (fun y => taylorPolynomial N (fun ζ => multiindexPartial δ (q y) ζ) η θ) =
        fun y => ∑ κ ∈ taylorIndexSet d N, taylorMultiindexCoefficient κ θ •
          multiindexPartial κ (fun ζ => multiindexPartial δ (q y) ζ) η := by
      funext y; exact taylorPolynomial_eq_sum_taylorIndexSet N _ η θ
    rw [hrew]
    refine ContDiff.sum fun κ _ => (contDiff_const (c := taylorMultiindexCoefficient κ θ)).smul ?_
    exact (contDiff_multiindexPartial_snd κ hsm_qδ).comp (contDiff_id.prodMk (contDiff_const (c := η)))
  have hsub : (fun y => multiindexPartial δ (q y) (η + θ) -
        taylorPolynomial N (fun ζ => multiindexPartial δ (q y) ζ) η θ) =
      fun y => multiindexPartial δ (q y) (η + θ) +
        (-1 : ℂ) * taylorPolynomial N (fun ζ => multiindexPartial δ (q y) ζ) η θ := by funext y; ring
  rw [hsub, congrFun (multiindexPartial_add_functions γ hsm_1 (contDiff_const.mul hsm_2)) z,
    congrFun (multiindexPartial_smul (-1 : ℂ) hsm_2) z]
  have hpoly_x : multiindexPartial γ (fun y => taylorPolynomial N (fun ζ => multiindexPartial δ (q y) ζ) η θ) z =
      taylorPolynomial N (fun ζ => multiindexPartial γ (fun y => multiindexPartial δ (q y) ζ) z) η θ := by
    have hrew : (fun y => taylorPolynomial N (fun ζ => multiindexPartial δ (q y) ζ) η θ) =
        fun y => ∑ κ ∈ taylorIndexSet d N, taylorMultiindexCoefficient κ θ •
          multiindexPartial κ (fun ζ => multiindexPartial δ (q y) ζ) η := by
      funext y; exact taylorPolynomial_eq_sum_taylorIndexSet N _ η θ
    rw [hrew, taylorPolynomial_eq_sum_taylorIndexSet N _ η θ,
      congrFun (multiindexPartial_finset_sum (taylorIndexSet d N)
        (fun κ y => taylorMultiindexCoefficient κ θ •
          multiindexPartial κ (fun ζ => multiindexPartial δ (q y) ζ) η)
        (fun κ _ => (contDiff_const (c := taylorMultiindexCoefficient κ θ)).smul
          ((contDiff_multiindexPartial_snd κ hsm_qδ).comp
            (contDiff_id.prodMk (contDiff_const (c := η))))) γ) z]
    refine Finset.sum_congr rfl fun κ _ => ?_
    have hsm_κ : ContDiff ℝ ∞ (fun y => multiindexPartial κ (fun ζ => multiindexPartial δ (q y) ζ) η) :=
      (contDiff_multiindexPartial_snd κ hsm_qδ).comp (contDiff_id.prodMk (contDiff_const (c := η)))
    rw [congrFun (multiindexPartial_smul_real (taylorMultiindexCoefficient κ θ) hsm_κ) z]
    congr 1
    exact multiindexPartial_fst_snd_comm hsm_qδ γ κ z η
  rw [hpoly_x]; ring

/-- Helper: Leibniz expansion of `mixedPartial γ δ` on the composition remainder integrand
`G(y, ζ, θ) = e^{i y·θ} · taylorRemainder N (q y) ζ θ · spatialFourier a θ ζ`. -/
private theorem mixedPartial_compositionIntegrand_formula {m₁ m₂ : ℝ}
    {q a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hq : IsClassicalSymbol m₁ q) (ha : IsClassicalSymbol m₂ a) (hKa : HasCompactSpatialSupport a K)
    (N : ℕ) (γ δ : Fin d → ℕ) (z η θ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial γ δ (fun y ζ => Fourier.planeWave θ y * taylorRemainder N (q y) ζ θ *
        spatialFourier a θ ζ) z η =
      ((multiindexLeibnizTerms δ).map fun q_i =>
        ((multiindexLeibnizTerms γ).map fun p_i =>
          ((Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ z) *
            taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q z ζ) η θ) *
          spatialFourier (fun y => multiindexPartial q_i.2 (a y)) θ η).sum).sum := by
  have hsf_sm := contDiff_spatialFourier_compact ha hKa θ
  have hsm_tr : ContDiff ℝ ∞ (Function.uncurry fun y ζ => taylorRemainder N (q y) ζ θ) :=
    (contDiff_taylorRemainder_joint_parameter hq.1 N).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  unfold mixedPartial
  have hζ : ∀ y : EuclideanSpace ℝ (Fin d),
      multiindexPartial δ (fun ζ => Fourier.planeWave θ y * taylorRemainder N (q y) ζ θ *
          spatialFourier a θ ζ) η =
        ((multiindexLeibnizTerms δ).map fun q_i =>
          (Fourier.planeWave θ y *
            taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ) *
          spatialFourier (fun w => multiindexPartial q_i.2 (a w)) θ η).sum := by
    intro y
    have hsm_l : ContDiff ℝ ∞ (fun ζ => Fourier.planeWave θ y * taylorRemainder N (q y) ζ θ) :=
      contDiff_const.mul (hsm_tr.comp (contDiff_const.prodMk contDiff_id))
    have hmul_fn : (fun ζ => Fourier.planeWave θ y * taylorRemainder N (q y) ζ θ *
        spatialFourier a θ ζ) = fun ζ =>
        ContinuousLinearMap.mul ℝ ℂ (Fourier.planeWave θ y * taylorRemainder N (q y) ζ θ)
          (spatialFourier a θ ζ) := rfl
    rw [hmul_fn, congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) δ hsm_l hsf_sm) η]
    congr 1
    refine List.map_congr_left fun q_i _ => ?_
    change multiindexPartial q_i.1 (fun ζ => Fourier.planeWave θ y * taylorRemainder N (q y) ζ θ) η *
        multiindexPartial q_i.2 (fun ζ => spatialFourier a θ ζ) η = _
    have htr_y : ContDiff ℝ ∞ (fun ζ => taylorRemainder N (q y) ζ θ) :=
      hsm_tr.comp (contDiff_const.prodMk contDiff_id)
    rw [congrFun (multiindexPartial_smul (Fourier.planeWave θ y) htr_y) η,
      multiindexPartial_spatialFourier ha hKa q_i.2 θ η]
    have h0 := mixedPartial_taylorRemainder hq N 0 q_i.1 y η θ
    simp only [mixedPartial, Pi.zero_def, multiindexPartial_zero] at h0
    rw [h0]
  simp_rw [hζ]
  have hpw_d : ∀ (α₀ : Fin d → ℕ),
      multiindexPartial α₀ (Fourier.planeWave θ) z =
        Complex.I ^ multiindexOrder α₀ * monomial α₀ θ * Fourier.planeWave θ z := by
    intro α₀
    have hpw : ∀ (j : Fin d) (k : ℕ),
        (coordinatePartial (F := ℂ) j ^ k) (Fourier.planeWave θ) =
          fun y => (Complex.I * (θ j : ℂ)) ^ k * Fourier.planeWave θ y := by
      intro j k
      induction k with
      | zero => funext y; rw [pow_zero, pow_zero, one_mul]; rfl
      | succ k ihk =>
          rw [pow_succ']
          change coordinatePartial j ((coordinatePartial (F := ℂ) j ^ k) (Fourier.planeWave θ)) = _
          rw [ihk]; funext y
          have hfd : fderiv ℝ (fun w => (Complex.I * (θ j : ℂ)) ^ k * Fourier.planeWave θ w) y =
              (((Complex.I * (θ j : ℂ)) ^ k • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
                (fderiv ℝ (Fourier.planeWave θ) y) :=
            ((((Complex.I * (θ j : ℂ)) ^ k • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).hasFDerivAt.comp y
              ((Fourier.contDiff_planeWave θ).differentiable (by simp) y).hasFDerivAt).fderiv
          change fderiv ℝ (fun w => (Complex.I * (θ j : ℂ)) ^ k * Fourier.planeWave θ w) y _ = _
          rw [hfd, ContinuousLinearMap.comp_apply]
          change (Complex.I * (θ j : ℂ)) ^ k *
            fderiv ℝ (Fourier.planeWave θ) y (EuclideanSpace.basisFun (Fin d) ℝ j) = _
          have h1 := iteratedFDeriv_planeWave_apply 1 θ y (fun _ => EuclideanSpace.basisFun (Fin d) ℝ j)
          rw [iteratedFDeriv_one_apply] at h1
          have h1' : fderiv ℝ (Fourier.planeWave θ) y (EuclideanSpace.basisFun (Fin d) ℝ j) =
              Complex.I * (θ j : ℂ) * Fourier.planeWave θ y := by
            rw [h1]; simp only [Fin.prod_univ_one, pow_one, Complex.real_smul]
            rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]; ring
          rw [h1', pow_succ]; ring
    have hlist : ∀ (l0 : List (Fin d)),
        ((l0.map fun j => coordinatePartial (F := ℂ) j ^ α₀ j).prod) (Fourier.planeWave θ) =
          fun y => (l0.map fun j => (Complex.I * (θ j : ℂ)) ^ α₀ j).prod * Fourier.planeWave θ y := by
      intro l0
      induction l0 with
      | nil => funext y; simp only [List.map_nil, List.prod_nil, one_mul]; rfl
      | cons j l0' ihl0 =>
          simp only [List.map_cons, List.prod_cons]
          change (coordinatePartial (F := ℂ) j ^ α₀ j)
            (((l0'.map fun i => coordinatePartial (F := ℂ) i ^ α₀ i).prod) (Fourier.planeWave θ)) = _
          rw [ihl0]
          have hconst : ∀ (c : ℂ) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ), ContDiff ℝ ∞ f →
              (coordinatePartial (F := ℂ) j ^ k) (fun y => c * f y) =
                fun y => c * (coordinatePartial (F := ℂ) j ^ k) f y := by
            intro c k
            induction k with
            | zero => intro f _; rfl
            | succ k ihk =>
                intro f hf; rw [pow_succ']
                change coordinatePartial j ((coordinatePartial (F := ℂ) j ^ k) (fun y => c * f y)) = _
                rw [ihk f hf]; funext y
                have hfk : ContDiff ℝ ∞ ((coordinatePartial (F := ℂ) j ^ k) f) := by
                  have hrep : (coordinatePartial (F := ℂ) j ^ k) =
                      ((List.replicate k j).map (coordinatePartial (F := ℂ))).prod := by
                    rw [List.map_replicate, List.prod_replicate]
                  rw [hrep]; exact contDiff_coordinatePartial_word _ hf
                have hfd : fderiv ℝ (fun w => c * (coordinatePartial (F := ℂ) j ^ k) f w) y =
                    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
                      (fderiv ℝ ((coordinatePartial (F := ℂ) j ^ k) f) y) :=
                  (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).hasFDerivAt.comp y
                    (hfk.differentiable (by simp) y).hasFDerivAt).fderiv
                change fderiv ℝ (fun w => c * (coordinatePartial (F := ℂ) j ^ k) f w) y _ = _
                rw [hfd, ContinuousLinearMap.comp_apply]; rfl
          rw [hconst _ (α₀ j) _ (Fourier.contDiff_planeWave θ), hpw j (α₀ j)]
          funext y; ring
    have hfull := congrFun (hlist (List.finRange d)) z
    change multiindexPartial α₀ (Fourier.planeWave θ) z = _ at hfull
    rw [hfull]
    have hprod : ((List.finRange d).map fun j => (Complex.I * (θ j : ℂ)) ^ α₀ j).prod =
        Complex.I ^ multiindexOrder α₀ * monomial α₀ θ := by
      rw [← Fin.prod_univ_def]
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod]
  have hlist_sm : ∀ (l : List ((Fin d → ℕ) × (Fin d → ℕ))),
      multiindexPartial γ (fun y => (l.map fun q_i =>
        (Fourier.planeWave θ y *
          taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ) *
        spatialFourier (fun w => multiindexPartial q_i.2 (a w)) θ η).sum) z =
      (l.map fun q_i => ((multiindexLeibnizTerms γ).map fun p_i =>
        ((Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ z) *
          taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q z ζ) η θ) *
        spatialFourier (fun w => multiindexPartial q_i.2 (a w)) θ η).sum).sum := by
    intro l
    induction l with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact congrFun (multiindexPartial_zero_function γ) z
    | cons q_i l' ih =>
        simp only [List.map_cons, List.sum_cons]
        have hterm_sm : ∀ q_j : (Fin d → ℕ) × (Fin d → ℕ),
            ContDiff ℝ ∞ (fun y => (Fourier.planeWave θ y *
              taylorRemainder N (fun ζ => multiindexPartial q_j.1 (q y) ζ) η θ) *
              spatialFourier (fun w => multiindexPartial q_j.2 (a w)) θ η) := by
          intro q_j
          have hq_j := hq.multiindexPartial_frequency q_j.1
          have htr_j : ContDiff ℝ ∞ (fun y => taylorRemainder N (fun ζ => multiindexPartial q_j.1 (q y) ζ) η θ) :=
            (contDiff_taylorRemainder_joint_parameter hq_j.1 N).comp
              (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
          exact ((Fourier.contDiff_planeWave θ).mul htr_j).mul contDiff_const
        have htail_sm : ContDiff ℝ ∞ (fun y => (l'.map fun q_j =>
            (Fourier.planeWave θ y *
              taylorRemainder N (fun ζ => multiindexPartial q_j.1 (q y) ζ) η θ) *
            spatialFourier (fun w => multiindexPartial q_j.2 (a w)) θ η).sum) := by
          clear ih
          induction l' with
          | nil => simp only [List.map_nil, List.sum_nil]; exact contDiff_const
          | cons r l'' ihl => simp only [List.map_cons, List.sum_cons]; exact (hterm_sm r).add ihl
        rw [congrFun (multiindexPartial_add_functions γ (hterm_sm q_i) htail_sm) z, ih]
        congr 1
        have hq_i := hq.multiindexPartial_frequency q_i.1
        have htr_i : ContDiff ℝ ∞ (fun y => taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ) :=
          (contDiff_taylorRemainder_joint_parameter hq_i.1 N).comp
            (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
        have hcomm_c : (fun y => (Fourier.planeWave θ y *
            taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ) *
            spatialFourier (fun w => multiindexPartial q_i.2 (a w)) θ η) =
            fun y => spatialFourier (fun w => multiindexPartial q_i.2 (a w)) θ η *
              (Fourier.planeWave θ y *
                taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ) := by
          funext y; ring
        rw [hcomm_c, congrFun (multiindexPartial_smul _ ((Fourier.contDiff_planeWave θ).mul htr_i)) z]
        have hbi := congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) γ
          (Fourier.contDiff_planeWave θ) htr_i) z
        change _ * multiindexPartial γ (fun y => ContinuousLinearMap.mul ℝ ℂ (Fourier.planeWave θ y)
          (taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ)) z = _
        rw [hbi]
        have hmul_sum : ∀ (c : ℂ) (ls : List ((Fin d → ℕ) × (Fin d → ℕ)))
            (f : ((Fin d → ℕ) × (Fin d → ℕ)) → ℂ),
            c * (ls.map f).sum = (ls.map fun p => f p * c).sum := by
          intro c ls f
          induction ls with
          | nil => simp
          | cons p ls' ihs => simp only [List.map_cons, List.sum_cons, mul_add, ihs, mul_comm c (f p)]
        rw [hmul_sum]
        congr 1
        refine List.map_congr_left fun p_i _ => ?_
        change (multiindexPartial p_i.1 (Fourier.planeWave θ) z *
            multiindexPartial p_i.2 (fun y => taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ) z) * _ = _
        have htr_eq : multiindexPartial p_i.2
            (fun y => taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ) z =
            taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q z ζ) η θ := by
          have h0 : ∀ y, taylorRemainder N (fun ζ => multiindexPartial q_i.1 (q y) ζ) η θ =
              multiindexPartial q_i.1 (fun ζ => taylorRemainder N (q y) ζ θ) η := fun y => by
            have h := mixedPartial_taylorRemainder hq N 0 q_i.1 y η θ
            simp only [mixedPartial, Pi.zero_def, multiindexPartial_zero] at h
            exact h.symm
          simp_rw [h0]
          exact mixedPartial_taylorRemainder hq N p_i.2 q_i.1 z η θ
        rw [hpw_d p_i.1, htr_eq]
  exact hlist_sm (multiindexLeibnizTerms δ)

/-- **Uniform finite-seminorm bound for `classicalCompositionRemainder N m₁ q a`**:
given fixed compact `K`, orders `m₁, m₂ : ℝ`, `N, J : ℕ`, there exist explicit finite derivative
orders `J_q := J + N` and `J_a : ℕ` (depending ONLY on `d, m₁, N, J`) and a SINGLE constant
`C_rem ≥ 0` (depending ONLY on `d, K, m₁, m₂, N, J`, completely independent of `q, a, B_q, B_a`!)
such that for EVERY `q ∈ S^{m₁}_{1,0}`, `a ∈ S^{m₂}_{1,0}` with `HasCompactSpatialSupport a K`,
`HasFiniteGlobalSymbolBound m₁ J_q B_q q`, and `HasFiniteGlobalSymbolBound m₂ J_a B_a a`:
`HasFiniteGlobalSymbolBound (m₁ + m₂ - N) J (C_rem * B_q * B_a) (classicalCompositionRemainder N m₁ q a)`! -/
theorem exists_classicalCompositionRemainder_finite_bound
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (m₁ m₂ : ℝ) (N J : ℕ) :
    let L_max : ℝ := (J : ℝ) + ((N : ℝ) + |m₁| + (J : ℝ)) + (d : ℝ) + 1
    let J_q : ℕ := J + N
    let J_a : ℕ := 2 * ⌈L_max / 2⌉₊ + J
    ∃ C_rem ≥ 0, ∀ {B_q B_a : ℝ}, 0 ≤ B_q → 0 ≤ B_a →
      ∀ {q a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol m₁ q → IsClassicalSymbol m₂ a →
        HasCompactSpatialSupport a K →
        HasFiniteGlobalSymbolBound m₁ J_q B_q q →
        HasFiniteGlobalSymbolBound m₂ J_a B_a a →
        HasFiniteGlobalSymbolBound (m₁ + m₂ - (N : ℝ)) J (C_rem * B_q * B_a)
          (classicalCompositionRemainder N m₁ q a) := by
  intro L_max J_q J_a
  have hint_d : Integrable (fun θ : EuclideanSpace ℝ (Fin d) => weight (-((d : ℝ) + 1)) θ) volume :=
    integrable_weight_neg (d := d) (by linarith)
  let I_d : ℝ := ∫ θ : EuclideanSpace ℝ (Fin d), weight (-((d : ℝ) + 1)) θ
  have hId0 : 0 ≤ I_d := integral_nonneg fun _ => weight_nonneg _ _
  choose C_T hCT0 hCT using fun k : ℕ => exists_taylorRemainder_uniform_const d N (m₁ - (k : ℝ))
  let C_Tmax : ℝ := ∑ k ∈ Finset.range (J + 1), C_T k
  have hCTmax0 : 0 ≤ C_Tmax := Finset.sum_nonneg fun k _ => hCT0 k
  choose C_sf hCsf_pos hsf using fun β : Fin d → ℕ => exists_spatialFourier_decay_finite hK L_max β
  let C_sfmax : ℝ := ∑ β ∈ taylorIndexSet d (J + 1), C_sf β
  have hCsfmax0 : 0 ≤ C_sfmax := Finset.sum_nonneg fun β _ => (hCsf_pos β).le
  let f_leib : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun pq =>
    ((multiindexLeibnizTerms pq.2).length * (multiindexLeibnizTerms pq.1).length : ℝ)
  let Sidx := (taylorIndexSet d (J + 1)) ×ˢ (taylorIndexSet d (J + 1))
  let L_leib : ℝ := ∑ pq ∈ Sidx, f_leib pq
  have hLleib0 : 0 ≤ L_leib := Finset.sum_nonneg fun _ _ => by positivity
  let c₀ : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let C_rem : ℝ := c₀ * L_leib * C_Tmax * C_sfmax * I_d
  have hCrem0 : 0 ≤ C_rem := by positivity
  refine ⟨C_rem, hCrem0, fun {B_q B_a} hBq hBa {q a} hq ha hKa hq_bd ha_bd α β hle x ξ => ?_⟩
  have hfun_eq : classicalCompositionRemainder N m₁ q a =
      fun z η => ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ, Fourier.planeWave θ z * taylorRemainder N (q z) η θ * spatialFourier a θ η := by
    funext z η; exact classicalCompositionRemainder_eq_spatialFourier_integral hq ha hKa N z η
  have hsm_int : ContDiff ℝ ∞ (Function.uncurry fun z η =>
      ∫ θ, Fourier.planeWave θ z * taylorRemainder N (q z) η θ * spatialFourier a θ η) := by
    have hsm_rem := (isClassicalSymbol_classicalCompositionRemainder hq ha N).1
    have heq2 : Function.uncurry (fun z η =>
        ∫ θ, Fourier.planeWave θ z * taylorRemainder N (q z) η θ * spatialFourier a θ η) =
        fun p => (((2 * Real.pi) ^ d : ℝ) : ℂ) *
          Function.uncurry (classicalCompositionRemainder N m₁ q a) p := by
      funext ⟨z, η⟩
      change ∫ θ, Fourier.planeWave θ z * taylorRemainder N (q z) η θ * spatialFourier a θ η =
        (((2 * Real.pi) ^ d : ℝ) : ℂ) * classicalCompositionRemainder N m₁ q a z η
      rw [hfun_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
        Complex.ofReal_one, one_mul]
    rw [heq2]; exact contDiff_const.mul hsm_rem
  rw [hfun_eq, mixedPartial_smul ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) hsm_int α β x ξ]
  let G : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun p θ => Fourier.planeWave θ p.1 * taylorRemainder N (q p.1) p.2 θ * spatialFourier a θ p.2
  have hG_sm : ∀ θ : EuclideanSpace ℝ (Fin d), ContDiff ℝ ∞ (fun p => G p θ) := fun θ =>
    (((Fourier.contDiff_planeWave θ).comp contDiff_fst).mul
      ((contDiff_taylorRemainder_joint_parameter hq.1 N).comp
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))).mul
      ((contDiff_spatialFourier_compact ha hKa θ).comp contDiff_snd)
  have hG_meas : ∀ (n : ℕ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      AEStronglyMeasurable (fun θ => iteratedFDeriv ℝ n (fun z => G z θ) p) volume := by
    intro n p
    have hsf_joint : ContDiff ℝ ∞ (fun q0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) => spatialFourier a q0.2 q0.1.2) := by
      have h1 : ContDiff ℝ ∞ (fun q0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) => (q0.2, q0.1.2)) :=
        contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)
      have h2 := (contDiff_spatialFourier_joint ha hKa).comp h1
      exact h2
    let G_joint : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) → ℂ := fun q0 => G q0.1 q0.2
    have hG_joint : ContDiff ℝ ∞ G_joint := by
      have hpw_j : ContDiff ℝ ∞ (fun q0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) => Fourier.planeWave q0.2 q0.1.1) := by
        have hinner : ContDiff ℝ ∞ (fun q0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) => inner ℝ q0.1.1 q0.2) :=
          (contDiff_fst.comp contDiff_fst).inner ℝ contDiff_snd
        exact Complex.contDiff_exp.comp ((contDiff_const (c := Complex.I)).mul
          (Complex.ofRealCLM.contDiff.comp hinner))
      have htr_j : ContDiff ℝ ∞ (fun q0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) => taylorRemainder N (q q0.1.1) q0.1.2 q0.2) := by
        have h1 : ContDiff ℝ ∞ (fun q0 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) => (q0.1.1, (q0.1.2, q0.2))) :=
          (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
        have h2 := (contDiff_taylorRemainder_joint_parameter hq.1 N).comp h1
        exact h2
      exact (hpw_j.mul htr_j).mul hsf_joint
    have h1 : Continuous (iteratedFDeriv ℝ n G_joint) :=
      hG_joint.continuous_iteratedFDeriv (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    let R := ContinuousMultilinearMap.compContinuousLinearMapL (G := ℂ)
      (fun _ : Fin n => ContinuousLinearMap.inl ℝ
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    have hcont : Continuous (fun θ => R (iteratedFDeriv ℝ n G_joint (p, θ))) :=
      R.continuous.comp (h1.comp ((continuous_const (y := p)).prodMk continuous_id))
    exact (hcont.congr fun θ => (iteratedFDeriv_slice_fst hG_joint n p θ).symm).aestronglyMeasurable
  have hG_dom : ∀ (n : ℕ) (p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ∃ s : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), s ∈ 𝓝 p₀ ∧
        ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b volume ∧
          ∀ᵐ θ ∂volume, ∀ p ∈ s, ‖iteratedFDeriv ℝ n (fun z => G z θ) p‖ ≤ b θ := by
    intro n p₀
    refine ⟨closedBall p₀ 1, closedBall_mem_nhds p₀ zero_lt_one, ?_⟩
    have hword_bd : ∀ (γ δ : Fin d → ℕ),
        ∃ C_gd ≥ 0, ∀ p ∈ closedBall p₀ 1, ∀ θ : EuclideanSpace ℝ (Fin d),
          ‖mixedPartial γ δ (fun y ζ => G (y, ζ) θ) p.1 p.2‖ ≤ C_gd * weight (-((d : ℝ) + 1)) θ := by
      intro γ δ
      have hL_term : ∀ (q_i : (Fin d → ℕ) × (Fin d → ℕ)) (p_i : (Fin d → ℕ) × (Fin d → ℕ)),
          ∃ C_pq ≥ 0, ∀ p ∈ closedBall p₀ 1, ∀ θ : EuclideanSpace ℝ (Fin d),
            ‖((Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ p.1) *
              taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q p.1 ζ) p.2 θ) *
              spatialFourier (fun y => multiindexPartial q_i.2 (a y)) θ p.2‖ ≤
              C_pq * weight (-((d : ℝ) + 1)) θ := by
        intro q_i p_i
        have hq_pq : IsClassicalSymbol (m₁ - (multiindexOrder q_i.1 : ℝ)) (mixedPartial p_i.2 q_i.1 q) :=
          (hq.multiindexPartial_frequency q_i.1).multiindexPartial_spatial p_i.2
        obtain ⟨B_pq, hBpq0, hBpq⟩ := (by
          choose Cκ hCκ0 hCκ using fun κ : Fin d → ℕ => hq_pq.2 0 κ
          let B := ∑ κ ∈ taylorIndexSet d (N + 1), Cκ κ
          exact ⟨B, Finset.sum_nonneg fun κ _ => hCκ0 κ, fun κ hκ z η => by
            have h1 : ‖multiindexPartial κ (fun ζ => mixedPartial p_i.2 q_i.1 q z ζ) η‖ ≤
                Cκ κ * weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (multiindexOrder κ : ℝ)) η := by
              simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero] using hCκ κ z η
            have hleB : Cκ κ ≤ B :=
              Finset.single_le_sum (f := Cκ) (fun _ _ => hCκ0 _) ((mem_taylorIndexSet (N + 1) κ).mpr (by omega))
            exact h1.trans (mul_le_mul_of_nonneg_right hleB (weight_nonneg _ _))⟩ :
          ∃ B ≥ 0, ∀ κ : Fin d → ℕ, multiindexOrder κ ≤ N → ∀ z η,
            ‖multiindexPartial κ (fun ζ => mixedPartial p_i.2 q_i.1 q z ζ) η‖ ≤
              B * weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (multiindexOrder κ : ℝ)) η)
        obtain ⟨Ct, hCt0, hCt⟩ := exists_taylorRemainder_uniform_const d N (m₁ - (multiindexOrder q_i.1 : ℝ))
        let L_need : ℝ := (multiindexOrder p_i.1 : ℝ) +
          taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ)) + (d : ℝ) + 1
        obtain ⟨Csf, hCsf_pos, hsf_bd⟩ := exists_spatialFourier_decay_of_compactSupport ha hKa L_need
          (add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (taylorMomentExponent_nonneg _ _))
            (Nat.cast_nonneg _)) zero_le_one) q_i.2
        obtain ⟨M_η, hMη⟩ := (isCompact_closedBall p₀ 1).exists_bound_of_continuousOn
          ((continuous_weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ))).mul
            (continuous_weight (m₂ - (multiindexOrder q_i.2 : ℝ))) |>.comp continuous_snd).continuousOn
        refine ⟨(Ct * B_pq) * Csf * max M_η 0, by positivity, fun p hp θ => ?_⟩
        have hmon : ‖Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ p.1‖ ≤
            weight (multiindexOrder p_i.1 : ℝ) θ := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
            Fourier.norm_planeWave, mul_one]
          exact norm_monomial_le_weight p_i.1 θ
        have htr := hCt hBpq0 ((hq_pq.contDiff_frequency p.1).of_le
          (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))) (fun κ hκ => hBpq κ hκ p.1) p.2 θ
        have hsf0 := hsf_bd θ p.2
        have hmη : weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) p.2 *
            weight (m₂ - (multiindexOrder q_i.2 : ℝ)) p.2 ≤ max M_η 0 := by
          have h : ‖weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) p.2 *
              weight (m₂ - (multiindexOrder q_i.2 : ℝ)) p.2‖ ≤ M_η := hMη p hp
          rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))] at h
          exact h.trans (le_max_left _ _)
        rw [norm_mul, norm_mul]
        calc
          ‖Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ p.1‖ *
              ‖taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q p.1 ζ) p.2 θ‖ *
              ‖spatialFourier (fun y => multiindexPartial q_i.2 (a y)) θ p.2‖
              ≤ (weight (multiindexOrder p_i.1 : ℝ) θ *
                  ((Ct * B_pq) * weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) p.2 *
                    weight (taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ))) θ)) *
                  (Csf * weight (-L_need) θ * weight (m₂ - (multiindexOrder q_i.2 : ℝ)) p.2) :=
                mul_le_mul (mul_le_mul hmon htr (norm_nonneg _) (weight_nonneg _ _)) hsf0
                  (norm_nonneg _) (mul_nonneg (weight_nonneg _ _)
                    (mul_nonneg (mul_nonneg (mul_nonneg hCt0 hBpq0) (weight_nonneg _ _))
                      (weight_nonneg _ _)))
          _ = (Ct * B_pq) * Csf *
                (weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) p.2 *
                  weight (m₂ - (multiindexOrder q_i.2 : ℝ)) p.2) *
                (weight (multiindexOrder p_i.1 : ℝ) θ *
                  weight (taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ))) θ *
                  weight (-L_need) θ) := by ring
          _ = (Ct * B_pq) * Csf *
                (weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) p.2 *
                  weight (m₂ - (multiindexOrder q_i.2 : ℝ)) p.2) * weight (-((d : ℝ) + 1)) θ := by
                congr 1; rw [← weight_add, ← weight_add]; congr 1; dsimp only [L_need]; ring
          _ ≤ ((Ct * B_pq) * Csf * max M_η 0) * weight (-((d : ℝ) + 1)) θ := by
                have hnn : 0 ≤ (Ct * B_pq) * Csf := by positivity
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmη hnn) (weight_nonneg _ _)
      choose C_pq hCpq0 hCpq using hL_term
      let C_gd : ℝ := ((multiindexLeibnizTerms δ).map fun q_i =>
        ((multiindexLeibnizTerms γ).map fun p_i => C_pq q_i p_i).sum).sum
      refine ⟨C_gd, List.sum_nonneg fun y hy => by
          rcases List.mem_map.mp hy with ⟨q_i, _, rfl⟩
          exact List.sum_nonneg fun z hz => by
            rcases List.mem_map.mp hz with ⟨p_i, _, rfl⟩; exact hCpq0 q_i p_i,
        fun p hp θ => ?_⟩
      rw [mixedPartial_compositionIntegrand_formula hq ha hKa N γ δ p.1 p.2 θ]
      exact norm_list_sum_le_mul (multiindexLeibnizTerms δ) _ _ _ fun q_i _ =>
        norm_list_sum_le_mul (multiindexLeibnizTerms γ) _ _ _ fun p_i _ => hCpq q_i p_i p hp θ
    choose C_gd hCgd0 hCgd using hword_bd
    let C_all : ℝ := ∑ t : Fin n → Fin d ⊕ Fin d,
      C_gd (fun j => (Finset.univ.filter fun i => t i = Sum.inl j).card)
        (fun j => (Finset.univ.filter fun i => t i = Sum.inr j).card)
    refine ⟨fun θ => C_all * weight (-((d : ℝ) + 1)) θ, hint_d.const_mul C_all,
      ae_of_all _ fun θ p hp => ?_⟩
    have hnorm := norm_multilinear_le_sum_productCoordinateBasis
      (iteratedFDeriv ℝ n (fun z => G z θ) p)
    refine hnorm.trans ?_
    dsimp only [C_all]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    set γ : Fin d → ℕ := fun j => (Finset.univ.filter fun i => t i = Sum.inl j).card
    set δ : Fin d → ℕ := fun j => (Finset.univ.filter fun i => t i = Sum.inr j).card
    have hword_eq :
        iteratedFDeriv ℝ n (fun z => G z θ) p (fun i => productCoordinateBasis (t i)) =
          mixedPartial γ δ (fun y ζ => G (y, ζ) θ) p.1 p.2 := by
      have hG_u : (fun z => G z θ) = Function.uncurry (fun y ζ => G (y, ζ) θ) := by
        funext ⟨y, ζ⟩; rfl
      rw [hG_u, iteratedFDeriv_productCoordinateBasis_eq_word (hG_u ▸ hG_sm θ) t p.1 p.2,
        productCoordinate_word_eq_mixedPartial (hG_u ▸ hG_sm θ) (List.ofFn t) p.1 p.2]
      congr 1
      · funext j; convert list_filter_ofFn_length t (Sum.inl j)
      · funext j; convert list_filter_ofFn_length t (Sum.inr j)
    rw [hword_eq]
    exact hCgd γ δ p hp θ
  rw [mixedPartial_parameterIntegral hG_sm hG_meas hG_dom α β x ξ,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ c₀)]
  have hpt_bound : ∀ θ : EuclideanSpace ℝ (Fin d),
      ‖mixedPartial α β (fun z η => G (z, η) θ) x ξ‖ ≤
        (L_leib * C_Tmax * C_sfmax * B_q * B_a) * weight (-((d : ℝ) + 1)) θ *
          weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
    intro θ
    rw [mixedPartial_compositionIntegrand_formula hq ha hKa N α β x ξ θ]
    have houter := norm_list_sum_le_mul (multiindexLeibnizTerms β)
      (fun q_i => ((multiindexLeibnizTerms α).map fun p_i =>
        ((Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ x) *
          taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q x ζ) ξ θ) *
        spatialFourier (fun y => multiindexPartial q_i.2 (a y)) θ ξ).sum)
      (fun _ => ((multiindexLeibnizTerms α).length : ℝ) * (C_Tmax * C_sfmax * B_q * B_a))
      (weight (-((d : ℝ) + 1)) θ * weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ)
      (fun q_i hq_i => by
        have hq_sum : multiindexOrder q_i.1 + multiindexOrder q_i.2 = multiindexOrder β := by
          unfold multiindexOrder; rw [← Finset.sum_add_distrib]
          exact congrArg (fun κ : Fin d → ℕ => ∑ j, κ j) (multiindexLeibnizTerms_add β q_i hq_i)
        have hinner := norm_list_sum_le_mul (multiindexLeibnizTerms α)
          (fun p_i => ((Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ x) *
            taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q x ζ) ξ θ) *
            spatialFourier (fun y => multiindexPartial q_i.2 (a y)) θ ξ)
          (fun _ => C_Tmax * C_sfmax * B_q * B_a)
          (weight (-((d : ℝ) + 1)) θ * weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ)
          (fun p_i hp_i => by
            have hp_sum : multiindexOrder p_i.1 + multiindexOrder p_i.2 = multiindexOrder α := by
              unfold multiindexOrder; rw [← Finset.sum_add_distrib]
              exact congrArg (fun κ : Fin d → ℕ => ∑ j, κ j) (multiindexLeibnizTerms_add α p_i hp_i)
            have hmon : ‖Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ x‖ ≤
                weight (multiindexOrder p_i.1 : ℝ) θ := by
              rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
                Fourier.norm_planeWave, mul_one]
              exact norm_monomial_le_weight p_i.1 θ
            have htr : ‖taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q x ζ) ξ θ‖ ≤
                (C_Tmax * B_q) * weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) ξ *
                  weight (taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ))) θ := by
              have hq_pq : IsClassicalSymbol (m₁ - (multiindexOrder q_i.1 : ℝ)) (mixedPartial p_i.2 q_i.1 q) :=
                (hq.multiindexPartial_frequency q_i.1).multiindexPartial_spatial p_i.2
              have hgrowth : ∀ κ : Fin d → ℕ, multiindexOrder κ ≤ N → ∀ ζ,
                  ‖multiindexPartial κ (fun η => mixedPartial p_i.2 q_i.1 q x η) ζ‖ ≤
                    B_q * weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (multiindexOrder κ : ℝ)) ζ := by
                intro κ hκ ζ
                have hmp_eq : multiindexPartial κ (fun η => mixedPartial p_i.2 q_i.1 q x η) ζ =
                    mixedPartial p_i.2 (κ + q_i.1) q x ζ := by
                  have h := mixedPartial_mixedPartial hq.1 0 κ p_i.2 q_i.1 x ζ
                  rw [zero_add] at h
                  simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero] using h
                rw [hmp_eq]
                have hord : multiindexOrder p_i.2 + multiindexOrder (κ + q_i.1) ≤ J_q := by
                  rw [multiindexOrder_add]; omega
                have h1 := hq_bd p_i.2 (κ + q_i.1) hord x ζ
                have hcast : (multiindexOrder (κ + q_i.1) : ℝ) =
                    (multiindexOrder κ : ℝ) + (multiindexOrder q_i.1 : ℝ) := by
                  rw [multiindexOrder_add]; push_cast; ring
                rw [hcast] at h1
                simpa only [sub_sub, add_comm (multiindexOrder q_i.1 : ℝ)] using h1
              have h1 := hCT (multiindexOrder q_i.1) hBq ((hq_pq.contDiff_frequency x).of_le
                (by exact_mod_cast (le_top : (N : ℕ∞) ≤ ⊤))) hgrowth ξ θ
              have hCT_le : C_T (multiindexOrder q_i.1) ≤ C_Tmax :=
                Finset.single_le_sum (f := C_T) (fun k _ => hCT0 k) (Finset.mem_range.mpr (by omega))
              refine h1.trans ?_
              have hw_nn := mul_nonneg (weight_nonneg (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) ξ)
                (weight_nonneg (taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ))) θ)
              simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCT_le hBq) hw_nn
            have hsf_term : ‖spatialFourier (fun y => multiindexPartial q_i.2 (a y)) θ ξ‖ ≤
                (C_sfmax * B_a) * weight (-L_max) θ * weight (m₂ - (multiindexOrder q_i.2 : ℝ)) ξ := by
              have h1 := hsf q_i.2 hBa ha hKa (ha_bd.mono_J (by omega)) θ ξ
              have hCsf_le : C_sf q_i.2 ≤ C_sfmax :=
                Finset.single_le_sum (f := C_sf) (fun _ _ => (hCsf_pos _).le)
                  ((mem_taylorIndexSet (J + 1) q_i.2).mpr (by omega))
              exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hCsf_le hBa) (weight_nonneg _ _)) (weight_nonneg _ _))
            have hL_le : (multiindexOrder p_i.1 : ℝ) +
                taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ)) - L_max ≤ -((d : ℝ) + 1) := by
              have hp1_le : (multiindexOrder p_i.1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show multiindexOrder p_i.1 ≤ J by omega)
              have hq1_le : (multiindexOrder q_i.1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show multiindexOrder q_i.1 ≤ J by omega)
              have hpi_le : taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ)) ≤
                  (N : ℝ) + |m₁| + (J : ℝ) := by
                unfold taylorMomentExponent
                have h1 : m₁ - (multiindexOrder q_i.1 : ℝ) ≤ |m₁| := by
                  linarith [le_abs_self m₁, Nat.cast_nonneg (α := ℝ) (multiindexOrder q_i.1)]
                have h2 : (N : ℝ) - (m₁ - (multiindexOrder q_i.1 : ℝ)) ≤ (N : ℝ) + |m₁| + (J : ℝ) := by
                  linarith [neg_abs_le m₁]
                exact max_le (max_le (by linarith [abs_nonneg m₁, Nat.cast_nonneg (α := ℝ) J])
                  (by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) J])) h2
              dsimp only [L_max]; linarith
            have hq_cast : (multiindexOrder q_i.1 : ℝ) + (multiindexOrder q_i.2 : ℝ) =
                (multiindexOrder β : ℝ) := by exact_mod_cast hq_sum
            rw [norm_mul, norm_mul]
            calc
              ‖Complex.I ^ multiindexOrder p_i.1 * monomial p_i.1 θ * Fourier.planeWave θ x‖ *
                  ‖taylorRemainder N (fun ζ => mixedPartial p_i.2 q_i.1 q x ζ) ξ θ‖ *
                  ‖spatialFourier (fun y => multiindexPartial q_i.2 (a y)) θ ξ‖
                  ≤ (weight (multiindexOrder p_i.1 : ℝ) θ *
                      ((C_Tmax * B_q) * weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) ξ *
                        weight (taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ))) θ)) *
                      ((C_sfmax * B_a) * weight (-L_max) θ * weight (m₂ - (multiindexOrder q_i.2 : ℝ)) ξ) :=
                    mul_le_mul (mul_le_mul hmon htr (norm_nonneg _) (weight_nonneg _ _)) hsf_term
                      (norm_nonneg _) (mul_nonneg (weight_nonneg _ _)
                        (mul_nonneg (mul_nonneg (mul_nonneg hCTmax0 hBq) (weight_nonneg _ _))
                          (weight_nonneg _ _)))
              _ = (C_Tmax * C_sfmax * B_q * B_a) *
                    ((weight (multiindexOrder p_i.1 : ℝ) θ *
                      weight (taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ))) θ *
                      weight (-L_max) θ) *
                    (weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) ξ *
                      weight (m₂ - (multiindexOrder q_i.2 : ℝ)) ξ)) := by ring
              _ ≤ (C_Tmax * C_sfmax * B_q * B_a) *
                    (weight (-((d : ℝ) + 1)) θ *
                      weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ) := by
                    have hwθ : weight (multiindexOrder p_i.1 : ℝ) θ *
                        weight (taylorMomentExponent N (m₁ - (multiindexOrder q_i.1 : ℝ))) θ *
                        weight (-L_max) θ ≤ weight (-((d : ℝ) + 1)) θ := by
                      rw [← weight_add, ← weight_add]
                      exact weight_mono (by linarith) θ
                    have hwξ : weight (m₁ - (multiindexOrder q_i.1 : ℝ) - (N : ℝ)) ξ *
                        weight (m₂ - (multiindexOrder q_i.2 : ℝ)) ξ =
                        weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
                      rw [← weight_add]; congr 1; linarith
                    rw [hwξ]
                    exact mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hwθ (weight_nonneg _ _)) (by positivity))
        simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using hinner)
    refine houter.trans ?_
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul]
    have hmem_αβ : (α, β) ∈ Sidx :=
      Finset.mem_product.mpr ⟨(mem_taylorIndexSet (J + 1) α).mpr (by omega),
        (mem_taylorIndexSet (J + 1) β).mpr (by omega)⟩
    have hlen : f_leib (α, β) ≤ L_leib :=
      Finset.single_le_sum (f := f_leib) (fun _ _ => by positivity) hmem_αβ
    have hnn : 0 ≤ C_Tmax * C_sfmax * B_q * B_a *
        (weight (-((d : ℝ) + 1)) θ * weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCTmax0 hCsfmax0) hBq) hBa)
        (mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
    calc
      (multiindexLeibnizTerms β).length *
          ((multiindexLeibnizTerms α).length * (C_Tmax * C_sfmax * B_q * B_a)) *
          (weight (-((d : ℝ) + 1)) θ * weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ)
          = f_leib (α, β) *
              (C_Tmax * C_sfmax * B_q * B_a *
                (weight (-((d : ℝ) + 1)) θ * weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ)) := by
            dsimp only [f_leib]; ring
      _ ≤ L_leib * (C_Tmax * C_sfmax * B_q * B_a *
            (weight (-((d : ℝ) + 1)) θ * weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ)) :=
            mul_le_mul_of_nonneg_right hlen hnn
      _ = (L_leib * C_Tmax * C_sfmax * B_q * B_a) * weight (-((d : ℝ) + 1)) θ *
            weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by ring
  have hint_norm : Integrable (fun θ => ‖mixedPartial α β (fun z η => G (z, η) θ) x ξ‖) volume := by
    have hdom_bd : Integrable (fun θ => (L_leib * C_Tmax * C_sfmax * B_q * B_a) *
        weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ * weight (-((d : ℝ) + 1)) θ) volume :=
      hint_d.const_mul _
    refine hdom_bd.mono' ?_ (ae_of_all _ fun θ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (hpt_bound θ).trans_eq (by ring))
    let l : List (Fin d ⊕ Fin d) :=
      ((List.finRange d).flatMap fun j => List.replicate (α j) j).map Sum.inl ++
      ((List.finRange d).flatMap fun j => List.replicate (β j) j).map Sum.inr
    have hm : AEStronglyMeasurable (fun θ =>
        (iteratedFDeriv ℝ l.length (fun z => G z θ) (x, ξ))
          (fun i => productCoordinateBasis (l.get i))) volume :=
      (ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin l.length => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ℂ
        (fun i => productCoordinateBasis (l.get i))).continuous.comp_aestronglyMeasurable
        (hG_meas l.length (x, ξ))
    refine hm.norm.congr (ae_of_all _ fun θ => ?_)
    dsimp only
    congr 1
    have hG_u : (fun z => G z θ) = Function.uncurry (fun y ζ => G (y, ζ) θ) := by
      funext ⟨y, ζ⟩; rfl
    rw [hG_u, iteratedFDeriv_productCoordinateBasis_eq_word (hG_u ▸ hG_sm θ) l.get x ξ, List.ofFn_get]
    exact productCoordinate_word_eq_mixedPartial_std (hG_u ▸ hG_sm θ) α β x ξ
  have hint_bound : ‖∫ θ, mixedPartial α β (fun z η => G (z, η) θ) x ξ‖ ≤
      (L_leib * C_Tmax * C_sfmax * B_q * B_a * I_d) *
        weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
    calc
      ‖∫ θ, mixedPartial α β (fun z η => G (z, η) θ) x ξ‖
          ≤ ∫ θ, ‖mixedPartial α β (fun z η => G (z, η) θ) x ξ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ θ, ((L_leib * C_Tmax * C_sfmax * B_q * B_a) *
            weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ) * weight (-((d : ℝ) + 1)) θ :=
            integral_mono hint_norm (hint_d.const_mul _) fun θ => (hpt_bound θ).trans_eq (by ring)
      _ = (L_leib * C_Tmax * C_sfmax * B_q * B_a * I_d) *
            weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
            rw [integral_const_mul]; ring
  calc
    c₀ * ‖∫ θ, mixedPartial α β (fun z η => G (z, η) θ) x ξ‖
        ≤ c₀ * ((L_leib * C_Tmax * C_sfmax * B_q * B_a * I_d) *
            weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ) :=
          mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = C_rem * B_q * B_a * weight (m₁ + m₂ - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
          dsimp only [C_rem]; ring

/-- Uniform finite-seminorm bound for `taylorSymbolPolynomial N q a` (order `m₁ + m₂`,
using derivatives up to `J + N` of `q` and `a`). -/
theorem exists_taylorSymbolPolynomial_finite_bound (d : ℕ) (m₁ m₂ : ℝ) (N J : ℕ) :
    ∃ C ≥ 0, ∀ {B_q B_a : ℝ}, 0 ≤ B_q → 0 ≤ B_a →
      ∀ {q a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ},
        IsClassicalSymbol m₁ q → IsClassicalSymbol m₂ a →
        HasFiniteGlobalSymbolBound m₁ (J + N) B_q q →
        HasFiniteGlobalSymbolBound m₂ (J + N) B_a a →
        HasFiniteGlobalSymbolBound (m₁ + m₂) J (C * B_q * B_a) (taylorSymbolPolynomial N q a) := by
  obtain ⟨C_mul, hCmul0, hCmul⟩ := exists_mul_finite_bound_const d J
  let C : ℝ := ∑ γ ∈ taylorIndexSet d N, ‖taylorFactorialCoefficient γ‖ * C_mul
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hCmul0
  refine ⟨C, hC0, fun {B_q B_a} hBq hBa {q a} hq ha hq_bd ha_bd => ?_⟩
  have heq : taylorSymbolPolynomial N q a = fun x ξ =>
      ∑ γ ∈ taylorIndexSet d N,
        taylorFactorialCoefficient γ *
          (mixedPartial 0 γ q x ξ *
            ((-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a x ξ)) := by
    funext x ξ
    unfold taylorSymbolPolynomial Symbol.normalizedSpatialPartial
    rw [← Finset.sum_attach (taylorIndexSet d N)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp [mixedPartial, Pi.zero_def, multiindexPartial_zero]
  rw [heq]
  have h0ord : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
  have h0r : (multiindexOrder (0 : Fin d → ℕ) : ℝ) = 0 := by exact_mod_cast h0ord
  have hsum := HasFiniteGlobalSymbolBound.finset_sum (taylorIndexSet d N)
    (fun γ => (‖taylorFactorialCoefficient γ‖ * C_mul) * B_q * B_a)
    (fun γ x ξ =>
      taylorFactorialCoefficient γ *
        (mixedPartial 0 γ q x ξ *
          ((-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a x ξ)))
    (fun γ _ => by
      have h1 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) hq.1.contDiffOn 0 γ
      have h2 := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha.1.contDiffOn γ 0
      rw [Set.univ_prod_univ, contDiffOn_univ] at h1 h2
      exact contDiff_const.mul (h1.mul (contDiff_const.mul h2)))
    (fun γ hγ => by
      have hγN : multiindexOrder γ < N := (mem_taylorIndexSet N γ).mp hγ
      have h1_mp := (hq_bd.mono_J (J₁ := J + multiindexOrder (0 : Fin d → ℕ) + multiindexOrder γ)
        (by omega)).mixedPartial hq.1 0 γ
      have hsm1_raw : ContDiff ℝ ∞ (Function.uncurry (mixedPartial 0 γ q)) := by
        have h := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) hq.1.contDiffOn 0 γ
        rwa [Set.univ_prod_univ, contDiffOn_univ] at h
      have h2_mp := (ha_bd.mono_J (J₁ := J + multiindexOrder γ + multiindexOrder (0 : Fin d → ℕ))
        (by omega)).mixedPartial ha.1 γ 0
      rw [h0r, sub_zero] at h2_mp
      have hsm2_raw : ContDiff ℝ ∞ (Function.uncurry (mixedPartial γ 0 a)) := by
        have h := contDiffOn_mixedPartial (isOpen_univ.prod isOpen_univ) ha.1.contDiffOn γ 0
        rwa [Set.univ_prod_univ, contDiffOn_univ] at h
      have h2 := h2_mp.smul ((-Complex.I) ^ multiindexOrder γ) hsm2_raw
      have hnormI : ‖(-Complex.I) ^ multiindexOrder γ‖ = 1 := by simp
      rw [hnormI, one_mul] at h2
      have hsm2 : ContDiff ℝ ∞ (Function.uncurry fun x ξ =>
          (-Complex.I) ^ multiindexOrder γ * mixedPartial γ 0 a x ξ) :=
        contDiff_const.mul hsm2_raw
      have hprod := (hCmul hBq hBa hsm1_raw hsm2 h1_mp h2).smul (taylorFactorialCoefficient γ)
        (hsm1_raw.mul hsm2)
      have hord : m₁ - (multiindexOrder γ : ℝ) + m₂ ≤ m₁ + m₂ := by
        linarith [Nat.cast_nonneg (α := ℝ) (multiindexOrder γ)]
      have hmono := hprod.mono_order hord (by positivity)
      simpa only [mul_assoc] using hmono)
  have hsum_eq : (∑ γ ∈ taylorIndexSet d N,
      ‖taylorFactorialCoefficient γ‖ * C_mul * B_q * B_a) = C * B_q * B_a := by
    dsimp only [C]; rw [Finset.sum_mul, Finset.sum_mul]
  rwa [hsum_eq] at hsum

private theorem coordinatePartial_pow_zero_fn (j : Fin d) (k : ℕ) :
    (coordinatePartial (F := ℂ) j ^ k) (0 : EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ']
      change coordinatePartial j ((coordinatePartial (F := ℂ) j ^ k) 0) = 0
      rw [ih, coordinatePartial_zero]

private theorem multiindexPartial_const_eq_zero (c : ℂ) (α : Fin d → ℕ)
    (hα : multiindexOrder α ≠ 0) :
    multiindexPartial α (fun _ : EuclideanSpace ℝ (Fin d) => c) = 0 := by
  have hex : ∃ j : Fin d, 0 < α j := by
    by_contra hall; push_neg at hall
    exact hα (Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero (hall j))
  have hlist : ∀ (l : List (Fin d)) (c₀ : ℂ), (∃ j ∈ l, 0 < α j) →
      ((l.map fun j => coordinatePartial (F := ℂ) j ^ α j).prod) (fun _ => c₀) = 0 := by
    intro l
    induction l with
    | nil => intro _ ⟨_, hm, _⟩; exact False.elim (List.not_mem_nil hm)
    | cons a l' ih =>
        intro c₀ hmem
        simp only [List.map_cons, List.prod_cons]
        change (coordinatePartial (F := ℂ) a ^ α a)
          (((l'.map fun j => coordinatePartial (F := ℂ) j ^ α j).prod) (fun _ => c₀)) = 0
        by_cases htail : ∃ j ∈ l', 0 < α j
        · rw [ih c₀ htail]; exact coordinatePartial_pow_zero_fn a (α a)
        · have ha_pos : 0 < α a := by
            rcases hmem with ⟨j, hj, hpos⟩
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hpos
            · exact False.elim (htail ⟨j, hj', hpos⟩)
          have hrest : ((l'.map fun j => coordinatePartial (F := ℂ) j ^ α j).prod) (fun _ => c₀) = fun _ => c₀ := by
            clear ih hmem ha_pos
            induction l' with
            | nil => rfl
            | cons b l'' ihl =>
                have hb0 : α b = 0 := Nat.eq_zero_of_le_zero (not_lt.mp fun h => htail ⟨b, List.mem_cons_self, h⟩)
                have ht' : ¬ ∃ j ∈ l'', 0 < α j := fun ⟨j, hj, hp⟩ => htail ⟨j, List.mem_cons_of_mem b hj, hp⟩
                simp only [List.map_cons, List.prod_cons, hb0, pow_zero]
                exact ihl ht'
          rw [hrest]
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha_pos.ne'
          rw [hk, pow_succ]
          change (coordinatePartial (F := ℂ) a ^ k) (coordinatePartial (F := ℂ) a (fun _ => c₀)) = 0
          have hc0 : coordinatePartial (F := ℂ) a (fun _ => c₀) = 0 := by
            funext x; change fderiv ℝ (fun _ => c₀) x _ = 0; simp
          rw [hc0]; exact coordinatePartial_pow_zero_fn a k
  exact hlist (List.finRange d) c (let ⟨j, hj⟩ := hex; ⟨j, List.mem_finRange j, hj⟩)

/-! ### Part 5: Explicit finite-seminorm Lemma A.13 (`lemma_A_13_finite_seminorm`) -/

/-- **Lemma A.13 (explicit finite-seminorm dependence, p. 23)**:
Fix the elliptic geometry `(X, m, x₀, ξ₀, U, Γ, c, R)` (`c, R > 0`).
There exist FIXED neighborhoods `U₁ ⊆ U` (`x₀ ∈ U₁`), `Γ₁ ⋐ Γ` (`ξ₀ ∈ Γ₁`), compact sets
`K_Q ⊆ U` and `K_sym ⊆ U`, a fixed cutoff `ρ_U ∈ 𝓓(X, ℂ)` with `tsupport ρ_U = K_sym` equal to `1`
on an open neighborhood `U_ρ ⊆ U` of `K_Q`, and canonical finite parametrix constructors
`(Q_of, E_of)` for every `A : ProperPDO X m` satisfying `(A.9)` on `U × Γ` and every `N ≥ 1`,
such that:
1. `Q_N := Q_of A hell N hN ∈ Ψ^{-m}_{1,0}(X)` has global classical symbol spatially supported in
   `K_Q`, acts via `u ↦ restrictTempered X (Op(Q_N.symbol)(cutoffTempered ρ_U u))`,
   `E_N := E_of A hell N hN = I - Q_N A` has order `≤ -N` on `U₁ × Γ₁`, and
   `E_N.symbol x ξ = 1 - classicalCompositionSymbol (-m) Q_N.symbol (cutoffSymbol ρ_U A.symbol) x ξ`
   for all `x ∈ U₁, ξ ∈ ℝ^d`;
2. **Finite-seminorm dependence**: for every `N ≥ 1` and derivative order `J : ℕ`, there exists
   a SINGLE finite derivative order `J_a : ℕ` (depending ONLY on `d, m, N, J`) such that for every
   bound `B ≥ 0`, there exists ONE uniform constant `C > 0` (quantified BEFORE `∀ A`, depending
   ONLY on `(d, X, m, x₀, ξ₀, U, Γ, c, R, N, J, B)`) such that for EVERY `A : ProperPDO X m`
   satisfying `(A.9)` and `HasFiniteSymbolBoundOn m K_sym J_a B A.symbol`:
   - `HasFiniteGlobalSymbolBound (-m) J C Q_N.symbol`,
   - `∀ |α| + |β| ≤ J, ∀ x ∈ U₁, ∀ ξ ∈ Γ₁, ‖mixedPartial α β E_N.symbol x ξ‖ ≤ C * weight (-N - |β|) ξ`,
   - `∀ |α| + |β| ≤ J, ∀ x ∈ U₁, ∀ ξ, ‖mixedPartial α β E_N.symbol x ξ‖ ≤ C * weight (0 - |β|) ξ`. -/
theorem lemma_A_13_finite_seminorm
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hξ₀ : ξ₀ ≠ 0)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) (hUX : U ⊆ X)
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ) (hξ₀Γ : ξ₀ ∈ Γ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) :
    ∃ (U₁ Γ₁ K_Q K_sym : Set (EuclideanSpace ℝ (Fin d)))
      (ρ_U : 𝓓(X, ℂ)) (U_ρ : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      IsPositiveCone Γ₁ ∧ IsOpen Γ₁ ∧ ξ₀ ∈ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧
      IsCompact K_Q ∧ U₁ ⊆ K_Q ∧ K_Q ⊆ U ∧
      IsCompact K_sym ∧ K_sym ⊆ U ∧
      tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ) = K_sym ∧
      IsOpen U_ρ ∧ K_Q ⊆ U_ρ ∧ U_ρ ⊆ U ∧ (∀ x ∈ U_ρ, ρ_U x = 1) ∧
      ∃ (Q_of : ∀ (A : ProperPDO X m),
          (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
          ∀ N : ℕ, 1 ≤ N → ProperPDO X (-m))
        (E_of : ∀ (A : ProperPDO X m),
          (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
          ∀ N : ℕ, 1 ≤ N → ProperPDO X 0),
        (∀ A hell N hN,
          (∃ hq_cl : IsClassicalSymbol (-m) (Q_of A hell N hN).symbol,
            ∀ u : ComplexDistribution X,
              (Q_of A hell N hN).op u =
                restrictTempered X (classicalQuantizationDistributionCLM hq_cl (cutoffTempered ρ_U u))) ∧
          HasCompactSpatialSupport (Q_of A hell N hN).symbol K_Q ∧
          (E_of A hell N hN).op = LinearMap.id - (Q_of A hell N hN).op.comp A.op ∧
          IsLocalOrderLeInCone X (E_of A hell N hN).symbol (-(N : ℝ)) U₁ Γ₁ ∧
          (∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
            (E_of A hell N hN).symbol x ξ =
              1 - classicalCompositionSymbol (-m) (Q_of A hell N hN).symbol
                (cutoffSymbol ρ_U A.symbol) x ξ)) ∧
        (∀ (N : ℕ) (hN : 1 ≤ N) (J : ℕ), ∃ J_a : ℕ, ∀ {B : ℝ}, 0 ≤ B →
          ∃ C > 0, ∀ (A : ProperPDO X m)
            (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖),
            HasFiniteSymbolBoundOn m K_sym J_a B A.symbol →
              HasFiniteGlobalSymbolBound (-m) J C (Q_of A hell N hN).symbol ∧
              (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
                ∀ x ∈ U₁, ∀ ξ ∈ Γ₁,
                  ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
                    C * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ) ∧
              (∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
                ∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
                  ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
                    C * weight (0 - (multiindexOrder β : ℝ)) ξ)) := by
  -- Step 1: Fixed geometry and cutoffs (independent of `A`, `N`, `J`, `B`!)
  let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
  obtain ⟨χ', _, U₁, hU₁_open, hx₀U₁, hU₁U, hχ'1⟩ :=
    exists_cutoff_eq_one_near (Ω := U_opens) hx₀U
  let χ : 𝓓(X, ℂ) := extendTestCLM (show U_opens ≤ X from hUX) χ'
  let K_Q : Set (EuclideanSpace ℝ (Fin d)) := tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
  have hKQ_comp : IsCompact K_Q := χ.hasCompactSupport
  have hKQ_U : K_Q ⊆ U := χ'.tsupport_subset
  have hKQ_X : K_Q ⊆ X := hKQ_U.trans hUX
  have hχ1 : ∀ x ∈ U₁, χ x = 1 := hχ'1
  have hU₁_KQ : U₁ ⊆ K_Q := fun x hx =>
    subset_tsupport _ (Function.mem_support.mpr (by rw [hχ1 x hx]; exact one_ne_zero))
  obtain ⟨ρ_U', _, U_ρ, hUρ_open, hKQ_Uρ, hUρU, hρ'1⟩ :=
    exists_cutoff_eq_one_on_compact (Ω := U_opens) hKQ_comp hKQ_U
  let ρ_U : 𝓓(X, ℂ) := extendTestCLM (show U_opens ≤ X from hUX) ρ_U'
  let K_sym : Set (EuclideanSpace ℝ (Fin d)) := tsupport (ρ_U : EuclideanSpace ℝ (Fin d) → ℂ)
  have hKsym_comp : IsCompact K_sym := ρ_U.hasCompactSupport
  have hKsym_U : K_sym ⊆ U := ρ_U'.tsupport_subset
  have hρU1 : ∀ x ∈ U_ρ, ρ_U x = 1 := hρ'1
  let v₀ : EuclideanSpace ℝ (Fin d) := NormedSpace.normalize ξ₀
  have hv₀_mem : v₀ ∈ Γ := by
    change ‖ξ₀‖⁻¹ • ξ₀ ∈ Γ
    exact hΓ hξ₀Γ (inv_pos.mpr (norm_pos_iff.mpr hξ₀))
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp hΓ_open v₀ hv₀_mem
  let δ : ℝ := min (δ' / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ'_pos) (by norm_num)
  have hδ_lt : δ < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'_pos)
  let Γ₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0 ∧ dist (NormedSpace.normalize ξ) v₀ < δ / 2}
  have hξ₀Γ₁ : ξ₀ ∈ Γ₁ := ⟨hξ₀, by simp [v₀, half_pos hδ_pos]⟩
  have hΓ₁_cone : IsPositiveCone Γ₁ := by
    intro ξ ⟨hne, hdist⟩ t ht
    refine ⟨smul_ne_zero ht.ne' hne, ?_⟩
    rw [normalize_smul_pos ht]; exact hdist
  have hΓ₁_open : IsOpen Γ₁ := by
    rw [isOpen_iff_mem_nhds]
    intro ξ ⟨hne, hdist⟩
    have hcont : ContinuousAt (fun η : EuclideanSpace ℝ (Fin d) => dist (NormedSpace.normalize η) v₀) ξ :=
      ((contDiffAt_normalize hne).continuousAt).dist continuousAt_const
    exact Filter.inter_mem (isOpen_ne.mem_nhds hne)
      (hcont.eventually (gt_mem_nhds hdist))
  have hΓ₁_prop : IsProperSubcone Γ₁ Γ := by
    refine ⟨hΓ₁_cone, hΓ₁_open, hΓ, hΓ_open, ?_⟩
    have hsub : Γ₁ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
        closedBall v₀ δ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rintro v ⟨⟨_, hdist⟩, hvs⟩
      have hv1 : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hvs
      have hnv : NormedSpace.normalize v = v := by
        change ‖v‖⁻¹ • v = v; rw [hv1, inv_one, one_smul]
      rw [hnv] at hdist
      exact ⟨Metric.mem_closedBall.mpr (by linarith), hvs⟩
    have hcl_sub : closure (Γ₁ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆
        closedBall v₀ δ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      closure_minimal hsub (isClosed_closedBall.inter isClosed_sphere)
    refine hcl_sub.trans fun v ⟨hv_cb, _⟩ => hδ'_sub ?_
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv_cb) hδ_lt)
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR_le_R₁ : R ≤ R₁ := le_max_left R 1
  let κ : EuclideanSpace ℝ (Fin d) → ℂ := conicHighFreqCutoff v₀ δ R₁
  have hκ_cl : IsClassicalSymbol 0 (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => κ ξ) :=
    isClassicalSymbol_conicHighFreqCutoff v₀ δ hR₁_pos
  let W : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    U_ρ ×ˢ (Γ ∩ {ξ : EuclideanSpace ℝ (Fin d) | R₁ < ‖ξ‖})
  have hW_open : IsOpen W :=
    hUρ_open.prod (hΓ_open.inter (isOpen_lt continuous_const continuous_norm))
  let S_ell : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    K_Q ×ˢ {ξ : EuclideanSpace ℝ (Fin d) |
      R₁ + R₁ / 2 ≤ ‖ξ‖ ∧ dist (NormedSpace.normalize ξ) v₀ ≤ δ}
  have hS_closed : IsClosed S_ell := by
    refine hKQ_comp.isClosed.prod ?_
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro ξ hξ
    by_cases hlo : ‖ξ‖ < R₁ + R₁ / 2
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlo] with η hη hmem
      exact not_le_of_gt hη hmem.1
    · have hge : R₁ + R₁ / 2 ≤ ‖ξ‖ := not_lt.mp hlo
      have hne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hgt : δ < dist (NormedSpace.normalize ξ) v₀ := by
        by_contra hle; exact hξ ⟨hge, not_lt.mp hle⟩
      have hcont : ContinuousAt (fun η : EuclideanSpace ℝ (Fin d) => dist (NormedSpace.normalize η) v₀) ξ :=
        ((contDiffAt_normalize hne).continuousAt).dist continuousAt_const
      filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with η hη hmem
      exact not_le_of_gt hη hmem.2
  have hSW : S_ell ⊆ W := by
    rintro ⟨x, ξ⟩ ⟨hxK, hξ_ge, hξ_dist⟩
    refine ⟨hKQ_Uρ hxK, ?_, show R₁ < ‖ξ‖ by linarith⟩
    have hξ_pos : 0 < ‖ξ‖ := by linarith
    have hnv_mem : NormedSpace.normalize ξ ∈ Γ :=
      hδ'_sub (Metric.mem_ball.mpr (lt_of_le_of_lt hξ_dist hδ_lt))
    have hrec : ξ = ‖ξ‖ • NormedSpace.normalize ξ := by
      change ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ)
      rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    rw [hrec]; exact hΓ hnv_mem hξ_pos
  let ψ_cut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x ξ => χ x * κ ξ
  have hχ_cl : IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => χ x) := by
    have h := isClassicalSymbol_cutoffSymbol (ProperPDO.id X).isLocalSymbol χ
    have heq : cutoffSymbol χ (ProperPDO.id X).symbol = fun x _ => χ x := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem χ _ hx]; change χ x * (1 : ℂ) = χ x; rw [mul_one]
      · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn, image_eq_zero_of_notMem_tsupport hn]
    rwa [heq] at h
  have hψ_cl : IsClassicalSymbol 0 ψ_cut := by
    have h := hχ_cl.mul hκ_cl; simpa only [zero_add] using h
  have hψ_zero_compl : ∀ p ∉ S_ell, ψ_cut p.1 p.2 = 0 := by
    rintro ⟨x, ξ⟩ hnot
    dsimp only [ψ_cut]
    by_cases hx : x ∈ K_Q
    · by_cases hlo : ‖ξ‖ ≤ R₁ + R₁ / 2
      · dsimp only [κ]
        rw [conicHighFreqCutoff_eq_zero_of_norm_le v₀ δ hR₁_pos hlo, mul_zero]
      · have hgt : R₁ + R₁ / 2 < ‖ξ‖ := not_le.mp hlo
        have hdist : δ < dist (NormedSpace.normalize ξ) v₀ := by
          by_contra hle; exact hnot ⟨hx, hgt.le, not_lt.mp hle⟩
        have hdist' : δ ≤ ‖NormedSpace.normalize ξ - v₀‖ := by rw [← dist_eq_norm]; exact hdist.le
        dsimp only [κ, conicHighFreqCutoff]
        rw [if_neg (by linarith), angularBump_eq_zero hδ_pos hdist', Complex.ofReal_zero,
          mul_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  -- Step 2: Canonical `b0_of`, `q_of`, `Q_of`, `E_of` for every elliptic `A` and `N ≥ 1`
  let a_loc_of : ProperPDO X m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun A => cutoffSymbol ρ_U A.symbol
  have ha_loc_cl : ∀ A : ProperPDO X m, IsClassicalSymbol m (a_loc_of A) :=
    fun A => isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U
  have ha_loc_K : ∀ A : ProperPDO X m, HasCompactSpatialSupport (a_loc_of A) K_sym :=
    fun A => hasCompactSpatialSupport_cutoffSymbol ρ_U A.symbol
  have ha_loc_eq : ∀ (A : ProperPDO X m) (x : EuclideanSpace ℝ (Fin d)), x ∈ U_ρ → ∀ ξ,
      a_loc_of A x ξ = A.symbol x ξ := fun A x hx ξ => by
    dsimp only [a_loc_of]
    rw [cutoffSymbol_eq_mul_of_mem ρ_U A.symbol (hUX (hUρU hx)) ξ, hρU1 x hx, one_mul]
  have ha_ell_W : ∀ (A : ProperPDO X m)
      (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖),
      ∀ p ∈ W, c * weight m p.2 ≤ ‖a_loc_of A p.1 p.2‖ := by
    intro A hell ⟨x, ξ⟩ ⟨hxUρ, hξΓ, hξR⟩
    have hξR' : R₁ < ‖ξ‖ := hξR
    rw [ha_loc_eq A x hxUρ ξ]
    exact hell x (hUρU hxUρ) ξ hξΓ (by linarith)
  have ha_nz_W : ∀ (A : ProperPDO X m)
      (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖),
      ∀ p ∈ W, a_loc_of A p.1 p.2 ≠ 0 := fun A hell p hp =>
    norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc (weight_pos m p.2)) (ha_ell_W A hell p hp))
  let b0_of : ProperPDO X m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun A x ξ => ψ_cut x ξ * (a_loc_of A x ξ)⁻¹
  have hb0_cl : ∀ (A : ProperPDO X m)
      (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖),
      IsClassicalSymbol (-m) (b0_of A) := by
    intro A hell
    have hb0_sm : ContDiff ℝ ∞ (Function.uncurry (b0_of A)) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : p ∈ W
      · exact (hψ_cl.1.contDiffAt).mul (((ha_loc_cl A).1.contDiffAt).inv (ha_nz_W A hell p hp))
      · have hpS : p ∉ S_ell := fun hm => hp (hSW hm)
        refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        refine Filter.eventually_of_mem (hS_closed.isOpen_compl.mem_nhds hpS) fun z hz => ?_
        dsimp only [Function.uncurry, b0_of]
        rw [hψ_zero_compl z hz, zero_mul]
    have hinv_bd := exists_mixedPartial_inv_bound_on hc hW_open hSW (ha_loc_cl A).1.contDiffOn
      (fun α β => by
        obtain ⟨C, hC, hbd⟩ := (ha_loc_cl A).2 α β
        exact ⟨C, hC, fun p _ => hbd p.1 p.2⟩)
      (fun p hp => ha_ell_W A hell p (hSW hp)) (ha_nz_W A hell)
    refine ⟨hb0_sm, fun α β => ?_⟩
    choose Cψ hCψ0 hCψ using hψ_cl.2
    choose Cinv hCinv0 hCinv using hinv_bd
    let C : ℝ := ((multiindexLeibnizTerms β).map fun q =>
      ((multiindexLeibnizTerms α).map fun p_i => Cψ p_i.1 q.1 * Cinv p_i.2 q.2).sum).sum
    have hC0 : 0 ≤ C := List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      exact List.sum_nonneg fun z hz => by
        rcases List.mem_map.mp hz with ⟨p_i, _, rfl⟩
        exact mul_nonneg (hCψ0 p_i.1 q.1) (hCinv0 p_i.2 q.2)
    refine ⟨C, hC0, fun x ξ => ?_⟩
    by_cases hp : (x, ξ) ∈ S_ell
    · have hinv_smW : ContDiffOn ℝ ∞ (Function.uncurry fun y η => (a_loc_of A y η)⁻¹) W :=
        (ha_loc_cl A).1.contDiffOn.inv (ha_nz_W A hell)
      rw [mixedPartial_mul_on hW_open hψ_cl.1.contDiffOn hinv_smW (hSW hp) α β]
      refine norm_list_sum_le_mul (multiindexLeibnizTerms β) _ _ _ fun q hq => ?_
      refine norm_list_sum_le_mul (multiindexLeibnizTerms α) _ _ _ fun p_i _ => ?_
      rw [norm_mul]
      have hq_ord : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) = (multiindexOrder β : ℝ) := by
        have hs : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
          unfold multiindexOrder; rw [← Finset.sum_add_distrib]
          exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add β q hq)
        exact_mod_cast hs
      calc
        ‖mixedPartial p_i.1 q.1 ψ_cut x ξ‖ *
            ‖mixedPartial p_i.2 q.2 (fun y η => (a_loc_of A y η)⁻¹) x ξ‖
            ≤ (Cψ p_i.1 q.1 * weight (0 - (multiindexOrder q.1 : ℝ)) ξ) *
                (Cinv p_i.2 q.2 * weight (-m - (multiindexOrder q.2 : ℝ)) ξ) :=
              mul_le_mul (hCψ p_i.1 q.1 x ξ) (hCinv p_i.2 q.2 (x, ξ) hp) (norm_nonneg _)
                (mul_nonneg (hCψ0 p_i.1 q.1) (weight_nonneg _ _))
        _ = (Cψ p_i.1 q.1 * Cinv p_i.2 q.2) *
              (weight (0 - (multiindexOrder q.1 : ℝ)) ξ * weight (-m - (multiindexOrder q.2 : ℝ)) ξ) := by ring
        _ = (Cψ p_i.1 q.1 * Cinv p_i.2 q.2) * weight (-m - (multiindexOrder β : ℝ)) ξ := by
              rw [← weight_add]; congr 2; linarith
    · have hev : Function.uncurry (b0_of A) =ᶠ[𝓝 (x, ξ)]
          Function.uncurry (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) :=
        Filter.eventually_of_mem (hS_closed.isOpen_compl.mem_nhds hp) fun z hz => by
          dsimp only [Function.uncurry, b0_of]; rw [hψ_zero_compl z hz, zero_mul]
      rw [mixedPartial_eq_of_eventuallyEq hev α β]
      have h0 : mixedPartial α β (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) x ξ = 0 := by
        rw [mixedPartial]
        have hf0 : (fun _ : EuclideanSpace ℝ (Fin d) =>
            multiindexPartial β (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) ξ) = fun _ => 0 := by
          funext _; exact congrFun (multiindexPartial_zero_function β) ξ
        rw [hf0]; exact congrFun (multiindexPartial_zero_function α) x
      rw [h0, norm_zero]; exact mul_nonneg hC0 (weight_nonneg _ _)
  have hb0_K : ∀ A : ProperPDO X m, HasCompactSpatialSupport (b0_of A) K_Q := fun A =>
    ⟨hKQ_comp, fun x hx ξ => by
      dsimp only [b0_of, ψ_cut]; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]⟩
  have hb0_inv : ∀ (A : ProperPDO X m)
      (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖),
      ∀ x ∈ U₁, ∀ ξ ∈ Γ₁, 2 * R₁ < ‖ξ‖ → b0_of A x ξ * a_loc_of A x ξ = 1 := by
    intro A hell x hxU₁ ξ hξΓ₁ hξ_hi
    dsimp only [b0_of, ψ_cut, κ]
    have hκ1 : conicHighFreqCutoff v₀ δ R₁ ξ = 1 := by
      rw [conicHighFreqCutoff_eq_angularBump_of_norm_ge v₀ δ hR₁_pos hξ_hi.le,
        angularBump_eq_one hδ_pos (by rw [← dist_eq_norm]; exact hξΓ₁.2.le), Complex.ofReal_one]
    have hxUρ : x ∈ U_ρ := hKQ_Uρ (hU₁_KQ hxU₁)
    have hξΓ : ξ ∈ Γ := by
      have hξ_pos : 0 < ‖ξ‖ := by linarith
      have hnv : NormedSpace.normalize ξ ∈ Γ :=
        hδ'_sub (Metric.mem_ball.mpr (lt_trans hξΓ₁.2 (lt_trans (half_lt_self hδ_pos) hδ_lt)))
      have hrec : ξ = ‖ξ‖ • NormedSpace.normalize ξ := by
        change ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ); rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      rw [hrec]; exact hΓ hnv hξ_pos
    rw [hχ1 x hxU₁, hκ1, one_mul, one_mul,
      inv_mul_cancel₀ (ha_nz_W A hell (x, ξ) ⟨hxUρ, hξΓ, show R₁ < ‖ξ‖ by linarith⟩)]
  let q_of : ProperPDO X m → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun A N x ξ => ∑ j ∈ Finset.range N, parametrixTerm (b0_of A) (a_loc_of A) j x ξ
  have hq_cl : ∀ (A : ProperPDO X m)
      (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) (N : ℕ),
      IsClassicalSymbol (-m) (q_of A N) := fun A hell N => by
    have hspec := parametrixTerm_spec (hb0_cl A hell) (hb0_K A) (ha_loc_cl A)
    exact IsClassicalSymbol.sum (Finset.range N) (fun j => parametrixTerm (b0_of A) (a_loc_of A) j)
      (fun j _ => (hspec j).1.mono (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  have hq_K : ∀ (A : ProperPDO X m)
      (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) (N : ℕ),
      HasCompactSpatialSupport (q_of A N) K_Q := fun A hell N =>
    ⟨hKQ_comp, fun x hx ξ => Finset.sum_eq_zero fun j _ =>
      (parametrixTerm_spec (hb0_cl A hell) (hb0_K A) (ha_loc_cl A) j).2.2 x hx ξ⟩
  let Q_of : ∀ (A : ProperPDO X m),
      (∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) →
      ∀ N : ℕ, 1 ≤ N → ProperPDO X (-m) :=
    fun A hell N _ => ProperPDO.ofCompactSymbol (hq_cl A hell N) (hq_K A hell N)
      hKQ_X ρ_U U_ρ hUρ_open hKQ_Uρ hρU1
  -- Build `E_of` via `exists_compCompactLeft`
  have hQA_exists : ∀ (A : ProperPDO X m)
      (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) (N : ℕ) (hN : 1 ≤ N),
      ∃ E_N : ProperPDO X 0,
        E_N.op = LinearMap.id - (Q_of A hell N hN).op.comp A.op ∧
        IsLocalOrderLeInCone X E_N.symbol (-(N : ℝ)) U₁ Γ₁ ∧
        (∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
          E_N.symbol x ξ = 1 - classicalCompositionSymbol (-m) (q_of A N) (a_loc_of A) x ξ) := by
    intro A hell N hN
    obtain ⟨η_N, W_N, QA_N, _, hKQ_WN, _, hηN1, hQAN_op, hQAN_sym⟩ :=
      exists_compCompactLeft (hq_cl A hell N) (hq_K A hell N) hKQ_X ρ_U U_ρ hUρ_open hKQ_Uρ hρU1 A
    let QA_N0 : ProperPDO X 0 := ProperPDO.ofOrderLe (show -m + m ≤ 0 by linarith) QA_N
    let E_N : ProperPDO X 0 := ProperPDO.sub (ProperPDO.id X) QA_N0
    have hE_sym : ∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
        E_N.symbol x ξ = 1 - classicalCompositionSymbol (-m) (q_of A N) (a_loc_of A) x ξ := by
      intro x hxU₁ ξ
      change (1 : ℂ) - QA_N.symbol x ξ = _
      rw [hQAN_sym, cutoffSymbol_eq_mul_of_mem η_N _ (hUX (hU₁U hxU₁)) ξ,
        hηN1 x (hKQ_WN (hU₁_KQ hxU₁)), one_mul]
    have hE_cone : IsLocalOrderLeInCone X E_N.symbol (-(N : ℝ)) U₁ Γ₁ := by
      let g_N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
        fun x ξ => -parametrixHighPart N (b0_of A) (a_loc_of A) x ξ -
          classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A) x ξ
      have hg_N_cl : IsClassicalSymbol (-(N : ℝ)) g_N := by
        have h1 : IsClassicalSymbol (-(N : ℝ)) (fun x ξ => -parametrixHighPart N (b0_of A) (a_loc_of A) x ξ) := by
          have h := (isClassicalSymbol_parametrixHighPart (hb0_cl A hell) (hb0_K A) (ha_loc_cl A) N).smul (-1 : ℂ)
          have heq : (fun x ξ => (-1 : ℂ) * parametrixHighPart N (b0_of A) (a_loc_of A) x ξ) =
              fun x ξ => -parametrixHighPart N (b0_of A) (a_loc_of A) x ξ := by funext x ξ; ring
          rwa [heq] at h
        have h2 : IsClassicalSymbol (-(N : ℝ))
            (fun x ξ => -classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A) x ξ) := by
          have h := ((isClassicalSymbol_classicalCompositionRemainder (hq_cl A hell N) (ha_loc_cl A) N).mono
            (show -m + m - (N : ℝ) ≤ -(N : ℝ) by linarith)).smul (-1 : ℂ)
          have heq : (fun x ξ => (-1 : ℂ) * classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A) x ξ) =
              fun x ξ => -classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A) x ξ := by
            funext x ξ; ring
          rwa [heq] at h
        have hsum := h1.add h2
        have heq : (fun x ξ => -parametrixHighPart N (b0_of A) (a_loc_of A) x ξ +
            -classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A) x ξ) = g_N := by
          funext x ξ; dsimp only [g_N]; ring
        rwa [heq] at hsum
      refine isLocalOrderLeInCone_of_eventuallyEq_highFreq E_N.isLocalSymbol hg_N_cl
        hU₁_open (hU₁U.trans hUX) hΓ₁_cone hΓ₁_open (show 0 < 2 * R₁ by positivity) ?_
      intro x hxU₁ ξ hξΓ₁ hξ_hi
      rw [hE_sym x hxU₁ ξ, classicalCompositionSymbol_taylor_expansion N x ξ]
      have hcancel := taylorSymbolPolynomial_parametrixSum_eq (hb0_cl A hell) (hb0_K A) (ha_loc_cl A) hN
        (hb0_inv A hell x hxU₁ ξ hξΓ₁ hξ_hi)
      dsimp only [g_N, q_of] at hcancel ⊢
      linear_combination -hcancel
    exact ⟨E_N, by change LinearMap.id - QA_N.op = _; rw [hQAN_op], hE_cone, hE_sym⟩
  choose E_of hE_op hE_cone hE_sym using hQA_exists
  -- Step 3: Package everything and prove the uniform finite-seminorm bounds!
  refine ⟨U₁, Γ₁, K_Q, K_sym, ρ_U, U_ρ,
    hU₁_open, hx₀U₁, hU₁U,
    hΓ₁_cone, hΓ₁_open, hξ₀Γ₁, hΓ₁_prop,
    hKQ_comp, hU₁_KQ, hKQ_U,
    hKsym_comp, hKsym_U, rfl,
    hUρ_open, hKQ_Uρ, hUρU, hρU1,
    Q_of, E_of, ?_, ?_⟩
  · intro A hell N hN
    exact ⟨⟨hq_cl A hell N, fun _ => rfl⟩, hq_K A hell N, hE_op A hell N hN,
      hE_cone A hell N hN, hE_sym A hell N hN⟩
  · intro N hN J
    let L_max : ℝ := (J : ℝ) + ((N : ℝ) + |-m| + (J : ℝ)) + (d : ℝ) + 1
    let J_rem : ℕ := 2 * ⌈L_max / 2⌉₊ + J
    let J_a : ℕ := max (J + 2 * N) J_rem
    refine ⟨J_a, fun {B} hB => ?_⟩
    -- (a) `a_loc = cutoffSymbol ρ_U A.symbol` bounded at order `J_a` by `C_cut * B`
    obtain ⟨C_cut, hCcut0, hCcut⟩ := exists_cutoffSymbol_finite_bound ρ_U J_a
    let B_a : ℝ := C_cut * B
    have hBa0 : 0 ≤ B_a := mul_nonneg hCcut0 hB
    -- (b) `b0 = ψ_cut * a_loc⁻¹` bounded at order `J + 2 * N` by `C_b0`
    obtain ⟨C_b0, hCb0, hCb0_bd⟩ := exists_cutoff_inv_finite_bound hc hψ_cl hW_open hS_closed hSW
      hψ_zero_compl (J + 2 * N) hBa0
    -- (c) `q_N` bounded at order `J + N` by `C_qN` (order `-m`)
    obtain ⟨C_qN, hCqN0, hCqN_bd⟩ := exists_parametrixSum_finite_bound d m N (J + N) hCb0 hBa0
    -- (d) `parametrixHighPart N b0 a_loc` bounded at order `J` by `C_hi_part` (order `-N`)
    obtain ⟨C_hp, hChp0, hChp_bd⟩ := exists_parametrixHighPart_finite_bound d m N J hCb0 hBa0
    -- (e) `taylorSymbolPolynomial N q_N a_loc` bounded at order `J` by `C_tay * C_qN * B_a` (order `0`)
    obtain ⟨C_tay, hCtay0, hCtay_bd⟩ := exists_taylorSymbolPolynomial_finite_bound d (-m) m N J
    -- (f) `classicalCompositionRemainder N (-m) q_N a_loc` bounded at order `J` by `C_rem * C_qN * B_a` (order `-N`)
    obtain ⟨C_rem, hCrem0, hCrem_bd⟩ := exists_classicalCompositionRemainder_finite_bound hKsym_comp (-m) m N J
    let C_hi : ℝ := C_hp + C_rem * C_qN * B_a
    let C_glob : ℝ := 1 + C_tay * C_qN * B_a + C_rem * C_qN * B_a
    let M_low : ℝ := (1 + 2 * R₁) ^ N
    have hMlow_ge1 : 1 ≤ M_low := one_le_pow₀ (by linarith)
    let C : ℝ := max 1 (max C_qN (max C_hi (C_glob * M_low)))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun A hell hA_bd => ?_⟩
    have ha_loc_bd : HasFiniteGlobalSymbolBound m J_a B_a (a_loc_of A) :=
      hCcut hB A.isLocalSymbol hA_bd
    have hb0_bd : HasFiniteGlobalSymbolBound (-m) (J + 2 * N) C_b0 (b0_of A) :=
      hCb0_bd (ha_loc_cl A) (ha_loc_bd.mono_J (le_max_left _ _)) (ha_ell_W A hell)
    have hqN_bd_JN : HasFiniteGlobalSymbolBound (-m) (J + N) C_qN (q_of A N) :=
      hCqN_bd (hb0_cl A hell) (ha_loc_cl A)
        (hb0_bd.mono_J (by omega)) (ha_loc_bd.mono_J (by omega))
    have hhp_bd : HasFiniteGlobalSymbolBound (-(N : ℝ)) J C_hp
        (parametrixHighPart N (b0_of A) (a_loc_of A)) :=
      hChp_bd (hb0_cl A hell) (ha_loc_cl A) hb0_bd (ha_loc_bd.mono_J (le_max_left _ _))
    have htay_bd : HasFiniteGlobalSymbolBound 0 J (C_tay * C_qN * B_a)
        (taylorSymbolPolynomial N (q_of A N) (a_loc_of A)) := by
      have h := hCtay_bd hCqN0 hBa0 (hq_cl A hell N) (ha_loc_cl A) hqN_bd_JN
        (ha_loc_bd.mono_J (by omega))
      simpa only [neg_add_cancel] using h
    have hrem_bd : HasFiniteGlobalSymbolBound (-(N : ℝ)) J (C_rem * C_qN * B_a)
        (classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A)) := by
      have h := hCrem_bd hCqN0 hBa0 (hq_cl A hell N) (ha_loc_cl A) (ha_loc_K A) hqN_bd_JN
        (ha_loc_bd.mono_J (le_max_right _ _))
      simpa only [neg_add_cancel, zero_sub] using h
    have hqN_bd_C : HasFiniteGlobalSymbolBound (-m) J C (q_of A N) :=
      (hqN_bd_JN.mono_J (Nat.le_add_right J N)).mono_B
        ((le_max_left C_qN _).trans (le_max_right 1 _))
    -- Global order-`0` bound on `U₁ × ℝ^d` for `E_N.symbol`:
    have hE_glob_bd : ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
        ∀ x ∈ U₁, ∀ ξ : EuclideanSpace ℝ (Fin d),
          ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
            C_glob * weight (0 - (multiindexOrder β : ℝ)) ξ := by
      intro α β hle x hxU₁ ξ
      let f_glob : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
        fun y η => (1 : ℂ) - taylorSymbolPolynomial N (q_of A N) (a_loc_of A) y η -
          classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A) y η
      have hev : Function.uncurry (E_of A hell N hN).symbol =ᶠ[𝓝 (x, ξ)] Function.uncurry f_glob :=
        Filter.eventually_of_mem ((hU₁_open.prod isOpen_univ).mem_nhds ⟨hxU₁, mem_univ ξ⟩)
          fun z hz => by
            dsimp only [Function.uncurry, f_glob]
            rw [hE_sym A hell N hN z.1 hz.1 z.2, classicalCompositionSymbol_taylor_expansion N z.1 z.2]
            ring
      rw [mixedPartial_eq_of_eventuallyEq hev α β]
      have h1_bd : HasFiniteGlobalSymbolBound 0 J 1 (fun _ _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) := by
        intro γ δ _ y η
        by_cases h0 : multiindexOrder γ + multiindexOrder δ = 0
        · have hγ0 : γ = 0 := by
            funext j
            have h := Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            change γ j ≤ multiindexOrder γ at h; change γ j = 0; omega
          have hδ0 : δ = 0 := by
            funext j
            have h := Finset.single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            change δ j ≤ multiindexOrder δ at h; change δ j = 0; omega
          subst hγ0; subst hδ0
          simp [mixedPartial, Pi.zero_def, multiindexPartial_zero, weight]
        · have hzero : mixedPartial γ δ (fun _ _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) y η = 0 := by
            by_cases hδ : δ = 0
            · subst hδ
              have h0' : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
              have hγ_ne : multiindexOrder γ ≠ 0 := by omega
              have hval : (fun _ : EuclideanSpace ℝ (Fin d) =>
                  multiindexPartial (0 : Fin d → ℕ) (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) η) =
                  fun _ => (1 : ℂ) := by
                funext _; simp [Pi.zero_def, multiindexPartial_zero]
              rw [mixedPartial, hval]
              exact congrFun (multiindexPartial_const_eq_zero (1 : ℂ) γ hγ_ne) y
            · have hδ_ne : multiindexOrder δ ≠ 0 := by
                intro hz; apply hδ; funext j
                have h := Finset.single_le_sum (f := δ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                change δ j ≤ multiindexOrder δ at h; change δ j = 0; omega
              have hval : (fun _ : EuclideanSpace ℝ (Fin d) =>
                  multiindexPartial δ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) η) = fun _ => 0 := by
                funext _; exact congrFun (multiindexPartial_const_eq_zero (1 : ℂ) δ hδ_ne) η
              rw [mixedPartial, hval]
              exact congrFun (multiindexPartial_zero_function γ) y
          rw [hzero, norm_zero]
          exact mul_nonneg zero_le_one (weight_nonneg _ _)
      have hsm_tay : ContDiff ℝ ∞ (Function.uncurry (taylorSymbolPolynomial N (q_of A N) (a_loc_of A))) :=
        ((hq_cl A hell N).taylorSymbolPolynomial (ha_loc_cl A) N).1
      have hsm_rem : ContDiff ℝ ∞ (Function.uncurry (classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A))) :=
        (isClassicalSymbol_classicalCompositionRemainder (hq_cl A hell N) (ha_loc_cl A) N).1
      have h1sub := h1_bd.sub contDiff_const hsm_tay htay_bd
      have hrem0 : HasFiniteGlobalSymbolBound 0 J (C_rem * C_qN * B_a)
          (classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A)) :=
        hrem_bd.mono_order (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)
      have hfg := h1sub.sub (contDiff_const.sub hsm_tay) hsm_rem hrem0
      exact hfg α β hle x ξ
    -- High-frequency cone order-`-N` bound on `U₁ × Γ₁`:
    have hE_cone_bd : ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β ≤ J →
        ∀ x ∈ U₁, ∀ ξ ∈ Γ₁,
          ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖ ≤
            C * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
      intro α β hle x hxU₁ ξ hξΓ₁
      by_cases hhi : 2 * R₁ < ‖ξ‖
      · let f_hi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
          fun y η => -parametrixHighPart N (b0_of A) (a_loc_of A) y η -
            classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A) y η
        have hopen : IsOpen (U₁ ×ˢ (Γ₁ ∩ {η : EuclideanSpace ℝ (Fin d) | 2 * R₁ < ‖η‖})) :=
          hU₁_open.prod (hΓ₁_open.inter (isOpen_lt continuous_const continuous_norm))
        have hev : Function.uncurry (E_of A hell N hN).symbol =ᶠ[𝓝 (x, ξ)] Function.uncurry f_hi :=
          Filter.eventually_of_mem (hopen.mem_nhds ⟨hxU₁, hξΓ₁, hhi⟩) fun z hz => by
            dsimp only [Function.uncurry, f_hi]
            rw [hE_sym A hell N hN z.1 hz.1 z.2, classicalCompositionSymbol_taylor_expansion N z.1 z.2]
            have hcancel := taylorSymbolPolynomial_parametrixSum_eq (hb0_cl A hell) (hb0_K A)
              (ha_loc_cl A) hN (hb0_inv A hell z.1 hz.1 z.2 hz.2.1 hz.2.2)
            dsimp only [q_of] at hcancel ⊢
            linear_combination -hcancel
        rw [mixedPartial_eq_of_eventuallyEq hev α β]
        have hsm_hp : ContDiff ℝ ∞ (Function.uncurry (parametrixHighPart N (b0_of A) (a_loc_of A))) :=
          (isClassicalSymbol_parametrixHighPart (hb0_cl A hell) (hb0_K A) (ha_loc_cl A) N).1
        have hsm_rem : ContDiff ℝ ∞ (Function.uncurry (classicalCompositionRemainder N (-m) (q_of A N) (a_loc_of A))) :=
          (isClassicalSymbol_classicalCompositionRemainder (hq_cl A hell N) (ha_loc_cl A) N).1
        have hneg_hp := hhp_bd.neg hsm_hp
        have hfhi := hneg_hp.sub hsm_hp.neg hsm_rem hrem_bd
        refine (hfhi α β hle x ξ).trans ?_
        have hleC : C_hi ≤ C :=
          ((le_max_left C_hi _).trans (le_max_right C_qN _)).trans (le_max_right 1 _)
        exact mul_le_mul_of_nonneg_right hleC (weight_nonneg _ _)
      · have hlo : ‖ξ‖ ≤ 2 * R₁ := not_lt.mp hhi
        have hbr : bracket ξ ≤ 1 + 2 * R₁ := by
          have h1 : bracket ξ ≤ 1 + ‖ξ‖ := by
            unfold bracket
            have hsq : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
            calc
              Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ Real.sqrt ((1 + ‖ξ‖) ^ 2) := Real.sqrt_le_sqrt hsq
              _ = 1 + ‖ξ‖ := Real.sqrt_sq (by linarith [norm_nonneg ξ])
          linarith
        have hwN : weight (N : ℝ) ξ ≤ M_low := by
          rw [weight, Real.rpow_natCast]
          exact pow_le_pow_left₀ (bracket_nonneg ξ) hbr N
        have hCglob_nn : 0 ≤ C_glob := by positivity
        have hleC : C_glob * M_low ≤ C :=
          ((le_max_right C_hi _).trans (le_max_right C_qN _)).trans (le_max_right 1 _)
        calc
          ‖mixedPartial α β (E_of A hell N hN).symbol x ξ‖
              ≤ C_glob * weight (0 - (multiindexOrder β : ℝ)) ξ := hE_glob_bd α β hle x hxU₁ ξ
          _ = C_glob * (weight (N : ℝ) ξ * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ) := by
                rw [← weight_add]; congr 2; ring
          _ ≤ C_glob * (M_low * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwN (weight_nonneg _ _)) hCglob_nn
          _ = (C_glob * M_low) * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ := by ring
          _ ≤ C * weight (-(N : ℝ) - (multiindexOrder β : ℝ)) ξ :=
                mul_le_mul_of_nonneg_right hleC (weight_nonneg _ _)
    refine ⟨hqN_bd_C, hE_cone_bd, fun α β hle x hxU₁ ξ => ?_⟩
    have hCglob_le : C_glob ≤ C := by
      have h1 : C_glob ≤ C_glob * M_low := le_mul_of_one_le_right (by positivity) hMlow_ge1
      exact h1.trans (((le_max_right C_hi _).trans (le_max_right C_qN _)).trans (le_max_right 1 _))
    exact (hE_glob_bd α β hle x hxU₁ ξ).trans (mul_le_mul_of_nonneg_right hCglob_le (weight_nonneg _ _))

end Barron.Microlocal

end
