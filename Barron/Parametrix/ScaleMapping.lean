module

public import Barron.Fourier.RadonOrder
public import Barron.Parametrix.Algebra
public import Barron.Analysis.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytic mappings of actual distribution endomorphisms on the Fourier–Radon scale

Each mapping assertion constructs a continuous linear map between the original
weighted spaces and identifies it with the same endomorphism on every original
distribution. The power theorem iterates an actual one-order gain through the
printed closed regularity window. It is a generic analytic helper; the concrete
parametrix must separately provide its genuine first-order defect estimates.
-/

@[expose] public noncomputable section

open scoped SchwartzMap

namespace Barron.Parametrix

open FourierRadon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A continuous realization on the original scale, agreeing on every input
with the given endomorphism of the full tempered-distribution carrier. -/
def MapsFourierRadon (T : Module.End ℂ 𝓢'(E, ℂ)) (s t : ℝ) : Prop :=
  ∃ Q : FourierRadon s E →L[ℂ] FourierRadon t E,
    ∀ u, (Q u).toDistribution = T u.toDistribution

namespace MapsFourierRadon

variable {S T : Module.End ℂ 𝓢'(E, ℂ)} {r s s' t t' ρ : ℝ}

theorem zero (s t : ℝ) : MapsFourierRadon (0 : Module.End ℂ 𝓢'(E, ℂ)) s t :=
  ⟨0, fun _ => toDistribution_zero t⟩

theorem one (s : ℝ) : MapsFourierRadon (1 : Module.End ℂ 𝓢'(E, ℂ)) s s :=
  ⟨ContinuousLinearMap.id ℂ _, fun _ => rfl⟩

/-- The actual input distribution is retained when its original moment is lowered. -/
theorem input_mono (hT : MapsFourierRadon T s t) (hss' : s ≤ s') :
    MapsFourierRadon T s' t := by
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨Q.comp (inclusionCLM hss'), fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hQ, inclusionCLM_toDistribution]

theorem output_mono (hT : MapsFourierRadon T s t) (htt' : t' ≤ t) :
    MapsFourierRadon T s t' := by
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨(inclusionCLM htt').comp Q, fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, inclusionCLM_toDistribution, hQ]

theorem add (hS : MapsFourierRadon S s t) (hT : MapsFourierRadon T s t) :
    MapsFourierRadon (S + T) s t := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨P + Q, fun u => ?_⟩
  change (P u + Q u).toDistribution = S u.toDistribution + T u.toDistribution
  rw [toDistribution_add, hP, hQ]

theorem sub (hS : MapsFourierRadon S s t) (hT : MapsFourierRadon T s t) :
    MapsFourierRadon (S - T) s t := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨P - Q, fun u => ?_⟩
  change (toDistributionLinearMap t) (P u - Q u) = _
  rw [map_sub]
  change (P u).toDistribution - (Q u).toDistribution = _
  rw [hP, hQ]
  rfl

theorem smul (hT : MapsFourierRadon T s t) (c : ℂ) :
    MapsFourierRadon (c • T) s t := by
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨c • Q, fun u => ?_⟩
  change (c • Q u).toDistribution = c • T u.toDistribution
  rw [toDistribution_smul, hQ]

/-- Endomorphism multiplication is actual composition in this order. -/
theorem mul (hS : MapsFourierRadon S r t) (hT : MapsFourierRadon T s r) :
    MapsFourierRadon (S * T) s t := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hT
  refine ⟨P.comp Q, fun u => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hP, hQ]
  rfl

theorem finset_sum {I : Type*} (F : I → Module.End ℂ 𝓢'(E, ℂ))
    (l : Finset I) (hF : ∀ i ∈ l, MapsFourierRadon (F i) s t) :
    MapsFourierRadon (∑ i ∈ l, F i) s t := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero (E := E) s t
  | @insert i l hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

theorem pow (hT : MapsFourierRadon T s s) (N : ℕ) :
    MapsFourierRadon (T ^ N) s s := by
  induction N with
  | zero => simpa only [pow_zero] using one (E := E) s
  | succ N ih => simpa only [pow_succ] using ih.mul hT

/-- One uniform operator bound precedes every original input. -/
theorem exists_bound (hT : MapsFourierRadon T s t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : FourierRadon s E,
      ∃ v : FourierRadon t E, v.toDistribution = T u.toDistribution ∧
        ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨Q, hQ⟩ := hT
  exact ⟨‖Q‖, norm_nonneg _, fun u => ⟨Q u, hQ u, Q.le_opNorm u⟩⟩

end MapsFourierRadon

/-- The actual N-fold error has N-order gain on exactly the printed closed
window. Zero iterations remain the identity, and both endpoints are included. -/
theorem mapsFourierRadon_pow_gain
    (T : Module.End ℂ 𝓢'(E, ℂ)) {ρ s : ℝ}
    (hT : ∀ r : ℝ, |r| ≤ ρ - 1 → MapsFourierRadon T (r - 1) r)
    (N : ℕ) (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    MapsFourierRadon (T ^ N) (s - (N : ℝ)) s := by
  induction N generalizing s with
  | zero => simpa only [Nat.cast_zero, sub_zero, pow_zero] using MapsFourierRadon.one (E := E) s
  | succ N ih =>
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hlower' : (N : ℝ) - ρ ≤ s - 1 := by
      push_cast at hlower
      linarith
    have hupper' : s - 1 ≤ ρ - 1 := by linarith
    have hs : |s| ≤ ρ - 1 := by
      apply abs_le.mpr
      constructor
      · push_cast at hlower
        linarith
      · exact hupper
    have hcomp := (hT s hs).mul (ih hlower' hupper')
    have hindex : (s - 1) - (N : ℝ) = s - ((N + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hindex, ← pow_succ'] at hcomp
    exact hcomp

/-- Finite parametrix sums are analytically bounded once their actual
initial inverse and actual one-order defect have the required scale maps. -/
theorem mapsFourierRadon_finiteParametrix
    (B P : Module.End ℂ 𝓢'(E, ℂ)) {ρ s : ℝ}
    (hB : MapsFourierRadon B s s)
    (hE : ∀ r : ℝ, |r| ≤ ρ - 1 → MapsFourierRadon (leftError B P) (r - 1) r)
    (N : ℕ) (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    MapsFourierRadon (finiteParametrix B P N) s s := by
  apply MapsFourierRadon.finset_sum
  intro j hj
  have hjN : j ≤ N := (Finset.mem_range.mp hj).le
  have hlowerj : (j : ℝ) - ρ ≤ s := by
    have hcast : (j : ℝ) ≤ N := by exact_mod_cast hjN
    linarith
  have hpower := mapsFourierRadon_pow_gain (leftError B P) hE j hlowerj hupper
  exact (hpower.input_mono (sub_le_self s (Nat.cast_nonneg j))).mul hB

end Barron.Parametrix

end
