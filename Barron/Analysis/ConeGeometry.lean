module

public import Barron.Analysis.Weight
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Separation of positive cones

The spherical closure, not merely the open spherical section, occurs in the
compact containment assumption. These geometric lemmas supply the separation
step in Appendix A.3. They do not construct distributions or establish the
localization estimate of that lemma.
-/

@[expose] public noncomputable section

open Set Metric NormedSpace

namespace Barron
namespace ConeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stability under every strictly positive real dilation. Convexity is not
part of the conic hypothesis in Appendix A. -/
def IsPositiveCone (Γ : Set E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ Γ → ∀ ⦃r : ℝ⦄, 0 < r → r • x ∈ Γ

/-- The actual spherical section of a cone. -/
def sphericalSection (Γ : Set E) : Set E := Γ ∩ sphere 0 1

theorem normalize_mem {Γ : Set E} (hΓ : IsPositiveCone Γ)
    {x : E} (hx : x ∈ Γ) (hx0 : x ≠ 0) : normalize x ∈ Γ :=
  hΓ hx (inv_pos.mpr (norm_pos_iff.mpr hx0))

theorem normalize_notMem {Γ : Set E} (hΓ : IsPositiveCone Γ)
    {x : E} (hx : x ∉ Γ) (hx0 : x ≠ 0) : normalize x ∉ Γ := by
  intro h
  have hm := hΓ h (norm_pos_iff.mpr hx0)
  rw [norm_smul_normalize] at hm
  exact hx hm

theorem normalize_mem_sphericalSection {Γ : Set E} (hΓ : IsPositiveCone Γ)
    {x : E} (hx : x ∈ Γ) (hx0 : x ≠ 0) :
    normalize x ∈ sphericalSection Γ := by
  refine ⟨normalize_mem hΓ hx hx0, ?_⟩
  simpa only [mem_sphere, dist_zero_right] using norm_normalize hx0

theorem norm_normalize_le_one (x : E) : ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (norm_normalize hx).le

/-- A division-free estimate relating a vector difference to its angular
difference. It also holds when either vector is zero. -/
theorem norm_mul_dist_normalize_le (x y : E) :
    ‖x‖ * dist (normalize x) (normalize y) ≤ 2 * ‖x - y‖ := by
  have heq : ‖x‖ • (normalize x - normalize y) =
      (x - y) + (‖y‖ - ‖x‖) • normalize y := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  calc
    ‖x‖ * dist (normalize x) (normalize y) =
        ‖‖x‖ • (normalize x - normalize y)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), dist_eq_norm]
    _ = ‖(x - y) + (‖y‖ - ‖x‖) • normalize y‖ := congrArg norm heq
    _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • normalize y‖ := norm_add_le _ _
    _ = ‖x - y‖ + |‖y‖ - ‖x‖| * ‖normalize y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ + |‖y‖ - ‖x‖| := by
      gcongr
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (norm_normalize_le_one y) (abs_nonneg (‖y‖ - ‖x‖))
    _ ≤ 2 * ‖x - y‖ := by
      have h := abs_norm_sub_norm_le y x
      rw [norm_sub_rev y x] at h
      linarith

/-- Compact containment of the closed spherical section produces one angular
separation constant, chosen before the two vectors. -/
theorem exists_angular_separation {Γ' Γ : Set E}
    (hΓ' : IsPositiveCone Γ') (hΓ : IsPositiveCone Γ)
    (ho : IsOpen Γ)
    (hc : IsCompact (closure (sphericalSection Γ')))
    (hsub : closure (sphericalSection Γ') ⊆ Γ) :
    ∃ δ > 0, ∀ x ∈ Γ', ∀ y ∉ Γ, y ≠ 0 →
      δ ≤ dist (normalize x) (normalize y) := by
  obtain ⟨δ, hδ, hb⟩ := hc.exists_thickening_subset_open ho hsub
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro x hx y hy hy0
  by_cases hx0 : x = 0
  · subst x
    simpa only [normalize_zero_eq_zero, dist_zero_left, norm_normalize hy0]
      using (min_le_right δ 1)
  apply (min_le_left δ 1).trans
  have hxc : normalize x ∈ closure (sphericalSection Γ') :=
    subset_closure (normalize_mem_sphericalSection hΓ' hx hx0)
  have hyn := normalize_notMem hΓ hy hy0
  by_contra! hdist
  apply hyn
  apply hb
  exact mem_thickening_iff.mpr ⟨normalize x, hxc, by simpa [dist_comm] using hdist⟩

/-- The bracket separation used in the off-cone integral. No restriction on
the size of the vectors, and no positive-dimension assumption, is needed. -/
theorem exists_bracket_separation {Γ' Γ : Set E}
    (hΓ' : IsPositiveCone Γ') (hΓ : IsPositiveCone Γ)
    (ho : IsOpen Γ)
    (hc : IsCompact (closure (sphericalSection Γ')))
    (hsub : closure (sphericalSection Γ') ⊆ Γ) :
    ∃ C > 0, ∀ x ∈ Γ', ∀ y ∉ Γ,
      bracket x + bracket y ≤ C * bracket (x - y) := by
  obtain ⟨δ, hδ, hd⟩ := exists_angular_separation hΓ' hΓ ho hc hsub
  refine ⟨2 + 4 / δ, by positivity, ?_⟩
  intro x hx y hy
  by_cases hy0 : y = 0
  · subst y
    simp only [sub_zero, bracket_zero]
    have hC : 0 ≤ 4 / δ := by positivity
    have h := one_le_bracket x
    nlinarith [mul_nonneg hC (bracket_nonneg x)]
  · have hsep := hd x hx y hy hy0
    have hnx := norm_mul_dist_normalize_le x y
    have hny := norm_mul_dist_normalize_le y x
    rw [dist_comm (normalize y) (normalize x), norm_sub_rev y x] at hny
    have hdx := mul_le_mul_of_nonneg_right hsep (norm_nonneg x)
    have hdy := mul_le_mul_of_nonneg_right hsep (norm_nonneg y)
    have hn : (‖x‖ + ‖y‖) * δ ≤ 4 * ‖x - y‖ := by nlinarith
    have hn' : ‖x‖ + ‖y‖ ≤ (4 / δ) * ‖x - y‖ := by
      have hn'' : ‖x‖ + ‖y‖ ≤ (4 * ‖x - y‖) / δ := (le_div_iff₀ hδ).2 hn
      simpa only [div_mul_eq_mul_div] using hn''
    have hC : 0 ≤ 4 / δ := by positivity
    calc
      bracket x + bracket y ≤ 2 + (‖x‖ + ‖y‖) := by
        linarith [bracket_le_one_add_norm x, bracket_le_one_add_norm y]
      _ ≤ 2 + (4 / δ) * ‖x - y‖ := by linarith [hn']
      _ ≤ (2 + 4 / δ) * bracket (x - y) := by
        have hm := mul_le_mul_of_nonneg_left (norm_le_bracket (x - y)) hC
        linarith [one_le_bracket (x - y)]

/-- In every proper real normed space, in particular the paper's Euclidean
space of any finite dimension, compactness of the closed spherical section
is automatic. The closure-containment premise is still required. -/
theorem exists_bracket_separation_of_proper [ProperSpace E] {Γ' Γ : Set E}
    (hΓ' : IsPositiveCone Γ') (hΓ : IsPositiveCone Γ)
    (ho : IsOpen Γ)
    (hsub : closure (sphericalSection Γ') ⊆ Γ) :
    ∃ C > 0, ∀ x ∈ Γ', ∀ y ∉ Γ,
      bracket x + bracket y ≤ C * bracket (x - y) := by
  apply exists_bracket_separation hΓ' hΓ ho _ hsub
  exact (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure
    (closure_minimal inter_subset_right isClosed_sphere)

end ConeGeometry
end Barron
