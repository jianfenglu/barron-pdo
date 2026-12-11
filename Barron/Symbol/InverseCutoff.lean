module

public import Barron.Symbol.InverseNormalization
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth cutoff of the actual inverse family

The cutoff vanishes on a neighborhood of the invertibility boundary. Thus
multiplying the genuine inverse by it extends smoothly through that boundary.
The cutoff estimates are proved from smoothness and equality to one outside
a ball; no derivative estimates of the cutoff are assumed.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Symbol

open Differential FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ}

private theorem compactSupport_of_zero_outside_ball {F : Type*} [Zero F]
    (f : EuclideanSpace ℝ (Fin d) → F) (T : ℝ)
    (hf : ∀ ξ, T < ‖ξ‖ → f ξ = 0) : HasCompactSupport f := by
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) T).of_isClosed_subset
    (isClosed_tsupport f)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  by_contra hout
  have hgt : T < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hout
  exact hξ (hf ξ hgt)

/-- A smooth scalar cutoff equal to one outside a ball has order-zero
frequency estimates of every order, with constants before the frequency. -/
theorem exists_cutoff_multiindex_bound
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (T : ℝ) (hone : ∀ ξ, T ≤ ‖ξ‖ → χ ξ = 1) (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial β χ ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ := by
  by_cases hβ : β = 0
  · subst β
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) T).exists_bound_of_continuousOn hχ.continuous.continuousOn
    refine ⟨max C 1, (zero_le_one.trans (le_max_right C 1)), fun ξ => ?_⟩
    simp only [Pi.zero_def, multiindexPartial_zero, multiindexOrder,
      Finset.sum_const_zero, Nat.cast_zero, neg_zero, weight_zero_order, mul_one]
    by_cases hξ : ‖ξ‖ ≤ T
    · exact (hC ξ (by simpa only [Metric.mem_closedBall, dist_zero_right] using hξ)).trans
        (le_max_left C 1)
    · rw [hone ξ (le_of_not_ge hξ), norm_one]
      exact le_max_right C 1
  · have hs : HasCompactSupport (multiindexPartial β χ) :=
      compactSupport_of_zero_outside_ball _ T (fun ξ hξ => by
        have heq : χ =ᶠ[𝓝 ξ] fun _ => (1 : ℂ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hξ] with η hη
          exact hone η hη.le
        rw [multiindexPartial_eq_of_eventuallyEq heq β,
          multiindexPartial_const_of_ne β hβ]
        rfl)
    have hc : Continuous (fun ξ =>
        weight (multiindexOrder β : ℝ) ξ * ‖multiindexPartial β χ ξ‖) :=
      (continuous_weight _).mul (contDiff_multiindexPartial β hχ).continuous.norm
    have hb : BddAbove (Set.range fun ξ =>
        weight (multiindexOrder β : ℝ) ξ * ‖multiindexPartial β χ ξ‖) :=
      hc.bddAbove_range_of_hasCompactSupport hs.norm.mul_left
    apply (exists_weight_bound_iff_bddAbove (-(multiindexOrder β : ℝ)) id
      (multiindexPartial β χ)).mpr
    simpa only [neg_neg, id_eq] using hb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ρ : ℝ}

/-- The cutoff inverse is the actual product of the given cutoff with the
native inverse. Its identity with the source zero extension is proved below. -/
def inverseCutoffFamily (hρ : 0 ≤ ρ)
    (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    (P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E) :
    EuclideanSpace ℝ (Fin d) → FourierRadon ρ E :=
  fun ξ => χ ξ • algebraInverse hρ (P ξ)

private theorem cutoff_eventually_zero
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} {R ε : ℝ}
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ < R + ε) :
    χ =ᶠ[𝓝 ξ] 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with η hη
  exact hzero η hη.le

/-- The gap between the cutoff's zero region and the invertibility boundary
gives genuine global norm smoothness of the source zero extension. -/
theorem contDiff_inverseCutoffFamily (hρ : 0 ≤ ρ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E}
    (hχ : ContDiff ℝ ∞ χ) (hP : ContDiff ℝ ∞ P)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ (P ξ)) :
    ContDiff ℝ ∞ (inverseCutoffFamily hρ χ P) := by
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  by_cases hξ : R ≤ ‖ξ‖
  · exact hχ.contDiffAt.smul
      ((contDiffAt_algebraInverse hρ (hunit ξ hξ) ∞).comp ξ hP.contDiffAt)
  · have hnear : χ =ᶠ[𝓝 ξ] 0 := cutoff_eventually_zero hzero (by linarith)
    apply (contDiffAt_const (c := (0 : FourierRadon ρ E))).congr_of_eventuallyEq
    exact hnear.mono fun η hη => by
      change χ η = 0 at hη
      change χ η • algebraInverse hρ (P η) = 0
      rw [hη, zero_smul]

/-- The cutoff family represents the literal reciprocal symbol outside the
source radius and its specified zero extension inside. -/
theorem inverseCutoffFamily_representative (hρ : 0 ≤ ρ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E}
    {p : E → EuclideanSpace ℝ (Fin d) → ℂ}
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ (P ξ))
    (x : E) (ξ : EuclideanSpace ℝ (Fin d)) :
    toBoundedContinuous hρ (inverseCutoffFamily hρ χ P ξ) x =
      if R ≤ ‖ξ‖ then χ ξ * (p x ξ)⁻¹ else 0 := by
  change (toBoundedContinuousCLM hρ (χ ξ • algebraInverse hρ (P ξ))) x = _
  rw [map_smul]
  change χ ξ * toBoundedContinuous hρ (algebraInverse hρ (P ξ)) x = _
  split_ifs with hξ
  · rw [toBoundedContinuous_algebraInverse hρ (hunit ξ hξ), hrep]
  · rw [hzero ξ (by linarith), zero_mul]

end Barron.Symbol

end
