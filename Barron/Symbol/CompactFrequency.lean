module

public import Barron.Symbol.Polynomial
public import Barron.Symbol.InverseGerm
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith

/-!
# Genuine symbols with compact frequency support

Every smooth compactly supported frequency function is a classical and
Fourier–Radon symbol of every real order. The actual norm-smooth family is
its scalar multiple of the constant distribution, and each derivative bound
is proved from compact support. The complement of the source's outer-one
cutoff is a concrete consumer. These facts supply compact-frequency smoothing
without assuming the smoothing estimate itself.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Differential

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every actual totalized ordinary partial is local; its topological support
is contained in the original function's support, without a smoothness premise. -/
theorem tsupport_multiindexPartial_subset (β : Fin d → ℕ)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    tsupport (multiindexPartial β f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro ξ hξ
  by_contra hnot
  have hgerm : f =ᶠ[𝓝 ξ] (0 : EuclideanSpace ℝ (Fin d) → F) :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have hz : multiindexPartial β f ξ = 0 := by
    rw [multiindexPartial_eq_of_eventuallyEq hgerm β, multiindexPartial_zero_function]
    rfl
  exact hξ hz

/-- The actual finite derivative preserves compact support. -/
theorem hasCompactSupport_multiindexPartial (β : Fin d → ℕ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : HasCompactSupport f) :
    HasCompactSupport (multiindexPartial β f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_multiindexPartial_subset β f)

end Barron.Differential

namespace Barron.Symbol

open Differential FourierRadon

variable {d : ℕ} {m ρ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℂ}

/-- Compact support supplies every real-order bound on every actual partial,
with the constant chosen before the frequency. -/
theorem exists_compact_frequency_multiindex_bound
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (m : ℝ) (β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial β f ξ‖ ≤ C * weight (m - multiindexOrder β) ξ := by
  apply (exists_weight_bound_iff_bddAbove (m - multiindexOrder β) id
    (multiindexPartial β f)).mpr
  have hc : Continuous (fun ξ =>
      weight (-(m - multiindexOrder β)) ξ * ‖multiindexPartial β f ξ‖) :=
    (continuous_weight _).mul (contDiff_multiindexPartial β hf).continuous.norm
  exact hc.bddAbove_range_of_hasCompactSupport
    (hasCompactSupport_multiindexPartial β hs).norm.mul_left

/-- A smooth compactly supported frequency function has arbitrary real
classical order; all positive spatial derivatives actually vanish. -/
theorem isClassicalSymbol_compact_frequency
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (m : ℝ) :
    IsClassicalSymbol m (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => f ξ) := by
  refine ⟨hf.comp contDiff_snd, fun α β => ?_⟩
  by_cases hα : α = 0
  · subst α
    obtain ⟨C, hC, hbound⟩ := exists_compact_frequency_multiindex_bound hf hs m β
    refine ⟨C, hC, fun x ξ => ?_⟩
    simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero, multiindexOrder]
      using hbound ξ
  · refine ⟨0, le_rfl, fun x ξ => ?_⟩
    simp only [mixedPartial, multiindexPartial_const_of_ne α hα, Pi.zero_apply,
      norm_zero, zero_mul, le_refl]

variable [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The actual constant-distribution family gives every nonnegative Fourier
moment and every real symbol order to a smooth compact frequency function. -/
theorem isFourierRadonSymbol_compact_frequency
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (hρ : 0 ≤ ρ) (m : ℝ) :
    IsFourierRadonSymbol m ρ (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => f ξ) := by
  let M : ℂ →L[ℝ] FourierRadon ρ (EuclideanSpace ℝ (Fin d)) :=
    (constantCLM ρ).restrictScalars ℝ
  refine ⟨isClassicalSymbol_compact_frequency hf hs m, hρ,
    M ∘ f, M.contDiff.comp hf, ?_, fun β => ?_⟩
  · intro x ξ
    change toBoundedContinuous hρ (constant ρ (f ξ)) x = f ξ
    rw [toBoundedContinuous_constant]
    rfl
  · obtain ⟨C, hC, hbound⟩ := exists_compact_frequency_multiindex_bound hf hs m β
    refine ⟨‖M‖ * C, mul_nonneg (norm_nonneg _) hC, fun ξ => ?_⟩
    have heq := congrFun (multiindexPartial_clm M β hf) ξ
    rw [heq]
    calc
      ‖M (multiindexPartial β f ξ)‖ ≤ ‖M‖ * ‖multiindexPartial β f ξ‖ := M.le_opNorm _
      _ ≤ ‖M‖ * (C * weight (m - multiindexOrder β) ξ) :=
        mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg _)
      _ = (‖M‖ * C) * weight (m - (∑ j, β j : ℕ)) ξ := by
        simp only [multiindexOrder, mul_assoc]

omit [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] in
/-- The complement of a cutoff equal to one outside a ball has genuine
compact support, even when the radius is zero or negative. -/
theorem hasCompactSupport_one_sub_of_eq_one_outside
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (T : ℝ)
    (hone : ∀ ξ, T ≤ ‖ξ‖ → χ ξ = 1) :
    HasCompactSupport (fun ξ => 1 - χ ξ) := by
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) T).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  by_contra hout
  have hgt : T < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hout
  exact hξ (by change 1 - χ ξ = 0; rw [hone ξ hgt.le, sub_self])

/-- The source cutoff complement is an actual Fourier–Radon symbol of
every order, with no compact-support or derivative-bound conclusion assumed. -/
theorem isFourierRadonSymbol_cutoff_complement
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (T : ℝ) (hone : ∀ ξ, T ≤ ‖ξ‖ → χ ξ = 1) (hρ : 0 ≤ ρ) (m : ℝ) :
    IsFourierRadonSymbol m ρ (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => 1 - χ ξ) :=
  isFourierRadonSymbol_compact_frequency (contDiff_const.sub hχ)
    (hasCompactSupport_one_sub_of_eq_one_outside T hone) hρ m

end Barron.Symbol

end
