module

public import Barron.Analysis.TestFunctionSchwartz

/-!
# Finite order on each compact support

The finite derivative budget and uniform constant are obtained from genuine
continuity on the native LF test space. They are not additional hypotheses
on the distribution. This is an ingredient for the compact-distribution
Fourier growth argument in Appendix A.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions SchwartzMap NNReal

namespace Barron.TestFunctionSchwartz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every unrestricted continuous distribution has finite order when tested
on one fixed compact support. The constant and derivative order precede all
test functions supported there. -/
theorem exists_fixedSupport_bound {Ω : Opens E} (T : ComplexDistribution Ω)
    (K : Compacts E) (hK : (K : Set E) ⊆ Ω) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ f : 𝓓_{K}(E, ℂ),
      ‖T (TestFunction.ofSupportedIn hK f)‖ ≤
        C * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N f := by
  let A : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ :=
    T.comp (TestFunction.ofSupportedInCLM ℂ hK)
  let p := ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K
  let q : Seminorm ℂ 𝓓_{K}(E, ℂ) := (normSeminorm ℂ ℂ).comp A.toLinearMap
  have hq : Continuous q := continuous_norm.comp A.continuous
  obtain ⟨s, C, hC, hb⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K) q hq
  refine ⟨s.sup id, C, by exact_mod_cast (pos_iff_ne_zero.mpr hC), ?_⟩
  intro f
  have hsub : s ⊆ Finset.Iic (s.sup id) := by
    intro i hi
    exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) hi)
  have hs : s.sup p ≤ (Finset.Iic (s.sup id)).sup p := Finset.sup_mono hsub
  have hb' := hb f
  change ‖A f‖ ≤ (C : ℝ) * s.sup p f at hb'
  change ‖A f‖ ≤ (C : ℝ) * (Finset.Iic (s.sup id)).sup p f
  exact hb'.trans (mul_le_mul_of_nonneg_left (hs f) C.coe_nonneg)

end Barron.TestFunctionSchwartz
