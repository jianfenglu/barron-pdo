module

public import Barron.Analysis.DistributionOrder
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Finite Banach jets for arbitrary distributions

On a fixed compact support, continuity of a distribution gives a finite
derivative bound. Complex Hahn–Banach then factors the distribution through
the genuine bounded-continuous derivatives up to that order. The resulting
ambient jet space is a Banach space, so subsequent parameter integration
does not require a nonexistent Bochner integral in the LF test space.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions BoundedContinuousFunction

namespace Barron.TestFunctionSchwartz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite product of actual bounded-continuous native derivative spaces. -/
abbrev FiniteJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (N : ℕ) :=
  ∀ i : Fin (N + 1), E →ᵇ (E [×i.val]→L[ℝ] ℂ)

/-- The first `N + 1` genuine derivatives of a fixed-support smooth test. -/
def finiteJetCLM (K : Compacts E) (N : ℕ) :
    𝓓_{K}(E, ℂ) →L[ℂ] FiniteJet E N :=
  ContinuousLinearMap.pi (fun i : Fin (N + 1) =>
    ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i.val)

@[simp] theorem finiteJetCLM_apply (K : Compacts E) (N : ℕ)
    (f : 𝓓_{K}(E, ℂ)) (i : Fin (N + 1)) :
    finiteJetCLM K N f i = ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i.val f := rfl

theorem finiteJetCLM_injective (K : Compacts E) (N : ℕ) :
    Function.Injective (finiteJetCLM K N) := by
  intro f g hfg
  apply ContDiffMapSupportedIn.structureMapCLM_zero_injective ℂ
  exact congrArg (fun v : FiniteJet E N => v ⟨0, Nat.zero_lt_succ N⟩) hfg

/-- The native finite-support seminorm is bounded by the Banach jet norm. -/
theorem supSeminorm_le_finiteJet_norm (K : Compacts E) (N : ℕ)
    (f : 𝓓_{K}(E, ℂ)) :
    ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N f ≤ ‖finiteJetCLM K N f‖ := by
  have h : ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N ≤
      (normSeminorm ℂ (FiniteJet E N)).comp (finiteJetCLM K N).toLinearMap := by
    apply Finset.sup_le
    intro i hi g
    change ‖ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i g‖ ≤
      ‖finiteJetCLM K N g‖
    exact norm_le_pi_norm (finiteJetCLM K N g)
      ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)⟩
  exact h f

/-- Every distribution, restricted to one compact support, factors through a
finite Banach jet by a genuine continuous complex-linear functional. The order
and functional are derived from LF continuity; neither is an input premise. -/
theorem exists_fixedSupport_jet_factorization {Ω : Opens E}
    (T : ComplexDistribution Ω) (K : Compacts E) (hK : (K : Set E) ⊆ Ω) :
    ∃ N : ℕ, ∃ L : FiniteJet E N →L[ℂ] ℂ,
      ∀ f : 𝓓_{K}(E, ℂ), T (TestFunction.ofSupportedIn hK f) = L (finiteJetCLM K N f) := by
  obtain ⟨N, C, hC, hbound⟩ := exists_fixedSupport_bound T K hK
  letI : NormedAddCommGroup (FiniteJet E N) := inferInstance
  letI : NormedSpace ℂ (FiniteJet E N) := inferInstance
  let J : 𝓓_{K}(E, ℂ) →ₗ[ℂ] FiniteJet E N := (finiteJetCLM K N).toLinearMap
  letI : NormedAddCommGroup J.range := inferInstance
  let A : 𝓓_{K}(E, ℂ) →L[ℂ] ℂ := T.comp (TestFunction.ofSupportedInCLM ℂ hK)
  let e : 𝓓_{K}(E, ℂ) ≃ₗ[ℂ] J.range :=
    LinearEquiv.ofInjective J (finiteJetCLM_injective K N)
  let F : J.range →ₗ[ℂ] ℂ := A.toLinearMap.comp e.symm.toLinearMap
  have hF : ∀ v, ‖F v‖ ≤ C * ‖v‖ := by
    intro v
    change ‖A (e.symm v)‖ ≤ C * ‖(v : FiniteJet E N)‖
    calc
      ‖A (e.symm v)‖ ≤ C * ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N
          (e.symm v) := hbound (e.symm v)
      _ ≤ C * ‖J (e.symm v)‖ :=
        mul_le_mul_of_nonneg_left (supSeminorm_le_finiteJet_norm K N (e.symm v)) hC.le
      _ = C * ‖(v : FiniteJet E N)‖ := by
        rw [show J (e.symm v) = (v : FiniteJet E N) from
          LinearEquiv.ofInjective_symm_apply J v]
  let Fcont : J.range →L[ℂ] ℂ := F.mkContinuous C hF
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq J.range Fcont
  refine ⟨N, L, ?_⟩
  intro f
  change A f = L (J f)
  rw [← show (e f : FiniteJet E N) = J f from rfl, hL]
  change A f = A (e.symm (e f))
  rw [e.symm_apply_apply]

end Barron.TestFunctionSchwartz
