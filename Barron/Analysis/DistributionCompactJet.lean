module

public import Barron.Analysis.DistributionJet
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Distribution factorization through native compact-domain jets

A distribution on the full LF test space restricts to a bounded functional
on finitely many actual derivatives over any fixed compact support. The
compact-domain realization supports norm-smooth parameter families without
requiring integration or differentiation in a nonnormed LF space.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions BoundedContinuousFunction

namespace Barron.TestFunctionSchwartz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def restrictCompactLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : Compacts E) : (E →ᵇ F) →ₗ[ℂ] C(K, F) where
  toFun f := ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictCompactCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : Compacts E) : (E →ᵇ F) →L[ℂ] C(K, F) :=
  (restrictCompactLM K).mkContinuous 1 (fun f => by
    rw [one_mul]
    exact (ContinuousMap.norm_le (restrictCompactLM K f) (norm_nonneg f)).mpr
      (fun x => f.norm_coe_le_norm x))

abbrev CompactJet (K : Compacts E) (N : ℕ) :=
  ∀ i : Fin (N + 1), C(K, E [×i.val]→L[ℝ] ℂ)

def compactJetCLM (K : Compacts E) (N : ℕ) :
    𝓓_{K}(E, ℂ) →L[ℂ] CompactJet K N :=
  ContinuousLinearMap.pi (fun i : Fin (N + 1) =>
    (restrictCompactCLM K).comp (ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i.val))

@[simp] theorem compactJetCLM_apply (K : Compacts E) (N : ℕ)
    (f : 𝓓_{K}(E, ℂ)) (i : Fin (N + 1)) (x : K) :
    compactJetCLM K N f i x = iteratedFDeriv ℝ i.val (f : E → ℂ) x := by
  change ContDiffMapSupportedIn.structureMapCLM ℂ ⊤ i.val f x = _
  rw [ContDiffMapSupportedIn.structureMapCLM_apply]

theorem compactJetCLM_injective (K : Compacts E) (N : ℕ) :
    Function.Injective (compactJetCLM K N) := by
  intro f g h
  ext x
  by_cases hx : x ∈ K
  · have hh := congrArg (fun v : CompactJet K N =>
      v ⟨0, Nat.zero_lt_succ N⟩ ⟨x, hx⟩ (fun i : Fin 0 => Fin.elim0 i)) h
    simpa only [compactJetCLM_apply, iteratedFDeriv_zero_apply] using hh
  · rw [f.zero_on_compl hx, g.zero_on_compl hx]

theorem supSeminorm_le_compactJet_norm (K : Compacts E) (N : ℕ)
    (f : 𝓓_{K}(E, ℂ)) :
    ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N f ≤ ‖compactJetCLM K N f‖ := by
  apply Seminorm.finset_sup_apply_le (norm_nonneg _)
  intro i hi
  let j : Fin (N + 1) := ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp hi)⟩
  apply (ContDiffMapSupportedIn.seminorm_le_iff ℂ (norm_nonneg _) i f).mpr
  intro x hx
  calc
    ‖iteratedFDeriv ℝ i (f : E → ℂ) x‖ = ‖compactJetCLM K N f j ⟨x, hx⟩‖ := by
      rw [compactJetCLM_apply]
    _ ≤ ‖compactJetCLM K N f j‖ := (compactJetCLM K N f j).norm_coe_le_norm ⟨x, hx⟩
    _ ≤ ‖compactJetCLM K N f‖ := norm_le_pi_norm (compactJetCLM K N f) j

private theorem functional_factorization
    {D V : Type*} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (J : D →ₗ[ℂ] V) (hJ : Function.Injective J) (A : D →ₗ[ℂ] ℂ)
    (C : ℝ) (hbound : ∀ u, ‖A u‖ ≤ C * ‖J u‖) :
    ∃ L : V →L[ℂ] ℂ, ∀ u, A u = L (J u) := by
  let e : D ≃ₗ[ℂ] J.range := LinearEquiv.ofInjective J hJ
  let F : J.range →ₗ[ℂ] ℂ := A.comp e.symm.toLinearMap
  have hF : ∀ v, ‖F v‖ ≤ C * ‖v‖ := by
    intro v
    change ‖A (e.symm v)‖ ≤ C * ‖(v : V)‖
    convert hbound (e.symm v) using 1
    rw [LinearEquiv.ofInjective_symm_apply J v]
  let Fcont : J.range →L[ℂ] ℂ := F.mkContinuous C hF
  obtain ⟨L, hL, _⟩ := exists_extension_norm_eq J.range Fcont
  refine ⟨L, fun u => ?_⟩
  rw [← show (e u : V) = J u from rfl, hL]
  change A u = A (e.symm (e u))
  rw [e.symm_apply_apply]

/-- Arbitrary distribution continuity gives a functional on finitely many
actual native derivatives restricted to a compact domain. -/
theorem exists_fixedSupport_compactJet_factorization {Ω : Opens E}
    (T : ComplexDistribution Ω) (K : Compacts E) (hK : (K : Set E) ⊆ Ω) :
    ∃ N : ℕ, ∃ L : CompactJet K N →L[ℂ] ℂ,
      ∀ f : 𝓓_{K}(E, ℂ), T (TestFunction.ofSupportedIn hK f) = L (compactJetCLM K N f) := by
  obtain ⟨N, C, hC, hb⟩ := exists_fixedSupport_bound T K hK
  letI : NormedAddCommGroup (CompactJet K N) := inferInstance
  letI : NormedSpace ℂ (CompactJet K N) := inferInstance
  let J := (compactJetCLM K N).toLinearMap
  let A := T.toLinearMap.comp (TestFunction.ofSupportedInCLM ℂ hK).toLinearMap
  obtain ⟨L, hL⟩ := functional_factorization J (compactJetCLM_injective K N) A C
    (fun f => (hb f).trans (mul_le_mul_of_nonneg_left
      (supSeminorm_le_compactJet_norm K N f) hC.le))
  exact ⟨N, L, hL⟩

end Barron.TestFunctionSchwartz
