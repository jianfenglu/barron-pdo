module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Test functions as Schwartz functions

The native LF topology on compactly supported smooth complex test functions
maps continuously into Schwartz space. This supplies the literal restriction
of a tempered distribution to tests in any open set, preserving the bilinear
complex pairing. No temperedness is imposed on the target distribution carrier.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions SchwartzMap NNReal

namespace Barron
namespace TestFunctionSchwartz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function supported in one compact set, as its actual Schwartz map. -/
def supportedToSchwartz {K : Compacts E} (f : 𝓓_{K}(E, ℂ)) : 𝓢(E, ℂ) :=
  f.compact_supp.toSchwartzMap f.contDiff

@[simp] theorem supportedToSchwartz_apply {K : Compacts E}
    (f : 𝓓_{K}(E, ℂ)) (x : E) : supportedToSchwartz f x = f x := rfl

/-- The Schwartz seminorm on a fixed compact support is controlled by the
corresponding ordinary derivative seminorm, uniformly in the test function. -/
theorem exists_supported_seminorm_bound (K : Compacts E) (k n : ℕ) :
    ∃ C ≥ 0, ∀ f : 𝓓_{K}(E, ℂ),
      SchwartzMap.seminorm ℂ k n (supportedToSchwartz f) ≤
        C * ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K n f := by
  obtain ⟨R, hR0, hR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  refine ⟨R ^ k, pow_nonneg hR0.le k, ?_⟩
  intro f
  apply SchwartzMap.seminorm_le_bound ℂ k n (supportedToSchwartz f)
    (mul_nonneg (pow_nonneg hR0.le k) (apply_nonneg _ _))
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f : E → ℂ) x‖ ≤ _
  by_cases hx : x ∈ K
  · have hp : ‖x‖ ^ k ≤ R ^ k := by gcongr; exact hR x hx
    exact mul_le_mul hp
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℂ)
      (norm_nonneg _) (pow_nonneg hR0.le k)
  · simp only [f.iteratedFDeriv_zero_on_compl hx, Pi.zero_apply, norm_zero, mul_zero]
    exact mul_nonneg (pow_nonneg hR0.le k) (apply_nonneg _ _)

def supportedToSchwartzLM (K : Compacts E) : 𝓓_{K}(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) where
  toFun := supportedToSchwartz
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Continuous inclusion for one fixed compact support. -/
def supportedToSchwartzCLM (K : Compacts E) : 𝓓_{K}(E, ℂ) →L[ℂ] 𝓢(E, ℂ) where
  toLinearMap := supportedToSchwartzLM K
  cont := by
    refine Seminorm.continuous_from_bounded
      (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K)
      (schwartz_withSeminorms ℂ E ℂ) (supportedToSchwartzLM K) ?_
    rintro ⟨k, n⟩
    obtain ⟨C, hC, hb⟩ := exists_supported_seminorm_bound K k n
    refine ⟨{n}, ⟨C, hC⟩, ?_⟩
    intro f
    simpa [Finset.sup_singleton, NNReal.smul_def] using hb f

@[simp] theorem supportedToSchwartzCLM_apply (K : Compacts E)
    (f : 𝓓_{K}(E, ℂ)) (x : E) : supportedToSchwartzCLM K f x = f x := rfl

/-- A native LF test function as the same pointwise Schwartz function. -/
def toSchwartz {Ω : Opens E} (f : 𝓓(Ω, ℂ)) : 𝓢(E, ℂ) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

@[simp] theorem toSchwartz_apply {Ω : Opens E} (f : 𝓓(Ω, ℂ)) (x : E) :
    toSchwartz f x = f x := rfl

/-- The genuine LF-to-Schwartz continuous linear inclusion. -/
def toSchwartzCLM (Ω : Opens E) : 𝓓(Ω, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  TestFunction.mkCLM ℂ toSchwartz
    (fun _ _ => by ext x; rfl) (fun _ _ => by ext x; rfl)
    (fun K hK => by
      have heq : toSchwartz ∘ TestFunction.ofSupportedIn hK =
          (supportedToSchwartzCLM K : 𝓓_{K}(E, ℂ) → 𝓢(E, ℂ)) := by
        funext f
        ext x
        rfl
      rw [heq]
      exact (supportedToSchwartzCLM K).continuous)

@[simp] theorem toSchwartzCLM_apply (Ω : Opens E) (f : 𝓓(Ω, ℂ)) (x : E) :
    toSchwartzCLM Ω f x = f x := rfl

theorem toSchwartzCLM_injective (Ω : Opens E) :
    Function.Injective (toSchwartzCLM Ω) := by
  intro f g h
  ext x
  exact congrArg (fun φ : 𝓢(E, ℂ) => φ x) h

/-- The usual complex bilinear test-function dual. Its elements are all
continuous complex-linear forms on the native LF space, without a growth
condition at infinity. -/
abbrev ComplexDistribution (Ω : Opens E) := 𝓓(Ω, ℂ) →L[ℂ] ℂ

/-- Restriction of a tempered distribution to the full distribution carrier
on an arbitrary open set, through the actual test inclusion. -/
def restrictTempered (Ω : Opens E) (T : 𝓢'(E, ℂ)) : ComplexDistribution Ω :=
  T.comp (toSchwartzCLM Ω)

@[simp] theorem restrictTempered_apply (Ω : Opens E) (T : 𝓢'(E, ℂ))
    (f : 𝓓(Ω, ℂ)) : restrictTempered Ω T f = T (toSchwartz f) := rfl

theorem restrictTempered_add (Ω : Opens E) (T U : 𝓢'(E, ℂ)) :
    restrictTempered Ω (T + U) = restrictTempered Ω T + restrictTempered Ω U := by
  ext f
  rfl

theorem restrictTempered_smul (Ω : Opens E) (c : ℂ) (T : 𝓢'(E, ℂ)) :
    restrictTempered Ω (c • T) = c • restrictTempered Ω T := by
  ext f
  rfl

end TestFunctionSchwartz
end Barron
