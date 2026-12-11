module

public import Barron.Analysis.TestFunctionSchwartz

/-!
# Compact cutoffs of arbitrary distributions

Multiplication by a fixed compactly supported smooth test sends Schwartz
functions continuously into the native LF test-function space. Transposition
therefore sends every distribution on an open set to an actual tempered
distribution on the ambient real vector space. The construction does not
assume the original distribution was tempered or already had a Fourier norm.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions SchwartzMap NNReal

namespace Barron.TestFunctionSchwartz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Factor a genuine Schwartz operator whose outputs vanish outside one fixed
compact set through the native fixed-support smooth space. -/
def supportedLiftLM (K : Compacts E) (A : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ))
    (hA : ∀ f : 𝓢(E, ℂ), ∀ x ∉ K, A f x = 0) :
    𝓢(E, ℂ) →ₗ[ℂ] 𝓓_{K}(E, ℂ) where
  toFun f := ⟨A f, (A f).smooth ⊤, hA f⟩
  map_add' f g := by ext x; exact congrArg (fun u : 𝓢(E, ℂ) => u x) (map_add A f g)
  map_smul' c f := by ext x; exact congrArg (fun u : 𝓢(E, ℂ) => u x) (map_smul A c f)

/-- The factorization is continuous because every fixed-support derivative
seminorm is bounded by the same unweighted Schwartz derivative seminorm. -/
def supportedLiftCLM (K : Compacts E) (A : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ))
    (hA : ∀ f : 𝓢(E, ℂ), ∀ x ∉ K, A f x = 0) :
    𝓢(E, ℂ) →L[ℂ] 𝓓_{K}(E, ℂ) where
  toLinearMap := supportedLiftLM K A hA
  cont := by
    refine Seminorm.continuous_of_continuous_comp
      (ContDiffMapSupportedIn.withSeminorms ℂ E ℂ ⊤ K)
      (supportedLiftLM K A hA) ?_
    intro n
    refine Seminorm.continuous_of_le
      (q := (SchwartzMap.seminorm ℂ 0 n).comp A.toLinearMap) ?_ ?_
    · exact (((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (0, n)).comp A.continuous)
    · intro f
      change ContDiffMapSupportedIn.seminorm ℂ E ℂ ⊤ K n
        (supportedLiftLM K A hA f) ≤ SchwartzMap.seminorm ℂ 0 n (A f)
      apply (ContDiffMapSupportedIn.seminorm_le_iff ℂ (apply_nonneg _ _) n _).mpr
      intro x _
      exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (A f) n x

@[simp] theorem supportedLiftCLM_apply (K : Compacts E)
    (A : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ))
    (hA : ∀ f : 𝓢(E, ℂ), ∀ x ∉ K, A f x = 0)
    (f : 𝓢(E, ℂ)) (x : E) : supportedLiftCLM K A hA f x = A f x := rfl

/-- The actual compact support of a native test function. -/
def cutoffSupport {Ω : Opens E} (χ : 𝓓(Ω, ℂ)) : Compacts E :=
  ⟨tsupport χ, χ.hasCompactSupport⟩

/-- Genuine pointwise multiplication by the test function on Schwartz space. -/
def cutoffSchwartzCLM {Ω : Opens E} (χ : 𝓓(Ω, ℂ)) :
    𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ χ

@[simp] theorem cutoffSchwartzCLM_apply {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(E, ℂ)) (x : E) :
    cutoffSchwartzCLM χ φ x = χ x * φ x :=
  SchwartzMap.smulLeftCLM_apply_apply (toSchwartz χ).hasTemperateGrowth φ x

theorem cutoffSchwartz_zero_on_compl {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(E, ℂ)) (x : E) (hx : x ∉ cutoffSupport χ) :
    cutoffSchwartzCLM χ φ x = 0 := by
  rw [cutoffSchwartzCLM_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- The cutoff product belongs continuously to the one fixed compact support,
independent of the incoming Schwartz function. -/
def cutoffToSupportedCLM {Ω : Opens E} (χ : 𝓓(Ω, ℂ)) :
    𝓢(E, ℂ) →L[ℂ] 𝓓_{cutoffSupport χ}(E, ℂ) :=
  supportedLiftCLM (cutoffSupport χ) (cutoffSchwartzCLM χ)
    (cutoffSchwartz_zero_on_compl χ)

/-- A compact cutoff sends a Schwartz function to the literal LF test χφ. -/
def cutoffToTestCLM {Ω : Opens E} (χ : 𝓓(Ω, ℂ)) :
    𝓢(E, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  (TestFunction.ofSupportedInCLM ℂ χ.tsupport_subset).comp (cutoffToSupportedCLM χ)

@[simp] theorem cutoffToTestCLM_apply {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(E, ℂ)) (x : E) :
    cutoffToTestCLM χ φ x = χ x * φ x := cutoffSchwartzCLM_apply χ φ x

theorem toSchwartz_cutoffToTestCLM {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (φ : 𝓢(E, ℂ)) :
    toSchwartz (cutoffToTestCLM χ φ) = cutoffSchwartzCLM χ φ := by
  ext x
  rfl

/-- The compact cutoff of any distribution is an actual tempered distribution.
No temperedness or Fourier-representability premise occurs on the input. -/
def cutoffTempered {Ω : Opens E} (χ : 𝓓(Ω, ℂ))
    (T : ComplexDistribution Ω) : 𝓢'(E, ℂ) := T.comp (cutoffToTestCLM χ)

@[simp] theorem cutoffTempered_apply {Ω : Opens E} (χ : 𝓓(Ω, ℂ))
    (T : ComplexDistribution Ω) (φ : 𝓢(E, ℂ)) :
    cutoffTempered χ T φ = T (cutoffToTestCLM χ φ) := rfl

theorem cutoffTempered_add {Ω : Opens E} (χ : 𝓓(Ω, ℂ))
    (T U : ComplexDistribution Ω) :
    cutoffTempered χ (T + U) = cutoffTempered χ T + cutoffTempered χ U := by
  ext φ
  rfl

theorem cutoffTempered_smul {Ω : Opens E} (χ : 𝓓(Ω, ℂ))
    (c : ℂ) (T : ComplexDistribution Ω) :
    cutoffTempered χ (c • T) = c • cutoffTempered χ T := by
  ext φ
  rfl

/-- On a tempered input, the full-distribution construction is exactly the
native bilinear Schwartz transpose of multiplication by χ. -/
theorem cutoffTempered_restrictTempered {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (T : 𝓢'(E, ℂ)) :
    cutoffTempered χ (restrictTempered Ω T) =
      TemperedDistribution.smulLeftCLM ℂ χ T := by
  ext φ
  change T (toSchwartz (cutoffToTestCLM χ φ)) = T (SchwartzMap.smulLeftCLM ℂ χ φ)
  rw [toSchwartz_cutoffToTestCLM]
  rfl

end Barron.TestFunctionSchwartz
