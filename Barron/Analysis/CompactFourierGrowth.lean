module

public import Barron.Analysis.DistributionOrder
public import Barron.Analysis.DistributionCutoff
public import Barron.Fourier.PlaneWaveDerivatives
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Polynomial Fourier growth for arbitrary compact distribution cutoffs

The negative angular plane wave is tested directly against the original LF
distribution. Finite derivative order follows from continuity, and native
Leibniz bounds give one polynomial frequency majorant. Identification with
the distributional Fourier transform and smoothness are proved separately.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions SchwartzMap ContDiff

namespace Barron.TestFunctionSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The literal negative angular plane wave multiplied by a fixed compact test. -/
def cutoffPlaneWaveSupported {Ω : Opens E} (χ : 𝓓(Ω, ℂ)) (ξ : E) :
    𝓓_{cutoffSupport χ}(E, ℂ) :=
  ⟨fun x => χ x * Fourier.planeWave (-ξ) x,
    χ.contDiff.mul (Fourier.contDiff_planeWave (-ξ)),
    fun x hx => by
      change χ x * Fourier.planeWave (-ξ) x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]⟩

@[simp] theorem cutoffPlaneWaveSupported_apply {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (ξ x : E) :
    cutoffPlaneWaveSupported χ ξ x = χ x * Fourier.planeWave (-ξ) x := rfl

/-- The forward angular Fourier value of the compact cutoff, defined directly
by the original distribution on the genuine compactly supported plane wave. -/
def cutoffFourierValue {Ω : Opens E} (χ : 𝓓(Ω, ℂ))
    (T : ComplexDistribution Ω) (ξ : E) : ℂ :=
  T (TestFunction.ofSupportedIn χ.tsupport_subset (cutoffPlaneWaveSupported χ ξ))

/-- Every fixed finite collection of spatial derivatives of the compact plane
wave has one uniform polynomial frequency bound. -/
theorem exists_cutoffPlaneWave_jet_bound {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ξ : E,
      ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ (cutoffSupport χ) N
        (cutoffPlaneWaveSupported χ ξ) ≤ D * (1 + ‖ξ‖) ^ N := by
  let B (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) * SchwartzMap.seminorm ℂ 0 i (toSchwartz χ)
  have hB (n : ℕ) : 0 ≤ B n :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  let D : ℝ := ∑ n ∈ Finset.range (N + 1), B n
  have hD : 0 ≤ D := Finset.sum_nonneg fun n _ => hB n
  refine ⟨D, hD, ?_⟩
  intro ξ
  apply Seminorm.finset_sup_apply_le (mul_nonneg hD (by positivity))
  intro n hn
  have hnN : n ≤ N := Finset.mem_Iic.mp hn
  apply (ContDiffMapSupportedIn.seminorm_le_iff ℂ
    (mul_nonneg hD (by positivity)) n _).mpr
  intro x _
  change ‖iteratedFDeriv ℝ n (fun y => χ y * Fourier.planeWave (-ξ) y) x‖ ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (χ : E → ℂ) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (Fourier.planeWave (-ξ)) x‖ :=
      norm_iteratedFDeriv_mul_le (N := ∞) χ.contDiff (Fourier.contDiff_planeWave (-ξ)) x
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        SchwartzMap.seminorm ℂ 0 i (toSchwartz χ) * (1 + ‖ξ‖) ^ N := by
      apply Finset.sum_le_sum
      intro i _
      have hχ : ‖iteratedFDeriv ℝ i (χ : E → ℂ) x‖ ≤
          SchwartzMap.seminorm ℂ 0 i (toSchwartz χ) :=
        SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (toSchwartz χ) i x
      have hp : ‖iteratedFDeriv ℝ (n - i) (Fourier.planeWave (-ξ)) x‖ ≤
          (1 + ‖ξ‖) ^ N := by
        calc
          _ ≤ ‖ξ‖ ^ (n - i) := by simpa only [norm_neg] using
            Fourier.norm_iteratedFDeriv_planeWave_le (n - i) (-ξ) x
          _ ≤ (1 + ‖ξ‖) ^ (n - i) :=
            pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) _
          _ ≤ (1 + ‖ξ‖) ^ N := pow_le_pow_right₀ (by linarith [norm_nonneg ξ])
            ((Nat.sub_le _ _).trans hnN)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hχ (Nat.cast_nonneg _)) hp
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    _ = B n * (1 + ‖ξ‖) ^ N := by dsimp only [B]; rw [Finset.sum_mul]
    _ ≤ D * (1 + ‖ξ‖) ^ N := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.single_le_sum (fun j _ => hB j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hnN))

/-- Polynomial Fourier growth follows from the actual LF continuity of an
arbitrary distribution; no temperedness or growth premise is assumed. -/
theorem exists_cutoffFourier_growth {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) :
    ∃ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ : E,
      ‖cutoffFourierValue χ T ξ‖ ≤ C * weight (N : ℝ) ξ := by
  obtain ⟨N, C, hC, hb⟩ := exists_fixedSupport_bound T (cutoffSupport χ) χ.tsupport_subset
  obtain ⟨D, hD, hjet⟩ := exists_cutoffPlaneWave_jet_bound χ N
  refine ⟨N, C * (D + 1) * 2 ^ N, by positivity, ?_⟩
  intro ξ
  have hbr : 1 + ‖ξ‖ ≤ 2 * bracket ξ := by
    linarith [one_le_bracket ξ, norm_le_bracket ξ]
  have hp : (1 + ‖ξ‖) ^ N ≤ 2 ^ N * weight (N : ℝ) ξ := by
    rw [weight, Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbr N
  calc
    ‖cutoffFourierValue χ T ξ‖ ≤ C *
        ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ (cutoffSupport χ) N
          (cutoffPlaneWaveSupported χ ξ) := hb _
    _ ≤ C * (D * (1 + ‖ξ‖) ^ N) := mul_le_mul_of_nonneg_left (hjet ξ) hC.le
    _ ≤ C * ((D + 1) * (1 + ‖ξ‖) ^ N) := by gcongr; linarith
    _ = C * (D + 1) * (1 + ‖ξ‖) ^ N := by ring
    _ ≤ C * (D + 1) * (2 ^ N * weight (N : ℝ) ξ) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end Barron.TestFunctionSchwartz
