module

public import Barron.Analysis.CompactFourierGrowth
public import Barron.Analysis.DistributionCompactJet
public import Barron.Analysis.CompactCurry

/-!
# Smooth Fourier transforms of arbitrary compact distribution cutoffs

The genuine compactly supported plane waves form a norm-smooth family of
finite native jets. The finite-order functional factorization derived from
LF distribution continuity therefore gives smooth Fourier values without
assuming temperedness, finite order, or Fourier regularity of the input.
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Distributions SchwartzMap ContDiff

namespace Barron.TestFunctionSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_cutoffPlaneWave_joint {Ω : Opens E} (χ : 𝓓(Ω, ℂ)) :
    ContDiff ℝ ∞ (fun p : E × E => χ p.1 * Fourier.planeWave (-p.2) p.1) := by
  apply (χ.contDiff.comp contDiff_fst).mul
  unfold Fourier.planeWave
  apply ContDiff.cexp
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (contDiff_fst.inner ℝ contDiff_snd.neg))

theorem contDiff_cutoffPlaneWave_nativeJet_joint {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : E × E =>
      iteratedFDeriv ℝ n (fun x => χ x * Fourier.planeWave (-p.2) x) p.1) :=
  ParameterIntegral.contDiff_iteratedFDeriv_fst
    (F := fun x ξ : E => χ x * Fourier.planeWave (-ξ) x)
    (contDiff_cutoffPlaneWave_joint χ) n

theorem contDiff_cutoffPlaneWave_compactJet_component {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (N : ℕ) (i : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun ξ : E =>
      compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ) i) := by
  letI : NormedAddCommGroup (E [×i.val]→L[ℝ] ℂ) := inferInstance
  letI : NormedSpace ℝ (E [×i.val]→L[ℝ] ℂ) := inferInstance
  let g : E × E → E [×i.val]→L[ℝ] ℂ :=
    fun p => iteratedFDeriv ℝ i.val (fun x => χ x * Fourier.planeWave (-p.1) x) p.2
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_cutoffPlaneWave_nativeJet_joint χ i.val).comp
      (f := fun p : E × E => (p.2, p.1))
      (contDiff_snd.prodMk contDiff_fst)
  have h := CompactCurry.contDiff_curryOnCompact (cutoffSupport χ) g hg
  exact h

theorem contDiff_cutoffPlaneWave_compactJet {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (N : ℕ) :
    ContDiff ℝ ∞ (fun ξ : E =>
      compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) :=
  contDiff_pi.mpr (contDiff_cutoffPlaneWave_compactJet_component χ N)

/-- Smoothness of the actual compact-cutoff Fourier value is derived for every
distribution in the full LF dual, with no prior temperedness or Fourier hypothesis. -/
theorem contDiff_cutoffFourierValue {Ω : Opens E}
    (χ : 𝓓(Ω, ℂ)) (T : ComplexDistribution Ω) :
    ContDiff ℝ ∞ (cutoffFourierValue χ T) := by
  obtain ⟨N, L, hL⟩ := exists_fixedSupport_compactJet_factorization T
    (cutoffSupport χ) χ.tsupport_subset
  letI : NormedAddCommGroup (CompactJet (cutoffSupport χ) N) := inferInstance
  letI : NormedSpace ℝ (CompactJet (cutoffSupport χ) N) := inferInstance
  have heq : cutoffFourierValue χ T = fun ξ =>
      L (compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) := by
    funext ξ
    exact hL (cutoffPlaneWaveSupported χ ξ)
  rw [heq]
  have hLcont : ContDiff ℝ ∞ (L.restrictScalars ℝ) :=
    (L.restrictScalars ℝ).contDiff
  exact hLcont.comp (contDiff_cutoffPlaneWave_compactJet χ N)

end Barron.TestFunctionSchwartz

end
