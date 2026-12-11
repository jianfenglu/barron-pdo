module

public import Barron.Analysis.CompactFourierSmooth
public import Barron.Analysis.WeightSchwartz

/-!
# Integrability of the actual compact Fourier jet family

The compact native jet norm equals the fixed-support derivative seminorm.
The polynomial jet bound and Schwartz decay give a genuine Banach integral
of the original cutoff plane waves, ready for distributional Fourier pairing.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter
open scoped Distributions SchwartzMap ContDiff Topology

namespace Barron.TestFunctionSchwartz

section Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compactJet_norm_le_supSeminorm (K : Compacts E) (N : ℕ)
    (f : 𝓓_{K}(E, ℂ)) :
    ‖compactJetCLM K N f‖ ≤ ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N f := by
  apply (pi_norm_le_iff_of_nonneg (apply_nonneg _ _)).mpr
  intro i
  apply (ContinuousMap.norm_le _ (apply_nonneg _ _)).mpr
  intro x
  rw [compactJetCLM_apply]
  exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℂ).trans
    (Seminorm.le_finset_sup_apply (Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)))

theorem compactJet_norm_eq_supSeminorm (K : Compacts E) (N : ℕ)
    (f : 𝓓_{K}(E, ℂ)) :
    ‖compactJetCLM K N f‖ = ContDiffMapSupportedIn.supSeminorm ℂ E ℂ ⊤ K N f :=
  le_antisymm (compactJet_norm_le_supSeminorm K N f)
    (supSeminorm_le_compactJet_norm K N f)

end Norm

variable {d : ℕ}

local instance compactJetNormedAddCommGroup (K : Compacts (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    NormedAddCommGroup (CompactJet K N) := inferInstance

local instance compactJetNormedSpace (K : Compacts (EuclideanSpace ℝ (Fin d))) (N : ℕ) :
    NormedSpace ℂ (CompactJet K N) := inferInstance

theorem integrable_one_add_norm_pow_mul_schwartz (φ : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) (N : ℕ) :
    Integrable (fun ξ : (EuclideanSpace ℝ (Fin d)) => (1 + ‖ξ‖) ^ N * ‖φ ξ‖) := by
  have hw : Integrable (fun ξ : (EuclideanSpace ℝ (Fin d)) => weight (N : ℝ) ξ * ‖φ ξ‖) := by
    apply (weightSchwartzCLM (N : ℝ) φ).integrable.norm.congr
    filter_upwards [] with ξ
    rw [weightSchwartzCLM_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (weight_nonneg _ _)]
  apply (hw.const_mul (2 ^ N)).mono'
    (((continuous_const.add continuous_norm).pow N).mul φ.continuous.norm).aestronglyMeasurable
  exact ae_of_all _ fun ξ => by
    change ‖(1 + ‖ξ‖) ^ N * ‖φ ξ‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [norm_nonneg ξ]) N)
      (norm_nonneg (φ ξ)))]
    have hp : (1 + ‖ξ‖) ^ N ≤ 2 ^ N * weight (N : ℝ) ξ := by
      rw [weight, Real.rpow_natCast, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith [one_le_bracket ξ, norm_le_bracket ξ]
    calc
      (1 + ‖ξ‖) ^ N * ‖φ ξ‖ ≤ (2 ^ N * weight (N : ℝ) ξ) * ‖φ ξ‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = _ := by ring

theorem integrable_cutoffPlaneWave_compactJet {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (χ : 𝓓(Ω, ℂ)) (N : ℕ) (φ : 𝓢((EuclideanSpace ℝ (Fin d)), ℂ)) :
    Integrable (fun ξ : (EuclideanSpace ℝ (Fin d)) =>
      φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) := by
  letI : SecondCountableTopology (EuclideanSpace ℝ (Fin d)) := inferInstance
  letI : SecondCountableTopologyEither (EuclideanSpace ℝ (Fin d)) (CompactJet (cutoffSupport χ) N) :=
    ⟨Or.inl inferInstance⟩
  obtain ⟨D, hD, hb⟩ := exists_cutoffPlaneWave_jet_bound χ N
  have hm : AEStronglyMeasurable (fun ξ : (EuclideanSpace ℝ (Fin d)) =>
      φ ξ • compactJetCLM (cutoffSupport χ) N (cutoffPlaneWaveSupported χ ξ)) volume :=
    (φ.continuous.smul (contDiff_cutoffPlaneWave_compactJet χ N).continuous).aestronglyMeasurable
  apply ((integrable_one_add_norm_pow_mul_schwartz φ N).const_mul D).mono' hm
  exact ae_of_all _ fun ξ => by
    rw [norm_smul, compactJet_norm_eq_supSeminorm]
    calc
      _ ≤ ‖φ ξ‖ * (D * (1 + ‖ξ‖) ^ N) :=
        mul_le_mul_of_nonneg_left (hb ξ) (norm_nonneg _)
      _ = D * ((1 + ‖ξ‖) ^ N * ‖φ ξ‖) := by ring

end Barron.TestFunctionSchwartz

end
