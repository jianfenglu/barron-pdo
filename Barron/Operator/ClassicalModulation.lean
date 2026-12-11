module

public import Barron.Fourier.Modulation
public import Barron.Symbol.FrequencyTranslation
public import Barron.Operator.ClassicalPDO

/-!
# Classical PDO covariance under modulation

The genuine classical transpose and full tempered-distribution PDO obey the
frequency-shift conjugation identity. This is the actual operator prerequisite
for the shifted-kernel formula on manuscript page 13.
-/

public noncomputable section
open MeasureTheory
open scoped SchwartzMap

namespace Barron.Operator

open Fourier Symbol
variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

theorem classicalTranspose_frequency_translate (ha : IsClassicalSymbol m a)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    classicalTransposeSchwartzCLM (ha.frequency_translate ζ) =
      (modulationSchwartzCLM ζ).comp
        ((classicalTransposeSchwartzCLM ha).comp (modulationSchwartzCLM (-ζ))) := by
  ext1 φ
  apply (angularFourier (EuclideanSpace ℝ (Fin d))).injective
  ext η
  change angularFourier _ (classicalTransposeSchwartzCLM (ha.frequency_translate ζ) φ) η =
    angularFourier _ (modulationSchwartzCLM ζ
      (classicalTransposeSchwartzCLM ha (modulationSchwartzCLM (-ζ) φ))) η
  calc
    _ = transposeAmplitude (fun x ξ => a x (ζ + ξ)) φ (-η) := by
      simpa only [neg_neg] using
        angularFourier_classicalTranspose_reflect (ha.frequency_translate ζ) φ (-η)
    _ = transposeAmplitude a (modulationSchwartzCLM (-ζ) φ) (ζ + -η) := by
      unfold transposeAmplitude
      apply integral_congr_ae
      filter_upwards [] with x
      rw [modulationSchwartzCLM_apply]
      have hphase : planeWave (ζ + -η) x * planeWave (-ζ) x = planeWave (-η) x := by
        rw [← planeWave_add_frequency]
        congr 1
        abel
      calc
        _ = (planeWave (ζ + -η) x * planeWave (-ζ) x) * a x (ζ + -η) * φ x := by
          rw [hphase]
        _ = _ := by ring
    _ = angularFourier _
        (classicalTransposeSchwartzCLM ha (modulationSchwartzCLM (-ζ) φ)) (η - ζ) := by
      have h := angularFourier_classicalTranspose_reflect ha
        (modulationSchwartzCLM (-ζ) φ) (ζ + -η)
      rw [show -(ζ + -η) = η - ζ by abel] at h
      exact h.symm
    _ = _ := (angularFourier_modulationSchwartzCLM ζ _ η).symm

theorem classicalQuantizationDistributionCLM_frequency_translate
    (ha : IsClassicalSymbol m a) (ζ : EuclideanSpace ℝ (Fin d)) :
    classicalQuantizationDistributionCLM (ha.frequency_translate ζ) =
      (modulationDistributionCLM (-ζ)).comp
        ((classicalQuantizationDistributionCLM ha).comp (modulationDistributionCLM ζ)) := by
  ext T φ
  change T (classicalTransposeSchwartzCLM (ha.frequency_translate ζ) φ) =
    T (modulationSchwartzCLM ζ
      (classicalTransposeSchwartzCLM ha (modulationSchwartzCLM (-ζ) φ)))
  rw [classicalTranspose_frequency_translate ha ζ]
  rfl

theorem classicalQuantizationDistributionCLM_modulation
    (ha : IsClassicalSymbol m a) (ζ : EuclideanSpace ℝ (Fin d))
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    classicalQuantizationDistributionCLM ha (modulationDistributionCLM ζ T) =
      modulationDistributionCLM ζ
        (classicalQuantizationDistributionCLM (ha.frequency_translate ζ) T) := by
  rw [classicalQuantizationDistributionCLM_frequency_translate ha ζ]
  simp only [ContinuousLinearMap.comp_apply, modulationDistributionCLM_apply_neg]

end Barron.Operator

end
