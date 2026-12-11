module

public import Barron.Operator.ClassicalKernel
public import Barron.Operator.ClassicalPDO
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-!
The physical kernel of a sufficiently negative classical symbol gives its
actual action on bounded continuous inputs. Both frequency/spatial and
spatial/spatial exchanges are justified by integrable product majorants.
The resulting equality is with the existing full tempered-distribution PDO.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory
open scoped SchwartzMap BoundedContinuousFunction

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Literal action of the physical kernel on a bounded continuous input. -/
def classicalKernelAction
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y, classicalKernel a x y * g (x + y)

/-- The displacement integral defining the action is genuinely integrable. -/
theorem integrable_classicalKernelAction_integrand (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => classicalKernel a x y * g (x + y)) :=
  (integrable_classicalKernel ha hm x).mul_bdd
    (g.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun y => g.norm_coe_le_norm (x + y))

/-- One integrable displacement majorant gives continuity of the actual
kernel action even when the input is merely bounded and continuous. -/
theorem continuous_classicalKernelAction (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    Continuous (classicalKernelAction a g) := by
  obtain ⟨b, hb, _, hbound⟩ := exists_integrable_classicalKernel_majorant ha hm
  apply continuous_of_dominated (bound := fun y => b y * ‖g‖)
  · intro x
    exact (integrable_classicalKernelAction_integrand ha hm g x).aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun y => by
      rw [norm_mul]
      exact mul_le_mul (hbound x y) (g.norm_coe_le_norm (x + y))
        (norm_nonneg _) ((norm_nonneg _).trans (hbound x y))
  · exact hb.mul_const ‖g‖
  · filter_upwards [] with y
    exact ((continuous_classicalKernel ha hm).comp
      (continuous_id.prodMk continuous_const)).mul
      (g.continuous.comp (continuous_id.add continuous_const))

/-- The same actual kernel bound controls all bounded continuous inputs. -/
theorem exists_classicalKernelAction_bound (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) x,
      ‖classicalKernelAction a g x‖ ≤ C * ‖g‖ := by
  obtain ⟨b, hb, hbnonneg, hbound⟩ := exists_integrable_classicalKernel_majorant ha hm
  refine ⟨∫ y, b y, integral_nonneg hbnonneg, fun g x => ?_⟩
  calc
    _ ≤ ∫ y, b y * ‖g‖ := norm_integral_le_of_norm_le (hb.mul_const ‖g‖)
      (ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_mul (hbound x y) (g.norm_coe_le_norm (x + y))
          (norm_nonneg _) (hbnonneg y))
    _ = _ := integral_mul_const _ _

/-- The proved actual action packaged as its bounded continuous representative. -/
def classicalKernelActionBCF (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  _root_.BoundedContinuousFunction.ofNormedAddCommGroup (classicalKernelAction a g)
    (continuous_classicalKernelAction ha hm g)
    ((exists_classicalKernelAction_bound ha hm).choose * ‖g‖)
    ((exists_classicalKernelAction_bound ha hm).choose_spec.2 g)

@[simp]
theorem classicalKernelActionBCF_apply (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    classicalKernelActionBCF ha hm g x =
      ∫ y, classicalKernel a x y * g (x + y) := rfl

/-- The negative-phase product is precisely the displacement appearing in
this paper's bilinear transpose; there is no complex conjugation. -/
theorem classicalKernel_phase (x z η : EuclideanSpace ℝ (Fin d)) :
    planeWave (-z) η * planeWave η x = planeWave (-(z - x)) η := by
  simp only [planeWave, inner_neg_right, inner_sub_right,
    real_inner_comm x η, Complex.ofReal_neg, Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

/-- The full frequency/spatial transpose kernel is absolutely integrable
before the frequency and spatial integrals are exchanged. -/
theorem integrable_classicalKernel_transpose_frequency (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      planeWave (-z) p.2 * (planeWave p.2 p.1 * a p.1 p.2 * φ p.1))
      (volume.prod volume) := by
  obtain ⟨C, _, hbound⟩ := ha.exists_bound
  have hphase : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) => planeWave p.2 p.1) := by
    unfold planeWave
    fun_prop
  have hc := ((continuous_planeWave (-z)).comp continuous_snd).mul
    ((hphase.mul ha.1.continuous).mul (φ.continuous.comp continuous_fst))
  apply (φ.integrable.norm.mul_prod
    ((integrable_weight_of_order_lt_neg_dim hm).const_mul C)).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun p => by
    change ‖planeWave (-z) p.2 * (planeWave p.2 p.1 * a p.1 p.2 * φ p.1)‖ ≤
      ‖φ p.1‖ * (C * weight m p.2)
    simp only [norm_mul, norm_planeWave, one_mul]
    exact (mul_le_mul_of_nonneg_right (hbound p.1 p.2) (norm_nonneg (φ p.1))).trans_eq
      (mul_comm _ _)

/-- The existing actual Schwartz transpose has the physical kernel formula.
The exchange is justified by the preceding two-variable integrability proof. -/
theorem classicalTransposeSchwartzCLM_eq_kernel (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (z : EuclideanSpace ℝ (Fin d)) :
    classicalTransposeSchwartzCLM ha φ z =
      ∫ x, classicalKernel a x (z - x) * φ x := by
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  have hnegative (η : EuclideanSpace ℝ (Fin d)) :
      Complex.exp (-Complex.I * (inner ℝ η z : ℂ)) = planeWave (-z) η := by
    simp only [planeWave, inner_neg_right, Complex.ofReal_neg]
    congr 1
    ring
  calc
    classicalTransposeSchwartzCLM ha φ z = c *
        ∫ η, planeWave (-z) η * ∫ x, planeWave η x * a x η * φ x := by
      rw [classicalTransposeSchwartzCLM_apply, angularFourier_apply_eq_integral]
      simp only [hnegative, transposeAmplitudeSchwartzCLM_apply, transposeAmplitude]
      rfl
    _ = c * ∫ η, ∫ x, planeWave (-z) η * (planeWave η x * a x η * φ x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with η
      exact (integral_const_mul _ _).symm
    _ = c * ∫ x, ∫ η, planeWave (-z) η * (planeWave η x * a x η * φ x) := by
      congr 1
      exact (integral_integral_swap (integrable_classicalKernel_transpose_frequency ha hm φ z)).symm
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [classicalKernel_eq_integral, mul_assoc c, ← integral_mul_const]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with η
      rw [← classicalKernel_phase x z η]
      ring

/-- The actual spatial/spatial action kernel against any Schwartz test is
absolutely integrable. The shear (x,z)↦(x,z−x) preserves Lebesgue measure. -/
theorem integrable_classicalKernel_pairing (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      classicalKernel a p.1 (p.2 - p.1) * φ p.1 * g p.2)
      (volume.prod volume) := by
  obtain ⟨b, hb, hbnonneg, hbound⟩ := exists_integrable_classicalKernel_majorant ha hm
  have hdom := (measurePreserving_prod_sub (volume : Measure (EuclideanSpace ℝ (Fin d)))
    volume).integrable_comp_of_integrable ((φ.integrable.norm.mul_prod hb).mul_const ‖g‖)
  have hc := (((continuous_classicalKernel ha hm).comp
    (continuous_fst.prodMk (continuous_snd.sub continuous_fst))).mul
    (φ.continuous.comp continuous_fst)).mul (g.continuous.comp continuous_snd)
  apply hdom.mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun p => by
    change ‖classicalKernel a p.1 (p.2 - p.1) * φ p.1 * g p.2‖ ≤
      ‖φ p.1‖ * b (p.2 - p.1) * ‖g‖
    simp only [norm_mul]
    calc
      _ ≤ b (p.2 - p.1) * ‖φ p.1‖ * ‖g‖ :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (hbound p.1 (p.2 - p.1)) (norm_nonneg _))
          (g.norm_coe_le_norm p.2) (norm_nonneg _)
          (mul_nonneg (hbnonneg _) (norm_nonneg _))
      _ = _ := by ring

/-- The actual kernel representative is the existing full-distribution PDO
applied to the bounded continuous input. No operator equality is assumed. -/
theorem classicalKernelActionBCF_toDistribution (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    BoundedContinuousFunction.toTemperedDistribution volume (classicalKernelActionBCF ha hm g) =
      classicalQuantizationDistributionCLM ha
        (BoundedContinuousFunction.toTemperedDistribution volume g) := by
  ext φ
  rw [BoundedContinuousFunction.toTemperedDistribution_apply,
    classicalQuantizationDistributionCLM_apply,
    BoundedContinuousFunction.toTemperedDistribution_apply]
  calc
    (∫ x, φ x * classicalKernelActionBCF ha hm g x) =
        ∫ x, ∫ z, classicalKernel a x (z - x) * φ x * g z := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [classicalKernelActionBCF_apply, ← integral_const_mul]
      have hshift := integral_add_left_eq_self (μ := volume)
        (fun z => classicalKernel a x (z - x) * φ x * g z) x
      rw [← hshift]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [add_sub_cancel_left]
      ring
    _ = ∫ z, ∫ x, classicalKernel a x (z - x) * φ x * g z :=
      integral_integral_swap (integrable_classicalKernel_pairing ha hm g φ)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [integral_mul_const, classicalTransposeSchwartzCLM_eq_kernel ha hm]

end Barron.Operator

end
