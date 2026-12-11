module

public import Barron.Operator.WeightedAmplitudeKernel
public import Barron.Operator.RegularizedAction
public import Barron.Analysis.MixedParameterIntegral

/-!
Actual physical-kernel action for an original smooth amplitude. The native
frequency-parameter jet assumptions concern the original amplitude only;
the integrated kernel action, all derivative formulas and L1 domination
are conclusions. The input is an actual classical symbol slice.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory Filter
open scoped Topology ContDiff BoundedContinuousFunction

namespace Barron.Operator

open Symbol Differential Fourier

variable {d : ℕ} {m n q : ℝ}
  {F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d) → ℂ}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
  (hF : ContDiff ℝ ∞ (Function.uncurry F))
  (hbound : ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (η : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (fun θ => iteratedFDeriv ℝ n (fun p => F p θ) z) η‖ ≤
        C * weight m z.2 * weight q η)
  (hq : q < -(d : ℝ))

/-- Literal physical integrand of the regularized shifted action. -/
def amplitudeKernelProduct
    (F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℂ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  amplitudeKernel F z y * b (z.1 + y) z.2

include hF hbound hq in
theorem contDiff_amplitudeKernelProduct_parameter
    (hb : IsClassicalSymbol n b) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun z => amplitudeKernelProduct F b z y) :=
  (contDiff_amplitudeKernel_parameter hF hbound hq y).mul
    (hb.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))

include hF hbound hq in
/-- The true native product jet is continuous in the physical integration
variable. This is proved by the bounded bilinear derivative rule. -/
theorem continuous_amplitudeKernelProduct_parameter_jet
    (hb : IsClassicalSymbol n b) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y => iteratedFDeriv ℝ k
      (fun p => amplitudeKernelProduct F b p y) z) :=
  ParameterIntegral.continuous_iteratedFDeriv_bilinear_parameter k
    (ContinuousLinearMap.mul ℝ ℂ)
    (contDiff_amplitudeKernel_parameter hF hbound hq)
    (fun y => hb.1.comp ((contDiff_fst.add
      (contDiff_const : ContDiff ℝ ∞
        (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => y))).prodMk contDiff_snd))
    (continuous_amplitudeKernel_parameter_jet hF hbound hq)
    (continuous_shiftedInput_parameter_jet hb) z

include hF hbound hq in
/-- Finite native Leibniz sums retain order m+n and arbitrary physical
decay. All constants precede all original parameters and displacements. -/
theorem exists_amplitudeKernelProduct_parameter_bound
    (hb : IsClassicalSymbol n b) (k p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (y : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (fun v => amplitudeKernelProduct F b v y) z‖ ≤
        C * weight (m + n) z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  classical
  choose A hA hAbound using fun n => exists_amplitudeKernel_parameter_decay hF hbound hq n p
  choose B hB hBbound using exists_shiftedInput_parameter_bound hb
  let C := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB (k - i))
  refine ⟨C, hC, fun z y => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun v => amplitudeKernel F v y) z‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun v => b (v.1 + y) v.2) z‖ :=
      norm_iteratedFDeriv_mul_le (contDiff_amplitudeKernel_parameter hF hbound hq y)
        (hb.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)) z
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (A i * weight m z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y)) *
        (B (k - i) * weight n z.2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hAbound i z y) (Nat.cast_nonneg _))
        (hBbound (k - i) z y) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (hA i) (weight_nonneg _ _)) (weight_nonneg _ _)))
    _ = ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * A i * B (k - i)) * weight (m + n) z.2 *
          weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weight_add]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

include hF hbound hq in
/-- Local physical domination for every actual native jet is derived from
the proven global decay, without an input estimate on the output integral. -/
theorem amplitudeKernelProduct_parameter_domination
    (hb : IsClassicalSymbol n b) (k : ℕ)
    (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Integrable g ∧
        ∀ᵐ y ∂volume, ∀ z ∈ S,
          ‖iteratedFDeriv ℝ k (fun p => amplitudeKernelProduct F b p y) z‖ ≤ g y := by
  obtain ⟨C, hC, hCb⟩ := exists_amplitudeKernelProduct_parameter_bound hF hbound hq hb k (d + 1)
  obtain ⟨M, _, hM⟩ := exists_local_frequency_weight_bound (m + n) z₀
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
    fun y => C * M * weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y), ?_, ?_⟩
  · have hw := integrable_weight_of_order_lt_neg_dim (d := d)
      (m := -((d + 1 : ℕ) : ℝ)) (by push_cast; linarith)
    exact (hw.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).const_mul (C * M)
  · exact ae_of_all _ fun y z hz => (hCb z y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM z hz) hC)
        (weight_nonneg _ _))

/-- The genuine regularized shifted PDO action on the scalar symbol slice. -/
def amplitudeAction
    (F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℂ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y, amplitudeKernelProduct F b (x, ξ) y

include hF hbound hq in
/-- The actual defining integral is smooth jointly in x and ξ. -/
theorem contDiff_amplitudeAction
    (hb : IsClassicalSymbol n b) :
    ContDiff ℝ ∞ (Function.uncurry (amplitudeAction F b)) :=
  ParameterIntegral.contDiff_integral
    (contDiff_amplitudeKernelProduct_parameter hF hbound hq hb)
    (fun k z => (continuous_amplitudeKernelProduct_parameter_jet hF hbound hq hb k z).aestronglyMeasurable)
    (amplitudeKernelProduct_parameter_domination hF hbound hq hb)

include hF hbound hq in
/-- Every native joint derivative is the actual integral of the original
native derivative of the physical kernel product. -/
theorem iteratedFDeriv_amplitudeAction
    (hb : IsClassicalSymbol n b) (k : ℕ) :
    iteratedFDeriv ℝ k (Function.uncurry (amplitudeAction F b)) =
      fun z => ∫ y, iteratedFDeriv ℝ k (fun p => amplitudeKernelProduct F b p y) z :=
  ParameterIntegral.iteratedFDeriv_integral
    (contDiff_amplitudeKernelProduct_parameter hF hbound hq hb)
    (fun k z => (continuous_amplitudeKernelProduct_parameter_jet hF hbound hq hb k z).aestronglyMeasurable)
    (amplitudeKernelProduct_parameter_domination hF hbound hq hb) k

include hF hbound hq in
/-- All native joint jets have one uniform original-order bound. Exact
frequency losses will be recovered from mixed derivative identities. -/
theorem exists_amplitudeAction_joint_bound
    (hb : IsClassicalSymbol n b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (amplitudeAction F b)) (x, ξ)‖ ≤
        C * weight (m + n) ξ := by
  obtain ⟨C, hC, hCb⟩ := exists_amplitudeKernelProduct_parameter_bound hF hbound hq hb k (d + 1)
  let w : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y)
  have hw : Integrable w :=
    (integrable_weight_of_order_lt_neg_dim (d := d) (m := -((d + 1 : ℕ) : ℝ))
      (by push_cast; linarith)).comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
  refine ⟨C * ∫ y, w y, mul_nonneg hC (integral_nonneg (fun y => weight_nonneg _ _)), fun x ξ => ?_⟩
  rw [iteratedFDeriv_amplitudeAction hF hbound hq hb]
  calc
    _ ≤ ∫ y, C * weight (m + n) ξ * w y :=
      norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ (hCb (x, ξ)))
    _ = _ := by rw [integral_const_mul]; ring


include hF hbound hq in
/-- The literal mixed derivative commutes with the actual physical
kernel action, using the derived native product-jet domination. -/
theorem mixedPartial_amplitudeAction (hb : IsClassicalSymbol n b)
    (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    mixedPartial α β (amplitudeAction F b) x ξ =
      ∫ y, mixedPartial α β (fun z ζ => amplitudeKernelProduct F b (z, ζ) y) x ξ :=
  mixedPartial_parameterIntegral
    (contDiff_amplitudeKernelProduct_parameter hF hbound hq hb)
    (fun k z => (continuous_amplitudeKernelProduct_parameter_jet hF hbound hq hb k z).aestronglyMeasurable)
    (amplitudeKernelProduct_parameter_domination hF hbound hq hb) α β x ξ


/-- At each base frequency the angular kernel is exactly the existing
classical PDO kernel of the original fixed-parameter amplitude. -/
theorem amplitudeKernel_eq_classicalKernel
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    amplitudeKernel F z y = classicalKernel (fun x η => F (x, z.2) η) z.1 y := by
  simp only [amplitudeKernel, classicalKernel, angularIntegral_eq_fourier, smul_eq_mul]

/-- If the original fixed-parameter amplitude is a genuine negative-order
classical symbol, its physical action has the canonical bounded realization. -/
def amplitudeActionBCF {r : ℝ} (hb : IsClassicalSymbol n b)
    (ξ : EuclideanSpace ℝ (Fin d))
    (hclass : IsClassicalSymbol r (fun x η => F (x, ξ) η)) (hr : r < -(d : ℝ)) :
    EuclideanSpace ℝ (Fin d) →ᵇ ℂ :=
  classicalKernelActionBCF hclass hr (hb.spatialPartialBCF 0 ξ)

theorem amplitudeActionBCF_apply {r : ℝ} (hb : IsClassicalSymbol n b)
    (ξ : EuclideanSpace ℝ (Fin d))
    (hclass : IsClassicalSymbol r (fun x η => F (x, ξ) η)) (hr : r < -(d : ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    amplitudeActionBCF hb ξ hclass hr x = amplitudeAction F b x ξ := by
  rw [amplitudeActionBCF, classicalKernelActionBCF_apply]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [IsClassicalSymbol.spatialPartialBCF_apply, Pi.zero_def, multiindexPartial_zero]
  rw [amplitudeKernelProduct, amplitudeKernel_eq_classicalKernel]

/-- The actual negative-order physical action agrees with the full native
PDO on the original canonical bounded symbol slice. -/
theorem amplitudeActionBCF_toDistribution {r : ℝ} (hb : IsClassicalSymbol n b)
    (ξ : EuclideanSpace ℝ (Fin d))
    (hclass : IsClassicalSymbol r (fun x η => F (x, ξ) η)) (hr : r < -(d : ℝ)) :
    BoundedContinuousFunction.toTemperedDistribution volume (amplitudeActionBCF hb ξ hclass hr) =
      classicalQuantizationDistributionCLM hclass
        (BoundedContinuousFunction.toTemperedDistribution volume (hb.spatialPartialBCF 0 ξ)) :=
  classicalKernelActionBCF_toDistribution hclass hr (hb.spatialPartialBCF 0 ξ)

end Barron.Operator

end
