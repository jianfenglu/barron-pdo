module

public import Barron.Operator.RegularizedKernel
public import Barron.Operator.ClassicalKernelAction
public import Barron.Analysis.ParameterJetProduct
public import Barron.Symbol.SpatialRadon
import Mathlib.Tactic.Linarith

/-!
The actual regularized physical-kernel action on a classical symbol slice
is jointly smooth and has uniform order m+n bounds on all native joint
jets. Every parameter-integral input is proved from the original symbols.
Exact frequency derivative gains are assembled separately.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory Filter
open scoped Topology ContDiff BoundedContinuousFunction

namespace Barron.Operator

open Symbol Differential Fourier

variable {d : ℕ} {m q s : ℝ}
  {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Literal spatial translation of the joint native derivative, including
its totalized value for an arbitrary scalar function. -/
theorem iteratedFDeriv_shiftedInput (k : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ k (fun p => b (p.1 + y) p.2) z =
      iteratedFDeriv ℝ k (Function.uncurry b) (z.1 + y, z.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      b (p.1 + y) p.2) =
      (fun p => Function.uncurry b (p + (y, 0))) := by
    funext p
    simp only [Function.uncurry, Prod.fst_add, Prod.snd_add, add_zero]
  rw [heq, iteratedFDeriv_comp_add_right]
  change iteratedFDeriv ℝ k (Function.uncurry b) (z.1 + y, z.2 + 0) = _
  rw [add_zero]

/-- Translation in the spatial integration variable leaves every actual
joint native jet of the input slice under its original frequency weight. -/
theorem exists_shiftedInput_parameter_bound (hb : IsClassicalSymbol q b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (y : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (fun p => b (p.1 + y) p.2) z‖ ≤ C * weight q z.2 := by
  obtain ⟨C, hC, hbound⟩ := hb.exists_iteratedFDeriv_joint_bound k
  refine ⟨C, hC, fun z y => ?_⟩
  rw [iteratedFDeriv_shiftedInput]
  exact hbound (z.1 + y) z.2

/-- The actual native input jets are continuous in the displacement. -/
theorem continuous_shiftedInput_parameter_jet (hb : IsClassicalSymbol q b)
    (k : ℕ) (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y => iteratedFDeriv ℝ k (fun p => b (p.1 + y) p.2) z) := by
  simp_rw [iteratedFDeriv_shiftedInput]
  exact (hb.1.continuous_iteratedFDeriv
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp
      ((continuous_const.add continuous_id).prodMk continuous_const)

/-- Literal physical integrand of the regularized shifted action. -/
def regularizedKernelProduct
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (s : ℝ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  regularizedKernel a s z y * b (z.1 + y) z.2

theorem contDiff_regularizedKernelProduct_parameter
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun z => regularizedKernelProduct a b s z y) :=
  (contDiff_regularizedKernel_parameter ha hs y).mul
    (hb.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd))

/-- The true native product jet is continuous in the physical integration
variable. This is proved by the bounded bilinear derivative rule. -/
theorem continuous_regularizedKernelProduct_parameter_jet
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) (k : ℕ)
    (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y => iteratedFDeriv ℝ k
      (fun p => regularizedKernelProduct a b s p y) z) :=
  ParameterIntegral.continuous_iteratedFDeriv_bilinear_parameter k
    (ContinuousLinearMap.mul ℝ ℂ)
    (contDiff_regularizedKernel_parameter ha hs)
    (fun y => hb.1.comp ((contDiff_fst.add
      (contDiff_const : ContDiff ℝ ∞
        (fun _ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => y))).prodMk contDiff_snd))
    (continuous_regularizedKernel_parameter_jet ha hs)
    (continuous_shiftedInput_parameter_jet hb) z

/-- Finite native Leibniz sums retain order m+q and arbitrary physical
decay. All constants precede all original parameters and displacements. -/
theorem exists_regularizedKernelProduct_parameter_bound
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) (k p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        (y : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ k (fun v => regularizedKernelProduct a b s v y) z‖ ≤
        C * weight (m + q) z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
  classical
  choose A hA hAbound using fun n => exists_regularizedKernel_parameter_decay ha hs n p
  choose B hB hBbound using exists_shiftedInput_parameter_bound hb
  let C := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * B (k - i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA i)) (hB (k - i))
  refine ⟨C, hC, fun z y => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun v => regularizedKernel a s v y) z‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun v => b (v.1 + y) v.2) z‖ :=
      norm_iteratedFDeriv_mul_le (contDiff_regularizedKernel_parameter ha hs y)
        (hb.1.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)) z
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
        (A i * weight m z.2 * weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y)) *
        (B (k - i) * weight q z.2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hAbound i z y) (Nat.cast_nonneg _))
        (hBbound (k - i) z y) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (hA i) (weight_nonneg _ _)) (weight_nonneg _ _)))
    _ = ∑ i ∈ Finset.range (k + 1),
        ((k.choose i : ℝ) * A i * B (k - i)) * weight (m + q) z.2 *
          weight (-(p : ℝ)) ((2 * Real.pi)⁻¹ • y) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [weight_add]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- Local physical domination for every actual native jet is derived from
the proven global decay, without an input estimate on the output integral. -/
theorem regularizedKernelProduct_parameter_domination
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) (k : ℕ)
    (z₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)), S ∈ 𝓝 z₀ ∧
      ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, Integrable g ∧
        ∀ᵐ y ∂volume, ∀ z ∈ S,
          ‖iteratedFDeriv ℝ k (fun p => regularizedKernelProduct a b s p y) z‖ ≤ g y := by
  obtain ⟨C, hC, hbound⟩ := exists_regularizedKernelProduct_parameter_bound ha hb hs k (d + 1)
  obtain ⟨M, _, hM⟩ := exists_local_frequency_weight_bound (m + q) z₀
  refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
    fun y => C * M * weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y), ?_, ?_⟩
  · have hw := integrable_weight_of_order_lt_neg_dim (d := d)
      (m := -((d + 1 : ℕ) : ℝ)) (by push_cast; linarith)
    exact (hw.comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)).const_mul (C * M)
  · exact ae_of_all _ fun y z hz => (hbound z y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM z hz) hC)
        (weight_nonneg _ _))

/-- The genuine regularized shifted PDO action on the scalar symbol slice. -/
def regularizedAction
    (a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) (s : ℝ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y, regularizedKernelProduct a b s (x, ξ) y

/-- The actual defining integral is smooth jointly in x and ξ. -/
theorem contDiff_regularizedAction
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) :
    ContDiff ℝ ∞ (Function.uncurry (regularizedAction a b s)) :=
  ParameterIntegral.contDiff_integral
    (contDiff_regularizedKernelProduct_parameter ha hb hs)
    (fun k z => (continuous_regularizedKernelProduct_parameter_jet ha hb hs k z).aestronglyMeasurable)
    (regularizedKernelProduct_parameter_domination ha hb hs)

/-- Every native joint derivative is the actual integral of the original
native derivative of the physical kernel product. -/
theorem iteratedFDeriv_regularizedAction
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) (k : ℕ) :
    iteratedFDeriv ℝ k (Function.uncurry (regularizedAction a b s)) =
      fun z => ∫ y, iteratedFDeriv ℝ k (fun p => regularizedKernelProduct a b s p y) z :=
  ParameterIntegral.iteratedFDeriv_integral
    (contDiff_regularizedKernelProduct_parameter ha hb hs)
    (fun k z => (continuous_regularizedKernelProduct_parameter_jet ha hb hs k z).aestronglyMeasurable)
    (regularizedKernelProduct_parameter_domination ha hb hs) k

/-- All native joint jets have one uniform original-order bound. Exact
frequency losses will be recovered from mixed derivative identities. -/
theorem exists_regularizedAction_joint_bound
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol q b)
    (hs : |m| - s < -(d : ℝ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖iteratedFDeriv ℝ k (Function.uncurry (regularizedAction a b s)) (x, ξ)‖ ≤
        C * weight (m + q) ξ := by
  obtain ⟨C, hC, hbound⟩ := exists_regularizedKernelProduct_parameter_bound ha hb hs k (d + 1)
  let w : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y)
  have hw : Integrable w :=
    (integrable_weight_of_order_lt_neg_dim (d := d) (m := -((d + 1 : ℕ) : ℝ))
      (by push_cast; linarith)).comp_smul (by positivity : (2 * Real.pi)⁻¹ ≠ 0)
  refine ⟨C * ∫ y, w y, mul_nonneg hC (integral_nonneg (fun y => weight_nonneg _ _)), fun x ξ => ?_⟩
  rw [iteratedFDeriv_regularizedAction ha hb hs]
  calc
    _ ≤ ∫ y, C * weight (m + q) ξ * w y :=
      norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ (hbound (x, ξ)))
    _ = _ := by rw [integral_const_mul]; ring

end Barron.Operator

end
