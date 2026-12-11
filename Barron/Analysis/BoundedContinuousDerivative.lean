module

public import Barron.Analysis.BoundedContinuousDistribution
public import Barron.Analysis.MultiindexComposition
public import Barron.Fourier.Multiindex.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Distributional derivatives of actual bounded continuous functions

If a bounded continuous function has a bounded continuous ordinary directional
derivative, its native distributional derivative is exactly the regular
distribution of that derivative. The three integrability obligations for
integration by parts are obtained from genuine Schwartz products. No decay of
the bounded function itself, finite reference mass, positive dimension, or
Fourier representation is assumed.

This is a general compatibility lemma. A symbol application must construct the
bounded continuous derivatives from its actual classical estimates.
-/

@[expose] public noncomputable section

open MeasureTheory LineDeriv
open scoped SchwartzMap BoundedContinuousFunction ContDiff

namespace Barron.BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [μ.HasTemperateGrowth]

/-- Actual bounded directional differentiation agrees with the native distribution derivative. -/
theorem lineDeriv_toTemperedDistribution (v : E) (f g : E →ᵇ ℂ)
    (hf : ∀ x, HasLineDerivAt ℝ f (g x) x v) :
    ∂_{v} (toTemperedDistribution μ f) = toTemperedDistribution μ g := by
  ext1 φ
  change toTemperedDistribution μ f (-∂_{v} φ) = toTemperedDistribution μ g φ
  rw [map_neg, toTemperedDistribution_apply, toTemperedDistribution_apply]
  exact (integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := μ) (B := ContinuousLinearMap.mul ℝ ℂ)
    (integrable_schwartz_mul μ f (∂_{v} φ))
    (integrable_schwartz_mul μ g φ)
    (integrable_schwartz_mul μ f φ)
    (fun x => (φ.hasFDerivAt x).hasLineDerivAt v) hf).symm

/-- A bounded continuous realization of a native Fréchet derivative has the same distribution. -/
theorem lineDeriv_toTemperedDistribution_of_fderiv (v : E) (f g : E →ᵇ ℂ)
    (hf : Differentiable ℝ f) (hg : ∀ x, fderiv ℝ f x v = g x) :
    ∂_{v} (toTemperedDistribution μ f) = toTemperedDistribution μ g := by
  apply lineDeriv_toTemperedDistribution μ v f g
  intro x
  rw [← hg x]
  exact (hf x).hasFDerivAt.hasLineDerivAt v

end Barron.BoundedContinuousFunction

open MeasureTheory
open scoped ENNReal SchwartzMap BoundedContinuousFunction

namespace Barron.BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.HasTemperateGrowth] [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure]

/-- The actual regular distribution determines a bounded continuous function pointwise. -/
theorem toTemperedDistribution_injective : Function.Injective (toTemperedDistribution μ) := by
  intro f g hfg
  letI : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  let u : Lp ℂ ∞ μ := (memLp_top μ f).toLp f
  let v : Lp ℂ ∞ μ := (memLp_top μ g).toLp g
  have hker := Lp.ker_toTemperedDistributionCLM_eq_bot
    (F := ℂ) (μ := μ) (p := ∞)
  rw [LinearMap.ker_eq_bot', ContinuousLinearMap.coe_coe] at hker
  have huv : u = v := by
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub]
    change toTemperedDistribution μ f - toTemperedDistribution μ g = 0
    rw [hfg, sub_self]
  have huv_ae : (u : E → ℂ) =ᵐ[μ] (v : E → ℂ) := by rw [huv]
  have hfg_ae : (f : E → ℂ) =ᵐ[μ] (g : E → ℂ) :=
    (memLp_top μ f).coeFn_toLp.symm.trans
      (huv_ae.trans (memLp_top μ g).coeFn_toLp)
  exact DFunLike.coe_injective ((f.continuous.ae_eq_iff_eq μ g.continuous).mp hfg_ae)

/-- Equality of all genuine Schwartz pairings determines the bounded continuous representative. -/
theorem eq_of_schwartz_pairings {f g : E →ᵇ ℂ}
    (h : ∀ φ : 𝓢(E, ℂ), (∫ x, φ x * f x ∂μ) = ∫ x, φ x * g x ∂μ) : f = g := by
  apply toTemperedDistribution_injective μ
  ext1 φ
  simpa only [toTemperedDistribution_apply] using h φ

end Barron.BoundedContinuousFunction

namespace Barron.BoundedContinuousFunction

open Differential

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- The literal regular distribution is complex linear under constant scaling. -/
theorem toTemperedDistribution_smul (c : ℂ)
    (f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) :
    toTemperedDistribution volume (c • f) = c • toTemperedDistribution volume f := by
  ext1 φ
  simp only [UniformConvergenceCLM.smul_apply, toTemperedDistribution_apply,
    _root_.BoundedContinuousFunction.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_left_comm _ _ _

/-- A complete family of bounded ordinary partials realizes the actual distribution derivative. -/
theorem multiindexDerivCLM_toTemperedDistribution
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : ContDiff ℝ ∞ f)
    (F : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) →ᵇ ℂ)
    (hF : ∀ α, (F α : EuclideanSpace ℝ (Fin d) → ℂ) = multiindexPartial α f)
    (α : Fin d → ℕ) :
    multiindexDerivCLM α (toTemperedDistribution volume (F 0)) =
      (-Complex.I) ^ multiindexOrder α • toTemperedDistribution volume (F α) := by
  classical
  let T (β : Fin d → ℕ) := toTemperedDistribution volume (F β)
  let D (j : Fin d) := normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j)
  have hstep (j : Fin d) (β : Fin d → ℕ) :
      D j (T β) = (-Complex.I) • T (Pi.single j 1 + β) := by
    change normalizedLineDerivCLM (EuclideanSpace.basisFun (Fin d) ℝ j) (T β) = _
    rw [normalizedLineDerivCLM_apply]
    apply congrArg ((-Complex.I) • ·)
    apply lineDeriv_toTemperedDistribution_of_fderiv
    · rw [hF β]
      exact (contDiff_multiindexPartial β hf).differentiable (by simp)
    · intro x
      rw [hF β, hF (Pi.single j 1 + β), multiindexPartial_add _ _ hf]
      rw [multiindexPartial_single_one]
  have hpow (j : Fin d) (n : ℕ) (β : Fin d → ℕ) :
      (D j ^ n) (T β) = (-Complex.I) ^ n • T (Pi.single j n + β) := by
    induction n with
    | zero => simp only [pow_zero, ContinuousLinearMap.one_apply, one_smul, Pi.single_zero,
        zero_add]
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hstep, smul_smul,
        ← pow_succ]
      have hindex : Pi.single j 1 + (Pi.single j n + β) =
          Pi.single j (n + 1) + β := by
        ext k
        simp only [Pi.add_apply, Pi.single_apply]
        split_ifs <;> omega
      rw [hindex]
  have hlist (l : List (Fin d)) (β : Fin d → ℕ) :
      ((l.map fun j => D j ^ α j).prod) (T β) =
        (-Complex.I) ^ (l.map α).sum •
          T ((l.map fun j => Pi.single j (α j)).sum + β) := by
    induction l with
    | nil => simp only [List.map_nil, List.prod_nil, ContinuousLinearMap.one_apply,
        List.sum_nil, pow_zero, zero_add, one_smul]
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons,
        ContinuousLinearMap.mul_apply]
      rw [ih, map_smul, hpow, smul_smul, ← pow_add, Nat.add_comm]
      rw [add_assoc]
  have h := hlist (List.finRange d) 0
  simpa only [← Fin.sum_univ_def, Finset.univ_sum_single, add_zero] using h

end Barron.BoundedContinuousFunction

end
