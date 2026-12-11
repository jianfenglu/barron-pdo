module

public import Barron.Operator.Quantization
public import Barron.Symbol.Growth
public import Barron.Fourier.PlaneWaveDerivatives
public import Barron.Analysis.ParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Spatial smoothness of the actual classical quantization integral

The only source premises are an actual classical symbol of real order `m`
and native Schwartz input. The literal positive angular phase, symbol, and
angular Fourier transform form the integrand. Every native spatial derivative
is measurable in frequency and has a genuine integrable majorant, produced
from the phase derivative bound, the already proved uniform native symbol
bounds, and the weighted Schwartz integrability theorem.

The conclusions are actual spatial smoothness and integral formulas for all
native real Fréchet derivatives, with the inverse angular normalization intact.
No Schwartz output, transpose, or distributional extension is asserted here.
All real orders and dimension zero are retained.
-/

public noncomputable section

open MeasureTheory Filter
open scoped Topology ContDiff SchwartzMap

namespace Barron.Operator

open Fourier Symbol

private theorem contDiff_iteratedFDeriv_fst
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : X → Y → Z} (hF : ContDiff ℝ ∞ (Function.uncurry F)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : X × Y =>
      iteratedFDeriv ℝ n (fun x => F x p.2) p.1) := by
  induction n with
  | zero =>
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] using
        (continuousMultilinearCurryFin0 ℝ X Z).symm.toContinuousLinearEquiv.contDiff.comp hF
  | succ n ih =>
      have hfamily : ContDiff ℝ ∞
          (Function.uncurry (fun p : X × Y => fun x : X =>
            iteratedFDeriv ℝ n (fun z => F z p.2) x)) :=
        ih.comp (contDiff_snd.prodMk contDiff_fst.snd)
      have hd : ContDiff ℝ ∞ (fun p : X × Y =>
          fderiv ℝ (iteratedFDeriv ℝ n (fun z => F z p.2)) p.1) :=
        hfamily.fderiv contDiff_fst (by simp)
      simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] using
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => X) Z).symm.toContinuousLinearEquiv.contDiff.comp hd

variable {d : ℕ} {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The phase-symbol product has a uniform native spatial derivative bound of order `m + n`. -/
theorem exists_iteratedFDeriv_oscillatorySymbol_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ n (fun y => planeWave ξ y * a y ξ) x‖ ≤
        C * weight (m + n) ξ := by
  classical
  choose C hC hbound using ha.exists_iteratedFDeriv_spatial_bound
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C (n - i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hC _)), ?_⟩
  intro x ξ
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (planeWave ξ) x‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun y => a y ξ) x‖ :=
      norm_iteratedFDeriv_mul_le (contDiff_planeWave ξ) (ha.contDiff_spatial ξ) x
        (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
    _ ≤ ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * C (n - i)) * weight (m + n) ξ := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hphase : ‖iteratedFDeriv ℝ i (planeWave ξ) x‖ ≤ weight (n : ℝ) ξ := by
        calc
          _ ≤ ‖ξ‖ ^ i := norm_iteratedFDeriv_planeWave_le i ξ x
          _ ≤ bracket ξ ^ i := pow_le_pow_left₀ (norm_nonneg _) (norm_le_bracket ξ) _
          _ = weight (i : ℝ) ξ := (Real.rpow_natCast _ _).symm
          _ ≤ weight (n : ℝ) ξ := weight_mono (by exact_mod_cast hin) ξ
      calc
        _ ≤ (n.choose i : ℝ) * weight (n : ℝ) ξ * (C (n - i) * weight m ξ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hphase (Nat.cast_nonneg _))
            (hbound (n - i) x ξ) (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (weight_nonneg _ _))
        _ = ((n.choose i : ℝ) * C (n - i)) * weight (m + n) ξ := by
          rw [weight_add]
          ring
    _ = _ := by rw [Finset.sum_mul]

/-- The actual quantization integrand is jointly smooth in position and frequency. -/
theorem contDiff_classicalQuantization_integrand
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      planeWave p.2 p.1 * a p.1 p.2 *
        angularFourier (EuclideanSpace ℝ (Fin d)) u p.2) := by
  have hp : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      planeWave p.2 p.1) := by
    exact (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.inner ℝ contDiff_snd))).cexp
  exact (hp.mul ha.1).mul
    (((angularFourier (EuclideanSpace ℝ (Fin d)) u).smooth ⊤).comp contDiff_snd)

/-- Every native spatial derivative of the actual integrand is continuous in frequency. -/
theorem continuous_iteratedFDeriv_classicalQuantization_integrand_frequency
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun ξ => iteratedFDeriv ℝ n
      (fun y => planeWave ξ y * a y ξ *
        angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x) := by
  have h := contDiff_iteratedFDeriv_fst
    (X := EuclideanSpace ℝ (Fin d)) (Y := EuclideanSpace ℝ (Fin d)) (Z := ℂ)
    (F := fun y ξ => planeWave ξ y * a y ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ)
    (contDiff_classicalQuantization_integrand ha u) n
  have hs : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => (x, ξ)) :=
    continuous_const.prodMk continuous_id
  simpa only [Function.comp_apply] using h.continuous.comp hs

/-- One source-produced constant controls all Schwartz inputs and both integration variables. -/
theorem exists_iteratedFDeriv_classicalQuantization_integrand_bound
    (ha : IsClassicalSymbol m a) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (x ξ : EuclideanSpace ℝ (Fin d)),
      ‖iteratedFDeriv ℝ n (fun y => planeWave ξ y * a y ξ *
        angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x‖ ≤
          C * (weight (m + n) ξ *
            ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_iteratedFDeriv_oscillatorySymbol_bound ha n
  refine ⟨C, hC, fun u x ξ => ?_⟩
  have hs : ContDiff ℝ ∞ (fun y => planeWave ξ y * a y ξ) :=
    (contDiff_planeWave ξ).mul (ha.contDiff_spatial ξ)
  have heq : (fun y => planeWave ξ y * a y ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) =
      fun y => angularFourier (EuclideanSpace ℝ (Fin d)) u ξ •
        (planeWave ξ y * a y ξ) := by
    funext y
    exact mul_comm _ _
  rw [heq, iteratedFDeriv_const_smul_apply' (i := n)
    (hs.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))), norm_smul]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left (hbound x ξ)
      (norm_nonneg (angularFourier (EuclideanSpace ℝ (Fin d)) u ξ))

private theorem classicalQuantization_integrand_localDom
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∀ (n : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)),
      ∃ s : Set (EuclideanSpace ℝ (Fin d)), s ∈ 𝓝 x₀ ∧
        ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
          ∀ᵐ ξ, ∀ x ∈ s,
            ‖iteratedFDeriv ℝ n (fun y => planeWave ξ y * a y ξ *
              angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x‖ ≤ b ξ := by
  intro n x₀
  obtain ⟨C, _, hC⟩ := exists_iteratedFDeriv_classicalQuantization_integrand_bound ha n
  exact ⟨Set.univ, Filter.univ_mem,
    fun ξ => C * (weight (m + n) ξ *
      ‖angularFourier (EuclideanSpace ℝ (Fin d)) u ξ‖),
    (integrable_weight_angularFourier (m + n) u).const_mul C,
    ae_of_all _ fun ξ x _ => hC u x ξ⟩

/-- Every native spatial derivative is genuinely integrable in the frequency variable. -/
theorem integrable_iteratedFDeriv_classicalQuantization_integrand
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ => iteratedFDeriv ℝ n
      (fun y => planeWave ξ y * a y ξ *
        angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x) :=
  ParameterIntegral.integrable_iteratedFDeriv
    (F := fun y ξ => planeWave ξ y * a y ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ)
    (fun n x => (continuous_iteratedFDeriv_classicalQuantization_integrand_frequency
      ha u n x).aestronglyMeasurable)
    (classicalQuantization_integrand_localDom ha u) n x

private theorem contDiff_classicalQuantization_integral
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ContDiff ℝ ∞ (fun x => ∫ ξ, planeWave ξ x * a x ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) := by
  apply ParameterIntegral.contDiff_integral
    (F := fun y ξ => planeWave ξ y * a y ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ)
  · intro ξ
    exact ((contDiff_planeWave ξ).mul (ha.contDiff_spatial ξ)).mul contDiff_const
  · intro n x
    exact (continuous_iteratedFDeriv_classicalQuantization_integrand_frequency
      ha u n x).aestronglyMeasurable
  · exact classicalQuantization_integrand_localDom ha u

/-- The actual source-domain classical quantization is smooth in position. -/
theorem contDiff_classicalQuantization
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ContDiff ℝ ∞ (classicalQuantization ha u) := by
  unfold classicalQuantization
  exact contDiff_const.mul (contDiff_classicalQuantization_integral ha u)

/-- Every native spatial derivative retains the literal inverse angular normalization. -/
theorem iteratedFDeriv_classicalQuantization_eq_integral
    (ha : IsClassicalSymbol m a) (u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (classicalQuantization ha u) x =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
        ∫ ξ, iteratedFDeriv ℝ n
          (fun y => planeWave ξ y * a y ξ *
            angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x := by
  change iteratedFDeriv ℝ n (fun y =>
    ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) •
      ∫ ξ, planeWave ξ y * a y ξ * angularFourier (EuclideanSpace ℝ (Fin d)) u ξ) x = _
  rw [iteratedFDeriv_const_smul_apply' (i := n)
    ((contDiff_classicalQuantization_integral ha u).contDiffAt.of_le
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))]
  congr 1
  exact congrFun (ParameterIntegral.iteratedFDeriv_integral
    (F := fun y ξ => planeWave ξ y * a y ξ *
      angularFourier (EuclideanSpace ℝ (Fin d)) u ξ)
    (fun ξ => ((contDiff_planeWave ξ).mul (ha.contDiff_spatial ξ)).mul contDiff_const)
    (fun n x => (continuous_iteratedFDeriv_classicalQuantization_integrand_frequency
      ha u n x).aestronglyMeasurable)
    (classicalQuantization_integrand_localDom ha u) n) x

end Barron.Operator

end
