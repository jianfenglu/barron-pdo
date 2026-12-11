module

public import Barron.Operator.TransposePairing
public import Barron.Analysis.ParameterIntegral
public import Barron.Fourier.PlaneWaveDerivatives
public import Barron.Symbol.Growth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Smoothness of the actual transpose amplitude

All frequency derivatives of the literal spatial integrand are measurable
and locally uniformly dominated by integrable functions. The majorants are
finite sums of polynomial weights times the Schwartz input, with constants
obtained from the actual classical symbol estimates. The original real-order
frequency weight is bounded only on a neighborhood of the parameter under
consideration. No global bound in frequency is assumed.

The resulting smoothness and derivative integral identities refer to the
actual positive-phase amplitude in equation (3.3), with no normalization
factor or complex conjugation inserted.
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

private theorem contDiff_transposeAmplitude_integrand_frequency
    (ha : IsClassicalSymbol m a) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun ξ => planeWave ξ x * a x ξ * φ x) := by
  have heq : (fun ξ => planeWave ξ x * a x ξ * φ x) =
      fun ξ => planeWave x ξ * a x ξ * φ x := by
    funext ξ
    simp only [planeWave, real_inner_comm]
  rw [heq]
  exact ((contDiff_planeWave x).mul (ha.contDiff_frequency x)).mul contDiff_const

/-- The literal transpose integrand is jointly smooth in frequency and space. -/
theorem contDiff_transposeAmplitude_integrand
    (ha : IsClassicalSymbol m a) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      planeWave p.1 p.2 * a p.2 p.1 * φ p.2) := by
  have hp : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      planeWave p.1 p.2) :=
    (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_fst))).cexp
  exact (hp.mul (ha.1.comp (contDiff_snd.prodMk contDiff_fst))).mul
    ((φ.smooth ⊤).comp contDiff_snd)

/-- Every native frequency derivative is continuous in the spatial integration variable. -/
theorem continuous_iteratedFDeriv_transposeAmplitude_integrand_spatial
    (ha : IsClassicalSymbol m a) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x => iteratedFDeriv ℝ n
      (fun ξ => planeWave ξ x * a x ξ * φ x) η) := by
  have h := contDiff_iteratedFDeriv_fst
    (X := EuclideanSpace ℝ (Fin d)) (Y := EuclideanSpace ℝ (Fin d)) (Z := ℂ)
    (F := fun ξ x => planeWave ξ x * a x ξ * φ x)
    (contDiff_transposeAmplitude_integrand ha φ) n
  have hs : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (η, x)) :=
    continuous_const.prodMk continuous_id
  simpa only [Function.comp_apply] using h.continuous.comp hs

/-- Classical estimates produce an integrable spatial majorant for each native derivative.
The remaining frequency dependence is exactly the original real-order weight. -/
theorem exists_integrable_transposeAmplitude_derivative_majorant
    (ha : IsClassicalSymbol m a) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (n : ℕ) :
    ∃ b : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable b ∧ (∀ x, 0 ≤ b x) ∧
      ∀ η x, ‖iteratedFDeriv ℝ n (fun ξ => planeWave ξ x * a x ξ * φ x) η‖ ≤
        weight m η * b x := by
  classical
  choose C hC hbound using ha.exists_iteratedFDeriv_frequency_bound
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    ∑ i ∈ Finset.range (n + 1),
      ((n.choose i : ℝ) * C (n - i)) * (‖x‖ ^ i * ‖φ x‖)
  refine ⟨b, ?_, ?_, fun η x => ?_⟩
  · exact integrable_finset_sum _ fun i _ =>
      (φ.integrable_pow_mul volume i).const_mul ((n.choose i : ℝ) * C (n - i))
  · intro x
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
  · have hs : ContDiff ℝ ∞ (fun ξ => planeWave x ξ * a x ξ) :=
      (contDiff_planeWave x).mul (ha.contDiff_frequency x)
    have heq : (fun ξ => planeWave ξ x * a x ξ * φ x) =
        fun ξ => φ x • (planeWave x ξ * a x ξ) := by
      funext ξ
      simp only [planeWave, real_inner_comm, smul_eq_mul]
      ring
    rw [heq, iteratedFDeriv_const_smul_apply' (i := n)
      (hs.contDiffAt.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))), norm_smul]
    calc
      _ ≤ ‖φ x‖ * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (planeWave x) η‖ *
          ‖iteratedFDeriv ℝ (n - i) (a x) η‖ :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_mul_le (contDiff_planeWave x) (ha.contDiff_frequency x) η
            (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) (norm_nonneg _)
      _ ≤ ‖φ x‖ * ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖x‖ ^ i * (C (n - i) * weight m η) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply Finset.sum_le_sum
        intro i _
        have hsymbol : ‖iteratedFDeriv ℝ (n - i) (a x) η‖ ≤ C (n - i) * weight m η :=
          (hbound (n - i) x η).trans (mul_le_mul_of_nonneg_left
            (weight_mono (sub_le_self m (Nat.cast_nonneg _)) η) (hC _))
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_planeWave_le i x η) (Nat.cast_nonneg _))
          hsymbol (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg _) _))
      _ = weight m η * b x := by
        simp only [b, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring

private theorem transposeAmplitude_integrand_localDom
    (ha : IsClassicalSymbol m a) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∀ (n : ℕ) (η₀ : EuclideanSpace ℝ (Fin d)),
      ∃ s : Set (EuclideanSpace ℝ (Fin d)), s ∈ 𝓝 η₀ ∧
        ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧
          ∀ᵐ x, ∀ η ∈ s,
            ‖iteratedFDeriv ℝ n (fun ξ => planeWave ξ x * a x ξ * φ x) η‖ ≤ b x := by
  intro n η₀
  obtain ⟨b, hb, hbnonneg, hbound⟩ :=
    exists_integrable_transposeAmplitude_derivative_majorant ha φ n
  let D := weight m η₀ + 1
  have hs : {η : EuclideanSpace ℝ (Fin d) | weight m η < D} ∈ 𝓝 η₀ :=
    Filter.Tendsto.eventually_lt_const (lt_add_one _) (continuous_weight m).continuousAt
  refine ⟨{η | weight m η < D}, hs, fun x => D * b x, hb.const_mul D, ?_⟩
  exact ae_of_all _ fun x η hη =>
    (hbound η x).trans (mul_le_mul_of_nonneg_right hη.le (hbnonneg x))

/-- Every native frequency derivative of the literal spatial integrand is genuinely integrable. -/
theorem integrable_iteratedFDeriv_transposeAmplitude_integrand
    (ha : IsClassicalSymbol m a) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x => iteratedFDeriv ℝ n
      (fun ξ => planeWave ξ x * a x ξ * φ x) η) :=
  ParameterIntegral.integrable_iteratedFDeriv
    (F := fun ξ x => planeWave ξ x * a x ξ * φ x)
    (fun n η => (continuous_iteratedFDeriv_transposeAmplitude_integrand_spatial
      ha φ n η).aestronglyMeasurable)
    (transposeAmplitude_integrand_localDom ha φ) n η

/-- The actual transpose amplitude is smooth on the full frequency space. -/
theorem contDiff_transposeAmplitude (ha : IsClassicalSymbol m a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ContDiff ℝ ∞ (transposeAmplitude a φ) := by
  apply ParameterIntegral.contDiff_integral
    (F := fun ξ x => planeWave ξ x * a x ξ * φ x)
  · intro x
    exact contDiff_transposeAmplitude_integrand_frequency ha φ x
  · intro n η
    exact (continuous_iteratedFDeriv_transposeAmplitude_integrand_spatial
      ha φ n η).aestronglyMeasurable
  · exact transposeAmplitude_integrand_localDom ha φ

/-- Every native derivative of the amplitude is the corresponding actual spatial integral. -/
theorem iteratedFDeriv_transposeAmplitude_eq_integral (ha : IsClassicalSymbol m a)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (n : ℕ) (η : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ n (transposeAmplitude a φ) η =
      ∫ x, iteratedFDeriv ℝ n (fun ξ => planeWave ξ x * a x ξ * φ x) η :=
  congrFun (ParameterIntegral.iteratedFDeriv_integral
    (F := fun ξ x => planeWave ξ x * a x ξ * φ x)
    (contDiff_transposeAmplitude_integrand_frequency ha φ)
    (fun n η => (continuous_iteratedFDeriv_transposeAmplitude_integrand_spatial
      ha φ n η).aestronglyMeasurable)
    (transposeAmplitude_integrand_localDom ha φ) n) η

end Barron.Operator

end
