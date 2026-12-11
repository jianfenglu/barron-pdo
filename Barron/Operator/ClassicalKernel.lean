module

public import Barron.Symbol.Growth
public import Barron.Fourier.Convention
public import Barron.Fourier.PlaneWave
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Actual frequency integrability and spatial kernel decay for classical symbols
of order below minus the dimension. The finite-derivative Fourier estimate is
proved first for arbitrary families with an actual integrable derivative
majorant, so later regularized Taylor amplitudes can use it without being
assumed to be classical symbols in their integration variable.
-/

@[expose] public noncomputable section

attribute [local instance 101] secondCountableTopologyEither_of_left

open MeasureTheory
open scoped ContDiff FourierTransform

namespace Barron

variable {d : ℕ}

/-- The exact real-order source weight is Lebesgue integrable below minus
its dimension. Dimension zero is included. -/
theorem integrable_weight_of_order_lt_neg_dim {m : ℝ} (hm : m < -(d : ℝ)) :
    Integrable (weight m : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -m := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have h := integrable_rpow_neg_one_add_norm_sq (μ := volume) hdim
  simpa only [neg_neg, ← weight_eq_one_add_norm_sq_rpow] using h

/-- A uniform bound and a power-weighted bound give the full Japanese
bracket decay, including the origin. -/
theorem norm_le_weight_neg_of_pow_bound {E : Type*} [NormedAddCommGroup E]
    {F : Type*} [NormedAddCommGroup F] (p : ℕ) {A : ℝ} {v : F} (y : E)
    (hzero : ‖v‖ ≤ A) (hpow : ‖y‖ ^ p * ‖v‖ ≤ A) :
    ‖v‖ ≤ (2 : ℝ) ^ p * A * weight (-(p : ℝ)) y := by
  rw [weight_neg, ← div_eq_mul_inv, le_div_iff₀ (weight_pos (p : ℝ) y)]
  rw [weight, Real.rpow_natCast]
  by_cases hy : ‖y‖ ≤ 1
  · have hb : bracket y ≤ 2 := (bracket_le_one_add_norm y).trans (by linarith)
    calc
      ‖v‖ * bracket y ^ p ≤ ‖v‖ * (2 : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_nonneg y) hb p)
          (norm_nonneg v)
      _ = (2 : ℝ) ^ p * ‖v‖ := mul_comm _ _
      _ ≤ (2 : ℝ) ^ p * A := mul_le_mul_of_nonneg_left hzero (by positivity)
  · have hb : bracket y ≤ 2 * ‖y‖ :=
      (bracket_le_one_add_norm y).trans (by linarith)
    calc
      ‖v‖ * bracket y ^ p ≤ ‖v‖ * (2 * ‖y‖) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_nonneg y) hb p)
          (norm_nonneg v)
      _ = (2 : ℝ) ^ p * (‖y‖ ^ p * ‖v‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ p * A := mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Genuine finite-order derivative majorants give a uniform Fourier decay
constant before the arbitrary family parameter and the Fourier variable. -/
theorem exists_uniform_fourier_decay {Z W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {f : Z → EuclideanSpace ℝ (Fin d) → W} (p : ℕ)
    (hf : ∀ z, ContDiff ℝ (p : ℕ) (f z))
    {b : EuclideanSpace ℝ (Fin d) → ℝ} (hb : Integrable b)
    (hbnonneg : ∀ η, 0 ≤ b η) (C : ℕ → ℝ)
    (hC : ∀ n, n ≤ p → 0 ≤ C n)
    (hbound : ∀ n, n ≤ p → ∀ z η, ‖iteratedFDeriv ℝ n (f z) η‖ ≤ C n * b η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z y,
      ‖𝓕 (f z) y‖ ≤ D * weight (-(p : ℝ)) y := by
  classical
  let I : ℝ := ∫ η, b η
  have hI : 0 ≤ I := integral_nonneg hbnonneg
  have hint (n : ℕ) (hn : n ≤ p) (z : Z) :
      Integrable (fun η => ‖iteratedFDeriv ℝ n (f z) η‖) := by
    apply (hb.const_mul (C n)).mono'
      ((hf z).continuous_iteratedFDeriv (by exact_mod_cast hn)).norm.aestronglyMeasurable
    exact ae_of_all _ fun η => by simpa only [norm_norm] using hbound n hn z η
  have hnorm (n : ℕ) (hn : n ≤ p) (z : Z) :
      (∫ η, ‖iteratedFDeriv ℝ n (f z) η‖) ≤ C n * I := by
    calc
      _ ≤ ∫ η, C n * b η := integral_mono_ae (hint n hn z) (hb.const_mul (C n))
        (ae_of_all _ (hbound n hn z))
      _ = _ := integral_const_mul _ _
  have hpower (n : ℕ) (hn : n ≤ p) (z : Z) (y : EuclideanSpace ℝ (Fin d)) :
      ‖y‖ ^ n * ‖𝓕 (f z) y‖ ≤ (2 : ℝ) ^ n *
        ∑ j ∈ Finset.range (n + 1), C j * I := by
    have hnative := Real.pow_mul_norm_iteratedFDeriv_fourier_le
      (K := 0) (N := (p : ℕ∞)) (k := 0) (n := n) (hf z)
      (fun k j hk hj => by
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
        subst k
        simpa only [pow_zero, one_mul] using hint j (by exact_mod_cast hj) z)
      (by simp) (by exact_mod_cast hn) y
    have hnative' : ‖y‖ ^ n * ‖𝓕 (f z) y‖ ≤ (2 : ℝ) ^ n *
        ∑ j ∈ Finset.range (n + 1), ∫ η, ‖iteratedFDeriv ℝ j (f z) η‖ := by
      simpa [Finset.sum_product] using hnative
    apply hnative'.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.sum_le_sum fun j hj => hnorm j
      ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hn) z
  let S : ℝ := (2 : ℝ) ^ p * ∑ j ∈ Finset.range (p + 1), C j * I
  have hS : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj =>
    mul_nonneg (hC j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) hI)
  let A : ℝ := C 0 * I + S
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (hC 0 (Nat.zero_le p)) hI) hS
  refine ⟨(2 : ℝ) ^ p * A, mul_nonneg (by positivity) hA, fun z y => ?_⟩
  apply norm_le_weight_neg_of_pow_bound p y
  · have h := hpower 0 (Nat.zero_le p) z y
    simp only [pow_zero, one_mul, Nat.zero_add, Finset.range_one,
      Finset.sum_singleton] at h
    exact h.trans (le_add_of_nonneg_right hS)
  · exact (hpower p le_rfl z y).trans
      (le_add_of_nonneg_left (mul_nonneg (hC 0 (Nat.zero_le p)) hI))

namespace Symbol

variable {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Every native frequency derivative of a negative-order symbol is
actually integrable; the bound remains uniform in the spatial parameter. -/
theorem IsClassicalSymbol.integrable_iteratedFDeriv_frequency
    (ha : IsClassicalSymbol m a) (hm : m < -(d : ℝ))
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (iteratedFDeriv ℝ n (a x)) := by
  obtain ⟨C, hC, hbound⟩ := ha.exists_iteratedFDeriv_frequency_bound n
  apply ((integrable_weight_of_order_lt_neg_dim hm).const_mul C).mono'
    ((ha.contDiff_frequency x).continuous_iteratedFDeriv
      (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).aestronglyMeasurable
  exact ae_of_all _ fun η => (hbound x η).trans
    (mul_le_mul_of_nonneg_left (weight_mono (sub_le_self m (Nat.cast_nonneg n)) η) hC)

/-- Negative-order symbols have uniformly rapidly decreasing Fourier
kernels, with a separate finite constant for each requested spatial decay. -/
theorem IsClassicalSymbol.exists_fourier_decay
    (ha : IsClassicalSymbol m a) (hm : m < -(d : ℝ)) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
      ‖𝓕 (a x) y‖ ≤ C * weight (-(p : ℝ)) y := by
  classical
  choose C hC hbound using ha.exists_iteratedFDeriv_frequency_bound
  apply exists_uniform_fourier_decay p
    (fun x => (ha.contDiff_frequency x).of_le
      (by exact_mod_cast (le_top : (p : ℕ∞) ≤ ⊤)))
    (integrable_weight_of_order_lt_neg_dim hm) (weight_nonneg m) C
    (fun n _ => hC n)
  intro n _ x η
  exact (hbound n x η).trans
    (mul_le_mul_of_nonneg_left (weight_mono (sub_le_self m (Nat.cast_nonneg n)) η) (hC n))

end Symbol
end Barron

namespace Barron.Operator

open Fourier Symbol

variable {d : ℕ}

/-- The actual spatial kernel with the paper's angular convention and
normalization. This definition itself uses the total Bochner integral. -/
def classicalKernel
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
    𝓕 (a x) ((2 * Real.pi)⁻¹ • y)

/-- The physical kernel has exactly the printed negative phase. -/
theorem classicalKernel_eq_integral
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    classicalKernel a x y = ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
      ∫ η, planeWave (-y) η * a x η := by
  rw [classicalKernel, Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards [] with η
  simp only [planeWave, inner_neg_right, inner_smul_right, smul_eq_mul]
  congr 2
  push_cast
  field_simp

variable {m : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Actual continuity of the joint kernel follows from a common integrable
frequency majorant, before any spatial kernel estimates are used. -/
theorem continuous_classicalKernel (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      classicalKernel a p.1 p.2) := by
  obtain ⟨C, _, hbound⟩ := ha.exists_bound
  simp_rw [classicalKernel_eq_integral]
  apply continuous_const.mul
  apply continuous_of_dominated
    (bound := fun η : EuclideanSpace ℝ (Fin d) => C * weight m η)
  · intro p
    exact ((continuous_planeWave (-p.2)).mul
      (ha.contDiff_frequency p.1).continuous).aestronglyMeasurable
  · intro p
    exact ae_of_all _ fun η => by
      simpa only [norm_mul, norm_planeWave, one_mul] using hbound p.1 η
  · exact (integrable_weight_of_order_lt_neg_dim hm).const_mul C
  · filter_upwards [] with η
    have hp : Continuous (fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) => planeWave (-p.2) η) := by
      unfold planeWave
      fun_prop
    exact hp.mul ((ha.contDiff_spatial η).continuous.comp continuous_fst)

/-- Every negative-order classical kernel has one genuine integrable
spatial majorant, uniform in the left spatial parameter. -/
theorem exists_integrable_classicalKernel_majorant (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) :
    ∃ b : EuclideanSpace ℝ (Fin d) → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ x y, ‖classicalKernel a x y‖ ≤ b y := by
  obtain ⟨C, hC, hbound⟩ := ha.exists_fourier_decay hm (d + 1)
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  let b : EuclideanSpace ℝ (Fin d) → ℝ := fun y =>
    (‖c‖ * C) * weight (-((d + 1 : ℕ) : ℝ)) ((2 * Real.pi)⁻¹ • y)
  refine ⟨b, ?_, ?_, ?_⟩
  · have hw : Integrable (weight (-((d + 1 : ℕ) : ℝ)) :
        EuclideanSpace ℝ (Fin d) → ℝ) :=
      integrable_weight_of_order_lt_neg_dim (by push_cast; linarith)
    exact (hw.comp_smul (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))).const_mul
      (‖c‖ * C)
  · intro y
    exact mul_nonneg (mul_nonneg (norm_nonneg _) hC) (weight_nonneg _ _)
  · intro x y
    change ‖c * 𝓕 (a x) ((2 * Real.pi)⁻¹ • y)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbound x ((2 * Real.pi)⁻¹ • y))
      (norm_nonneg c)).trans_eq (mul_assoc _ _ _).symm

/-- The physical kernel is genuinely integrable in its displacement. -/
theorem integrable_classicalKernel (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (classicalKernel a x) := by
  obtain ⟨b, hb, _, hbound⟩ := exists_integrable_classicalKernel_majorant ha hm
  exact hb.mono' ((continuous_classicalKernel ha hm).comp
    (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (ae_of_all _ (hbound x))

/-- The actual kernels have a uniform L¹ norm bound. -/
theorem exists_integral_norm_classicalKernel_bound (ha : IsClassicalSymbol m a)
    (hm : m < -(d : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (∫ y, ‖classicalKernel a x y‖) ≤ C := by
  obtain ⟨b, hb, hbnonneg, hbound⟩ := exists_integrable_classicalKernel_majorant ha hm
  refine ⟨∫ y, b y, integral_nonneg hbnonneg, fun x => ?_⟩
  exact integral_mono_ae (integrable_classicalKernel ha hm x).norm hb
    (ae_of_all _ (hbound x))

end Barron.Operator

end
