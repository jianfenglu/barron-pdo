module

public import Barron.Operator.ClassicalPDOLinear
public import Barron.Operator.PlaneWaveExt
public import Barron.Symbol.PolynomialDerivatives
public import Barron.Symbol.Growth
public import Barron.Fourier.Multiindex.Basic

/-!
# Classical polynomial PDOs are actual differential operators

The native classical transpose identifies frequency-only symbols with
Fourier multipliers, using the paper's angular normalization. Monomials
therefore act by the actual normalized derivative on every tempered
distribution. Spatial coefficients multiply that derivative through the
same complex bilinear transpose.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace Barron.Operator

open Fourier Symbol Differential

variable {d : ℕ}

/-- Pointwise equal symbols at any valid orders define the same actual
distributional PDO. Their classical membership proofs carry no extra data. -/
theorem classicalQuantizationDistributionCLM_congr_symbol {m n : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) (hab : a = b) :
    classicalQuantizationDistributionCLM ha = classicalQuantizationDistributionCLM hb := by
  subst b
  exact classicalQuantizationDistributionCLM_order_independent ha hb

/-- A frequency-only symbol factors out of its actual spatial amplitude. -/
theorem transposeAmplitude_frequency (p : EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude (fun _ ξ => p ξ) φ η =
      p η * angularFourier (EuclideanSpace ℝ (Fin d)) φ (-η) := by
  rw [transposeAmplitude_eq_integral, angularFourier_apply_eq_integral,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [inner_neg_right, Complex.ofReal_neg, neg_mul_neg]
  ring

/-- The actual transpose of a frequency multiplier intertwines the forward
angular transform with the genuine Schwartz multiplier. -/
theorem classicalTranspose_frequency_fourier {m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ}
    (hp : IsClassicalSymbol m (fun _ ξ => p ξ))
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    classicalTransposeSchwartzCLM hp (angularFourier (EuclideanSpace ℝ (Fin d)) φ) =
      angularFourier (EuclideanSpace ℝ (Fin d)) (SchwartzMap.smulLeftCLM ℂ p φ) := by
  let c : ℂ := ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hflip (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
      c * angularFourier (EuclideanSpace ℝ (Fin d))
        (angularFourier (EuclideanSpace ℝ (Fin d)) ψ) (-η) = ψ η := by
    have h := angularFourier_symm_apply_eq_reflect
      (angularFourier (EuclideanSpace ℝ (Fin d)) ψ) η
    rw [angularFourier_symm_apply_apply, finrank_euclideanSpace_fin] at h
    exact h.symm
  apply schwartz_eq_of_planeWave_pairings
  intro η
  rw [planeWaveDistribution_apply_eq_angularFourier,
    planeWaveDistribution_apply_eq_angularFourier,
    angularFourier_classicalTranspose_reflect, transposeAmplitude_frequency]
  apply (mul_left_cancel₀ hc)
  calc
    c * (p η * angularFourier (EuclideanSpace ℝ (Fin d))
        (angularFourier (EuclideanSpace ℝ (Fin d)) φ) (-η)) =
      p η * (c * angularFourier (EuclideanSpace ℝ (Fin d))
        (angularFourier (EuclideanSpace ℝ (Fin d)) φ) (-η)) := by ring
    _ = p η * φ η := by rw [hflip]
    _ = SchwartzMap.smulLeftCLM ℂ p φ η :=
      (SchwartzMap.smulLeftCLM_apply_apply (hp.hasTemperateGrowth_frequency 0) φ η).symm
    _ = _ := (hflip (SchwartzMap.smulLeftCLM ℂ p φ) η).symm

/-- On the full native distribution carrier, quantization of a frequency
symbol is its actual Fourier multiplier. -/
theorem angularFourierDistribution_classical_frequency {m : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℂ}
    (hp : IsClassicalSymbol m (fun _ ξ => p ξ))
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    angularFourierDistribution (EuclideanSpace ℝ (Fin d))
        (classicalQuantizationDistributionCLM hp T) =
      TemperedDistribution.smulLeftCLM ℂ p
        (angularFourierDistribution (EuclideanSpace ℝ (Fin d)) T) := by
  ext φ
  rw [angularFourierDistribution_apply, classicalQuantizationDistributionCLM_apply,
    TemperedDistribution.smulLeftCLM_apply_apply, angularFourierDistribution_apply,
    classicalTranspose_frequency_fourier hp]

/-- Every frequency monomial quantizes to the actual normalized derivative
`D^α=(-i∂)^α` on every tempered distribution. -/
theorem classicalQuantizationDistributionCLM_frequency_monomial (α : Fin d → ℕ) :
    classicalQuantizationDistributionCLM
        (isFourierRadonSymbol_frequency_monomial (ρ := 0) (by rfl) α).1 =
      multiindexDerivCLM α := by
  ext1 T
  apply (angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
  rw [angularFourierDistribution_classical_frequency,
    angularFourierDistribution_multiindexDerivCLM]

/-- A spatial coefficient moves into the test in the literal bilinear
transpose amplitude, with no complex conjugation. -/
theorem transposeAmplitude_spatial_mul
    {c : EuclideanSpace ℝ (Fin d) → ℂ} (hc : Function.HasTemperateGrowth c)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (η : EuclideanSpace ℝ (Fin d)) :
    transposeAmplitude (fun x ξ => c x * a x ξ) φ η =
      transposeAmplitude a (SchwartzMap.smulLeftCLM ℂ c φ) η := by
  rw [transposeAmplitude_eq_integral, transposeAmplitude_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [SchwartzMap.smulLeftCLM_apply_apply hc, smul_eq_mul]
  ring

/-- Multiplication of a symbol by a spatial coefficient is actual
multiplication after quantization, at the level of Schwartz transposes. -/
theorem classicalTranspose_spatial_mul {m n : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℂ} (hc : Function.HasTemperateGrowth c)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a)
    (hca : IsClassicalSymbol n (fun x ξ => c x * a x ξ)) :
    classicalTransposeSchwartzCLM hca =
      (classicalTransposeSchwartzCLM ha).comp (SchwartzMap.smulLeftCLM ℂ c) := by
  apply schwartzCLM_eq_of_planeWave_pairings
  intro η φ
  rw [planeWaveDistribution_apply_eq_angularFourier,
    planeWaveDistribution_apply_eq_angularFourier,
    angularFourier_classicalTranspose_reflect, ContinuousLinearMap.comp_apply,
    angularFourier_classicalTranspose_reflect]
  exact transposeAmplitude_spatial_mul hc a φ η

/-- Spatial coefficient multiplication commutes with classical
quantization in the exact order `Op(ca)=c Op(a)` on the full native S′. -/
theorem classicalQuantizationDistributionCLM_spatial_mul {m n : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℂ} (hc : Function.HasTemperateGrowth c)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a)
    (hca : IsClassicalSymbol n (fun x ξ => c x * a x ξ)) :
    classicalQuantizationDistributionCLM hca =
      (TemperedDistribution.smulLeftCLM ℂ c).comp
        (classicalQuantizationDistributionCLM ha) := by
  ext T φ
  change T (classicalTransposeSchwartzCLM hca φ) =
    T (classicalTransposeSchwartzCLM ha (SchwartzMap.smulLeftCLM ℂ c φ))
  rw [classicalTranspose_spatial_mul hc ha hca]
  rfl

/-- A genuine coefficient monomial acts by its literal coefficient times
the actual normalized distributional derivative. -/
theorem classicalQuantizationDistributionCLM_coefficient_monomial {m : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℂ} (hc : Function.HasTemperateGrowth c)
    (α : Fin d → ℕ)
    (ha : IsClassicalSymbol m (fun x ξ => c x * monomial α ξ)) :
    classicalQuantizationDistributionCLM ha =
      (TemperedDistribution.smulLeftCLM ℂ c).comp (multiindexDerivCLM α) := by
  rw [classicalQuantizationDistributionCLM_spatial_mul hc
    (isFourierRadonSymbol_frequency_monomial (ρ := 0) (by rfl) α).1 ha,
    classicalQuantizationDistributionCLM_frequency_monomial]

private theorem classicalQuantizationDistributionCLM_sum_members {I : Type*}
    {m : ℝ} (s : Finset I)
    (a : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ s, IsClassicalSymbol m (a i)) :
    classicalQuantizationDistributionCLM (IsClassicalSymbol.sum s a ha) =
      ∑ i : s, classicalQuantizationDistributionCLM (ha i.val i.property) := by
  have h := classicalQuantizationDistributionCLM_sum Finset.univ
    (fun i : s => a i.val) (fun i => ha i.val i.property)
  have hsymbol : (fun x ξ => ∑ i : s, a i.val x ξ) =
      (fun x ξ => ∑ i ∈ s, a i x ξ) := by
    funext x ξ
    exact Finset.sum_coe_sort s (fun i => a i x ξ)
  exact (classicalQuantizationDistributionCLM_congr_symbol _ _ hsymbol.symm).trans h

/-- The complete coefficient polynomial acts as the full finite sum of
coefficient multipliers and normalized derivatives on all tempered
distributions. Only the coefficients actually present in the sum are used. -/
theorem classicalQuantizationDistributionCLM_coefficientPolynomial {m : ℝ}
    (q : ℕ) (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C)
    (ha : IsClassicalSymbol m (coefficientPolynomial q c)) :
    classicalQuantizationDistributionCLM ha =
      ∑ α ∈ boundedDegreeMultiindices d q,
        (TemperedDistribution.smulLeftCLM ℂ (c α)).comp (multiindexDerivCLM α) := by
  classical
  let s := boundedDegreeMultiindices d q
  have hcoeff (α : Fin d → ℕ) (hα : α ∈ s) :
      IsClassicalSymbol 0 (fun x _ => c α x) :=
    isClassicalSymbol_spatial_independent
      (hsmooth α ((mem_boundedDegreeMultiindices q α).mp hα))
      (hbound α ((mem_boundedDegreeMultiindices q α).mp hα))
  have hterm (α : Fin d → ℕ) (hα : α ∈ s) :
      IsClassicalSymbol (q : ℝ) (fun x ξ => c α x * monomial α ξ) := by
    have hm := (hcoeff α hα).mul
      (isFourierRadonSymbol_frequency_monomial (ρ := 0) (by rfl) α).1
    apply hm.mono
    simpa only [zero_add] using
      (Nat.cast_le.mpr ((mem_boundedDegreeMultiindices q α).mp hα) :
        (multiindexOrder α : ℝ) ≤ (q : ℝ))
  have hsum := IsClassicalSymbol.sum s (fun α x ξ => c α x * monomial α ξ) hterm
  rw [classicalQuantizationDistributionCLM_order_independent ha hsum,
    classicalQuantizationDistributionCLM_sum_members s _ hterm]
  calc
    (∑ α : s, classicalQuantizationDistributionCLM (hterm α.val α.property)) =
        ∑ α : s, (TemperedDistribution.smulLeftCLM ℂ (c α.val)).comp
          (multiindexDerivCLM α.val) := by
      apply Finset.sum_congr rfl
      intro α _
      exact classicalQuantizationDistributionCLM_coefficient_monomial
        ((hcoeff α.val α.property).hasTemperateGrowth_spatial 0) α.val
        (hterm α.val α.property)
    _ = _ := Finset.sum_coe_sort s
      (fun α => (TemperedDistribution.smulLeftCLM ℂ (c α)).comp (multiindexDerivCLM α))

/-- The original Proposition 2.10 hypotheses produce the actual full
polynomial differential operator, together with literal high-frequency
derivative vanishing. This consumes the existing symbol producer and the
recovered polynomial derivative proofs without adding coefficient hypotheses. -/
theorem coefficientPolynomial_operator_and_frequency_vanishing
    {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℕ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous hρ u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ q →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C) :
    classicalQuantizationDistributionCLM
        (isFourierRadonSymbol_coefficientPolynomial hρ q c hFR hsmooth hbound).1 =
      (∑ α ∈ boundedDegreeMultiindices d q,
        (TemperedDistribution.smulLeftCLM ℂ (c α)).comp (multiindexDerivCLM α)) ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) (β : Fin d → ℕ),
      q < multiindexOrder β → multiindexPartial β (coefficientPolynomial q c x) = 0 := by
  exact ⟨classicalQuantizationDistributionCLM_coefficientPolynomial q c hsmooth hbound
    (isFourierRadonSymbol_coefficientPolynomial hρ q c hFR hsmooth hbound).1,
    fun x β hβ => multiindexPartial_coefficientPolynomial_eq_zero q c x β hβ⟩

end Barron.Operator

end
