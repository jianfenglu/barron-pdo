module

public import Barron.Wiener.DifferentialOperator
public import Barron.Parametrix.DifferentialEstimate
public import Barron.Approximation.ReLU
public import Barron.Approximation.SobolevH1

/-!
# Source statements of Section 4, Theorem 1.2, Corollary 1.3, and Remark 1.4

Exact candidate source-statement assemblies for:
* Theorem 1.2 / Theorem 4.1 (global Fourier–Radon elliptic estimate with `C > 0`);
* Corollary 4.2 (global spectral Barron elliptic estimate with `C > 0`);
* Corollary 4.3 (second-order differential operators with Fourier–Radon coefficients
  and uniform inverse, written directly for `L = ∑_{|α| ≤ 2} a_α D^α`);
* Lemma 4.4 (higher-order inverse closure in `A_k = ℂ + B^k(ℝ^d)` and direct-sum
  uniqueness for `d ≥ 1`);
* Corollary 4.5 / Corollary 1.3 (second-order uniformly elliptic differential
  operators with `a_α = c_α + f_α`, `f_α ∈ B^k(ℝ^d) ∩ C_b^∞(ℝ^d)`, without any
  uniform inverse hypothesis);
* Remark 1.4 (shallow ReLU `H¹(Ω)` approximation bound for real-valued solutions
  of uniformly elliptic second-order PDEs in `B⁰(ℝ^d)`, under author ruling `Q-REAL`).

These are ordinary checked theorems — candidates for exact source-statement
review, not frozen anchors or source seals.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff SchwartzMap

namespace Barron.Source

open Fourier FourierRadon Symbol Operator Parametrix Differential Wiener

variable {d : ℕ}

/-- Theorem 1.2 / Theorem 4.1: global elliptic regularity on the Fourier–Radon
scale, with a strictly positive constant `C > 0`. -/
theorem theorem_1_2_and_4_1 {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a)
    (hinv : HasUniformInverse m ha.nonneg a)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : FourierRadon (s + m - N) (EuclideanSpace ℝ (Fin d)),
      ∀ f : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM ha.1 u.toDistribution = f.toDistribution →
          ∃ v : FourierRadon (s + m) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧
              ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨C, hC, hest⟩ := exists_ellipticEstimate ha hinv N hN s hlower hupper
  refine ⟨C + 1, by linarith, fun u f hLu => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hest u f hLu
  refine ⟨v, hv, hnorm.trans ?_⟩
  have hnn : 0 ≤ ‖f‖ + ‖u‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Corollary 4.2: global elliptic regularity on the spectral Barron scale,
with a strictly positive constant `C > 0`. -/
theorem corollary_4_2 {m ρ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a)
    (hinv : HasUniformInverse m ha.nonneg a)
    (N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (hlower : (N : ℝ) - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u : SpectralBarron (s + m - N) (EuclideanSpace ℝ (Fin d)),
      ∀ f : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        classicalQuantizationDistributionCLM ha.1 u.toDistribution = f.toDistribution →
          ∃ v : SpectralBarron (s + m) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧
              ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨C, hC, hest⟩ := exists_spectralBarron_ellipticEstimate ha hinv N hN s hlower hupper
  refine ⟨C + 1, by linarith, fun u f hLu => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hest u f hLu
  refine ⟨v, hv, hnorm.trans ?_⟩
  have hnn : 0 ≤ ‖f‖ + ‖u‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Corollary 4.3 (Fourier–Radon form), stated directly for the differential
operator `L = ∑_{|α| ≤ 2} a_α D^α` with a strictly positive constant `C > 0`. -/
theorem corollary_4_3_fourierRadon
    (ρ : ℝ) (hρ : 3 / 2 ≤ ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous (by linarith) u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C)
    (hinv : HasUniformInverse 2 (by linarith : (0 : ℝ) ≤ ρ)
      (fun x ξ => ∑ α ∈ boundedDegreeMultiindices d 2, c α x * monomial α ξ))
    (s : ℝ) (hlower : 2 - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u f : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        (∑ α ∈ boundedDegreeMultiindices d 2,
          (TemperedDistribution.smulLeftCLM ℂ (c α)).comp (multiindexDerivCLM α))
            u.toDistribution = f.toDistribution →
          ∃ v : FourierRadon (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  have ha := coefficientPolynomial_mem_fourierRadonSymbol ρ (by linarith) 2 c
    hFR hsmooth hbound
  have hL_eq : classicalQuantizationDistributionCLM ha.1 =
      ∑ α ∈ boundedDegreeMultiindices d 2,
        (TemperedDistribution.smulLeftCLM ℂ (c α)).comp (multiindexDerivCLM α) :=
    classicalQuantizationDistributionCLM_coefficientPolynomial 2 c hsmooth hbound ha.1
  obtain ⟨C, hC, hest⟩ := exists_secondOrder_ellipticEstimate ρ hρ c hFR hsmooth hbound
    hinv s hlower hupper
  refine ⟨C + 1, by linarith, fun u f hLu => ?_⟩
  rw [← hL_eq] at hLu
  obtain ⟨v, hv, hnorm⟩ := hest u f hLu
  refine ⟨v, hv, hnorm.trans ?_⟩
  have hnn : 0 ≤ ‖f‖ + ‖u‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- Corollary 4.3 (spectral Barron form), stated directly for `L = ∑_{|α| ≤ 2} a_α D^α`
with a strictly positive constant `C > 0`. -/
theorem corollary_4_3_spectralBarron
    (ρ : ℝ) (hρ : 3 / 2 ≤ ρ)
    (c : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hFR : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∃ u : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
        ∀ x, FourierRadon.toBoundedContinuous (by linarith) u x = c α x)
    (hsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 → ContDiff ℝ ∞ (c α))
    (hbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖multiindexPartial γ (c α) x‖ ≤ C)
    (hinv : HasUniformInverse 2 (by linarith : (0 : ℝ) ≤ ρ)
      (fun x ξ => ∑ α ∈ boundedDegreeMultiindices d 2, c α x * monomial α ξ))
    (s : ℝ) (hlower : 2 - ρ ≤ s) (hupper : s ≤ ρ - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u f : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        (∑ α ∈ boundedDegreeMultiindices d 2,
          (TemperedDistribution.smulLeftCLM ℂ (c α)).comp (multiindexDerivCLM α))
            u.toDistribution = f.toDistribution →
          ∃ v : SpectralBarron (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖f‖ + ‖u‖) := by
  obtain ⟨C, hC, hest⟩ := corollary_4_3_fourierRadon ρ hρ c hFR hsmooth hbound hinv s hlower hupper
  refine ⟨C, hC, fun u f hLu => ?_⟩
  obtain ⟨v, hv, hnorm⟩ := hest u.1 f.1 hLu
  exact ⟨⟨v, SpectralBarron.hasFourierDensity_of_toDistribution_eq u v hv.symm⟩, hv, hnorm⟩

/-- Lemma 4.4: higher-order inverse closure in `A_k = ℂ + B^k(ℝ^d)`. -/
theorem lemma_4_4 {k : ℕ} (a : UnitizedSpectral k d) (b₀ : UnitizedSpectral 0 d)
    (hinv : product (Nat.cast_nonneg 0)
        (inclusion (Nat.cast_le.mpr (Nat.zero_le k)) a.toFourierRadon) b₀.toFourierRadon =
      FourierRadon.constant ((0 : ℕ) : ℝ) 1) :
    ∃ b : UnitizedSpectral k d,
      product (Nat.cast_nonneg k) a.toFourierRadon b.toFourierRadon = constant (k : ℝ) 1 ∧
      inclusion (Nat.cast_le.mpr (Nat.zero_le k)) b.toFourierRadon = b₀.toFourierRadon :=
  UnitizedSpectral.exists_inverse_of_zero_inverse a b₀ hinv

/-- Direct-sum uniqueness for `A_k = ℂ + B^k(ℝ^d)` in positive dimension `d ≥ 1`
(per `Q-DIM` in `docs/ERRATA-AND-DEVIATIONS.md`). -/
theorem lemma_4_4_directSum_unique {k : ℕ} (hd : 0 < d) :
    Function.Injective (UnitizedSpectral.toFourierRadon (k := k) (d := d)) :=
  UnitizedSpectral.toFourierRadon_injective hd

/-- Corollary 4.5 / Corollary 1.3 (Fourier–Radon form). -/
theorem corollary_1_3_and_4_5_fourierRadon
    (k : ℕ) (hk : 2 ≤ k)
    (c : (Fin d → ℕ) → ℂ)
    (f : (Fin d → ℕ) → SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha_eq : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ x, a α x = c α + toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x)
    (hfsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ContDiff ℝ ∞ (fun x => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x))
    (hfbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖multiindexPartial γ
          (fun z => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 z) x‖ ≤ C)
    (hellip : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (x ξ : EuclideanSpace ℝ (Fin d)), C₀ ≤ ‖ξ‖ →
        c₀ * ‖ξ‖ ^ 2 ≤ ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖)
    (s : ℝ) (hlower : 2 - (k : ℝ) ≤ s) (hupper : s ≤ (k : ℝ) - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u g : FourierRadon s (EuclideanSpace ℝ (Fin d)),
        (∑ α ∈ boundedDegreeMultiindices d 2,
          (TemperedDistribution.smulLeftCLM ℂ (a α)).comp (multiindexDerivCLM α))
            u.toDistribution = g.toDistribution →
          ∃ v : FourierRadon (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖g‖ + ‖u‖) :=
  corollary_4_5_fourierRadon k hk c f a ha_eq hfsmooth hfbound hellip s hlower hupper

/-- Corollary 4.5 / Corollary 1.3 (spectral Barron form). -/
theorem corollary_1_3_and_4_5_spectralBarron
    (k : ℕ) (hk : 2 ≤ k)
    (c : (Fin d → ℕ) → ℂ)
    (f : (Fin d → ℕ) → SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha_eq : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ x, a α x = c α + toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x)
    (hfsmooth : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ContDiff ℝ ∞ (fun x => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 x))
    (hfbound : ∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
      ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x, ‖multiindexPartial γ
          (fun z => toBoundedContinuous (Nat.cast_nonneg k) (f α).1 z) x‖ ≤ C)
    (hellip : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (x ξ : EuclideanSpace ℝ (Fin d)), C₀ ≤ ‖ξ‖ →
        c₀ * ‖ξ‖ ^ 2 ≤ ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖)
    (s : ℝ) (hlower : 2 - (k : ℝ) ≤ s) (hupper : s ≤ (k : ℝ) - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ u g : SpectralBarron s (EuclideanSpace ℝ (Fin d)),
        (∑ α ∈ boundedDegreeMultiindices d 2,
          (TemperedDistribution.smulLeftCLM ℂ (a α)).comp (multiindexDerivCLM α))
            u.toDistribution = g.toDistribution →
          ∃ v : SpectralBarron (s + 2) (EuclideanSpace ℝ (Fin d)),
            v.toDistribution = u.toDistribution ∧ ‖v‖ ≤ C * (‖g‖ + ‖u‖) :=
  corollary_4_5_spectralBarron k hk c f a ha_eq hfsmooth hfbound hellip s hlower hupper

/-- Remark 1.4 (under author ruling `Q-REAL`, weak-gradient `SobolevH1 Ω` form):
for any bounded open domain `Ω ⊂ ℝ^d` (with no regularity assumption on `∂Ω`), there
is a constant `C_{Ω,d} > 0` depending ONLY on `Ω` and `d` (uniform across all elliptic
operators `L`), such that for any uniformly elliptic second-order operator
`L = ∑_{|α| ≤ 2} a_α D^α` as in Corollary 1.3 there is `C_L > 0` such that every
real-valued solution `u ∈ B⁰(ℝ^d)` of `L u = f` (`f ∈ B⁰`) lies in `B²(ℝ^d)` with
`‖u‖_{B²} ≤ C_L (‖f‖_{B⁰} + ‖u‖_{B⁰})`, belongs to the weak-gradient Sobolev space
`Approximation.SobolevH1 Ω` (with `HasWeakGradientOn Ω`), and admits for every `n ≥ 1`
an `n`-neuron real shallow ReLU network `u_n ∈ Approximation.SobolevH1 Ω` (also verified
by linewise integration by parts to satisfy `HasWeakGradientOn Ω`) satisfying the genuine
weak-gradient `H¹(Ω)` norm bound `‖uH1 - uNetH1‖ ≤ C_{Ω,d} n^{-1/2} ‖u‖_{B²}`. -/
theorem remark_1_4
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ CΩ : ℝ, 0 < CΩ ∧
      ∀ (k : ℕ), 2 ≤ k →
      ∀ (c : (Fin d → ℕ) → ℂ)
        (fcoeff : (Fin d → ℕ) → SpectralBarron (k : ℝ) (EuclideanSpace ℝ (Fin d)))
        (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
          ∀ x, a α x = c α + toBoundedContinuous (Nat.cast_nonneg k) (fcoeff α).1 x) →
        (∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
          ContDiff ℝ ∞ (fun x => toBoundedContinuous (Nat.cast_nonneg k) (fcoeff α).1 x)) →
        (∀ α : Fin d → ℕ, multiindexOrder α ≤ 2 →
          ∀ γ : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ x, ‖multiindexPartial γ
              (fun z => toBoundedContinuous (Nat.cast_nonneg k) (fcoeff α).1 z) x‖ ≤ C) →
        (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
          ∀ (x ξ : EuclideanSpace ℝ (Fin d)), C₀ ≤ ‖ξ‖ →
            c₀ * ‖ξ‖ ^ 2 ≤ ‖∑ α ∈ principalMultiindices d, a α x * monomial α ξ‖) →
        ∃ CL : ℝ, 0 < CL ∧
          ∀ (u f : SpectralBarron 0 (EuclideanSpace ℝ (Fin d))),
            (∀ x, (toBoundedContinuous (le_refl 0) u.1 x).im = 0) →
            (∑ α ∈ boundedDegreeMultiindices d 2,
              (TemperedDistribution.smulLeftCLM ℂ (a α)).comp (multiindexDerivCLM α))
                u.toDistribution = f.toDistribution →
            ∃ (v : SpectralBarron (2 : ℝ) (EuclideanSpace ℝ (Fin d))),
              v.toDistribution = u.toDistribution ∧
              (∀ x, toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) v.1 x =
                ((toBoundedContinuous (le_refl 0) u.1 x).re : ℂ)) ∧
              ‖v‖ ≤ CL * (‖f‖ + ‖u‖) ∧
              ∀ (n : ℕ), 1 ≤ n →
                ∃ (uGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                  (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
                  (uH1 uNetH1 : Approximation.SobolevH1 Ω),
                  (∀ x, HasFDerivAt (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re)
                    (innerSL ℝ (uGrad x)) x) ∧
                  Approximation.HasWeakGradientOn Ω
                    (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) uGrad ∧
                  (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
                    HasFDerivAt (Approximation.shallowReLUNetwork n β w b)
                      (innerSL ℝ (Approximation.shallowReLUNetworkGrad n β w b x)) x) ∧
                  Approximation.HasWeakGradientOn Ω
                    (Approximation.shallowReLUNetwork n β w b)
                    (Approximation.shallowReLUNetworkGrad n β w b) ∧
                  (uH1.valFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    fun y => (toBoundedContinuous (le_refl 0) u.1 y).re) ∧
                  (uH1.gradFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    uGrad) ∧
                  (uNetH1.valFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    Approximation.shallowReLUNetwork n β w b) ∧
                  (uNetH1.gradFn =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω]
                    Approximation.shallowReLUNetworkGrad n β w b) ∧
                  ‖uH1 - uNetH1‖ =
                    Real.sqrt
                      ((∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                          ((toBoundedContinuous (le_refl 0) u.1 x).re -
                            Approximation.shallowReLUNetwork n β w b x) ^ 2
                        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
                       (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                          ‖uGrad x - Approximation.shallowReLUNetworkGrad n β w b x‖ ^ 2
                        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))) ∧
                  ‖uH1 - uNetH1‖ ≤ CΩ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖v‖ :=
  Approximation.remark_1_4_elliptic_relu_sobolevH1 Ω hΩ

end Barron.Source

end
