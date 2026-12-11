module

public import Barron.Symbol.InverseRadialCutoff
public import Barron.Symbol.InverseEllipticity

/-!
# Exact Definition 2.11 and Lemma 2.12 candidates

Pinned source: Barron_PDO.pdf, pages 8–9. These are candidates for explicit
author statement review, not frozen declarations or new source seals.
Every proof consumes existing checked inverse production theorems.
-/

@[expose] public noncomputable section

open scoped ContDiff

namespace Barron.Symbol

open FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} {m ρ : ℝ}
  [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))]

/-- Definition 2.11, equation (2.10): the original scalar ellipticity
inequality, with one strictly positive constant and radius. -/
def IsGloballyElliptic
    (m : ℝ) (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧
    ∀ x ξ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖a x ξ‖

/-- Definition 2.11, equation (2.11), at a radius for which it holds.
The inverse witness satisfies precisely the two actual product identities
and the uniform original Fourier–Radon norm bound. No derivative estimate
or smoothness of the inverse appears as a field. -/
def HasUniformInverseAt (m : ℝ) (hρ : 0 ≤ ρ) (R : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  0 < R ∧
    ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      (∀ x ξ, toBoundedContinuous hρ (A ξ) x = a x ξ) ∧
      ∃ M : ℝ, ∀ ξ, R ≤ ‖ξ‖ →
        ∃ Q : FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
          product hρ ((weight (-m) ξ : ℂ) • A ξ) Q = constant ρ 1 ∧
          product hρ Q ((weight (-m) ξ : ℂ) • A ξ) = constant ρ 1 ∧
          ‖Q‖ ≤ M

/-- Definition 2.11: some strictly positive radius satisfies the uniform
inverse condition. All positivity and uniformity are in the preceding
literal definition. -/
def HasUniformInverse (m : ℝ) (hρ : 0 ≤ ρ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ R : ℝ, HasUniformInverseAt m hρ R a

/-- The assertion immediately after Definition 2.11: the uniform inverse
condition implies global ellipticity in the original scalar sense. -/
theorem HasUniformInverse.isGloballyElliptic
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hρ : 0 ≤ ρ) (h : HasUniformInverse m hρ a) :
    IsGloballyElliptic m a := by
  obtain ⟨R, hR, A, hrep, M, hinv⟩ := h
  have hunit (ξ : EuclideanSpace ℝ (Fin d)) (hξ : R ≤ ‖ξ‖) :
      HasProductInverse hρ ((weight (-m) ξ : ℂ) • A ξ) := by
    obtain ⟨Q, hPQ, hQP, _⟩ := hinv ξ hξ
    exact ⟨Q, hPQ, hQP⟩
  have hbound (ξ : EuclideanSpace ℝ (Fin d)) (hξ : R ≤ ‖ξ‖) :
      ‖algebraInverse hρ ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M := by
    obtain ⟨Q, hPQ, hQP, hQ⟩ := hinv ξ hξ
    rw [algebraInverse_eq hρ hPQ hQP]
    exact hQ
  obtain ⟨c, hc, hcell⟩ :=
    exists_ellipticity_constant_of_uniform_inverse hρ A hrep R hunit M hbound
  exact ⟨c, hc, R, hR, hcell⟩

/-- Lemma 2.12: every chosen smooth radial cutoff with the two printed
radii gives the literal normalized reciprocal outside R and zero inside.
The conclusion is the full classical and norm-smooth Fourier–Radon symbol
predicate, including every mixed derivative estimate. -/
theorem inverseCutoff_mem_fourierRadonSymbol
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hρ : 0 ≤ ρ)
    (R : ℝ) (hinv : HasUniformInverseAt m hρ R a)
    (ε : ℝ) (hε : 0 < ε)
    (χ : EuclideanSpace ℝ (Fin d) → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (_hradial : ∀ ξ η, ‖ξ‖ = ‖η‖ → χ ξ = χ η)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1) :
    IsFourierRadonSymbol 0 ρ
      (fun x ξ => if R ≤ ‖ξ‖ then
        χ ξ * ((weight (-m) ξ : ℂ) * a x ξ)⁻¹ else 0) := by
  obtain ⟨_, A, hrep, M, hinverse⟩ := hinv
  have hunit (ξ : EuclideanSpace ℝ (Fin d)) (hξ : R ≤ ‖ξ‖) :
      HasProductInverse hρ ((weight (-m) ξ : ℂ) • A ξ) := by
    obtain ⟨Q, hPQ, hQP, _⟩ := hinverse ξ hξ
    exact ⟨Q, hPQ, hQP⟩
  have hbound (ξ : EuclideanSpace ℝ (Fin d)) (hξ : R ≤ ‖ξ‖) :
      ‖algebraInverse hρ ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M := by
    obtain ⟨Q, hPQ, hQP, hQ⟩ := hinverse ξ hξ
    rw [algebraInverse_eq hρ hPQ hQP]
    exact hQ
  exact ha.inverseCutoff hρ A hrep hχ R ε hε hzero hone hunit M hbound

/-- The cutoff choice in Lemma 2.12 is actually available. Its full zero
extension conclusion is proved for an explicitly constructed radial cutoff. -/
theorem exists_radial_inverseCutoff
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hρ : 0 ≤ ρ)
    (R : ℝ) (hinv : HasUniformInverseAt m hρ R a)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℂ,
      ContDiff ℝ ∞ χ ∧
      (∀ ξ η, ‖ξ‖ = ‖η‖ → χ ξ = χ η) ∧
      (∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0) ∧
      (∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1) ∧
      IsFourierRadonSymbol 0 ρ
        (fun x ξ => if R ≤ ‖ξ‖ then
          χ ξ * ((weight (-m) ξ : ℂ) * a x ξ)⁻¹ else 0) := by
  refine ⟨radialInverseCutoff R ε, contDiff_radialInverseCutoff R ε,
    radialInverseCutoff_radial R ε,
    radialInverseCutoff_zero hinv.1.le hε,
    radialInverseCutoff_one hinv.1.le hε, ?_⟩
  exact inverseCutoff_mem_fourierRadonSymbol ha hρ R hinv ε hε
    (radialInverseCutoff R ε) (contDiff_radialInverseCutoff R ε)
    (radialInverseCutoff_radial R ε)
    (radialInverseCutoff_zero hinv.1.le hε) (radialInverseCutoff_one hinv.1.le hε)

end Barron.Symbol

end
