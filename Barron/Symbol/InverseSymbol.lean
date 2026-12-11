module

public import Barron.Symbol.InverseCutoffBounds
import Mathlib.Tactic.Linarith

/-!
# The literal zero-extended reciprocal symbol

The source cutoff symbol is defined by its printed zero extension. The
actual Fourier–Radon cutoff family represents it, and both joint scalar
smoothness and every Fourier–Radon frequency estimate are proved from the
given symbol and uniform inverse bound. Classical mixed derivative estimates
are a separate remaining requirement for full symbol membership.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Symbol

open Differential FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} {E : Type*}

/-- The literal reciprocal cutoff for `‖ξ‖ ≥ R`, extended by zero inside. -/
def inverseCutoffSymbol (R : ℝ) (χ : EuclideanSpace ℝ (Fin d) → ℂ)
    (p : E → EuclideanSpace ℝ (Fin d) → ℂ)
    (x : E) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if R ≤ ‖ξ‖ then χ ξ * (p x ξ)⁻¹ else 0

/-- The cutoff's zero region makes its product with the total scalar
reciprocal exactly the source zero extension, at every point. -/
theorem inverseCutoffSymbol_eq_mul
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    (p : E → EuclideanSpace ℝ (Fin d) → ℂ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0) :
    inverseCutoffSymbol R χ p = fun x ξ => χ ξ * (p x ξ)⁻¹ := by
  funext x ξ
  unfold inverseCutoffSymbol
  split_ifs with hξ
  · rfl
  · rw [hzero ξ (by linarith), zero_mul]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ρ : ℝ}

/-- Genuine joint smoothness of the scalar zero extension follows from
the source smooth symbol, actual inverse and cutoff gap. -/
theorem contDiff_inverseCutoffSymbol (hρ : 0 ≤ ρ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ E}
    {p : E → EuclideanSpace ℝ (Fin d) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ (Function.uncurry p))
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ (P ξ)) :
    ContDiff ℝ ∞ (Function.uncurry (inverseCutoffSymbol R χ p)) := by
  rw [inverseCutoffSymbol_eq_mul p R ε hε hzero]
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hξ : R ≤ ‖z.2‖
  · have hne : p z.1 z.2 ≠ 0 := by
      intro hz
      have h := toBoundedContinuous_mul_algebraInverse hρ (hunit z.2 hξ) z.1
      rw [hrep, hz, zero_mul] at h
      exact zero_ne_one h
    exact (hχ.contDiffAt.comp z contDiffAt_snd).mul (hp.contDiffAt.inv hne)
  · have hsmall : ‖z.2‖ < R + ε := by linarith
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hsmall] with y hy
    change χ y.2 * (p y.1 y.2)⁻¹ = 0
    rw [hzero y.2 hy.le, zero_mul]

end Barron.Symbol

end
