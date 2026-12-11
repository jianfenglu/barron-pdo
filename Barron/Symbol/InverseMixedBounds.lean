module

public import Barron.Symbol.InverseMixedCalculus
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

/-!
# Full classical estimates for the cutoff reciprocal

The all-frequency base is derived from the actual Fourier–Radon inverse
norm estimates. Induction on spatial order then proves every classical
mixed derivative bound. The given symbol supplies all input estimates;
no inverse derivative or cutoff derivative bound is assumed.
-/

@[expose] public noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Barron.Symbol

open Differential FourierRadon FourierRadon.InverseMechanism

variable {d : ℕ} [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] {ρ : ℝ}

/-- The actual normalized inverse hypothesis produces every classical mixed
estimate. The frequency estimates are first derived in the Fourier–Radon norm;
an induction on the spatial order uses the given classical symbol derivatives.
No estimate on any spatial derivative of the inverse is a premise. -/
theorem exists_mixedPartial_reciprocal_bound_on
    (hρ : 0 ≤ ρ) (S : Set (EuclideanSpace ℝ (Fin d)))
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hp : IsClassicalSymbol 0 p) (hP : ContDiff ℝ ∞ P)
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (hunit : ∀ ξ ∈ S, HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ ∈ S, ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hbound : ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S,
      ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ)
    (α β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
      ‖mixedPartial α β (fun y η => (p y η)⁻¹) x ξ‖ ≤
        C * weight (-(multiindexOrder β : ℝ)) ξ := by
  let U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {z | p z.1 z.2 ≠ 0}
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ξ => (p x ξ)⁻¹
  have hU : IsOpen U := isOpen_ne_fun hp.1.continuous continuous_const
  have hSU (x ξ) (hξ : ξ ∈ S) : (x, ξ) ∈ U := by
    intro hz
    have h := toBoundedContinuous_mul_algebraInverse hρ (hunit ξ hξ) x
    rw [hrep, hz, zero_mul] at h
    exact zero_ne_one h
  have hq : ContDiffOn ℝ ∞ (Function.uncurry q) U :=
    hp.1.contDiffOn.inv (fun _ hz => hz)
  have hqfrequency (η : Fin d → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
      ‖multiindexPartial η (q x) ξ‖ ≤
        C * weight (-(multiindexOrder η : ℝ)) ξ :=
    exists_multiindex_reciprocal_bound_on hρ S hP hrep hunit M hM hbound η
  have hmain : ∀ k : ℕ, ∀ γ : Fin d → ℕ, multiindexOrder γ = k →
      ∀ η : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
        ‖mixedPartial γ η q x ξ‖ ≤ C * weight (-(multiindexOrder η : ℝ)) ξ := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro γ hγ η
      by_cases hγzero : γ = 0
      · subst γ
        simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero] using hqfrequency η
      · obtain ⟨δ, j, hsplit, horder⟩ := exists_multiindex_predecessor γ hγzero
        let pj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
          fun x ξ => (-1 : ℂ) * multiindexPartial (Pi.single j 1) (fun y => p y ξ) x
        have hpj : IsClassicalSymbol 0 pj :=
          (hp.multiindexPartial_spatial (Pi.single j 1)).smul (-1)
        let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
          fun x ξ => pj x ξ * q x ξ
        let r : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
          fun x ξ => q x ξ * v x ξ
        have hv : ContDiffOn ℝ ∞ (Function.uncurry v) U := hpj.1.contDiffOn.mul hq
        have hqlower (γ' η' : Fin d → ℕ)
            (hγ' : multiindexOrder γ' ≤ multiindexOrder δ) :
            ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
              ‖mixedPartial γ' η' q x ξ‖ ≤
                C * weight (-(multiindexOrder η' : ℝ)) ξ :=
          ih (multiindexOrder γ') (by omega) γ' rfl η'
        have hvbound (γ' η' : Fin d → ℕ)
            (hγ' : multiindexOrder γ' ≤ multiindexOrder δ) :
            ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
              ‖mixedPartial γ' η' v x ξ‖ ≤
                C * weight (-(multiindexOrder η' : ℝ)) ξ := by
          have h := exists_mixedPartial_mul_bound_on hU hSU hpj.1.contDiffOn hq 0 0 γ' η'
            (fun γ'' η'' _ _ => by
              obtain ⟨C, hC, hCbound⟩ := hpj.2 γ'' η''
              exact ⟨C, hC, fun x ξ _ => hCbound x ξ⟩)
            (fun γ'' η'' hγ'' _ => by
              simpa only [zero_sub] using hqlower γ'' η'' (hγ''.trans hγ'))
          simpa only [zero_add, zero_sub] using h
        obtain ⟨C, hC, hCr⟩ := exists_mixedPartial_mul_bound_on hU hSU hq hv 0 0 δ η
          (fun γ' η' hγ' _ => by
            simpa only [zero_sub] using hqlower γ' η' hγ')
          (fun γ' η' hγ' _ => by
            simpa only [zero_sub] using hvbound γ' η' hγ')
        refine ⟨C, hC, fun x ξ hξ => ?_⟩
        have hcoord : Function.uncurry
            (fun y ζ => multiindexPartial (Pi.single j 1) (fun t => q t ζ) y)
              =ᶠ[𝓝 (x, ξ)] Function.uncurry r := by
          filter_upwards [hU.mem_nhds (hSU x ξ hξ)] with z hz
          exact multiindexPartial_reciprocal_spatial_first hp.1 j z.1 z.2 hz
        have hderiv : mixedPartial γ η q x ξ = mixedPartial δ η r x ξ := by
          rw [hsplit, ← mixedPartial_spatial_on hU hq (hSU x ξ hξ) (Pi.single j 1) δ η]
          exact mixedPartial_eq_of_eventuallyEq hcoord δ η
        rw [hderiv]
        simpa only [zero_add, zero_sub] using hCr x ξ hξ
  exact hmain (multiindexOrder α) α rfl β

omit [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
  [BorelSpace (EuclideanSpace ℝ (Fin d))] in
/-- A smooth frequency cutoff equal to one at infinity is an actual classical
order-zero symbol. Positive spatial derivatives vanish; all frequency
derivatives have their exact negative order. -/
theorem isClassicalSymbol_frequencyCutoff
    {χ : EuclideanSpace ℝ (Fin d) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (T : ℝ) (hone : ∀ ξ, T ≤ ‖ξ‖ → χ ξ = 1) :
    IsClassicalSymbol 0 (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => χ ξ) := by
  refine ⟨hχ.comp contDiff_snd, fun α β => ?_⟩
  by_cases hα : α = 0
  · subst α
    obtain ⟨C, hC, hCbound⟩ := exists_cutoff_multiindex_bound hχ T hone β
    refine ⟨C, hC, fun x ξ => ?_⟩
    simpa only [mixedPartial, Pi.zero_def, multiindexPartial_zero, zero_sub] using hCbound ξ
  · refine ⟨0, le_rfl, fun x ξ => ?_⟩
    simp only [mixedPartial, multiindexPartial_const_of_ne α hα,
      Pi.zero_apply, norm_zero, zero_mul, le_refl]

/-- Every mixed derivative of the source's literal cutoff reciprocal has
exact order minus the frequency multiindex. The zero region is handled by its
actual neighborhood germ, including every boundary frequency. -/
theorem exists_inverseCutoffSymbol_mixed_bound
    (hρ : 0 ≤ ρ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hp : IsClassicalSymbol 0 p) (hP : ContDiff ℝ ∞ P)
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ, R ≤ ‖ξ‖ → ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hbound : ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ)
    (α β : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedPartial α β (inverseCutoffSymbol R χ p) x ξ‖ ≤
        C * weight (-(multiindexOrder β : ℝ)) ξ := by
  let U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {z | p z.1 z.2 ≠ 0}
  let S : Set (EuclideanSpace ℝ (Fin d)) := {ξ | R ≤ ‖ξ‖}
  let q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ξ => (p x ξ)⁻¹
  have hU : IsOpen U := isOpen_ne_fun hp.1.continuous continuous_const
  have hSU (x ξ) (hξ : ξ ∈ S) : (x, ξ) ∈ U := by
    intro hz
    have h := toBoundedContinuous_mul_algebraInverse hρ (hunit ξ hξ) x
    rw [hrep, hz, zero_mul] at h
    exact zero_ne_one h
  have hq : ContDiffOn ℝ ∞ (Function.uncurry q) U :=
    hp.1.contDiffOn.inv (fun _ hz => hz)
  have hχc := isClassicalSymbol_frequencyCutoff hχ (R + 2 * ε) hone
  have hqbound (γ η : Fin d → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ, ξ ∈ S →
      ‖mixedPartial γ η q x ξ‖ ≤ C * weight (-(multiindexOrder η : ℝ)) ξ :=
    exists_mixedPartial_reciprocal_bound_on hρ S hp hP hrep hunit M hM
      (fun γ => by
        obtain ⟨C, hC, hCbound⟩ := hbound γ
        exact ⟨C, hC, fun ξ _ => hCbound ξ⟩) γ η
  obtain ⟨C, hC, hCbound⟩ := exists_mixedPartial_mul_bound_on hU hSU
    hχc.1.contDiffOn hq 0 0 α β
    (fun γ η _ _ => by
      obtain ⟨D, hD, hDbound⟩ := hχc.2 γ η
      exact ⟨D, hD, fun x ξ _ => hDbound x ξ⟩)
    (fun γ η _ _ => by simpa only [zero_sub] using hqbound γ η)
  refine ⟨C, hC, fun x ξ => ?_⟩
  rw [inverseCutoffSymbol_eq_mul p R ε hε hzero]
  by_cases hξ : R ≤ ‖ξ‖
  · simpa only [zero_add, zero_sub] using hCbound x ξ hξ
  · have hsmall : ‖ξ‖ < R + ε := by linarith
    have hnear : Function.uncurry (fun y η => χ η * (p y η)⁻¹) =ᶠ[𝓝 (x, ξ)]
        Function.uncurry (fun (_ _ : EuclideanSpace ℝ (Fin d)) => (0 : ℂ)) := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hsmall] with z hz
      change χ z.2 * (p z.1 z.2)⁻¹ = 0
      rw [hzero z.2 hz.le, zero_mul]
    rw [mixedPartial_eq_of_eventuallyEq hnear α β, mixedPartial_zero_function, norm_zero]
    exact mul_nonneg hC (weight_nonneg _ _)

/-- The literal cutoff reciprocal satisfies the full classical order-zero
condition, with joint smoothness and all mixed derivative estimates proved. -/
theorem isClassicalSymbol_inverseCutoffSymbol
    (hρ : 0 ≤ ρ)
    {χ : EuclideanSpace ℝ (Fin d) → ℂ}
    {P : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hp : IsClassicalSymbol 0 p) (hP : ContDiff ℝ ∞ P)
    (hrep : ∀ x ξ, toBoundedContinuous hρ (P ξ) x = p x ξ)
    (R ε : ℝ) (hε : 0 < ε)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hunit : ∀ ξ, R ≤ ‖ξ‖ → HasProductInverse hρ (P ξ))
    (M : ℝ) (hM : ∀ ξ, R ≤ ‖ξ‖ → ‖algebraInverse hρ (P ξ)‖ ≤ M)
    (hbound : ∀ β : Fin d → ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ,
      ‖multiindexPartial β P ξ‖ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ) :
    IsClassicalSymbol 0 (inverseCutoffSymbol R χ p) := by
  refine ⟨contDiff_inverseCutoffSymbol hρ hχ hp.1 hrep R ε hε hzero hunit,
    fun α β => ?_⟩
  simpa only [zero_sub] using exists_inverseCutoffSymbol_mixed_bound hρ hχ hp hP hrep
    R ε hε hzero hone hunit M hM hbound α β

end Barron.Symbol

end
