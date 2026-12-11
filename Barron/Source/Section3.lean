module

public import Barron.Frozen.Operator.RadonMapping
public import Barron.Operator.ClassicalRemainderRadon
public import Barron.Parametrix.BesselFinite
public import Barron.Symbol.UniformInverse

/-!
# Source statements of Section 3 and Theorem 1.1

Exact assemblies, from the checked producers, of

* Theorem 1.1 (the mapping estimate for `a ∈ S^m_{R̂,ρ}`, with a constant
  depending only on `d` and `r`);
* Remark 3.3 (the distributional operator depends only on the symbol, not
  on the orders used to describe it, and all Fourier–Radon restrictions are
  restrictions of that single operator);
* the characterization of the composition symbol `a # b` as the unique
  classical symbol of `Op(a) Op(b)`, and Theorem 3.5;
* Proposition 3.6 and Theorem 3.7 for the literal cutoff inverse of
  Lemma 2.12.

These are ordinary checked theorems. They are candidates for the source
statement review; they are not frozen anchors or source seals.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped SchwartzMap ContDiff BoundedContinuousFunction

namespace Barron.Operator

open Fourier Symbol FourierRadon FourierRadon.InverseMechanism Differential

variable {d : ℕ}

/-! ### Remark 3.3 -/

/-- The bilinear transpose depends only on the symbol function. -/
theorem classicalTransposeSchwartzCLM_congr {m₁ m₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h₁ : IsClassicalSymbol m₁ a) (h₂ : IsClassicalSymbol m₂ a) :
    classicalTransposeSchwartzCLM h₁ = classicalTransposeSchwartzCLM h₂ := by
  ext φ x
  rfl

/-- Remark 3.3, first assertion: `Op(a)` on all tempered distributions
depends only on `a`, not on the classical order used to describe it. -/
theorem classicalQuantizationDistributionCLM_congr {m₁ m₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (h₁ : IsClassicalSymbol m₁ a) (h₂ : IsClassicalSymbol m₂ a) :
    classicalQuantizationDistributionCLM h₁ = classicalQuantizationDistributionCLM h₂ := by
  ext T φ
  rw [classicalQuantizationDistributionCLM_apply, classicalQuantizationDistributionCLM_apply,
    classicalTransposeSchwartzCLM_congr h₁ h₂]

/-- Classical symbols are determined by their distributional operators:
plane-wave testing (3.4) recovers every value of the symbol. -/
theorem classicalSymbol_eq_of_quantization_eq {m₁ m₂ : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m₁ a) (hb : IsClassicalSymbol m₂ b)
    (h : classicalQuantizationDistributionCLM ha = classicalQuantizationDistributionCLM hb) :
    a = b := by
  funext x η
  have hη := congrArg (fun T => T (planeWaveDistribution η)) h
  simp only [classicalQuantizationDistributionCLM_planeWave] at hη
  have hf := congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵇ ℂ => f x)
    (Barron.BoundedContinuousFunction.toTemperedDistribution_injective volume hη)
  simp only [classicalPlaneWaveOutput_apply] at hf
  have hp : Fourier.planeWave η x ≠ 0 := by
    unfold Fourier.planeWave
    exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hp hf

/-- Remark 3.3, second assertion: for `a ∈ S^m_{R̂,ρ}`, any two bounded
Fourier–Radon restrictions of `Op(a)`, at any admissible orders, act by the
same distributional operator; in particular they agree on common inputs. -/
theorem fourierRadon_restrictions_agree {m ρ r₁ r₂ : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a)
    (Q₁ : FourierRadon (r₁ + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon r₁ (EuclideanSpace ℝ (Fin d)))
    (Q₂ : FourierRadon (r₂ + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
      FourierRadon r₂ (EuclideanSpace ℝ (Fin d)))
    (hQ₁ : ∀ u, (Q₁ u).toDistribution = classicalQuantizationDistributionCLM ha.1 u.toDistribution)
    (hQ₂ : ∀ u, (Q₂ u).toDistribution = classicalQuantizationDistributionCLM ha.1 u.toDistribution)
    (u₁ : FourierRadon (r₁ + m) (EuclideanSpace ℝ (Fin d)))
    (u₂ : FourierRadon (r₂ + m) (EuclideanSpace ℝ (Fin d)))
    (hu : u₁.toDistribution = u₂.toDistribution) :
    (Q₁ u₁).toDistribution = (Q₂ u₂).toDistribution := by
  rw [hQ₁, hQ₂, hu]

/-! ### Theorem 1.1 -/

/-- Theorem 1.1. For every real `r` there is one constant `C > 0`
(depending only on `d` and `r`) such that for every `a ∈ S^m_{R̂,ρ}` with
`|r| ≤ ρ`, `Op(a)` restricts to a bounded operator `R̂^{r+m} → R̂^r` with
`‖Op(a)u‖ ≤ C (sup_ξ ⟨ξ⟩^{-m} ‖a(·,ξ)‖_{R̂^ρ}) ‖u‖`. Here `A ξ` is the
element of `R̂^ρ` whose continuous representative is `a(·, ξ)`. -/
theorem fourierRadonSymbol_mapping (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m ρ : ℝ}
      {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
      (ha : IsFourierRadonSymbol m ρ a), |r| ≤ ρ →
      ∃ Q : FourierRadon (r + m) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
          FourierRadon r (EuclideanSpace ℝ (Fin d)),
        (∀ u, (Q u).toDistribution = classicalQuantizationDistributionCLM ha.1 u.toDistribution) ∧
        ∀ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
          (∀ x ξ, toBoundedContinuous ha.nonneg (A ξ) x = a x ξ) →
          ∀ u, ‖Q u‖ ≤ C * sSup (Set.range fun ξ => weight (-m) ξ * ‖A ξ‖) * ‖u‖ := by
  refine ⟨((2 * Real.pi) ^ d)⁻¹ * Real.sqrt 2 ^ |r|, by positivity, ?_⟩
  intro m ρ a ha hr
  obtain ⟨hρ, A₀, hA₀, hrep₀, hbound₀⟩ := ha.2
  have hbdd : BddAbove (Set.range fun η => weight (-m) η * ‖A₀ η‖) := by
    have h := (exists_weight_bound_iff_bddAbove m id A₀).mp
      (by simpa using hbound₀ (fun _ => 0))
    simpa using h
  obtain ⟨Q, ⟨hQ, _, hQnorm, _⟩, _⟩ :=
    classicalQuantization_fourierRadon_mapping ha.1 hρ hr A₀ hA₀.continuous hrep₀ hbdd
  refine ⟨Q, hQ, fun A hA u => ?_⟩
  have hAA : A = A₀ := fourierRadon_family_unique ha.nonneg hA hrep₀
  subst hAA
  exact hQnorm u

/-! ### The composition symbol and Theorem 3.5 -/

/-- The composition symbol is *the* symbol of the composition: the actual
regularized Kohn–Nirenberg symbol `a # b` is classical of order `m + n`,
`Op(a # b) = Op(a) Op(b)` on all of `S'`, and any classical symbol (of any
order) whose operator is `Op(a) Op(b)` equals `a # b`. -/
theorem classicalCompositionSymbol_characterization {m n : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsClassicalSymbol m a) (hb : IsClassicalSymbol n b) :
    ∃ hc : IsClassicalSymbol (m + n) (classicalCompositionSymbol m a b),
      classicalQuantizationDistributionCLM hc =
          (classicalQuantizationDistributionCLM ha).comp
            (classicalQuantizationDistributionCLM hb) ∧
        ∀ (p : ℝ) (c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
          (hc' : IsClassicalSymbol p c),
          classicalQuantizationDistributionCLM hc' =
              (classicalQuantizationDistributionCLM ha).comp
                (classicalQuantizationDistributionCLM hb) →
            c = classicalCompositionSymbol m a b := by
  refine ⟨isClassicalSymbol_classicalCompositionSymbol ha hb,
    classicalQuantizationDistributionCLM_classicalCompositionSymbol ha hb,
    fun p c hc' h => ?_⟩
  exact classicalSymbol_eq_of_quantization_eq hc'
    (isClassicalSymbol_classicalCompositionSymbol ha hb)
    (h.trans (classicalQuantizationDistributionCLM_classicalCompositionSymbol ha hb).symm)

/-- Theorem 3.5, first part. For `a ∈ S^m_{R̂,ρ}`, `b ∈ S^n_{R̂,ρ}` and
`ρ ≥ |m|`, with `M₀ = ρ - |m|`: `a # b ∈ S^{m+n}_{1,0}`, the map
`ξ ↦ (a # b)(·, ξ) ∈ R̂^{M₀}` is norm continuous with
`sup_ξ ⟨ξ⟩^{-m-n} ‖(a # b)(·, ξ)‖_{R̂^{M₀}} < ∞`, and for `|t| ≤ M₀`
the identity `Op(a) Op(b) = Op(a # b)` holds on `R̂^{t+m+n}`, where both
sides restrict to one bounded operator `R̂^{t+m+n} → R̂^t`. -/
theorem composition_fourierRadon {m n ρ : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (hρ : |m| ≤ ρ) :
    ∃ hc : IsClassicalSymbol (m + n) (classicalCompositionSymbol m a b),
      (∃ F : EuclideanSpace ℝ (Fin d) → FourierRadon (ρ - |m|) (EuclideanSpace ℝ (Fin d)),
        Continuous F ∧
        (∀ x ξ, toBoundedContinuous (sub_nonneg.mpr hρ) (F ξ) x =
          classicalCompositionSymbol m a b x ξ) ∧
        BddAbove (Set.range fun ξ => weight (-(m + n)) ξ * ‖F ξ‖)) ∧
      ∀ t : ℝ, |t| ≤ ρ - |m| →
        ∃ Q : FourierRadon (t + (m + n)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
            FourierRadon t (EuclideanSpace ℝ (Fin d)),
          ∀ u, (Q u).toDistribution = classicalQuantizationDistributionCLM ha.1
              (classicalQuantizationDistributionCLM hb.1 u.toDistribution) ∧
            (Q u).toDistribution = classicalQuantizationDistributionCLM hc u.toDistribution := by
  refine ⟨isClassicalSymbol_classicalCompositionSymbol ha.1 hb.1, ?_, fun t ht => ?_⟩
  · obtain ⟨F, hF, hrep, C, hC, hbound⟩ :=
      exists_classicalCompositionSymbol_fourierRadon_family ha hb hρ
    exact ⟨F, hF, hrep, (exists_weight_bound_iff_bddAbove (m + n) id F).mp ⟨C, hC, hbound⟩⟩
  · obtain ⟨Q, hQ⟩ := exists_continuous_classicalComposition_quantization ha hb hρ t ht
    refine ⟨Q, fun u => ⟨hQ u, ?_⟩⟩
    rw [hQ u, classicalQuantizationDistributionCLM_classicalCompositionSymbol ha.1 hb.1,
      ContinuousLinearMap.comp_apply]

/-- Theorem 3.5, second part. If moreover `N ≥ 1` and `ρ ≥ π_N(m)`, with
`M_N = ρ - π_N(m)` and `r_N = a # b - ∑_{|α|<N} (1/α!) ∂_ξ^α a D_x^α b`,
then `r_N ∈ S^{m+n-N}_{1,0}`, `ξ ↦ r_N(·, ξ) ∈ R̂^{M_N}` is norm continuous
with `sup_ξ ⟨ξ⟩^{-m-n+N} ‖r_N(·, ξ)‖_{R̂^{M_N}} < ∞`, and for `|t| ≤ M_N`,
`Op(r_N)` is bounded `R̂^{t+m+n-N} → R̂^t` (3.7). The conclusion is proved
for every `N`, including `N = 0`. -/
theorem compositionRemainder_fourierRadon {m n ρ : ℝ}
    {a b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : IsFourierRadonSymbol m ρ a) (hb : IsFourierRadonSymbol n ρ b)
    (N : ℕ) (hρ : taylorMomentExponent N m ≤ ρ) :
    ∃ hr : IsClassicalSymbol (m + n - N) (classicalCompositionRemainder N m a b),
      (∀ x ξ, classicalCompositionRemainder N m a b x ξ =
        classicalCompositionSymbol m a b x ξ - taylorSymbolPolynomial N a b x ξ) ∧
      (∃ F : EuclideanSpace ℝ (Fin d) →
          FourierRadon (ρ - taylorMomentExponent N m) (EuclideanSpace ℝ (Fin d)),
        Continuous F ∧
        (∀ x ξ, toBoundedContinuous (sub_nonneg.mpr hρ) (F ξ) x =
          classicalCompositionRemainder N m a b x ξ) ∧
        BddAbove (Set.range fun ξ => weight (-(m + n - N)) ξ * ‖F ξ‖)) ∧
      ∀ t : ℝ, |t| ≤ ρ - taylorMomentExponent N m →
        ∃ Q : FourierRadon (t + (m + n - N)) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
            FourierRadon t (EuclideanSpace ℝ (Fin d)),
          ∀ u, (Q u).toDistribution = classicalQuantizationDistributionCLM hr u.toDistribution := by
  refine ⟨isClassicalSymbol_classicalCompositionRemainder ha.1 hb.1 N, fun _ _ => rfl, ?_,
    fun t ht => ?_⟩
  · obtain ⟨F, hF, hrep, C, hC, hbound⟩ :=
      exists_classicalCompositionRemainder_fourierRadon_family ha hb N hρ
    exact ⟨F, hF, hrep, (exists_weight_bound_iff_bddAbove (m + n - N) id F).mp ⟨C, hC, hbound⟩⟩
  · obtain ⟨Q, hQ⟩ := exists_continuous_classicalCompositionRemainder_quantization
      ha hb N hρ t ht
    exact ⟨Q, fun u => (hQ u).1⟩

end Barron.Operator

namespace Barron.Parametrix

open Symbol FourierRadon FourierRadon.InverseMechanism Operator

variable {d : ℕ} {m ρ : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The literal Lemma 2.12 data supply the algebra-level inverse witnesses
used by the analytic producers. -/
theorem hasUniformInverseAt_witnesses (ha : IsFourierRadonSymbol m ρ a) {R : ℝ}
    (hinv : HasUniformInverseAt m ha.nonneg R a) :
    ∃ A : EuclideanSpace ℝ (Fin d) → FourierRadon ρ (EuclideanSpace ℝ (Fin d)),
      (∀ x ξ, toBoundedContinuous ha.nonneg (A ξ) x = a x ξ) ∧
      (∀ ξ, R ≤ ‖ξ‖ → HasProductInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ)) ∧
      ∃ M : ℝ, ∀ ξ, R ≤ ‖ξ‖ →
        ‖algebraInverse ha.nonneg ((weight (-m) ξ : ℂ) • A ξ)‖ ≤ M := by
  obtain ⟨_, A, hrep, M, hinverse⟩ := hinv
  refine ⟨A, hrep, fun ξ hξ => ?_, M, fun ξ hξ => ?_⟩
  · obtain ⟨Q, hPQ, hQP, _⟩ := hinverse ξ hξ
    exact ⟨Q, hPQ, hQP⟩
  · obtain ⟨Q, hPQ, hQP, hQ⟩ := hinverse ξ hξ
    rw [algebraInverse_eq ha.nonneg hPQ hQP]
    exact hQ

/-- Proposition 3.6. Let `a ∈ S^m_{R̂,ρ}` satisfy the uniform inverse
condition at radius `R`, let `ε > 0` and let `χ` be the smooth cutoff of
Lemma 2.12, with `b₀ = χ p⁻¹` extended by zero and `p = ⟨ξ⟩^{-m} a`.
If `ρ ≥ 1`, then for every `|t| ≤ ρ - 1`, `E_L = I - Op(b₀) Op(p)` and
`E_R = I - Op(p) Op(b₀)` restrict to bounded maps `R̂^{t-1} → R̂^t`. -/
theorem firstOrder_errors (ha : IsFourierRadonSymbol m ρ a) (R : ℝ)
    (hinv : HasUniformInverseAt m ha.nonneg R a) (ε : ℝ) (hε : 0 < ε)
    (χ : EuclideanSpace ℝ (Fin d) → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1)
    (hρ : 1 ≤ ρ) :
    ∃ hb : IsFourierRadonSymbol 0 ρ
        (fun x ξ => if R ≤ ‖ξ‖ then χ ξ * ((weight (-m) ξ : ℂ) * a x ξ)⁻¹ else 0),
      ∀ t : ℝ, |t| ≤ ρ - 1 →
        ∃ E_L E_R : FourierRadon (t - 1) (EuclideanSpace ℝ (Fin d)) →L[ℂ]
            FourierRadon t (EuclideanSpace ℝ (Fin d)),
          ∀ u, (E_L u).toDistribution = u.toDistribution -
              classicalQuantizationDistributionCLM hb.1
                (classicalQuantizationDistributionCLM ha.normalize.1 u.toDistribution) ∧
            (E_R u).toDistribution = u.toDistribution -
              classicalQuantizationDistributionCLM ha.normalize.1
                (classicalQuantizationDistributionCLM hb.1 u.toDistribution) := by
  obtain ⟨A, hrep, hunit, M, hM⟩ := hasUniformInverseAt_witnesses ha hinv
  exact exists_cutoffInverse_firstOrderDefects ha A hrep hχ R ε hε hzero hone hunit M hM hρ

/-- Theorem 3.7. With the data of Proposition 3.6, `B₀ = Op(b₀)`,
`P = Op(p)`, `E_L = I - B₀P`, `E_R = I - PB₀`, `C_N = ∑_{j<N} E_L^j B₀ = ∑_{j<N} B₀ E_R^j`,
and `B_N = Λ^{-m} C_N`: for every integer `N ≥ 1` and `N - ρ ≤ s ≤ ρ - 1`,
`C_N` is bounded on `R̂^s`, `E_L^N, E_R^N` are bounded `R̂^{s-N} → R̂^s`,
`C_N P = I - E_L^N`, `P C_N = I - E_R^N`, `v = C_N P v + E_L^N v` in `S'`,
and `B_N` is bounded `R̂^s → R̂^{s+m}` with `B_N L = I - Λ^{-m} E_L^N Λ^m`,
`L B_N = I - E_R^N`, `u = B_N L u + Λ^{-m} E_L^N Λ^m u` in `S'`, and
`Λ^{-m} E_L^N Λ^m : R̂^{s+m-N} → R̂^{s+m}`. -/
theorem finite_parametrix (ha : IsFourierRadonSymbol m ρ a) (R : ℝ)
    (hinv : HasUniformInverseAt m ha.nonneg R a) (ε : ℝ) (hε : 0 < ε)
    (χ : EuclideanSpace ℝ (Fin d) → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hzero : ∀ ξ, ‖ξ‖ ≤ R + ε → χ ξ = 0)
    (hone : ∀ ξ, R + 2 * ε ≤ ‖ξ‖ → χ ξ = 1) :
    ∃ hb : IsFourierRadonSymbol 0 ρ
        (fun x ξ => if R ≤ ‖ξ‖ then χ ξ * ((weight (-m) ξ : ℂ) * a x ξ)⁻¹ else 0),
      ∀ N : ℕ, 1 ≤ N → ∀ s : ℝ, (N : ℝ) - ρ ≤ s → s ≤ ρ - 1 →
        let B := (classicalQuantizationDistributionCLM hb.1).toLinearMap
        let P := (classicalQuantizationDistributionCLM ha.normalize.1).toLinearMap
        let L := (classicalQuantizationDistributionCLM ha.1).toLinearMap
        let J := (classicalQuantizationDistributionCLM
          (isClassicalSymbol_weight (d := d) m)).toLinearMap
        let Ji := (classicalQuantizationDistributionCLM
          (isClassicalSymbol_weight (d := d) (-m))).toLinearMap
        let C := finiteParametrix B P N
        let Q := Ji * C
        MapsFourierRadon C s s ∧
        MapsFourierRadon (leftError B P ^ N) (s - N) s ∧
        MapsFourierRadon (rightError B P ^ N) (s - N) s ∧
        C = ∑ j ∈ Finset.range N, leftError B P ^ j * B ∧
        C = ∑ j ∈ Finset.range N, B * rightError B P ^ j ∧
        C * P = 1 - leftError B P ^ N ∧
        P * C = 1 - rightError B P ^ N ∧
        (∀ v : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          v = C (P v) + (leftError B P ^ N) v) ∧
        MapsFourierRadon Q s (s + m) ∧
        MapsFourierRadon (Ji * leftError B P ^ N * J) (s + m - N) (s + m) ∧
        Q * L = 1 - Ji * leftError B P ^ N * J ∧
        L * Q = 1 - rightError B P ^ N ∧
        ∀ u : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          u = Q (L u) + (Ji * leftError B P ^ N * J) u := by
  obtain ⟨A, hrep, hunit, M, hM⟩ := hasUniformInverseAt_witnesses ha hinv
  obtain ⟨hb, hfin⟩ := exists_cutoffInverse_finiteParametrix ha A hrep hχ R ε hε
    hzero hone hunit M hM
  obtain ⟨hb', hbessel⟩ := exists_cutoffInverse_besselFiniteParametrix ha A hrep hχ R ε hε
    hzero hone hunit M hM
  refine ⟨hb, fun N hN s hlower hupper => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hfin N hN s hlower hupper
  obtain ⟨hQ, hRem, _, hQL, hLQ, hu_id⟩ := hbessel N hN s hlower hupper
  exact ⟨h1, h2, h3, rfl, h4, h5, h6, h7, hQ, hRem, hQL, hLQ, hu_id⟩

end Barron.Parametrix

end
