module

public import Barron.Microlocal.ProperPDO
public import Barron.Symbol.InverseRadialCutoff
public import Barron.Symbol.InverseMixedCalculus
public import Barron.Analysis.MultiindexAffine

/-!
# Appendix A.4 (Part 1): Microlocal ellipticity (Definition A.12) and parametrix construction (Lemma A.13)

This module formalizes:
- **Definition A.12**: microlocal ellipticity `(A.9)` at `(x₀, ξ₀)` and the characteristic set
  `Char_m(a)` / `Char_m(A)`;
- Smooth conic high-frequency cutoffs in `S^0_{1,0}` via degree-0 homogeneity;
- Mixed-partial bounds for reciprocals `a⁻¹` on elliptic regions by induction on `|α| + |β|`;
- Recursive parametrix symbols `b_j ∈ S^{-m - j}_{1,0}` with exact Taylor composition cancellation;
- Borel asymptotic summation `b_inf ∼ ∑_j b_j` with `b_inf - ∑_{j < N} b_j ∈ S^{-m - N}_{1,0}`;
- **Lemma A.13**: finite parametrices `Q_N ∈ Ψ^{-m}_{1,0}(X)` with `E_N = I - Q_N A` of order `-N`
  and infinite parametrix `Q ∈ Ψ^{-m}_{1,0}(X)` with `E = I - Q A` microlocally smoothing,
  all with compact spatial support in `U` and acting on a common smaller product neighborhood
  of `(x₀, ξ₀)`.
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeasureTheory Filter Metric NormedSpace Function
open scoped Classical Distributions SchwartzMap ContDiff Topology ENNReal

namespace Barron.Microlocal

open Barron.TestFunctionSchwartz Barron.ConeGeometry Barron.Symbol Barron.Operator
  Barron.Differential Barron.Fourier

variable {d : ℕ}

/-! ### Definition A.12: Microlocal ellipticity and characteristic set -/

/-- **Definition A.12 (equation (A.9))**: A local symbol `a ∈ S^m_{1,0}(X × ℝ^d)` is microlocally
elliptic at `(x₀, ξ₀)` if `x₀ ∈ X`, `ξ₀ ≠ 0`, and there exist an open neighborhood `U ⊆ X` of `x₀`,
an open positive cone `Γ ∋ ξ₀`, and constants `c, R > 0` such that
`|a(x, ξ)| ≥ c ⟨ξ⟩^m` for all `x ∈ U`, `ξ ∈ Γ`, `‖ξ‖ ≥ R`. -/
def IsMicrolocallyElliptic (X : Opens (EuclideanSpace ℝ (Fin d))) (m : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  x₀ ∈ X ∧ ξ₀ ≠ 0 ∧
    ∃ U Γ : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧
      IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      ∃ c R : ℝ, 0 < c ∧ 0 < R ∧
        ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖a x ξ‖

/-- **Definition A.12**: The characteristic set `Char_m(a) ⊆ X × (ℝ^d \ {0})` of order `m`. -/
def characteristicSet (X : Opens (EuclideanSpace ℝ (Fin d))) (m : ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  {p | p.1 ∈ X ∧ p.2 ≠ 0 ∧ ¬ IsMicrolocallyElliptic X m a p.1 p.2}

/-- **Definition A.12**: The characteristic set `Char_m(A) = Char_m(a)` of a properly supported PDO. -/
def ProperPDO.characteristicSet {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  Barron.Microlocal.characteristicSet X m A.symbol

theorem notMem_characteristicSet_iff {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X) (hξ₀ : ξ₀ ≠ 0) :
    (x₀, ξ₀) ∉ characteristicSet X m a ↔ IsMicrolocallyElliptic X m a x₀ ξ₀ := by
  simp [characteristicSet, hx₀, hξ₀]

/-! ### Smooth conic high-frequency cutoff in `S^0_{1,0}` -/

/-- Smooth angular bump around unit vector `v₀` (`‖v₀‖ = 1`), equal to `1` when
`‖normalize ξ - v₀‖ ≤ δ / 2` and `0` when `‖normalize ξ - v₀‖ ≥ δ`. -/
def angularBump (v₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - Real.smoothTransition
    ((‖NormedSpace.normalize ξ - v₀‖ ^ 2 - (δ / 2) ^ 2) / (δ ^ 2 - (δ / 2) ^ 2))

theorem angularBump_smul_pos (v₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    {t : ℝ} (ht : 0 < t) (ξ : EuclideanSpace ℝ (Fin d)) :
    angularBump v₀ δ (t • ξ) = angularBump v₀ δ ξ := by
  unfold angularBump
  rw [normalize_smul_pos ht]

theorem angularBump_eq_one {v₀ ξ : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ‖NormedSpace.normalize ξ - v₀‖ ≤ δ / 2) :
    angularBump v₀ δ ξ = 1 := by
  unfold angularBump
  have hden : 0 < δ ^ 2 - (δ / 2) ^ 2 := by nlinarith
  have hnum : ‖NormedSpace.normalize ξ - v₀‖ ^ 2 - (δ / 2) ^ 2 ≤ 0 := by
    have hsq : ‖NormedSpace.normalize ξ - v₀‖ ^ 2 ≤ (δ / 2) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hdist
    linarith
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

theorem angularBump_eq_zero {v₀ ξ : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    (hdist : δ ≤ ‖NormedSpace.normalize ξ - v₀‖) :
    angularBump v₀ δ ξ = 0 := by
  unfold angularBump
  have hden : 0 < δ ^ 2 - (δ / 2) ^ 2 := by nlinarith
  have hsq : δ ^ 2 ≤ ‖NormedSpace.normalize ξ - v₀‖ ^ 2 :=
    (sq_le_sq₀ hδ.le (norm_nonneg _)).2 hdist
  have h1 : 1 ≤ (‖NormedSpace.normalize ξ - v₀‖ ^ 2 - (δ / 2) ^ 2) / (δ ^ 2 - (δ / 2) ^ 2) :=
    (le_div_iff₀ hden).2 (by linarith)
  rw [Real.smoothTransition.one_of_one_le h1, sub_self]

theorem contDiffAt_normalize {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (NormedSpace.normalize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ξ := by
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hnsq_pos : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have heq : (NormedSpace.normalize : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 ξ]
      fun η => (Real.sqrt (‖η‖ ^ 2))⁻¹ • η := by
    filter_upwards [isOpen_ne.mem_nhds hξ] with η _
    change ‖η‖⁻¹ • η = (Real.sqrt (‖η‖ ^ 2))⁻¹ • η
    rw [Real.sqrt_sq (norm_nonneg η)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  have hsq : ContDiffAt ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => ‖η‖ ^ 2) ξ :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hsqrt : ContDiffAt ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => Real.sqrt (‖η‖ ^ 2)) ξ :=
    (Real.contDiffAt_sqrt hnsq_pos.ne').comp ξ hsq
  have hinv : ContDiffAt ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => (Real.sqrt (‖η‖ ^ 2))⁻¹) ξ :=
    hsqrt.inv (by rw [Real.sqrt_sq (norm_nonneg ξ)]; exact hnorm_pos.ne')
  exact hinv.smul contDiffAt_id

theorem contDiffAt_angularBump (v₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ (angularBump v₀ δ) ξ := by
  unfold angularBump
  have hsub : ContDiffAt ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => NormedSpace.normalize η - v₀) ξ :=
    (contDiffAt_normalize hξ).sub contDiffAt_const
  have hnsq : ContDiffAt ℝ ∞ (fun η : EuclideanSpace ℝ (Fin d) => ‖NormedSpace.normalize η - v₀‖ ^ 2) ξ :=
    (contDiff_norm_sq ℝ).contDiffAt.comp ξ hsub
  exact contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp ξ
    ((hnsq.sub contDiffAt_const).div_const _))

/-- Smooth conic high-frequency cutoff `κ(ξ) = radialInverseCutoff R (R/2) ξ * angularBump v₀ δ ξ`
(zero for `‖ξ‖ ≤ 3R/2`, equal to `angularBump v₀ δ ξ` for `‖ξ‖ ≥ 2R`). -/
def conicHighFreqCutoff (v₀ : EuclideanSpace ℝ (Fin d)) (δ R : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  if ‖ξ‖ ≤ R then 0 else radialInverseCutoff R (R / 2) ξ * (angularBump v₀ δ ξ : ℂ)

theorem conicHighFreqCutoff_eq_zero_of_norm_le (v₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ ≤ R + R / 2) :
    conicHighFreqCutoff v₀ δ R ξ = 0 := by
  unfold conicHighFreqCutoff
  split_ifs with h
  · rfl
  · rw [radialInverseCutoff_zero hR.le (by positivity) ξ hξ, zero_mul]

theorem conicHighFreqCutoff_eq_angularBump_of_norm_ge (v₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) {ξ : EuclideanSpace ℝ (Fin d)} (hξ : 2 * R ≤ ‖ξ‖) :
    conicHighFreqCutoff v₀ δ R ξ = (angularBump v₀ δ ξ : ℂ) := by
  unfold conicHighFreqCutoff
  rw [if_neg (by linarith), radialInverseCutoff_one hR.le (by positivity) ξ (by linarith), one_mul]

theorem contDiff_conicHighFreqCutoff (v₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ ∞ (conicHighFreqCutoff v₀ δ R) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ‖ξ‖ < R + R / 2
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with η hη
    exact conicHighFreqCutoff_eq_zero_of_norm_le v₀ δ hR hη.le
  · have hgt : R < ‖ξ‖ := by linarith
    have hne : ξ ≠ 0 := norm_pos_iff.mp (hR.trans hgt)
    have hloc : conicHighFreqCutoff v₀ δ R =ᶠ[𝓝 ξ]
        fun η => radialInverseCutoff R (R / 2) η * (angularBump v₀ δ η : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with η hη
      unfold conicHighFreqCutoff
      rw [if_neg (not_le.mpr hη)]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
    exact (contDiff_radialInverseCutoff R (R / 2)).contDiffAt.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (contDiffAt_angularBump v₀ δ hne))

/-- `conicHighFreqCutoff` viewed as a frequency-only symbol belongs to `S^0_{1,0}`, proved via
degree-0 homogeneity outside `ball 0 (2R)`! -/
theorem isClassicalSymbol_conicHighFreqCutoff (v₀ : EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    {R : ℝ} (hR : 0 < R) :
    IsClassicalSymbol 0 (fun (_ : EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) =>
      conicHighFreqCutoff v₀ δ R ξ) := by
  have hκ_sm : ContDiff ℝ ∞ (conicHighFreqCutoff v₀ δ R) := contDiff_conicHighFreqCutoff v₀ δ hR
  refine ⟨hκ_sm.comp contDiff_snd, fun α β => ?_⟩
  by_cases hα : α = 0
  · subst hα
    -- Need `∃ C ≥ 0, ∀ ξ, ‖multiindexPartial β (conicHighFreqCutoff v₀ δ R) ξ‖ ≤ C * weight (-|β|) ξ`
    -- For `‖ξ‖ > 2R`, `conicHighFreqCutoff` agrees locally with `angularBump`, which is degree-0 homogeneous!
    -- Choose an auxiliary smooth function `g_ext` agreeing with `angularBump` for `‖η‖ ≥ 1/2` via `conicHighFreqCutoff v₀ δ (1/4)`.
    let g_ext : EuclideanSpace ℝ (Fin d) → ℂ := conicHighFreqCutoff v₀ δ (1 / 4)
    have hg_sm : ContDiff ℝ ∞ g_ext := contDiff_conicHighFreqCutoff v₀ δ (by norm_num)
    -- Bound `‖multiindexPartial β g_ext v‖` on the compact unit sphere `sphere 0 1`!
    obtain ⟨Ms, hMs⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
      (contDiff_multiindexPartial β hg_sm).continuous.continuousOn
    -- Bound `weight |β| ξ * ‖multiindexPartial β κ ξ‖` on the compact ball `closedBall 0 (3R)`!
    obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 * R)).exists_bound_of_continuousOn
      ((continuous_weight (multiindexOrder β : ℝ)).mul
        (contDiff_multiindexPartial β hκ_sm).continuous.norm).continuousOn
    let cR : ℝ := 1 + (2 * R)⁻¹
    have hcR : 0 < cR := by positivity
    let C : ℝ := max (max Mb 0) (max Ms 0 * cR ^ multiindexOrder β)
    have hC0 : 0 ≤ C := le_trans (le_max_right Mb 0) (le_max_left _ _)
    refine ⟨C, hC0, fun x ξ => ?_⟩
    change ‖multiindexPartial 0 (fun _ => multiindexPartial β (conicHighFreqCutoff v₀ δ R) ξ) x‖ ≤
      C * weight (0 - (multiindexOrder β : ℝ)) ξ
    rw [Pi.zero_def, multiindexPartial_zero, zero_sub]
    by_cases hξ : ‖ξ‖ ≤ 3 * R
    · have hball : ξ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 * R) := by
        simpa [mem_closedBall, dist_zero_right] using hξ
      have h1 := hMb ξ hball
      dsimp only [Pi.mul_apply] at h1
      rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))] at h1
      have hle : weight (multiindexOrder β : ℝ) ξ *
          ‖multiindexPartial β (conicHighFreqCutoff v₀ δ R) ξ‖ ≤ C :=
        h1.trans ((le_max_left Mb 0).trans (le_max_left _ _))
      calc
        ‖multiindexPartial β (conicHighFreqCutoff v₀ δ R) ξ‖
            = weight (-(multiindexOrder β : ℝ)) ξ *
                (weight (multiindexOrder β : ℝ) ξ *
                  ‖multiindexPartial β (conicHighFreqCutoff v₀ δ R) ξ‖) := by
              rw [← mul_assoc, mul_comm (weight (-(multiindexOrder β : ℝ)) ξ), weight_mul_neg, one_mul]
        _ ≤ weight (-(multiindexOrder β : ℝ)) ξ * C :=
              mul_le_mul_of_nonneg_left hle (weight_nonneg _ _)
        _ = C * weight (-(multiindexOrder β : ℝ)) ξ := mul_comm _ _
    · have hgt : 3 * R < ‖ξ‖ := not_le.mp hξ
      have hpos : 0 < ‖ξ‖ := by linarith
      -- Locally near `ξ`, `conicHighFreqCutoff v₀ δ R η = g_ext (‖ξ‖⁻¹ • η)`!
      let t : ℝ := ‖ξ‖⁻¹
      have ht_pos : 0 < t := inv_pos.mpr hpos
      have hloc : conicHighFreqCutoff v₀ δ R =ᶠ[𝓝 ξ] fun η => g_ext (0 + t • η) := by
        have hopen₁ : IsOpen {η : EuclideanSpace ℝ (Fin d) | 2 * R < ‖η‖} :=
          isOpen_lt continuous_const continuous_norm
        have hopen₂ : IsOpen {η : EuclideanSpace ℝ (Fin d) | ‖ξ‖ / 2 < ‖η‖} :=
          isOpen_lt continuous_const continuous_norm
        have hmem : {η | 2 * R < ‖η‖} ∩ {η | ‖ξ‖ / 2 < ‖η‖} ∈ 𝓝 ξ :=
          Filter.inter_mem (hopen₁.mem_nhds (show 2 * R < ‖ξ‖ by linarith))
            (hopen₂.mem_nhds (show ‖ξ‖ / 2 < ‖ξ‖ by linarith))
        filter_upwards [hmem] with η ⟨hη₁, hη₂⟩
        have hη₁' : 2 * R < ‖η‖ := hη₁
        have hη₂' : ‖ξ‖ / 2 < ‖η‖ := hη₂
        rw [zero_add]
        have htη : 2 * (1 / 4 : ℝ) ≤ ‖t • η‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          dsimp only [t]
          have : 1 / 2 ≤ ‖ξ‖⁻¹ * ‖η‖ := by
            rw [inv_mul_eq_div, le_div_iff₀ hpos]
            linarith
          linarith
        dsimp only [g_ext]
        rw [conicHighFreqCutoff_eq_angularBump_of_norm_ge v₀ δ hR hη₁'.le,
          conicHighFreqCutoff_eq_angularBump_of_norm_ge v₀ δ (by norm_num) htη,
          angularBump_smul_pos v₀ δ ht_pos η]
      have hderiv : multiindexPartial β (conicHighFreqCutoff v₀ δ R) ξ =
          (t ^ multiindexOrder β : ℝ) • multiindexPartial β g_ext (t • ξ) := by
        rw [multiindexPartial_eq_of_eventuallyEq hloc β,
          congrFun (multiindexPartial_comp_affine_smul hg_sm 0 t β) ξ, zero_add]
      rw [hderiv, norm_smul, Real.norm_of_nonneg (pow_nonneg ht_pos.le _)]
      have hsph : t • ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]
        exact inv_mul_cancel₀ hpos.ne'
      have hMs_le : ‖multiindexPartial β g_ext (t • ξ)‖ ≤ max Ms 0 :=
        (hMs (t • ξ) hsph).trans (le_max_left Ms 0)
      have ht_le : t ≤ cR * weight (-1) ξ := by
        have hbr_le : bracket ξ ≤ cR * ‖ξ‖ := by
          have h1 : bracket ξ ≤ 1 + ‖ξ‖ := by
            unfold bracket
            have hsq : 1 + ‖ξ‖ ^ 2 ≤ (1 + ‖ξ‖) ^ 2 := by
              have hnn := norm_nonneg ξ
              nlinarith
            calc
              Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ Real.sqrt ((1 + ‖ξ‖) ^ 2) := Real.sqrt_le_sqrt hsq
              _ = 1 + ‖ξ‖ := Real.sqrt_sq (by linarith [norm_nonneg ξ])
          have h2 : (1 : ℝ) ≤ (2 * R)⁻¹ * ‖ξ‖ := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
            linarith
          dsimp only [cR]
          linarith
        dsimp only [t]
        rw [weight, Real.rpow_neg_one]
        have hbr_pos := bracket_pos ξ
        calc
          ‖ξ‖⁻¹ = (‖ξ‖⁻¹ * bracket ξ) * (bracket ξ)⁻¹ := by
            field_simp [hpos.ne', hbr_pos.ne']
          _ ≤ cR * (bracket ξ)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hbr_pos.le)
            rw [inv_mul_le_iff₀ hpos]
            linarith
      have ht_pow : t ^ multiindexOrder β ≤ cR ^ multiindexOrder β * weight (-(multiindexOrder β : ℝ)) ξ := by
        calc
          t ^ multiindexOrder β ≤ (cR * weight (-1) ξ) ^ multiindexOrder β :=
            pow_le_pow_left₀ ht_pos.le ht_le _
          _ = cR ^ multiindexOrder β * (weight (-1) ξ) ^ multiindexOrder β := mul_pow _ _ _
          _ = cR ^ multiindexOrder β * weight (-(multiindexOrder β : ℝ)) ξ := by
            congr 1
            rw [← Real.rpow_natCast, weight, ← Real.rpow_mul (bracket_nonneg ξ)]
            simp [weight]
      calc
        t ^ multiindexOrder β * ‖multiindexPartial β g_ext (t • ξ)‖
            ≤ (cR ^ multiindexOrder β * weight (-(multiindexOrder β : ℝ)) ξ) * max Ms 0 :=
              mul_le_mul ht_pow hMs_le (norm_nonneg _)
                (mul_nonneg (pow_nonneg hcR.le _) (weight_nonneg _ _))
        _ = (max Ms 0 * cR ^ multiindexOrder β) * weight (-(multiindexOrder β : ℝ)) ξ := by ring
        _ ≤ C * weight (-(multiindexOrder β : ℝ)) ξ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg _ _)
  · -- `α ≠ 0`: spatial derivative of a frequency-only function is `0`!
    refine ⟨0, le_rfl, fun x ξ => ?_⟩
    change ‖multiindexPartial α (fun _ => multiindexPartial β (conicHighFreqCutoff v₀ δ R) ξ) x‖ ≤ _
    rw [multiindexPartial_const_of_ne α hα, Pi.zero_apply, norm_zero, zero_mul]

/-! ### Reciprocal mixed-partial bounds on elliptic regions -/

/-- Exact recursive Leibniz identity for mixed partials of a reciprocal `a⁻¹` on an open
nonvanishing region `W`: for `|α| + |β| > 0`, `mixedPartial α β a⁻¹` equals
`-a⁻¹` times the sum over strictly lower-order Leibniz pairs `(p, q)` of
`(mixedPartial p.1 q.1 a) * (mixedPartial p.2 q.2 a⁻¹)`. -/
theorem mixedPartial_inv_eq_neg_inv_mul_sum
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {W : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (ha_sm : ContDiffOn ℝ ∞ (Function.uncurry a) W)
    (ha_nz : ∀ p ∈ W, a p.1 p.2 ≠ 0)
    {α β : Fin d → ℕ} (hne : multiindexOrder α + multiindexOrder β ≠ 0)
    {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} (hpW : p ∈ W) :
    let pairs := ((multiindexLeibnizTerms β).flatMap fun q =>
      (multiindexLeibnizTerms α).map fun p_i => (p_i, q)).filter
        (fun pq => ¬ (pq.1.1 = 0 ∧ pq.2.1 = 0))
    mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2 =
      -(a p.1 p.2)⁻¹ * (pairs.map fun pq => mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
        mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2).sum := by
  intro pairs
  have hinv_sm : ContDiffOn ℝ ∞ (Function.uncurry fun x ξ => (a x ξ)⁻¹) W :=
    ha_sm.inv ha_nz
  have hprod_zero : mixedPartial α β (fun x ξ => a x ξ * (a x ξ)⁻¹) p.1 p.2 = 0 := by
    have heq : Function.uncurry (fun x ξ => a x ξ * (a x ξ)⁻¹) =ᶠ[𝓝 p]
        Function.uncurry (fun _ _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) :=
      Filter.eventually_of_mem (hW.mem_nhds hpW) fun z hz =>
        mul_inv_cancel₀ (ha_nz z hz)
    rw [mixedPartial_eq_of_eventuallyEq heq α β, mixedPartial]
    by_cases hα0 : α = 0
    · subst hα0
      have hβne : β ≠ 0 := by
        intro hβ0; subst hβ0
        have h0 : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
        omega
      rw [Pi.zero_def, multiindexPartial_zero, multiindexPartial_const_of_ne β hβne, Pi.zero_apply]
    · rw [multiindexPartial_const_of_ne α hα0, Pi.zero_apply]
  have hleib := mixedPartial_mul_on hW ha_sm hinv_sm hpW α β
  rw [hprod_zero] at hleib
  have hcount_zero : ∀ γ : Fin d → ℕ,
      (multiindexLeibnizTerms γ).countP (fun q => q.1 == 0) = 1 ∧
      ∀ q ∈ multiindexLeibnizTerms γ, q.1 = 0 → q.2 = γ := by
    intro γ
    have h2 : ∀ q ∈ multiindexLeibnizTerms γ, q.1 = 0 → q.2 = γ := by
      intro q hq hq1
      have hadd := multiindexLeibnizTerms_add γ q hq
      rw [hq1, zero_add] at hadd; exact hadd
    refine ⟨?_, h2⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ))
    have hv_deriv : ∀ δ : Fin d → ℕ,
        multiindexPartial δ (Fourier.planeWave v) 0 = Complex.I ^ multiindexOrder δ := by
      intro δ
      have hpw : ∀ (j : Fin d) (k : ℕ),
          (coordinatePartial (F := ℂ) j ^ k) (Fourier.planeWave v) =
            fun x => (Complex.I * (v j : ℂ)) ^ k * Fourier.planeWave v x := by
        intro j k
        induction k with
        | zero =>
            funext x
            rw [pow_zero, pow_zero, one_mul]
            rfl
        | succ k ih =>
            rw [pow_succ']
            change coordinatePartial j ((coordinatePartial (F := ℂ) j ^ k) (Fourier.planeWave v)) = _
            rw [ih]
            funext x
            have hfd : fderiv ℝ (fun y => (Complex.I * (v j : ℂ)) ^ k * Fourier.planeWave v y) x =
                (((Complex.I * (v j : ℂ)) ^ k • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
                  (fderiv ℝ (Fourier.planeWave v) x) :=
              ((((Complex.I * (v j : ℂ)) ^ k • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).hasFDerivAt.comp x
                ((Fourier.contDiff_planeWave v).differentiable (by simp) x).hasFDerivAt).fderiv
            change fderiv ℝ (fun y => (Complex.I * (v j : ℂ)) ^ k * Fourier.planeWave v y) x _ = _
            rw [hfd, ContinuousLinearMap.comp_apply]
            change (Complex.I * (v j : ℂ)) ^ k *
              fderiv ℝ (Fourier.planeWave v) x (EuclideanSpace.basisFun (Fin d) ℝ j) = _
            have h1 := iteratedFDeriv_planeWave_apply 1 v x (fun _ => EuclideanSpace.basisFun (Fin d) ℝ j)
            rw [iteratedFDeriv_one_apply] at h1
            have h1' : fderiv ℝ (Fourier.planeWave v) x (EuclideanSpace.basisFun (Fin d) ℝ j) =
                Complex.I * (v j : ℂ) * Fourier.planeWave v x := by
              rw [h1]
              simp only [Fin.prod_univ_one, pow_one, Complex.real_smul]
              rw [real_inner_comm, EuclideanSpace.inner_basisFun_real]
              ring
            rw [h1', pow_succ]
            ring
      have hlist : ∀ (l : List (Fin d)),
          ((l.map fun j => coordinatePartial (F := ℂ) j ^ δ j).prod) (Fourier.planeWave v) =
            fun x => (l.map fun j => (Complex.I * (v j : ℂ)) ^ δ j).prod * Fourier.planeWave v x := by
        intro l
        induction l with
        | nil =>
            funext x
            simp only [List.map_nil, List.prod_nil, one_mul]
            rfl
        | cons j l' ih =>
            simp only [List.map_cons, List.prod_cons]
            change (coordinatePartial (F := ℂ) j ^ δ j)
              (((l'.map fun i => coordinatePartial (F := ℂ) i ^ δ i).prod) (Fourier.planeWave v)) = _
            rw [ih]
            have hconst : ∀ (c : ℂ) (k : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ), ContDiff ℝ ∞ f →
                (coordinatePartial (F := ℂ) j ^ k) (fun x => c * f x) =
                  fun x => c * (coordinatePartial (F := ℂ) j ^ k) f x := by
              intro c k
              induction k with
              | zero => intro f _; rfl
              | succ k ihk =>
                  intro f hf
                  rw [pow_succ']
                  change coordinatePartial j ((coordinatePartial (F := ℂ) j ^ k) (fun x => c * f x)) = _
                  rw [ihk f hf]
                  funext x
                  have hfk : ContDiff ℝ ∞ ((coordinatePartial (F := ℂ) j ^ k) f) := by
                    have hrep : (coordinatePartial (F := ℂ) j ^ k) =
                        ((List.replicate k j).map (coordinatePartial (F := ℂ))).prod := by
                      rw [List.map_replicate, List.prod_replicate]
                    rw [hrep]; exact contDiff_coordinatePartial_word _ hf
                  have hfd : fderiv ℝ (fun y => c * (coordinatePartial (F := ℂ) j ^ k) f y) x =
                      ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).comp
                        (fderiv ℝ ((coordinatePartial (F := ℂ) j ^ k) f) x) :=
                    (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).hasFDerivAt.comp x
                      (hfk.differentiable (by simp) x).hasFDerivAt).fderiv
                  change fderiv ℝ (fun y => c * (coordinatePartial (F := ℂ) j ^ k) f y) x _ = _
                  rw [hfd, ContinuousLinearMap.comp_apply]
                  rfl
            rw [hconst _ (δ j) _ (Fourier.contDiff_planeWave v), hpw j (δ j)]
            funext x; ring
      have hfull := congrFun (hlist (List.finRange d)) 0
      change multiindexPartial δ (Fourier.planeWave v) 0 = _ at hfull
      rw [hfull]
      have hpw0 : Fourier.planeWave v 0 = 1 := by simp [Fourier.planeWave]
      rw [hpw0, mul_one]
      have hprod : ((List.finRange d).map fun j => (Complex.I * (v j : ℂ)) ^ δ j).prod =
          ∏ j : Fin d, Complex.I ^ δ j := by
        rw [← Fin.prod_univ_def]
        apply Finset.prod_congr rfl
        intro j _
        have hvj : v j = 1 := rfl
        rw [hvj, Complex.ofReal_one, mul_one]
      rw [hprod, Finset.prod_pow_eq_pow_sum]
      rfl
    have hbi := congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) γ
      (contDiff_const (c := (1 : ℂ))) (Fourier.contDiff_planeWave v)) 0
    have hlhs : multiindexPartial γ (fun x => ContinuousLinearMap.mul ℝ ℂ 1 (Fourier.planeWave v x)) 0 =
        Complex.I ^ multiindexOrder γ := by
      have heq : (fun x => ContinuousLinearMap.mul ℝ ℂ (1 : ℂ) (Fourier.planeWave v x)) =
          Fourier.planeWave v := by funext x; change (1 : ℂ) * _ = _; rw [one_mul]
      rw [heq, hv_deriv γ]
    have hrhs : ∀ l : List ((Fin d → ℕ) × (Fin d → ℕ)),
        (∀ q ∈ l, q.1 = 0 → q.2 = γ) →
        (l.map fun q => ContinuousLinearMap.mul ℝ ℂ
          (multiindexPartial q.1 (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℂ)) 0)
          (multiindexPartial q.2 (Fourier.planeWave v) 0)).sum =
          (l.countP (fun q => q.1 == 0) : ℂ) * Complex.I ^ multiindexOrder γ := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons q l' ihl =>
          intro hq2
          simp only [List.map_cons, List.sum_cons, List.countP_cons]
          rw [ihl (fun r hr => hq2 r (List.mem_cons_of_mem q hr))]
          by_cases hq0 : q.1 = 0
          · have hq2' := hq2 q List.mem_cons_self hq0
            have hbeq : (q.1 == 0) = true := beq_iff_eq.mpr hq0
            rw [hbeq, if_pos rfl, Nat.cast_add, Nat.cast_one, hq0, hq2',
              Pi.zero_def, multiindexPartial_zero]
            change (1 : ℂ) * multiindexPartial γ (Fourier.planeWave v) 0 + _ = _
            rw [hv_deriv γ]; ring
          · have hbeq : (q.1 == 0) = false := beq_eq_false_iff_ne.mpr hq0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
            change multiindexPartial q.1 (fun _ => (1 : ℂ)) 0 * _ + _ = _
            rw [multiindexPartial_const_of_ne q.1 hq0, Pi.zero_apply, zero_mul, zero_add]
    rw [hlhs, hrhs (multiindexLeibnizTerms γ) h2] at hbi
    have hI_ne : Complex.I ^ multiindexOrder γ ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    have hnat_c : ((multiindexLeibnizTerms γ).countP (fun q => q.1 == 0) : ℂ) = 1 := by
      apply mul_right_cancel₀ hI_ne
      rw [one_mul]
      exact hbi.symm
    exact Nat.cast_injective (R := ℂ) (by simpa using hnat_c)
  have hflat : ∀ (f : ((Fin d → ℕ) × (Fin d → ℕ)) → ((Fin d → ℕ) × (Fin d → ℕ)) → ℂ),
      ((multiindexLeibnizTerms β).map fun q => ((multiindexLeibnizTerms α).map fun p_i => f p_i q).sum).sum =
      (((multiindexLeibnizTerms β).flatMap fun q =>
        (multiindexLeibnizTerms α).map fun p_i => (p_i, q)).map fun pq => f pq.1 pq.2).sum := by
    intro f
    induction multiindexLeibnizTerms β with
    | nil => simp
    | cons q l ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, List.map_map, Function.comp_def, ih]
  rw [hflat] at hleib
  let allPairs := (multiindexLeibnizTerms β).flatMap fun q =>
    (multiindexLeibnizTerms α).map fun p_i => (p_i, q)
  let Pzero : (((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) → Bool :=
    fun pq => (pq.1.1 == 0) && (pq.2.1 == 0)
  have hsplit_filter : ∀ (l : List (((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))))
      (P : (((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) → Bool)
      (f : (((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) → ℂ),
      (l.map f).sum = ((l.filter P).map f).sum + ((l.filter (fun x => !P x)).map f).sum := by
    intro l P f
    induction l with
    | nil => simp
    | cons x l' ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases hPx : P x <;> simp [ih] <;> ring
  have hsp := hsplit_filter allPairs Pzero
    (fun pq => mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
      mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2)
  have hzero_count : (allPairs.filter Pzero).length = 1 := by
    rw [← List.countP_eq_length_filter]
    have hcp_flat : ∀ (l₁ : List ((Fin d → ℕ) × (Fin d → ℕ)))
        (l₂ : List ((Fin d → ℕ) × (Fin d → ℕ))),
        (l₁.flatMap fun q => l₂.map fun p_i => (p_i, q)).countP Pzero =
          l₁.countP (fun q => q.1 == 0) * l₂.countP (fun p_i => p_i.1 == 0) := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons q l₁' ih =>
          simp only [List.flatMap_cons, List.countP_append, List.countP_map, List.countP_cons, ih]
          cases hq : (q.1 == 0)
          · have h0 : l₂.countP (Pzero ∘ fun p_i => (p_i, q)) = 0 := by
              rw [List.countP_eq_zero]
              intro p_i _; simp [Pzero, hq]
            simp [h0]
          · have h1 : l₂.countP (Pzero ∘ fun p_i => (p_i, q)) = l₂.countP (fun p_i => p_i.1 == 0) := by
              congr 1; funext p_i; simp [Pzero, hq]
            rw [h1]
            simp only [↓reduceIte]
            ring
    rw [hcp_flat, (hcount_zero β).1, (hcount_zero α).1, mul_one]
  have hzero_all : ∀ pq ∈ allPairs.filter Pzero, pq = ((0, α), (0, β)) := by
    intro pq hpq
    rcases List.mem_filter.mp hpq with ⟨hm, hP⟩
    rcases List.mem_flatMap.mp hm with ⟨q, hq, hm'⟩
    rcases List.mem_map.mp hm' with ⟨p_i, hp_i, rfl⟩
    have h1 : p_i.1 = 0 ∧ q.1 = 0 := by simpa [Pzero] using hP
    have h2 := (hcount_zero α).2 p_i hp_i h1.1
    have h3 := (hcount_zero β).2 q hq h1.2
    ext <;> simp [h1.1, h1.2, h2, h3]
  have hzero_list : allPairs.filter Pzero = [((0, α), (0, β))] := by
    cases hfl : allPairs.filter Pzero with
    | nil => rw [hfl] at hzero_count; simp at hzero_count
    | cons x xs =>
        rw [hfl] at hzero_count
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hzero_count)
        subst hxs
        have hx := hzero_all x (by rw [hfl]; exact List.mem_cons_self)
        rw [hx]
  have hfilt_eq : allPairs.filter (fun x => !Pzero x) = pairs := by
    dsimp only [pairs, allPairs, Pzero]
    congr 1; funext pq
    by_cases h1 : pq.1.1 = 0 <;> by_cases h2 : pq.2.1 = 0 <;> simp [h1, h2]
  rw [hzero_list, hfilt_eq] at hsp
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsp
  rw [hsp] at hleib
  have h00 : mixedPartial 0 0 a p.1 p.2 = a p.1 p.2 := by
    simp [mixedPartial, Pi.zero_def, multiindexPartial_zero]
  rw [h00] at hleib
  have ha0 : a p.1 p.2 ≠ 0 := ha_nz p hpW
  have h1 : a p.1 p.2 * mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2 =
      -(pairs.map fun pq => mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
        mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2).sum := by
    linear_combination -hleib
  calc
    mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2
        = (a p.1 p.2)⁻¹ * (a p.1 p.2 * mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2) := by
          rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
    _ = _ := by rw [h1]; ring

/-- On an open set `W ⊆ E × E` and a subset `S ⊆ W` where `a` is smooth on `W`, satisfies
order-`m` mixed-partial bounds on `S`, and satisfies `c ⟨ξ⟩^m ≤ ‖a x ξ‖` on `S` (`c > 0`),
the reciprocal `a⁻¹` satisfies order-`(-m)` mixed-partial bounds on `S`! -/
theorem exists_mixedPartial_inv_bound_on {m c : ℝ} (hc : 0 < c)
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {W S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hW : IsOpen W) (hSW : S ⊆ W) (ha_sm : ContDiffOn ℝ ∞ (Function.uncurry a) W)
    (ha_bd : ∀ α β : Fin d → ℕ, ∃ C ≥ 0, ∀ p ∈ S,
      ‖mixedPartial α β a p.1 p.2‖ ≤ C * weight (m - (multiindexOrder β : ℝ)) p.2)
    (ha_ell : ∀ p ∈ S, c * weight m p.2 ≤ ‖a p.1 p.2‖)
    (ha_nz : ∀ p ∈ W, a p.1 p.2 ≠ 0) :
    ∀ α β : Fin d → ℕ, ∃ C ≥ 0, ∀ p ∈ S,
      ‖mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖ ≤
        C * weight (-m - (multiindexOrder β : ℝ)) p.2 := by
  -- Strong induction on `n = |α| + |β|`
  have hmain : ∀ n : ℕ, ∀ α β : Fin d → ℕ, multiindexOrder α + multiindexOrder β = n →
      ∃ C ≥ 0, ∀ p ∈ S,
        ‖mixedPartial α β (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖ ≤
          C * weight (-m - (multiindexOrder β : ℝ)) p.2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro α β hαβ
        by_cases hn : n = 0
        · have hα0 : α = 0 := by
            ext j
            have hle : α j ≤ multiindexOrder α :=
              Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
            show α j = 0; omega
          have hβ0 : β = 0 := by
            ext j
            have hle : β j ≤ multiindexOrder β :=
              Finset.single_le_sum (fun i _ => Nat.zero_le (β i)) (Finset.mem_univ j)
            show β j = 0; omega
          subst hα0; subst hβ0
          refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun p hp => ?_⟩
          simp only [mixedPartial, Pi.zero_def, multiindexPartial_zero, multiindexOrder_zero,
            Nat.cast_zero, sub_zero, norm_inv]
          have hpos : 0 < c * weight m p.2 := mul_pos hc (weight_pos m p.2)
          have hle := ha_ell p hp
          calc
            ‖a p.1 p.2‖⁻¹ ≤ (c * weight m p.2)⁻¹ := inv_anti₀ hpos hle
            _ = c⁻¹ * weight (-m) p.2 := by rw [mul_inv, weight_neg]
        · -- `n > 0`: locally at any `p ∈ W`, `(a * a⁻¹) = 1`, so `mixedPartial α β (a * a⁻¹) p = 0`!
          -- All terms in the double Leibniz sum except `(p1, q1) = (0, 0), (p2, q2) = (α, β)` have strictly smaller order!
          let pairs := ((multiindexLeibnizTerms β).flatMap fun q =>
            (multiindexLeibnizTerms α).map fun p => (p, q)).filter
              (fun pq => ¬ (pq.1.1 = 0 ∧ pq.2.1 = 0))
          have hterm_bd : ∀ pq ∈ pairs, ∃ C ≥ 0, ∀ p ∈ S,
              ‖mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
                mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖ ≤
                C * weight (-(multiindexOrder β : ℝ)) p.2 := by
            intro pq hpq
            rcases List.mem_filter.mp hpq with ⟨hmem, hne⟩
            rcases List.mem_flatMap.mp hmem with ⟨q, hq, hmem'⟩
            rcases List.mem_map.mp hmem' with ⟨p_idx, hp_idx, rfl⟩
            have hp_sum : multiindexOrder p_idx.1 + multiindexOrder p_idx.2 = multiindexOrder α := by
              unfold multiindexOrder; rw [← Finset.sum_add_distrib]
              exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add α p_idx hp_idx)
            have hq_sum : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
              unfold multiindexOrder; rw [← Finset.sum_add_distrib]
              exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add β q hq)
            have hpos_left : 0 < multiindexOrder p_idx.1 + multiindexOrder q.1 := by
              by_contra h0
              push_neg at h0
              have hp1 : p_idx.1 = 0 := by
                ext j
                have hle : p_idx.1 j ≤ multiindexOrder p_idx.1 :=
                  Finset.single_le_sum (fun i _ => Nat.zero_le (p_idx.1 i)) (Finset.mem_univ j)
                show p_idx.1 j = 0; omega
              have hq1 : q.1 = 0 := by
                ext j
                have hle : q.1 j ≤ multiindexOrder q.1 :=
                  Finset.single_le_sum (fun i _ => Nat.zero_le (q.1 i)) (Finset.mem_univ j)
                show q.1 j = 0; omega
              exact (of_decide_eq_true hne) ⟨hp1, hq1⟩
            have hlt : multiindexOrder p_idx.2 + multiindexOrder q.2 < n := by omega
            obtain ⟨C₁, hC₁, hb₁⟩ := ha_bd p_idx.1 q.1
            obtain ⟨C₂, hC₂, hb₂⟩ := ih (multiindexOrder p_idx.2 + multiindexOrder q.2) hlt p_idx.2 q.2 rfl
            refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun p hp => ?_⟩
            rw [norm_mul]
            calc
              ‖mixedPartial p_idx.1 q.1 a p.1 p.2‖ *
                  ‖mixedPartial p_idx.2 q.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖
                  ≤ (C₁ * weight (m - (multiindexOrder q.1 : ℝ)) p.2) *
                      (C₂ * weight (-m - (multiindexOrder q.2 : ℝ)) p.2) :=
                    mul_le_mul (hb₁ p hp) (hb₂ p hp) (norm_nonneg _)
                      (mul_nonneg hC₁ (weight_nonneg _ _))
              _ = (C₁ * C₂) * weight (-(multiindexOrder β : ℝ)) p.2 := by
                    have hq_cast : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) =
                        (multiindexOrder β : ℝ) := by exact_mod_cast hq_sum
                    rw [show (C₁ * weight (m - (multiindexOrder q.1 : ℝ)) p.2) *
                        (C₂ * weight (-m - (multiindexOrder q.2 : ℝ)) p.2) =
                        (C₁ * C₂) * (weight (m - (multiindexOrder q.1 : ℝ)) p.2 *
                          weight (-m - (multiindexOrder q.2 : ℝ)) p.2) by ring,
                      ← weight_add]
                    congr 2; linarith
          -- Sum constants over `pairs`
          have hsum_bd : ∃ C_sum ≥ 0, ∀ p ∈ S,
              ‖(pairs.map fun pq => mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
                mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2).sum‖ ≤
                C_sum * weight (-(multiindexOrder β : ℝ)) p.2 := by
            have haux : ∀ l : List (((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
                (∀ pq ∈ l, ∃ C ≥ 0, ∀ p ∈ S,
                  ‖mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
                    mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2‖ ≤
                    C * weight (-(multiindexOrder β : ℝ)) p.2) →
                ∃ C ≥ 0, ∀ p ∈ S,
                  ‖(l.map fun pq => mixedPartial pq.1.1 pq.2.1 a p.1 p.2 *
                    mixedPartial pq.1.2 pq.2.2 (fun x ξ => (a x ξ)⁻¹) p.1 p.2).sum‖ ≤
                    C * weight (-(multiindexOrder β : ℝ)) p.2 := by
              intro l
              induction l with
              | nil => intro _; exact ⟨0, le_rfl, fun _ _ => by simp⟩
              | cons pq l' ihl =>
                  intro hall
                  obtain ⟨C1, hC1, hb1⟩ := hall pq List.mem_cons_self
                  obtain ⟨C2, hC2, hb2⟩ := ihl (fun r hr => hall r (List.mem_cons_of_mem pq hr))
                  refine ⟨C1 + C2, add_nonneg hC1 hC2, fun p hp => ?_⟩
                  simp only [List.map_cons, List.sum_cons, add_mul]
                  exact (norm_add_le _ _).trans (add_le_add (hb1 p hp) (hb2 p hp))
            exact haux pairs hterm_bd
          obtain ⟨C_sum, hC_sum0, hC_sum⟩ := hsum_bd
          refine ⟨c⁻¹ * C_sum, mul_nonneg (inv_nonneg.mpr hc.le) hC_sum0, fun p hp => ?_⟩
          have hsolve := mixedPartial_inv_eq_neg_inv_mul_sum hW ha_sm ha_nz (by rw [hαβ]; exact hn) (hSW hp)
          rw [hsolve, norm_mul, norm_neg, norm_inv]
          have hinv_le : ‖a p.1 p.2‖⁻¹ ≤ c⁻¹ * weight (-m) p.2 := by
            have hpos : 0 < c * weight m p.2 := mul_pos hc (weight_pos m p.2)
            calc
              ‖a p.1 p.2‖⁻¹ ≤ (c * weight m p.2)⁻¹ := inv_anti₀ hpos (ha_ell p hp)
              _ = c⁻¹ * weight (-m) p.2 := by rw [mul_inv, weight_neg]
          calc
            ‖a p.1 p.2‖⁻¹ * ‖(pairs.map fun pq => _).sum‖
                ≤ (c⁻¹ * weight (-m) p.2) * (C_sum * weight (-(multiindexOrder β : ℝ)) p.2) :=
                  mul_le_mul hinv_le (hC_sum p hp) (norm_nonneg _)
                    (mul_nonneg (inv_nonneg.mpr hc.le) (weight_nonneg _ _))
            _ = (c⁻¹ * C_sum) * (weight (-m) p.2 * weight (-(multiindexOrder β : ℝ)) p.2) := by ring
            _ = (c⁻¹ * C_sum) * weight (-m - (multiindexOrder β : ℝ)) p.2 := by
                  rw [← weight_add, sub_eq_add_neg]
  intro α β
  exact hmain (multiindexOrder α + multiindexOrder β) α β rfl

/-! ### Uniform radial rescaling bounds and Borel asymptotic summation -/

/-- `radialInverseCutoff R R` has uniform `S^0_{1,0}` bounds independent of `R ≥ 1`! -/
theorem exists_radialCutoff_uniform_bounds (β : Fin d → ℕ) :
    ∃ C ≥ 0, ∀ R : ℝ, 1 ≤ R → ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖multiindexPartial β (radialInverseCutoff R R) ξ‖ ≤
        C * weight (-(multiindexOrder β : ℝ)) ξ := by
  let θ₁ : EuclideanSpace ℝ (Fin d) → ℂ := radialInverseCutoff 1 1
  have hθ₁_sm : ContDiff ℝ ∞ θ₁ := contDiff_radialInverseCutoff 1 1
  -- On `R > 0`, `radialInverseCutoff R R ξ = θ₁ (0 + R⁻¹ • ξ)`!
  have hscale : ∀ {R : ℝ}, 0 < R →
      radialInverseCutoff (d := d) R R = fun ξ => θ₁ (0 + R⁻¹ • ξ) := by
    intro R hR
    funext ξ
    rw [zero_add]
    unfold θ₁ radialInverseCutoff
    congr 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mul_pow]
    field_simp [hR.ne']
  by_cases hβ : β = 0
  · subst hβ
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 3).exists_bound_of_continuousOn
      hθ₁_sm.continuous.continuousOn
    refine ⟨max (max B 1) 0, le_max_right _ _, fun R hR ξ => ?_⟩
    have hR0 : 0 < R := by linarith
    rw [hscale hR0, Pi.zero_def, multiindexPartial_zero, zero_add]
    simp only [multiindexOrder_zero, Nat.cast_zero, neg_zero, weight_zero_order, mul_one]
    by_cases hη : ‖R⁻¹ • ξ‖ ≤ 3
    · have h1 := hB (R⁻¹ • ξ) (by simpa [mem_closedBall, dist_zero_right] using hη)
      exact h1.trans ((le_max_left B 1).trans (le_max_left _ _))
    · dsimp only [θ₁]
      rw [radialInverseCutoff_one zero_le_one zero_lt_one (R⁻¹ • ξ) (by linarith), norm_one]
      exact (le_max_right B 1).trans (le_max_left _ _)
  · -- For `β ≠ 0`, `multiindexPartial β θ₁ η = 0` outside `{2 ≤ ‖η‖ ≤ 3}`!
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 3).exists_bound_of_continuousOn
      (contDiff_multiindexPartial β hθ₁_sm).continuous.continuousOn
    refine ⟨max B 0 * 4 ^ multiindexOrder β, mul_nonneg (le_max_right _ _) (by positivity),
      fun R hR ξ => ?_⟩
    have hR0 : 0 < R := by linarith
    rw [hscale hR0, congrFun (multiindexPartial_comp_affine_smul hθ₁_sm 0 R⁻¹ β) ξ, zero_add,
      norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR0.le) _)]
    by_cases hlo : ‖R⁻¹ • ξ‖ < 2
    · have hloc : θ₁ =ᶠ[𝓝 (R⁻¹ • ξ)] fun _ => (0 : ℂ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlo] with η hη
        exact radialInverseCutoff_zero zero_le_one zero_lt_one η (by linarith)
      rw [multiindexPartial_eq_of_eventuallyEq hloc β, multiindexPartial_const_of_ne β hβ,
        Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (weight_nonneg _ _)
    · by_cases hhi : 3 < ‖R⁻¹ • ξ‖
      · have hloc : θ₁ =ᶠ[𝓝 (R⁻¹ • ξ)] fun _ => (1 : ℂ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hhi] with η hη
          exact radialInverseCutoff_one zero_le_one zero_lt_one η (by linarith)
        rw [multiindexPartial_eq_of_eventuallyEq hloc β, multiindexPartial_const_of_ne β hβ,
          Pi.zero_apply, norm_zero, mul_zero]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (weight_nonneg _ _)
      · have hle3 : ‖R⁻¹ • ξ‖ ≤ 3 := not_lt.mp hhi
        have hξ_le : ‖ξ‖ ≤ 3 * R := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR0.le), inv_mul_le_iff₀ hR0] at hle3
          linarith
        have hbr_le : bracket ξ ≤ 4 * R := by
          have h1 : bracket ξ ≤ 1 + ‖ξ‖ := by
            unfold bracket
            calc
              Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ Real.sqrt ((1 + ‖ξ‖) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith [norm_nonneg ξ])
              _ = 1 + ‖ξ‖ := Real.sqrt_sq (by linarith [norm_nonneg ξ])
          linarith
        have hRinv : R⁻¹ ≤ 4 * weight (-1) ξ := by
          rw [weight, Real.rpow_neg_one]
          have hbr_pos := bracket_pos ξ
          calc
            R⁻¹ = (R⁻¹ * bracket ξ) * (bracket ξ)⁻¹ := by field_simp [hR0.ne', hbr_pos.ne']
            _ ≤ 4 * (bracket ξ)⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hbr_pos.le)
              rw [inv_mul_le_iff₀ hR0]; linarith
        have hpow : (R⁻¹) ^ multiindexOrder β ≤ 4 ^ multiindexOrder β * weight (-(multiindexOrder β : ℝ)) ξ := by
          calc
            (R⁻¹) ^ multiindexOrder β ≤ (4 * weight (-1) ξ) ^ multiindexOrder β :=
              pow_le_pow_left₀ (inv_nonneg.mpr hR0.le) hRinv _
            _ = 4 ^ multiindexOrder β * (weight (-1) ξ) ^ multiindexOrder β := mul_pow _ _ _
            _ = 4 ^ multiindexOrder β * weight (-(multiindexOrder β : ℝ)) ξ := by
              congr 1; rw [← Real.rpow_natCast, weight, ← Real.rpow_mul (bracket_nonneg ξ)]; simp [weight]
        have hB_le : ‖multiindexPartial β θ₁ (R⁻¹ • ξ)‖ ≤ max B 0 :=
          (hB (R⁻¹ • ξ) (by simpa [mem_closedBall, dist_zero_right] using hle3)).trans (le_max_left B 0)
        calc
          (R⁻¹) ^ multiindexOrder β * ‖multiindexPartial β θ₁ (R⁻¹ • ξ)‖
              ≤ (4 ^ multiindexOrder β * weight (-(multiindexOrder β : ℝ)) ξ) * max B 0 :=
                mul_le_mul hpow hB_le (norm_nonneg _)
                  (mul_nonneg (by positivity) (weight_nonneg _ _))
          _ = (max B 0 * 4 ^ multiindexOrder β) * weight (-(multiindexOrder β : ℝ)) ξ := by ring

/-- **Borel asymptotic summation for classical symbols**: given a sequence `b_j ∈ S^{m - j}_{1,0}`
(`j : ℕ`) all supported in a compact spatial set `K`, there exists a single symbol
`b_inf ∈ S^m_{1,0}` with compact spatial support in `K` such that for every `N ≥ 1`,
`b_inf - ∑_{j < N} b_j ∈ S^{m - N}_{1,0}`! -/
theorem exists_borel_asymptotic_sum {m : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (b : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hb : ∀ j : ℕ, IsClassicalSymbol (m - (j : ℝ)) (b j))
    (hK : ∀ j : ℕ, HasCompactSpatialSupport (b j) K) :
    ∃ b_inf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ,
      IsClassicalSymbol m b_inf ∧
      HasCompactSpatialSupport b_inf K ∧
      ∀ N : ℕ, 1 ≤ N →
        IsClassicalSymbol (m - (N : ℝ))
          (fun x ξ => b_inf x ξ - ∑ j ∈ Finset.range N, b j x ξ) := by
  -- Step 1: Uniform constants `E j α β` for `mixedPartial α β (radialInverseCutoff R R * b j)` over ALL `R ≥ 1`!
  have hθ_cl : ∀ R : ℝ, 1 ≤ R → IsClassicalSymbol 0 (fun (_ : EuclideanSpace ℝ (Fin d)) ξ =>
      radialInverseCutoff R R ξ) := by
    intro R hR
    refine ⟨(contDiff_radialInverseCutoff R R).comp contDiff_snd, fun α β => ?_⟩
    by_cases hα : α = 0
    · subst hα
      obtain ⟨C, hC, hbd⟩ := exists_radialCutoff_uniform_bounds (d := d) β
      refine ⟨C, hC, fun x ξ => ?_⟩
      change ‖multiindexPartial 0 (fun _ => multiindexPartial β (radialInverseCutoff R R) ξ) x‖ ≤
        C * weight (0 - (multiindexOrder β : ℝ)) ξ
      rw [Pi.zero_def, multiindexPartial_zero, zero_sub]
      exact hbd R hR ξ
    · refine ⟨0, le_rfl, fun x ξ => ?_⟩
      change ‖multiindexPartial α (fun _ => multiindexPartial β (radialInverseCutoff R R) ξ) x‖ ≤ _
      rw [multiindexPartial_const_of_ne α hα, Pi.zero_apply, norm_zero, zero_mul]
  have hprod_unif : ∀ (j : ℕ) (α β : Fin d → ℕ),
      ∃ E ≥ 0, ∀ R : ℝ, 1 ≤ R → ∀ x ξ : EuclideanSpace ℝ (Fin d),
        ‖mixedPartial α β (fun y η => radialInverseCutoff R R η * b j y η) x ξ‖ ≤
          E * weight (m - (j : ℝ) - (multiindexOrder β : ℝ)) ξ := by
    intro j α β
    choose Cθ hCθ0 hCθ using fun δ : Fin d → ℕ => exists_radialCutoff_uniform_bounds (d := d) δ
    choose Cb hCb0 hCb using fun γ δ => (hb j).2 γ δ
    let E : ℝ := ((multiindexLeibnizTerms β).map fun q => Cθ q.1 * Cb α q.2).sum
    have hE0 : 0 ≤ E := List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      exact mul_nonneg (hCθ0 q.1) (hCb0 α q.2)
    refine ⟨E, hE0, fun R hR x ξ => ?_⟩
    rw [mixedPartial_mul (hθ_cl R hR) (hb j) α β x ξ]
    -- In the inner `α`-sum, only `p.1 = 0` survives (since `radialInverseCutoff` is `x`-independent)!
    have hinner : ∀ q ∈ multiindexLeibnizTerms β,
        ‖((multiindexLeibnizTerms α).map fun p =>
          mixedPartial p.1 q.1 (fun _ η => radialInverseCutoff R R η) x ξ *
          mixedPartial p.2 q.2 (b j) x ξ).sum‖ ≤
          (Cθ q.1 * Cb α q.2) * weight (m - (j : ℝ) - (multiindexOrder β : ℝ)) ξ := by
      intro q hq
      -- Notice `multiindexPartial_bilinear` on `(const c) * g`: even simpler, `fun y => c * g y` has `mixedPartial α q.2 = c * mixedPartial α q.2`!
      have hsame : ((multiindexLeibnizTerms α).map fun p =>
          mixedPartial p.1 q.1 (fun _ η => radialInverseCutoff R R η) x ξ *
          mixedPartial p.2 q.2 (b j) x ξ).sum =
          multiindexPartial q.1 (radialInverseCutoff R R) ξ * mixedPartial α q.2 (b j) x ξ := by
        have h1 := congrFun (multiindexPartial_bilinear (ContinuousLinearMap.mul ℝ ℂ) α
          (contDiff_const (c := multiindexPartial q.1 (radialInverseCutoff R R) ξ))
          (((hb j).multiindexPartial_frequency q.2).contDiff_spatial ξ)) x
        have hlhs : multiindexPartial α (fun y => ContinuousLinearMap.mul ℝ ℂ
            (multiindexPartial q.1 (radialInverseCutoff R R) ξ) (multiindexPartial q.2 (b j y) ξ)) x =
            multiindexPartial q.1 (radialInverseCutoff R R) ξ * mixedPartial α q.2 (b j) x ξ := by
          have hsm : (fun y => ContinuousLinearMap.mul ℝ ℂ
              (multiindexPartial q.1 (radialInverseCutoff R R) ξ) (multiindexPartial q.2 (b j y) ξ)) =
              ((multiindexPartial q.1 (radialInverseCutoff R R) ξ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ∘
              (fun y => multiindexPartial q.2 (b j y) ξ) := by
            funext y; rfl
          rw [hsm]
          exact congrFun (multiindexPartial_clm
            ((multiindexPartial q.1 (radialInverseCutoff R R) ξ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
            α (((hb j).multiindexPartial_frequency q.2).contDiff_spatial ξ)) x
        rw [hlhs] at h1
        exact h1.symm
      rw [hsame, norm_mul]
      have hq_sum : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) =
          (multiindexOrder β : ℝ) := by
        have hs : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
          unfold multiindexOrder; rw [← Finset.sum_add_distrib]
          exact congrArg (fun γ : Fin d → ℕ => ∑ i, γ i) (multiindexLeibnizTerms_add β q hq)
        exact_mod_cast hs
      calc
        ‖multiindexPartial q.1 (radialInverseCutoff R R) ξ‖ * ‖mixedPartial α q.2 (b j) x ξ‖
            ≤ (Cθ q.1 * weight (-(multiindexOrder q.1 : ℝ)) ξ) *
                (Cb α q.2 * weight (m - (j : ℝ) - (multiindexOrder q.2 : ℝ)) ξ) :=
              mul_le_mul (hCθ q.1 R hR ξ) (hCb α q.2 x ξ) (norm_nonneg _)
                (mul_nonneg (hCθ0 q.1) (weight_nonneg _ _))
        _ = (Cθ q.1 * Cb α q.2) * (weight (-(multiindexOrder q.1 : ℝ)) ξ *
              weight (m - (j : ℝ) - (multiindexOrder q.2 : ℝ)) ξ) := by ring
        _ = (Cθ q.1 * Cb α q.2) * weight (m - (j : ℝ) - (multiindexOrder β : ℝ)) ξ := by
              rw [← weight_add]; congr 2; linarith
    have houter : ∀ l : List ((Fin d → ℕ) × (Fin d → ℕ)),
        (∀ q ∈ l, ‖((multiindexLeibnizTerms α).map fun p =>
          mixedPartial p.1 q.1 (fun _ η => radialInverseCutoff R R η) x ξ *
          mixedPartial p.2 q.2 (b j) x ξ).sum‖ ≤
          (Cθ q.1 * Cb α q.2) * weight (m - (j : ℝ) - (multiindexOrder β : ℝ)) ξ) →
        ‖(l.map fun q => ((multiindexLeibnizTerms α).map fun p =>
          mixedPartial p.1 q.1 (fun _ η => radialInverseCutoff R R η) x ξ *
          mixedPartial p.2 q.2 (b j) x ξ).sum).sum‖ ≤
          (l.map fun q => Cθ q.1 * Cb α q.2).sum * weight (m - (j : ℝ) - (multiindexOrder β : ℝ)) ξ := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons q l' ih =>
          intro hall
          simp only [List.map_cons, List.sum_cons, add_mul]
          exact (norm_add_le _ _).trans (add_le_add (hall q List.mem_cons_self)
            (ih fun r hr => hall r (List.mem_cons_of_mem q hr)))
    exact houter (multiindexLeibnizTerms β) hinner
  choose E hE0 hE using hprod_unif
  -- Step 2: Explicit radii `R_seq j ≥ j + 1` giving `(1 / 2)^j` decay for all `|α| + |β| ≤ j`!
  let M_fin (j : ℕ) : ℝ :=
    ∑ α ∈ taylorIndexSet d (j + 1), ∑ β ∈ taylorIndexSet d (j + 1), E j α β
  have hM_fin0 : ∀ j, 0 ≤ M_fin j := fun j =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hE0 j _ _
  let R_seq (j : ℕ) : ℝ := max ((j : ℝ) + 1) (2 ^ j * M_fin j + 1)
  have hR_ge : ∀ j : ℕ, (j : ℝ) + 1 ≤ R_seq j := fun j => le_max_left _ _
  have hR_ge1 : ∀ j : ℕ, 1 ≤ R_seq j := fun j => by linarith [hR_ge j, Nat.cast_nonneg (α := ℝ) j]
  -- Define each term `u j x ξ := radialInverseCutoff (R_seq j) (R_seq j) ξ * b j x ξ`
  let u (j : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
    radialInverseCutoff (R_seq j) (R_seq j) ξ * b j x ξ
  have hu_cl : ∀ j : ℕ, IsClassicalSymbol (m - (j : ℝ)) (u j) := fun j => by
    have h := (hθ_cl (R_seq j) (hR_ge1 j)).mul (hb j)
    simpa only [zero_add] using h
  have hu_zero_ball : ∀ j x ξ, ‖ξ‖ < 2 * R_seq j → u j x ξ = 0 := fun j x ξ hξ => by
    dsimp only [u]
    rw [radialInverseCutoff_zero (by linarith [hR_ge1 j]) (by linarith [hR_ge1 j]) ξ (by linarith),
      zero_mul]
  -- Key decay bound for `u j` when `|α| ≤ j` and `|β| ≤ j`:
  have hu_decay : ∀ j α β, multiindexOrder α ≤ j → multiindexOrder β ≤ j →
      ∀ x ξ : EuclideanSpace ℝ (Fin d),
        ‖mixedPartial α β (u j) x ξ‖ ≤
          (1 / 2 : ℝ) ^ j * weight (m - (j : ℝ) + 1 - (multiindexOrder β : ℝ)) ξ := by
    intro j α β hα hβ x ξ
    by_cases hξ : ‖ξ‖ < 2 * R_seq j
    · have hzero : mixedPartial α β (u j) x ξ = 0 := by
        have hloc : (fun y => multiindexPartial β (u j y) ξ) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Filter.univ_mem] with y _
          have hfl : u j y =ᶠ[𝓝 ξ] fun _ => 0 := by
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hξ] with η hη
            exact hu_zero_ball j y η hη
          rw [multiindexPartial_eq_of_eventuallyEq hfl β]
          exact congrFun (multiindexPartial_zero_function β) ξ
        rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
        exact congrFun (multiindexPartial_zero_function α) x
      rw [hzero, norm_zero]
      exact mul_nonneg (by positivity) (weight_nonneg _ _)
    · have hge : 2 * R_seq j ≤ ‖ξ‖ := not_lt.mp hξ
      have hα_mem : α ∈ taylorIndexSet d (j + 1) := by
        rw [taylorIndexSet, Finset.mem_biUnion]
        refine ⟨multiindexOrder α, Finset.mem_range.mpr (Nat.lt_succ_of_le hα), ?_⟩
        rw [Finset.mem_piAntidiag]
        exact ⟨rfl, fun _ _ => Finset.mem_univ _⟩
      have hβ_mem : β ∈ taylorIndexSet d (j + 1) := by
        rw [taylorIndexSet, Finset.mem_biUnion]
        refine ⟨multiindexOrder β, Finset.mem_range.mpr (Nat.lt_succ_of_le hβ), ?_⟩
        rw [Finset.mem_piAntidiag]
        exact ⟨rfl, fun _ _ => Finset.mem_univ _⟩
      have hE_le : E j α β ≤ M_fin j := by
        have h1 : E j α β ≤ ∑ β' ∈ taylorIndexSet d (j + 1), E j α β' :=
          Finset.single_le_sum (f := fun β' => E j α β') (fun _ _ => hE0 j α _) hβ_mem
        have h2 : (∑ β' ∈ taylorIndexSet d (j + 1), E j α β') ≤ M_fin j :=
          Finset.single_le_sum (f := fun α' => ∑ β' ∈ taylorIndexSet d (j + 1), E j α' β')
            (fun _ _ => Finset.sum_nonneg fun _ _ => hE0 j _ _) hα_mem
        exact h1.trans h2
      have hw_neg1 : weight (-1) ξ ≤ (2 * R_seq j)⁻¹ := by
        rw [weight, Real.rpow_neg_one]
        exact inv_anti₀ (by linarith [hR_ge1 j]) (hge.trans (norm_le_bracket ξ))
      have hcoeff : E j α β * (2 * R_seq j)⁻¹ ≤ (1 / 2 : ℝ) ^ j := by
        have hR2 : 2 ^ j * M_fin j + 1 ≤ R_seq j := le_max_right _ _
        have hRpos : 0 < 2 * R_seq j := by linarith [hR_ge1 j]
        rw [← div_eq_mul_inv, div_le_iff₀ hRpos]
        have hpow_mul : (1 / 2 : ℝ) ^ j * (2 ^ j * M_fin j) = M_fin j := by
          rw [← mul_assoc, ← mul_pow]; norm_num
        have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
        nlinarith
      calc
        ‖mixedPartial α β (u j) x ξ‖
            ≤ E j α β * weight (m - (j : ℝ) - (multiindexOrder β : ℝ)) ξ :=
              hE j α β (R_seq j) (hR_ge1 j) x ξ
        _ = E j α β * (weight (-1) ξ * weight (m - (j : ℝ) + 1 - (multiindexOrder β : ℝ)) ξ) := by
              rw [← weight_add]; congr 2; ring
        _ ≤ E j α β * ((2 * R_seq j)⁻¹ * weight (m - (j : ℝ) + 1 - (multiindexOrder β : ℝ)) ξ) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hw_neg1 (weight_nonneg _ _)) (hE0 j α β)
        _ = (E j α β * (2 * R_seq j)⁻¹) * weight (m - (j : ℝ) + 1 - (multiindexOrder β : ℝ)) ξ := by ring
        _ ≤ (1 / 2 : ℝ) ^ j * weight (m - (j : ℝ) + 1 - (multiindexOrder β : ℝ)) ξ :=
              mul_le_mul_of_nonneg_right hcoeff (weight_nonneg _ _)
  -- Step 3: Define `b_inf x ξ := b 0 x ξ + ∑' k : ℕ, u (k + 1) x ξ` (locally finite in `ξ`!)
  let b_inf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ξ => b 0 x ξ + ∑' k : ℕ, u (k + 1) x ξ
  -- Local finiteness: on `{‖ξ‖ < M}`, `b_inf x ξ = b 0 x ξ + ∑ k ∈ Finset.range M, u (k + 1) x ξ`!
  have hb_inf_fin : ∀ (M : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)), ‖ξ‖ < (M : ℝ) →
      b_inf x ξ = b 0 x ξ + ∑ k ∈ Finset.range M, u (k + 1) x ξ := by
    intro M x ξ hξ
    dsimp only [b_inf]
    congr 1
    rw [tsum_eq_sum]
    intro k hk
    have hk_ge : M ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
    apply hu_zero_ball (k + 1) x ξ
    have hRk : ((k + 1 : ℕ) : ℝ) + 1 ≤ R_seq (k + 1) := hR_ge (k + 1)
    have hM_le : (M : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
    push_cast at hRk
    linarith
  have hb_inf_sm : ContDiff ℝ ∞ (Function.uncurry b_inf) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x, ξ⟩
    obtain ⟨M, hM⟩ := exists_nat_gt ‖ξ‖
    have hopen : IsOpen ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ
        {η : EuclideanSpace ℝ (Fin d) | ‖η‖ < (M : ℝ)}) :=
      isOpen_univ.prod (isOpen_lt continuous_norm continuous_const)
    have heq : Function.uncurry b_inf =ᶠ[𝓝 (x, ξ)]
        fun z => b 0 z.1 z.2 + ∑ k ∈ Finset.range M, u (k + 1) z.1 z.2 :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨mem_univ x, hM⟩) fun z hz =>
        hb_inf_fin M z.1 z.2 hz.2
    refine ((hb 0).1.add (ContDiff.sum fun k _ => (hu_cl (k + 1)).1)).contDiffAt.congr_of_eventuallyEq heq
  have hb_inf_K : HasCompactSpatialSupport b_inf K := by
    refine ⟨(hK 0).1, fun x hx ξ => ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_gt ‖ξ‖
    rw [hb_inf_fin M x ξ hM, (hK 0).2 x hx ξ, zero_add]
    apply Finset.sum_eq_zero
    intro k _
    dsimp only [u]
    rw [(hK (k + 1)).2 x hx ξ, mul_zero]
  -- Exact mixedPartial formula on `{‖ξ‖ < M}`:
  have hb_inf_mp : ∀ (M : ℕ) (α β : Fin d → ℕ) (x ξ : EuclideanSpace ℝ (Fin d)), ‖ξ‖ < (M : ℝ) →
      mixedPartial α β b_inf x ξ =
        mixedPartial α β (b 0) x ξ + ∑ k ∈ Finset.range M, mixedPartial α β (u (k + 1)) x ξ := by
    intro M α β x ξ hξ
    have hloc_x : (fun y => multiindexPartial β (b_inf y) ξ) =ᶠ[𝓝 x]
        fun y => multiindexPartial β (b 0 y) ξ +
          ∑ k ∈ Finset.range M, multiindexPartial β (u (k + 1) y) ξ := by
      filter_upwards [Filter.univ_mem] with y _
      have hfl : b_inf y =ᶠ[𝓝 ξ] fun η => b 0 y η + ∑ k ∈ Finset.range M, u (k + 1) y η :=
        Filter.eventually_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hξ)
          fun η hη => hb_inf_fin M y η hη
      rw [multiindexPartial_eq_of_eventuallyEq hfl β,
        congrFun (multiindexPartial_add_functions β ((hb 0).contDiff_frequency y)
          (ContDiff.sum fun k _ => (hu_cl (k + 1)).contDiff_frequency y)) ξ,
        congrFun (multiindexPartial_finset_sum (Finset.range M) (fun k => u (k + 1) y)
          (fun k _ => (hu_cl (k + 1)).contDiff_frequency y) β) ξ]
    rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc_x α,
      congrFun (multiindexPartial_add_functions α
        (((hb 0).multiindexPartial_frequency β).contDiff_spatial ξ)
        (ContDiff.sum fun k _ => ((hu_cl (k + 1)).multiindexPartial_frequency β).contDiff_spatial ξ)) x,
      congrFun (multiindexPartial_finset_sum (Finset.range M)
        (fun k y => multiindexPartial β (u (k + 1) y) ξ)
        (fun k _ => ((hu_cl (k + 1)).multiindexPartial_frequency β).contDiff_spatial ξ) α) x]
    rfl
  -- Step 4: Prove remainder `b_inf - ∑_{j < N} b j ∈ S^{m - N}_{1,0}` for every `N ≥ 1`!
  have hrem_cl : ∀ N : ℕ, 1 ≤ N →
      IsClassicalSymbol (m - (N : ℝ))
        (fun x ξ => b_inf x ξ - ∑ j ∈ Finset.range N, b j x ξ) := by
    intro N hN
    have hsum_sm : ContDiff ℝ ∞ (Function.uncurry fun x ξ => ∑ j ∈ Finset.range N, b j x ξ) :=
      ContDiff.sum fun j _ => (hb j).1
    refine ⟨hb_inf_sm.sub hsum_sm, fun α β => ?_⟩
    let K_cut : ℕ := max (N + 1) (max (multiindexOrder α) (multiindexOrder β) + 1)
    -- Split `b_inf - ∑_{j < N} b j` into:
    --   (1) compact-frequency cutoff error `∑_{1 ≤ j < N} (θ_{R_j} - 1) * b j` (vanishes for `‖ξ‖ ≥ 3 R_N`, hence `S^{m - N}`!),
    --   (2) finite middle sum `∑_{N ≤ j < K_cut} u j` (each in `S^{m - N}`!),
    --   (3) tail `∑_{j ≥ K_cut} u j` (each bounded by `(1/2)^j * weight (m - N - |β|) ξ`, summing to `≤ 2`!).
    have hcomp_err : ∀ j : ℕ, ∃ C ≥ 0, ∀ x ξ,
        ‖mixedPartial α β (fun y η => u j y η - b j y η) x ξ‖ ≤
          C * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
      intro j
      -- `u j - b j = (θ_{R_j} - 1) * b j` vanishes for `‖ξ‖ > 3 * R_seq j` AND `x ∉ K`!
      have hdiff_sm : ContDiff ℝ ∞ (Function.uncurry fun y η => u j y η - b j y η) :=
        (hu_cl j).1.sub (hb j).1
      have hKprod : IsCompact (K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 * R_seq j)) :=
        (hK j).1.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 * R_seq j))
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          weight (-(m - (N : ℝ) - (multiindexOrder β : ℝ))) z.2 *
            ‖mixedPartial α β (fun y η => u j y η - b j y η) z.1 z.2‖) :=
        (continuous_weight _ |>.comp continuous_snd).mul
          (contDiff_multiindexPartial_fst α (contDiff_multiindexPartial_snd β hdiff_sm)).continuous.norm
      obtain ⟨B, hB⟩ := hKprod.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun x ξ => ?_⟩
      by_cases hx : x ∈ K
      · by_cases hξ : ‖ξ‖ ≤ 3 * R_seq j
        · have hz : (x, ξ) ∈ K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (3 * R_seq j) :=
            ⟨hx, by simpa [mem_closedBall, dist_zero_right] using hξ⟩
          have h1 := (hB (x, ξ) hz).trans (le_max_left B 0)
          rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))] at h1
          calc
            ‖mixedPartial α β (fun y η => u j y η - b j y η) x ξ‖
                = weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ *
                    (weight (-(m - (N : ℝ) - (multiindexOrder β : ℝ))) ξ *
                      ‖mixedPartial α β (fun y η => u j y η - b j y η) x ξ‖) := by
                  rw [← mul_assoc, weight_mul_neg, one_mul]
            _ ≤ weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ * max B 0 :=
                  mul_le_mul_of_nonneg_left h1 (weight_nonneg _ _)
            _ = max B 0 * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := mul_comm _ _
        · have hgt : 3 * R_seq j < ‖ξ‖ := not_le.mp hξ
          have hzero : mixedPartial α β (fun y η => u j y η - b j y η) x ξ = 0 := by
            have hloc : (fun y => multiindexPartial β (fun η => u j y η - b j y η) ξ) =ᶠ[𝓝 x] fun _ => 0 := by
              filter_upwards [Filter.univ_mem] with y _
              have hfl : (fun η => u j y η - b j y η) =ᶠ[𝓝 ξ] fun _ => 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with η hη
                dsimp only [u]
                rw [radialInverseCutoff_one (by linarith [hR_ge1 j]) (by linarith [hR_ge1 j]) η (by linarith),
                  one_mul, sub_self]
              rw [multiindexPartial_eq_of_eventuallyEq hfl β]
              exact congrFun (multiindexPartial_zero_function β) ξ
            rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
            exact congrFun (multiindexPartial_zero_function α) x
          rw [hzero, norm_zero]
          exact mul_nonneg (le_max_right _ _) (weight_nonneg _ _)
      · have hzero : mixedPartial α β (fun y η => u j y η - b j y η) x ξ = 0 := by
          have hloc : (fun y => multiindexPartial β (fun η => u j y η - b j y η) ξ) =ᶠ[𝓝 x] fun _ => 0 := by
            refine Filter.eventually_of_mem ((hK j).1.isClosed.isOpen_compl.mem_nhds hx) fun y hy => ?_
            have hfl : (fun η => u j y η - b j y η) = fun _ => 0 := by
              funext η; dsimp only [u]; rw [(hK j).2 y hy η, mul_zero, sub_self]
            dsimp only
            rw [hfl]
            exact congrFun (multiindexPartial_zero_function β) ξ
          rw [mixedPartial, multiindexPartial_eq_of_eventuallyEq hloc α]
          exact congrFun (multiindexPartial_zero_function α) x
        rw [hzero, norm_zero]
        exact mul_nonneg (le_max_right _ _) (weight_nonneg _ _)
    choose Ce hCe0 hCe using hcomp_err
    choose Cu hCu0 hCu using fun j => (hu_cl j).2 α β
    let C_pre : ℝ := ∑ j ∈ Finset.range N, Ce j
    let C_mid : ℝ := ∑ j ∈ Finset.Ico N K_cut, Cu j
    refine ⟨C_pre + C_mid + 2, by
      have h1 : 0 ≤ C_pre := Finset.sum_nonneg fun j _ => hCe0 j
      have h2 : 0 ≤ C_mid := Finset.sum_nonneg fun j _ => hCu0 j
      linarith, fun x ξ => ?_⟩
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ‖ξ‖
    let M : ℕ := max M₀ K_cut
    have hξM : ‖ξ‖ < (M : ℝ) := lt_of_lt_of_le hM₀ (Nat.cast_le.mpr (le_max_left _ _))
    -- Compute `mixedPartial α β (b_inf - ∑_{j < N} b j) x ξ` using `hb_inf_mp M`!
    have hmp_sub : mixedPartial α β (fun y η => b_inf y η - ∑ j ∈ Finset.range N, b j y η) x ξ =
        (∑ j ∈ Finset.Ico 1 N, mixedPartial α β (fun y η => u j y η - b j y η) x ξ) +
        (∑ j ∈ Finset.Ico N K_cut, mixedPartial α β (u j) x ξ) +
        (∑ j ∈ Finset.Ico K_cut (M + 1), mixedPartial α β (u j) x ξ) := by
      have hsub1 : mixedPartial α β (fun y η => b_inf y η - ∑ j ∈ Finset.range N, b j y η) x ξ =
          mixedPartial α β b_inf x ξ -
            ∑ j ∈ Finset.range N, mixedPartial α β (b j) x ξ := by
        have hloc : (fun y => multiindexPartial β (fun η => b_inf y η - ∑ j ∈ Finset.range N, b j y η) ξ) =
            fun y => multiindexPartial β (b_inf y) ξ -
              ∑ j ∈ Finset.range N, multiindexPartial β (b j y) ξ := by
          funext y
          have hs1 : ContDiff ℝ ∞ (b_inf y) := hb_inf_sm.comp (contDiff_const.prodMk contDiff_id)
          have hs2 : ContDiff ℝ ∞ (fun η => ∑ j ∈ Finset.range N, b j y η) :=
            ContDiff.sum fun j _ => (hb j).contDiff_frequency y
          let Lneg : ℂ →L[ℝ] ℂ := ((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
          have hsub_eq : (fun η => b_inf y η - ∑ j ∈ Finset.range N, b j y η) =
              fun η => b_inf y η + (Lneg ∘ fun η => ∑ j ∈ Finset.range N, b j y η) η := by
            funext η
            change b_inf y η - ∑ j ∈ Finset.range N, b j y η =
              b_inf y η + (-1 : ℂ) * ∑ j ∈ Finset.range N, b j y η
            ring
          rw [hsub_eq, congrFun (multiindexPartial_add_functions β hs1 (Lneg.contDiff.comp hs2)) ξ,
            congrFun (multiindexPartial_clm Lneg β hs2) ξ, Function.comp_apply,
            congrFun (multiindexPartial_finset_sum (Finset.range N) (fun j => b j y)
              (fun j _ => (hb j).contDiff_frequency y) β) ξ]
          have hL : ∀ z : ℂ, Lneg z = -z := fun z => by change (-1 : ℂ) * z = -z; ring
          rw [hL]
          ring
        rw [mixedPartial, hloc]
        have hs1 : ContDiff ℝ ∞ (fun y => multiindexPartial β (b_inf y) ξ) :=
          (contDiff_multiindexPartial_snd β hb_inf_sm).comp (contDiff_id.prodMk contDiff_const)
        have hs2 : ContDiff ℝ ∞ (fun y => ∑ j ∈ Finset.range N, multiindexPartial β (b j y) ξ) :=
          ContDiff.sum fun j _ => ((hb j).multiindexPartial_frequency β).contDiff_spatial ξ
        let Lneg : ℂ →L[ℝ] ℂ := ((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
        have hsub_eq : (fun y => multiindexPartial β (b_inf y) ξ -
            ∑ j ∈ Finset.range N, multiindexPartial β (b j y) ξ) =
            fun y => multiindexPartial β (b_inf y) ξ +
              (Lneg ∘ fun y => ∑ j ∈ Finset.range N, multiindexPartial β (b j y) ξ) y := by
          funext y
          change multiindexPartial β (b_inf y) ξ - ∑ j ∈ Finset.range N, multiindexPartial β (b j y) ξ =
            multiindexPartial β (b_inf y) ξ + (-1 : ℂ) * ∑ j ∈ Finset.range N, multiindexPartial β (b j y) ξ
          ring
        rw [hsub_eq, congrFun (multiindexPartial_add_functions α hs1 (Lneg.contDiff.comp hs2)) x,
          congrFun (multiindexPartial_clm Lneg α hs2) x, Function.comp_apply,
          congrFun (multiindexPartial_finset_sum (Finset.range N)
            (fun j y => multiindexPartial β (b j y) ξ)
            (fun j _ => ((hb j).multiindexPartial_frequency β).contDiff_spatial ξ) α) x]
        have hL : ∀ z : ℂ, Lneg z = -z := fun z => by change (-1 : ℂ) * z = -z; ring
        rw [hL]
        change mixedPartial α β b_inf x ξ + -(∑ j ∈ Finset.range N, mixedPartial α β (b j) x ξ) = _
        ring
      rw [hsub1, hb_inf_mp M α β x ξ hξM]
      -- Reindex `∑ k ∈ range M, f (k + 1) = ∑ j ∈ Ico 1 (M + 1), f j` and split at `N` and `K_cut`!
      have hreidx : (∑ k ∈ Finset.range M, mixedPartial α β (u (k + 1)) x ξ) =
          ∑ j ∈ Finset.Ico 1 (M + 1), mixedPartial α β (u j) x ξ := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel_right]
        apply Finset.sum_congr rfl; intro k _; congr 2; omega
      have hN_le_K : N ≤ K_cut := (Nat.le_succ N).trans (le_max_left _ _)
      have hK_le_M1 : K_cut ≤ M + 1 := (le_max_right M₀ K_cut).trans (Nat.le_succ _)
      have hsplit1 : (∑ j ∈ Finset.Ico 1 (M + 1), mixedPartial α β (u j) x ξ) =
          (∑ j ∈ Finset.Ico 1 N, mixedPartial α β (u j) x ξ) +
          (∑ j ∈ Finset.Ico N K_cut, mixedPartial α β (u j) x ξ) +
          (∑ j ∈ Finset.Ico K_cut (M + 1), mixedPartial α β (u j) x ξ) := by
        rw [Finset.sum_Ico_consecutive (fun j => mixedPartial α β (u j) x ξ) hN hN_le_K,
          Finset.sum_Ico_consecutive (fun j => mixedPartial α β (u j) x ξ) (hN.trans hN_le_K) hK_le_M1]
      have hsplit_b : (∑ j ∈ Finset.range N, mixedPartial α β (b j) x ξ) =
          mixedPartial α β (b 0) x ξ + ∑ j ∈ Finset.Ico 1 N, mixedPartial α β (b j) x ξ := by
        rw [Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive (fun j => mixedPartial α β (b j) x ξ) (Nat.zero_le 1) hN,
          ← Finset.range_eq_Ico, Finset.range_one, Finset.sum_singleton]
      have hdiff_mp : ∀ j, mixedPartial α β (fun y η => u j y η - b j y η) x ξ =
          mixedPartial α β (u j) x ξ - mixedPartial α β (b j) x ξ := by
        intro j
        have heq : (fun y η => u j y η - b j y η) = fun y η => u j y η + (-1 : ℂ) * b j y η := by
          funext y η; ring
        rw [heq, mixedPartial_add (hu_cl j).1 ((hb j).smul (-1 : ℂ)).1 α β x ξ,
          mixedPartial_smul (-1 : ℂ) (hb j).1 α β x ξ]
        ring
      rw [hreidx, hsplit1, hsplit_b]
      simp_rw [hdiff_mp, Finset.sum_sub_distrib]
      ring
    rw [hmp_sub]
    have hb1 : ‖∑ j ∈ Finset.Ico 1 N, mixedPartial α β (fun y η => u j y η - b j y η) x ξ‖ ≤
        C_pre * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
      calc
        _ ≤ ∑ j ∈ Finset.Ico 1 N, ‖mixedPartial α β (fun y η => u j y η - b j y η) x ξ‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico 1 N, Ce j * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ :=
              Finset.sum_le_sum fun j _ => hCe j x ξ
        _ = (∑ j ∈ Finset.Ico 1 N, Ce j) * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ C_pre * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
              apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                (fun j _ _ => hCe0 j)
    have hb2 : ‖∑ j ∈ Finset.Ico N K_cut, mixedPartial α β (u j) x ξ‖ ≤
        C_mid * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
      calc
        _ ≤ ∑ j ∈ Finset.Ico N K_cut, ‖mixedPartial α β (u j) x ξ‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico N K_cut, Cu j * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
              apply Finset.sum_le_sum
              intro j hj
              have hNj : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1
              have hord : m - (j : ℝ) - (multiindexOrder β : ℝ) ≤
                  m - (N : ℝ) - (multiindexOrder β : ℝ) := by linarith
              exact (hCu j x ξ).trans (mul_le_mul_of_nonneg_left (weight_mono hord ξ) (hCu0 j))
        _ = C_mid * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := (Finset.sum_mul _ _ _).symm
    have hb3 : ‖∑ j ∈ Finset.Ico K_cut (M + 1), mixedPartial α β (u j) x ξ‖ ≤
        2 * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
      have hgeom : (∑ j ∈ Finset.Ico K_cut (M + 1), (1 / 2 : ℝ) ^ j) ≤ 2 := by
        calc
          (∑ j ∈ Finset.Ico K_cut (M + 1), (1 / 2 : ℝ) ^ j)
              ≤ ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
                  (fun _ _ _ => by positivity)
          _ = (1 - (1 / 2 : ℝ) ^ (M + 1)) / (1 - 1 / 2) := by
                rw [geom_sum_eq (by norm_num)]; ring
          _ ≤ 2 := by
                have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
                have hden : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
                rw [hden]
                linarith
      calc
        _ ≤ ∑ j ∈ Finset.Ico K_cut (M + 1), ‖mixedPartial α β (u j) x ξ‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico K_cut (M + 1),
              (1 / 2 : ℝ) ^ j * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := by
              apply Finset.sum_le_sum
              intro j hj
              have hjK : K_cut ≤ j := (Finset.mem_Ico.mp hj).1
              have hαj : multiindexOrder α ≤ j :=
                ((le_max_left _ _).trans (Nat.le_succ _)).trans ((le_max_right (N + 1) _).trans hjK)
              have hβj : multiindexOrder β ≤ j :=
                ((le_max_right _ _).trans (Nat.le_succ _)).trans ((le_max_right (N + 1) _).trans hjK)
              have hjN1 : N + 1 ≤ j := (le_max_left (N + 1) _).trans hjK
              have hord : m - (j : ℝ) + 1 - (multiindexOrder β : ℝ) ≤
                  m - (N : ℝ) - (multiindexOrder β : ℝ) := by
                have : (N : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjN1
                linarith
              exact (hu_decay j α β hαj hβj x ξ).trans
                (mul_le_mul_of_nonneg_left (weight_mono hord ξ) (by positivity))
        _ = (∑ j ∈ Finset.Ico K_cut (M + 1), (1 / 2 : ℝ) ^ j) *
              weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * weight (m - (N : ℝ) - (multiindexOrder β : ℝ)) ξ :=
              mul_le_mul_of_nonneg_right hgeom (weight_nonneg _ _)
    exact (norm_add_le _ _).trans
      ((add_le_add (norm_add_le _ _) le_rfl).trans
        ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by unfold multiindexOrder; ring)))
  -- `b_inf = (b_inf - b 0) + b 0 ∈ S^m_{1,0}`!
  have hb_inf_cl : IsClassicalSymbol m b_inf := by
    have h1 := (hrem_cl 1 le_rfl).mono (show m - (1 : ℕ) ≤ m by simp)
    have hb0_m : IsClassicalSymbol m (b 0) := by simpa using hb 0
    have h2 : IsClassicalSymbol m (fun x ξ => (b_inf x ξ - ∑ j ∈ Finset.range 1, b j x ξ) + b 0 x ξ) :=
      h1.add hb0_m
    have heq : (fun x ξ => (b_inf x ξ - ∑ j ∈ Finset.range 1, b j x ξ) + b 0 x ξ) = b_inf := by
      funext x ξ; simp
    rwa [heq] at h2
  exact ⟨b_inf, hb_inf_cl, hb_inf_K, hrem_cl⟩

/-! ### Recursive microlocal parametrix symbols and Lemma A.13 -/

/-- Recursive parametrix symbol sequence `b_0, b_1, b_2, ...` from the proof of Lemma A.13:
`b_0` is the cut-off principal inverse, and
`b_{j+1}(x, ξ) = -b_0(x, ξ) ∑_{k ≤ j} ∑_{|α| = j+1-k} (α!)⁻¹ (∂_ξ^α b_k)(x, ξ) (D_x^α a)(x, ξ)`. -/
def parametrixTerm
    (b0 a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ
  | 0 => b0
  | j + 1 => fun x ξ =>
      -b0 x ξ * ∑ k : Fin (j + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val),
          taylorFactorialCoefficient α *
            (multiindexPartial α (parametrixTerm b0 a k.val x) ξ *
              normalizedSpatialPartial α a x ξ)

@[simp]
theorem parametrixTerm_zero
    (b0 a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ) :
    parametrixTerm b0 a 0 = b0 := by
  funext x ξ; simp [parametrixTerm]

theorem parametrixTerm_succ
    (b0 a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (j : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)) :
    parametrixTerm b0 a (j + 1) x ξ =
      -b0 x ξ * ∑ k : Fin (j + 1),
        ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val),
          taylorFactorialCoefficient α *
            (multiindexPartial α (parametrixTerm b0 a k.val x) ξ *
              normalizedSpatialPartial α a x ξ) := by
  rw [parametrixTerm]

/-- Each recursive parametrix term `b_j` lies in `S^{-m - j}_{1,0}` with compact spatial support `K`. -/
theorem parametrixTerm_spec {m : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {b0 a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb0 : IsClassicalSymbol (-m) b0) (hKb0 : HasCompactSpatialSupport b0 K)
    (ha : IsClassicalSymbol m a) :
    ∀ j : ℕ,
      IsClassicalSymbol (-m - (j : ℝ)) (parametrixTerm b0 a j) ∧
      HasCompactSpatialSupport (parametrixTerm b0 a j) K := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      cases j with
      | zero =>
          simpa only [parametrixTerm_zero, Nat.cast_zero, sub_zero] using ⟨hb0, hKb0⟩
      | succ n =>
          have hsum_cl : IsClassicalSymbol (-((n + 1 : ℕ) : ℝ))
              (fun x ξ => ∑ k : Fin (n + 1),
                ∑ α ∈ Finset.piAntidiag Finset.univ (n + 1 - k.val),
                  taylorFactorialCoefficient α *
                    (multiindexPartial α (parametrixTerm b0 a k.val x) ξ *
                      normalizedSpatialPartial α a x ξ)) := by
            apply IsClassicalSymbol.sum (Finset.univ : Finset (Fin (n + 1)))
            intro k _
            apply IsClassicalSymbol.sum (Finset.piAntidiag Finset.univ (n + 1 - k.val))
            intro α hα
            have hα_ord : (∑ i : Fin d, α i) = n + 1 - k.val := (Finset.mem_piAntidiag.mp hα).1
            have hk_cl := (ih k.val k.isLt).1
            have hleft := hk_cl.multiindexPartial_frequency α
            have hright := ha.normalizedSpatialPartial α
            have hprod := (hleft.mul hright).smul (taylorFactorialCoefficient α)
            have hord : ((-m - (k.val : ℝ)) - ((∑ i : Fin d, α i : ℕ) : ℝ)) + m ≤
                -((n + 1 : ℕ) : ℝ) := by
              have hcast : ((∑ i : Fin d, α i : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - (k.val : ℝ) := by
                rw [hα_ord, Nat.cast_sub (Nat.le_of_lt k.isLt)]
              linarith
            exact hprod.mono hord
          have hb0_neg : IsClassicalSymbol (-m) (fun x ξ => -b0 x ξ) := by
            have h := hb0.smul (-1 : ℂ)
            have heq : (fun x ξ => (-1 : ℂ) * b0 x ξ) = fun x ξ => -b0 x ξ := by
              funext x ξ; ring
            rwa [heq] at h
          have hcl : IsClassicalSymbol (-m - ((n + 1 : ℕ) : ℝ)) (parametrixTerm b0 a (n + 1)) := by
            have h := hb0_neg.mul hsum_cl
            have hord : -m + -((n + 1 : ℕ) : ℝ) ≤ -m - ((n + 1 : ℕ) : ℝ) := by linarith
            have heq : parametrixTerm b0 a (n + 1) =
                fun x ξ => -b0 x ξ * ∑ k : Fin (n + 1),
                  ∑ α ∈ Finset.piAntidiag Finset.univ (n + 1 - k.val),
                    taylorFactorialCoefficient α *
                      (multiindexPartial α (parametrixTerm b0 a k.val x) ξ *
                        normalizedSpatialPartial α a x ξ) := by
              funext x ξ; exact parametrixTerm_succ b0 a n x ξ
            rw [heq]
            exact h.mono hord
          have hK : HasCompactSpatialSupport (parametrixTerm b0 a (n + 1)) K := by
            refine ⟨hKb0.1, fun x hx ξ => ?_⟩
            rw [parametrixTerm_succ, hKb0.2 x hx ξ, neg_zero, zero_mul]
          exact ⟨hcl, hK⟩

/-- Additivity of `taylorSymbolPolynomial` in a finite sum in the first argument. -/
theorem taylorSymbolPolynomial_finset_sum_left {I : Type*} (s : Finset I) (N : ℕ)
    (f : I → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d))
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i x)) :
    taylorSymbolPolynomial N (fun y η => ∑ i ∈ s, f i y η) a x ξ =
      ∑ i ∈ s, taylorSymbolPolynomial N (f i) a x ξ := by
  unfold taylorSymbolPolynomial
  have h1 : ∀ α : taylorIndexSet d N,
      taylorFactorialCoefficient α.val *
        (multiindexPartial α.val (fun η => ∑ i ∈ s, f i x η) ξ *
          normalizedSpatialPartial α.val a x ξ) =
      ∑ i ∈ s, taylorFactorialCoefficient α.val *
        (multiindexPartial α.val (f i x) ξ * normalizedSpatialPartial α.val a x ξ) := by
    intro α
    rw [congrFun (multiindexPartial_finset_sum s (fun i => f i x) hf α.val) ξ,
      Finset.sum_mul, Finset.mul_sum]
  simp_rw [h1]
  exact Finset.sum_comm

/-- Linearity (subtraction) of `taylorSymbolPolynomial` in the first argument. -/
theorem taylorSymbolPolynomial_sub_left (N : ℕ)
    (f g a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ ∞ (f x)) (hg : ContDiff ℝ ∞ (g x)) :
    taylorSymbolPolynomial N (fun y η => f y η - g y η) a x ξ =
      taylorSymbolPolynomial N f a x ξ - taylorSymbolPolynomial N g a x ξ := by
  unfold taylorSymbolPolynomial
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro α _
  let Lneg : ℂ →L[ℝ] ℂ := ((-1 : ℂ) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hsub_eq : (fun η => f x η - g x η) =
      fun η => f x η + (Lneg ∘ g x) η := by
    funext η
    change f x η - g x η = f x η + (-1 : ℂ) * g x η
    ring
  dsimp only
  rw [hsub_eq, congrFun (multiindexPartial_add_functions α.val hf (Lneg.contDiff.comp hg)) ξ,
    congrFun (multiindexPartial_clm Lneg α.val hg) ξ]
  change taylorFactorialCoefficient α.val *
      ((multiindexPartial α.val (f x) ξ + (-1 : ℂ) * multiindexPartial α.val (g x) ξ) *
        normalizedSpatialPartial α.val a x ξ) = _
  ring

/-- The high-order (`k + |α| ≥ N`) terms of `taylorSymbolPolynomial N (∑_{k < N} b_k) a`, which
have global order `≤ -N`. -/
def parametrixHighPart (N : ℕ)
    (b0 a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (x ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ p ∈ (Finset.range N ×ˢ taylorIndexSet d N).filter
      (fun p => N ≤ p.1 + multiindexOrder p.2),
    taylorFactorialCoefficient p.2 *
      (multiindexPartial p.2 (parametrixTerm b0 a p.1 x) ξ *
        normalizedSpatialPartial p.2 a x ξ)

/-- `parametrixHighPart N b0 a` is globally in `S^{-N}_{1,0}`. -/
theorem isClassicalSymbol_parametrixHighPart {m : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {b0 a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb0 : IsClassicalSymbol (-m) b0) (hKb0 : HasCompactSpatialSupport b0 K)
    (ha : IsClassicalSymbol m a) (N : ℕ) :
    IsClassicalSymbol (-(N : ℝ)) (parametrixHighPart N b0 a) := by
  unfold parametrixHighPart
  apply IsClassicalSymbol.sum
  intro p hp
  have hge : N ≤ p.1 + multiindexOrder p.2 := (Finset.mem_filter.mp hp).2
  have hb_cl := (parametrixTerm_spec hb0 hKb0 ha p.1).1
  have hterm := ((hb_cl.multiindexPartial_frequency p.2).mul (ha.normalizedSpatialPartial p.2)).smul
    (taylorFactorialCoefficient p.2)
  have hord : ((-m - (p.1 : ℝ)) - ((∑ i : Fin d, p.2 i : ℕ) : ℝ)) + m ≤ -(N : ℝ) := by
    have hcast : (N : ℝ) ≤ (p.1 : ℝ) + ((∑ i : Fin d, p.2 i : ℕ) : ℝ) := by
      exact_mod_cast hge
    linarith
  exact hterm.mono hord

/-- **Exact finite Taylor cancellation**: at any `(x, ξ)` where `b0 x ξ * a x ξ = 1`, the
order-`N` Taylor polynomial of `(∑_{k < N} b_k)` with `a` equals `1 + parametrixHighPart N b0 a`! -/
theorem taylorSymbolPolynomial_parametrixSum_eq {m : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {b0 a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hb0 : IsClassicalSymbol (-m) b0) (hKb0 : HasCompactSpatialSupport b0 K)
    (ha : IsClassicalSymbol m a) {N : ℕ} (hN : 1 ≤ N)
    {x ξ : EuclideanSpace ℝ (Fin d)} (hinv : b0 x ξ * a x ξ = 1) :
    taylorSymbolPolynomial N (fun y η => ∑ k ∈ Finset.range N, parametrixTerm b0 a k y η) a x ξ =
      1 + parametrixHighPart N b0 a x ξ := by
  let term : ℕ → (Fin d → ℕ) → ℂ := fun k α =>
    taylorFactorialCoefficient α *
      (multiindexPartial α (parametrixTerm b0 a k x) ξ * normalizedSpatialPartial α a x ξ)
  have hterm0 : ∀ k : ℕ, term k 0 = parametrixTerm b0 a k x ξ * a x ξ := fun k => by
    dsimp only [term]
    simp only [taylorFactorialCoefficient, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one,
      inv_one, Complex.ofReal_one, one_mul, normalizedSpatialPartial, multiindexOrder,
      Finset.sum_const_zero, pow_zero, Pi.zero_def, multiindexPartial_zero]
  have hstart : taylorSymbolPolynomial N
      (fun y η => ∑ k ∈ Finset.range N, parametrixTerm b0 a k y η) a x ξ =
      ∑ p ∈ Finset.range N ×ˢ taylorIndexSet d N, term p.1 p.2 := by
    rw [taylorSymbolPolynomial_finset_sum_left (Finset.range N) N _ a x ξ
      (fun k _ => (parametrixTerm_spec hb0 hKb0 ha k).1.contDiff_frequency x)]
    have heq : ∀ k ∈ Finset.range N,
        taylorSymbolPolynomial N (parametrixTerm b0 a k) a x ξ =
          ∑ α ∈ taylorIndexSet d N, term k α := fun k _ => by
      unfold taylorSymbolPolynomial
      exact Finset.sum_coe_sort (taylorIndexSet d N) (fun α => term k α)
    rw [Finset.sum_congr rfl heq, ← Finset.sum_product']
  rw [hstart, ← Finset.sum_filter_add_sum_filter_not
    (Finset.range N ×ˢ taylorIndexSet d N)
    (fun p => p.1 + multiindexOrder p.2 < N)]
  have hhigh : (∑ p ∈ (Finset.range N ×ˢ taylorIndexSet d N).filter
      (fun p => ¬ (p.1 + multiindexOrder p.2 < N)), term p.1 p.2) =
      parametrixHighPart N b0 a x ξ := by
    unfold parametrixHighPart
    apply Finset.sum_congr
    · ext p; simp [not_lt]
    · intro p _; rfl
  rw [hhigh]
  congr 1
  -- Group the `< N` part by total order `r = p.1 + |p.2| ∈ Finset.range N`!
  let lowSet := (Finset.range N ×ˢ taylorIndexSet d N).filter
    (fun p => p.1 + multiindexOrder p.2 < N)
  have hfiber : (∑ p ∈ lowSet, term p.1 p.2) =
      ∑ r ∈ Finset.range N,
        ∑ p ∈ lowSet.filter (fun p => p.1 + multiindexOrder p.2 = r), term p.1 p.2 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) _
  rw [hfiber]
  -- Evaluate the `r = 0` fiber (equals `1`) and all `1 ≤ r < N` fibers (each equals `0`)!
  have h0_mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ h0_mem]
  have hr0 : (∑ p ∈ lowSet.filter (fun p => p.1 + multiindexOrder p.2 = 0), term p.1 p.2) = 1 := by
    have hsing : lowSet.filter (fun p => p.1 + multiindexOrder p.2 = 0) = {(0, (0 : Fin d → ℕ))} := by
      ext ⟨k, α⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Prod.mk.injEq, lowSet]
      constructor
      · rintro ⟨⟨⟨_, _⟩, _⟩, hsum⟩
        have hk0 : k = 0 := by omega
        have hα0 : α = 0 := by
          ext j
          have hle : α j ≤ multiindexOrder α :=
            Finset.single_le_sum (fun i _ => Nat.zero_le (α i)) (Finset.mem_univ j)
          show α j = 0; omega
        exact ⟨hk0, hα0⟩
      · rintro ⟨rfl, rfl⟩
        have hα_mem : (0 : Fin d → ℕ) ∈ taylorIndexSet d N := by
          rw [taylorIndexSet, Finset.mem_biUnion]
          refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Finset.mem_piAntidiag]
          exact ⟨by simp, fun _ _ => Finset.mem_univ _⟩
        have h0ord : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
        exact ⟨⟨⟨by omega, hα_mem⟩, by omega⟩, by omega⟩
    rw [hsing, Finset.sum_singleton, hterm0 0, parametrixTerm_zero, hinv]
  have hr_pos : ∑ r ∈ (Finset.range N).erase 0,
      ∑ p ∈ lowSet.filter (fun p => p.1 + multiindexOrder p.2 = r), term p.1 p.2 = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hr_ne, hr_lt⟩
    have hrN : r < N := Finset.mem_range.mp hr_lt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
    -- Split `S_{j+1}` into `p.1 = j + 1` (singleton `(j + 1, 0)`) and `p.1 ≠ j + 1`!
    rw [← Finset.sum_filter_add_sum_filter_not
      (lowSet.filter (fun p => p.1 + multiindexOrder p.2 = j + 1)) (fun p => p.1 = j + 1)]
    have htop : (lowSet.filter (fun p => p.1 + multiindexOrder p.2 = j + 1)).filter
        (fun p => p.1 = j + 1) = {(j + 1, (0 : Fin d → ℕ))} := by
      ext ⟨k, α⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        Prod.mk.injEq, lowSet]
      constructor
      · rintro ⟨⟨⟨⟨_, _⟩, _⟩, hsum⟩, rfl⟩
        refine ⟨rfl, ?_⟩
        ext i
        have hle : α i ≤ multiindexOrder α :=
          Finset.single_le_sum (fun l _ => Nat.zero_le (α l)) (Finset.mem_univ i)
        show α i = 0; omega
      · rintro ⟨rfl, rfl⟩
        have hα_mem : (0 : Fin d → ℕ) ∈ taylorIndexSet d N := by
          rw [taylorIndexSet, Finset.mem_biUnion]
          refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Finset.mem_piAntidiag]
          exact ⟨by simp, fun _ _ => Finset.mem_univ _⟩
        have h0ord : multiindexOrder (0 : Fin d → ℕ) = 0 := by simp [multiindexOrder]
        exact ⟨⟨⟨⟨hrN, hα_mem⟩, by omega⟩, by omega⟩, rfl⟩
    have hrest : (∑ p ∈ (lowSet.filter (fun p => p.1 + multiindexOrder p.2 = j + 1)).filter
        (fun p => ¬ (p.1 = j + 1)), term p.1 p.2) =
        ∑ k : Fin (j + 1),
          ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), term k.val α := by
      have hsig : (∑ k : Fin (j + 1),
          ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), term k.val α) =
          ∑ s ∈ (Finset.univ : Finset (Fin (j + 1))).sigma
            (fun k => Finset.piAntidiag Finset.univ (j + 1 - k.val)), term s.1.val s.2 :=
        Finset.sum_sigma' _ _ _
      rw [hsig]
      refine Finset.sum_bij
        (fun (p : ℕ × (Fin d → ℕ)) (hp : p ∈ (lowSet.filter (fun p => p.1 + multiindexOrder p.2 = j + 1)).filter
            (fun p => ¬ (p.1 = j + 1))) =>
          (⟨⟨p.1, by
            have h1 := (Finset.mem_filter.mp hp).1
            have h2 := (Finset.mem_filter.mp hp).2
            have h3 := (Finset.mem_filter.mp h1).2
            omega⟩, p.2⟩ : Σ k : Fin (j + 1), (Fin d → ℕ)))
        ?_ ?_ ?_ ?_
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).1
        have h2 := (Finset.mem_filter.mp hp).2
        have h3 := (Finset.mem_filter.mp h1).2
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_piAntidiag]
        exact ⟨by show multiindexOrder p.2 = j + 1 - p.1; omega, fun _ _ => Finset.mem_univ _⟩
      · intro p₁ _ p₂ _ heq
        have h1 : p₁.1 = p₂.1 := by
          have := congrArg Sigma.fst heq
          exact congrArg Fin.val this
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
        exact Prod.ext h1 h2
      · rintro ⟨k, α⟩ hmem
        rw [Finset.mem_sigma] at hmem
        have hα_ord : multiindexOrder α = j + 1 - k.val := (Finset.mem_piAntidiag.mp hmem.2).1
        have hα_mem : α ∈ taylorIndexSet d N := by
          rw [taylorIndexSet, Finset.mem_biUnion]
          refine ⟨multiindexOrder α, Finset.mem_range.mpr (by omega), ?_⟩
          rw [Finset.mem_piAntidiag]
          exact ⟨rfl, fun _ _ => Finset.mem_univ _⟩
        refine ⟨(k.val, α), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, lowSet]
        exact ⟨⟨⟨⟨lt_trans k.isLt hrN, hα_mem⟩, by omega⟩, by omega⟩, Nat.ne_of_lt k.isLt⟩
      · intro p _; rfl
    rw [htop, Finset.sum_singleton, hrest, hterm0 (j + 1), parametrixTerm_succ]
    calc
      -b0 x ξ * (∑ k : Fin (j + 1), ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), term k.val α) *
          a x ξ + (∑ k : Fin (j + 1), ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), term k.val α)
          = (1 - b0 x ξ * a x ξ) *
              (∑ k : Fin (j + 1), ∑ α ∈ Finset.piAntidiag Finset.univ (j + 1 - k.val), term k.val α) := by ring
      _ = 0 := by rw [hinv, sub_self, zero_mul]
  rw [hr0, hr_pos, add_zero]

/-- If a local classical symbol `e` agrees with a global symbol `g ∈ S^r_{1,0}` on the open
high-frequency conic region `U₁ × (Γ₁ ∩ {‖ξ‖ > R₀})`, then `e` has local order `≤ r` on `U₁ × Γ₁`! -/
theorem isLocalOrderLeInCone_of_eventuallyEq_highFreq
    {X : Opens (EuclideanSpace ℝ (Fin d))} {m₀ r R₀ : ℝ}
    {e g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}
    {U₁ Γ₁ : Set (EuclideanSpace ℝ (Fin d))}
    (he : IsLocalClassicalSymbol X m₀ e) (hg : IsClassicalSymbol r g)
    (hU₁ : IsOpen U₁) (hU₁X : U₁ ⊆ X) (hΓ₁ : IsPositiveCone Γ₁) (hΓ₁_open : IsOpen Γ₁)
    (hR₀ : 0 < R₀)
    (hagree : ∀ x ∈ U₁, ∀ ξ ∈ Γ₁, R₀ < ‖ξ‖ → e x ξ = g x ξ) :
    IsLocalOrderLeInCone X e r U₁ Γ₁ := by
  refine ⟨hU₁, hU₁X, hΓ₁, hΓ₁_open, fun K hK hKU₁ α β => ?_⟩
  obtain ⟨C₁, hC₁, hg_bd⟩ := hg.2 α β
  have hmp_cont : ContinuousOn (Function.uncurry (mixedPartial α β e))
      ((X : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ) :=
    (contDiffOn_mixedPartial (X.isOpen.prod isOpen_univ) he.1 α β).continuousOn
  have hKprod : IsCompact (K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R₀)) :=
    hK.prod (isCompact_closedBall 0 (2 * R₀))
  have hKsub : K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R₀) ⊆
      (X : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Set.univ :=
    fun z hz => ⟨hU₁X (hKU₁ hz.1), mem_univ _⟩
  have hcont_w : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      weight (-(r - (multiindexOrder β : ℝ))) z.2 * ‖mixedPartial α β e z.1 z.2‖)
      (K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R₀)) :=
    ((continuous_weight _).comp continuous_snd).continuousOn.mul
      (hmp_cont.mono hKsub).norm
  obtain ⟨B, hB⟩ := hKprod.exists_bound_of_continuousOn hcont_w
  refine ⟨max C₁ (max B 0), le_trans (le_max_right B 0) (le_max_right _ _), fun x hxK ξ hξΓ₁ => ?_⟩
  by_cases hξ : ‖ξ‖ ≤ 2 * R₀
  · have hz : (x, ξ) ∈ K ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * R₀) :=
      ⟨hxK, by simpa [mem_closedBall, dist_zero_right] using hξ⟩
    have h1 := (hB (x, ξ) hz).trans ((le_max_left B 0).trans (le_max_right C₁ _))
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))] at h1
    calc
      ‖mixedPartial α β e x ξ‖
          = weight (r - (multiindexOrder β : ℝ)) ξ *
              (weight (-(r - (multiindexOrder β : ℝ))) ξ * ‖mixedPartial α β e x ξ‖) := by
            rw [← mul_assoc, weight_mul_neg, one_mul]
      _ ≤ weight (r - (multiindexOrder β : ℝ)) ξ * max C₁ (max B 0) :=
            mul_le_mul_of_nonneg_left h1 (weight_nonneg _ _)
      _ = max C₁ (max B 0) * weight (r - (multiindexOrder β : ℝ)) ξ := mul_comm _ _
  · have hgt : R₀ < ‖ξ‖ := by linarith
    have hopen : IsOpen (U₁ ×ˢ (Γ₁ ∩ {η : EuclideanSpace ℝ (Fin d) | R₀ < ‖η‖})) :=
      hU₁.prod (hΓ₁_open.inter (isOpen_lt continuous_const continuous_norm))
    have hev : Function.uncurry e =ᶠ[𝓝 (x, ξ)] Function.uncurry g :=
      Filter.eventually_of_mem (hopen.mem_nhds ⟨hKU₁ hxK, hξΓ₁, hgt⟩) fun z hz =>
        hagree z.1 hz.1 z.2 hz.2.1 hz.2.2
    rw [mixedPartial_eq_of_eventuallyEq hev α β]
    exact (hg_bd x ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_nonneg _ _))

/-- **Lemma A.13 (neighborhood-localized microlocal parametrix)**:
Given `A ∈ Ψ^m_{1,0}(X)` satisfying the microlocal ellipticity lower bound `(A.9)` on `U × Γ`
around `(x₀, ξ₀)`, there exist a smaller open neighborhood `U₁ ⊆ U` of `x₀`, a proper open
subcone `Γ₁ ⋐ Γ` containing `ξ₀`, a compact set `K_Q ⊆ U`, an infinite parametrix
`Q ∈ Ψ^{-m}_{1,0}(X)` with `E = I - Q A` microlocally smoothing on `U₁ × Γ₁`, AND for every
integer `N ≥ 1` a finite parametrix `Q_N ∈ Ψ^{-m}_{1,0}(X)` with `E_N = I - Q_N A` of order
`≤ -N` on `U₁ × Γ₁`, all having `Q.symbol` / `Q_N.symbol` spatially supported in `K_Q ⊆ U`! -/
theorem lemma_A_13_in_nbhd {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hξ₀ : ξ₀ ≠ 0)
    {U Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hU_open : IsOpen U) (hx₀U : x₀ ∈ U) (hUX : U ⊆ X)
    (hΓ : IsPositiveCone Γ) (hΓ_open : IsOpen Γ) (hξ₀Γ : ξ₀ ∈ Γ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R)
    (hell : ∀ x ∈ U, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → c * weight m ξ ≤ ‖A.symbol x ξ‖) :
    ∃ (U₁ Γ₁ K_Q : Set (EuclideanSpace ℝ (Fin d)))
      (Q : ProperPDO X (-m)) (E : ProperPDO X 0),
      IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      IsPositiveCone Γ₁ ∧ IsOpen Γ₁ ∧ ξ₀ ∈ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧
      IsCompact K_Q ∧ K_Q ⊆ U ∧
      HasCompactSpatialSupport Q.symbol K_Q ∧
      E.op = LinearMap.id - Q.op.comp A.op ∧
      IsLocalOrderNegInfInCone X E.symbol U₁ Γ₁ ∧
      ∀ N : ℕ, 1 ≤ N →
        ∃ (Q_N : ProperPDO X (-m)) (E_N : ProperPDO X 0),
          HasCompactSpatialSupport Q_N.symbol K_Q ∧
          E_N.op = LinearMap.id - Q_N.op.comp A.op ∧
          IsLocalOrderLeInCone X E_N.symbol (-(N : ℝ)) U₁ Γ₁ := by
  -- Step 1: Spatial cutoffs `χ` (supported in `K_Q ⊆ U`, `= 1` on `U₁ ∋ x₀`) and `ρ_U` (`= 1` on `U_ρ ⊇ K_Q`)
  let U_opens : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U, hU_open⟩
  obtain ⟨χ', _, U₁, hU₁_open, hx₀U₁, hU₁U, hχ'1⟩ :=
    exists_cutoff_eq_one_near (Ω := U_opens) hx₀U
  let χ : 𝓓(X, ℂ) := extendTestCLM (show U_opens ≤ X from hUX) χ'
  let K_Q : Set (EuclideanSpace ℝ (Fin d)) := tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ)
  have hKQ_comp : IsCompact K_Q := χ.hasCompactSupport
  have hKQ_U : K_Q ⊆ U := χ'.tsupport_subset
  have hKQ_X : K_Q ⊆ X := hKQ_U.trans hUX
  have hχ1 : ∀ x ∈ U₁, χ x = 1 := hχ'1
  have hU₁_KQ : U₁ ⊆ K_Q := fun x hx =>
    subset_tsupport _ (Function.mem_support.mpr (by rw [hχ1 x hx]; exact one_ne_zero))
  obtain ⟨ρ_U', _, U_ρ, hUρ_open, hKQ_Uρ, hUρU, hρ'1⟩ :=
    exists_cutoff_eq_one_on_compact (Ω := U_opens) hKQ_comp hKQ_U
  let ρ_U : 𝓓(X, ℂ) := extendTestCLM (show U_opens ≤ X from hUX) ρ_U'
  have hρU1 : ∀ x ∈ U_ρ, ρ_U x = 1 := hρ'1
  let a_loc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := cutoffSymbol ρ_U A.symbol
  have ha_loc_cl : IsClassicalSymbol m a_loc := isClassicalSymbol_cutoffSymbol A.isLocalSymbol ρ_U
  have ha_loc_eq : ∀ x ∈ U_ρ, ∀ ξ, a_loc x ξ = A.symbol x ξ := fun x hx ξ => by
    dsimp only [a_loc]
    rw [cutoffSymbol_eq_mul_of_mem ρ_U A.symbol (hUX (hUρU hx)) ξ, hρU1 x hx, one_mul]
  -- Step 2: Conic high-frequency cutoff `κ` around `v₀ = normalize ξ₀`
  let v₀ : EuclideanSpace ℝ (Fin d) := NormedSpace.normalize ξ₀
  have hv₀_mem : v₀ ∈ Γ := by
    change ‖ξ₀‖⁻¹ • ξ₀ ∈ Γ
    exact hΓ hξ₀Γ (inv_pos.mpr (norm_pos_iff.mpr hξ₀))
  obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := Metric.isOpen_iff.mp hΓ_open v₀ hv₀_mem
  let δ : ℝ := min (δ' / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ'_pos) (by norm_num)
  have hδ_lt : δ < δ' := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ'_pos)
  let Γ₁ : Set (EuclideanSpace ℝ (Fin d)) :=
    {ξ : EuclideanSpace ℝ (Fin d) | ξ ≠ 0 ∧ dist (NormedSpace.normalize ξ) v₀ < δ / 2}
  have hξ₀Γ₁ : ξ₀ ∈ Γ₁ := ⟨hξ₀, by simp [v₀, half_pos hδ_pos]⟩
  have hΓ₁_cone : IsPositiveCone Γ₁ := by
    intro ξ ⟨hne, hdist⟩ t ht
    refine ⟨smul_ne_zero ht.ne' hne, ?_⟩
    rw [normalize_smul_pos ht]; exact hdist
  have hΓ₁_open : IsOpen Γ₁ := by
    rw [isOpen_iff_mem_nhds]
    intro ξ ⟨hne, hdist⟩
    have hcont : ContinuousAt (fun η : EuclideanSpace ℝ (Fin d) => dist (NormedSpace.normalize η) v₀) ξ :=
      ((contDiffAt_normalize hne).continuousAt).dist continuousAt_const
    exact Filter.inter_mem (isOpen_ne.mem_nhds hne)
      (hcont.eventually (gt_mem_nhds hdist))
  have hΓ₁_prop : IsProperSubcone Γ₁ Γ := by
    refine ⟨hΓ₁_cone, hΓ₁_open, hΓ, hΓ_open, ?_⟩
    have hsub : Γ₁ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
        closedBall v₀ δ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rintro v ⟨⟨_, hdist⟩, hvs⟩
      have hv1 : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hvs
      have hnv : NormedSpace.normalize v = v := by
        change ‖v‖⁻¹ • v = v; rw [hv1, inv_one, one_smul]
      rw [hnv] at hdist
      exact ⟨Metric.mem_closedBall.mpr (by linarith), hvs⟩
    have hcl_sub : closure (Γ₁ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆
        closedBall v₀ δ ∩ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      closure_minimal hsub (isClosed_closedBall.inter isClosed_sphere)
    refine hcl_sub.trans fun v ⟨hv_cb, _⟩ => hδ'_sub ?_
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hv_cb) hδ_lt)
  let R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hR_le_R₁ : R ≤ R₁ := le_max_left R 1
  let κ : EuclideanSpace ℝ (Fin d) → ℂ := conicHighFreqCutoff v₀ δ R₁
  have hκ_cl : IsClassicalSymbol 0 (fun (_ : EuclideanSpace ℝ (Fin d)) ξ => κ ξ) :=
    isClassicalSymbol_conicHighFreqCutoff v₀ δ hR₁_pos
  -- Step 3: Principal parametrix symbol `b0 x ξ := χ x * κ ξ * (a_loc x ξ)⁻¹ ∈ S^{-m}_{1,0}`
  let W : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    U_ρ ×ˢ (Γ ∩ {ξ : EuclideanSpace ℝ (Fin d) | R₁ < ‖ξ‖})
  have hW_open : IsOpen W :=
    hUρ_open.prod (hΓ_open.inter (isOpen_lt continuous_const continuous_norm))
  let S_ell : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    K_Q ×ˢ {ξ : EuclideanSpace ℝ (Fin d) |
      R₁ + R₁ / 2 ≤ ‖ξ‖ ∧ dist (NormedSpace.normalize ξ) v₀ ≤ δ}
  have hS_closed : IsClosed S_ell := by
    refine hKQ_comp.isClosed.prod ?_
    have hclosed_ann : IsClosed {ξ : EuclideanSpace ℝ (Fin d) | R₁ + R₁ / 2 ≤ ‖ξ‖} :=
      isClosed_le continuous_const continuous_norm
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro ξ hξ
    by_cases hlo : ‖ξ‖ < R₁ + R₁ / 2
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlo] with η hη hmem
      exact not_le_of_gt hη hmem.1
    · have hge : R₁ + R₁ / 2 ≤ ‖ξ‖ := not_lt.mp hlo
      have hne : ξ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hgt : δ < dist (NormedSpace.normalize ξ) v₀ := by
        by_contra hle; exact hξ ⟨hge, not_lt.mp hle⟩
      have hcont : ContinuousAt (fun η : EuclideanSpace ℝ (Fin d) => dist (NormedSpace.normalize η) v₀) ξ :=
        ((contDiffAt_normalize hne).continuousAt).dist continuousAt_const
      filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with η hη hmem
      exact not_le_of_gt hη hmem.2
  have hSW : S_ell ⊆ W := by
    rintro ⟨x, ξ⟩ ⟨hxK, hξ_ge, hξ_dist⟩
    have hξ_ge' : R₁ + R₁ / 2 ≤ ‖ξ‖ := hξ_ge
    have hξ_dist' : dist (NormedSpace.normalize ξ) v₀ ≤ δ := hξ_dist
    refine ⟨hKQ_Uρ hxK, ?_, show R₁ < ‖ξ‖ by linarith⟩
    have hξ_pos : 0 < ‖ξ‖ := by linarith
    have hnv_mem : NormedSpace.normalize ξ ∈ Γ :=
      hδ'_sub (Metric.mem_ball.mpr (lt_of_le_of_lt hξ_dist' hδ_lt))
    have hrec : ξ = ‖ξ‖ • NormedSpace.normalize ξ := by
      change ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ)
      rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    rw [hrec]
    exact hΓ hnv_mem hξ_pos
  have ha_ell_W : ∀ p ∈ W, c * weight m p.2 ≤ ‖a_loc p.1 p.2‖ := by
    rintro ⟨x, ξ⟩ ⟨hxUρ, hξΓ, hξR⟩
    have hξR' : R₁ < ‖ξ‖ := hξR
    rw [ha_loc_eq x hxUρ ξ]
    exact hell x (hUρU hxUρ) ξ hξΓ (by linarith)
  have ha_nz_W : ∀ p ∈ W, a_loc p.1 p.2 ≠ 0 := fun p hp => by
    have hpos : 0 < c * weight m p.2 := mul_pos hc (weight_pos m p.2)
    exact norm_pos_iff.mp (lt_of_lt_of_le hpos (ha_ell_W p hp))
  let ψ_cut : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x ξ => χ x * κ ξ
  have hχ_cl : IsClassicalSymbol 0 (fun x (_ : EuclideanSpace ℝ (Fin d)) => χ x) := by
    have h := isClassicalSymbol_cutoffSymbol (ProperPDO.id X).isLocalSymbol χ
    have heq : cutoffSymbol χ (ProperPDO.id X).symbol = fun x _ => χ x := by
      funext x ξ
      by_cases hx : x ∈ X
      · rw [cutoffSymbol_eq_mul_of_mem χ _ hx]
        change χ x * (1 : ℂ) = χ x
        rw [mul_one]
      · have hn : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℂ) := fun hm => hx (χ.tsupport_subset hm)
        rw [cutoffSymbol_eq_zero_of_notMem_tsupport χ _ hn, image_eq_zero_of_notMem_tsupport hn]
    rwa [heq] at h
  have hψ_cl : IsClassicalSymbol 0 ψ_cut := by
    have h := hχ_cl.mul hκ_cl
    simpa only [zero_add] using h
  have hψ_zero_compl : ∀ p ∉ S_ell, ψ_cut p.1 p.2 = 0 := by
    rintro ⟨x, ξ⟩ hnot
    dsimp only [ψ_cut]
    by_cases hx : x ∈ K_Q
    · by_cases hlo : ‖ξ‖ ≤ R₁ + R₁ / 2
      · dsimp only [κ]
        rw [conicHighFreqCutoff_eq_zero_of_norm_le v₀ δ hR₁_pos hlo, mul_zero]
      · have hgt : R₁ + R₁ / 2 < ‖ξ‖ := not_le.mp hlo
        have hdist : δ < dist (NormedSpace.normalize ξ) v₀ := by
          by_contra hle; exact hnot ⟨hx, hgt.le, not_lt.mp hle⟩
        have hdist' : δ ≤ ‖NormedSpace.normalize ξ - v₀‖ := by
          rw [← dist_eq_norm]; exact hdist.le
        dsimp only [κ, conicHighFreqCutoff]
        rw [if_neg (by linarith), angularBump_eq_zero hδ_pos hdist', Complex.ofReal_zero,
          mul_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let b0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ξ => ψ_cut x ξ * (a_loc x ξ)⁻¹
  have hb0_sm : ContDiff ℝ ∞ (Function.uncurry b0) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ W
    · exact (hψ_cl.1.contDiffAt).mul ((ha_loc_cl.1.contDiffAt).inv (ha_nz_W p hp))
    · have hpS : p ∉ S_ell := fun hm => hp (hSW hm)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      refine Filter.eventually_of_mem (hS_closed.isOpen_compl.mem_nhds hpS) fun z hz => ?_
      dsimp only [Function.uncurry, b0]
      rw [hψ_zero_compl z hz, zero_mul]
  have hinv_bd := exists_mixedPartial_inv_bound_on hc hW_open hSW ha_loc_cl.1.contDiffOn
    (fun α β => by
      obtain ⟨C, hC, hbd⟩ := ha_loc_cl.2 α β
      exact ⟨C, hC, fun p _ => hbd p.1 p.2⟩)
    (fun p hp => ha_ell_W p (hSW hp)) ha_nz_W
  have hb0_cl : IsClassicalSymbol (-m) b0 := by
    refine ⟨hb0_sm, fun α β => ?_⟩
    choose Cψ hCψ0 hCψ using hψ_cl.2
    choose Cinv hCinv0 hCinv using hinv_bd
    let C : ℝ := ((multiindexLeibnizTerms β).map fun q =>
      ((multiindexLeibnizTerms α).map fun p_i => Cψ p_i.1 q.1 * Cinv p_i.2 q.2).sum).sum
    have hC0 : 0 ≤ C := List.sum_nonneg fun y hy => by
      rcases List.mem_map.mp hy with ⟨q, _, rfl⟩
      exact List.sum_nonneg fun z hz => by
        rcases List.mem_map.mp hz with ⟨p_i, _, rfl⟩
        exact mul_nonneg (hCψ0 p_i.1 q.1) (hCinv0 p_i.2 q.2)
    refine ⟨C, hC0, fun x ξ => ?_⟩
    by_cases hp : (x, ξ) ∈ S_ell
    · have hinv_smW : ContDiffOn ℝ ∞ (Function.uncurry fun y η => (a_loc y η)⁻¹) W :=
        ha_loc_cl.1.contDiffOn.inv ha_nz_W
      rw [mixedPartial_mul_on hW_open hψ_cl.1.contDiffOn hinv_smW (hSW hp) α β]
      have hlist_bd : ∀ (l : List ((Fin d → ℕ) × (Fin d → ℕ)))
          (f : ((Fin d → ℕ) × (Fin d → ℕ)) → ℂ) (g : ((Fin d → ℕ) × (Fin d → ℕ)) → ℝ)
          (w : ℝ), (∀ q ∈ l, ‖f q‖ ≤ g q * w) → ‖(l.map f).sum‖ ≤ (l.map g).sum * w := by
        intro l f g w hall
        induction l with
        | nil => simp
        | cons q l' ih =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            exact (norm_add_le _ _).trans
              (add_le_add (hall q List.mem_cons_self)
                (ih fun r hr => hall r (List.mem_cons_of_mem q hr)))
      apply hlist_bd
      intro q hq
      apply hlist_bd
      intro p_i _
      rw [norm_mul]
      have hq_ord : (multiindexOrder q.1 : ℝ) + (multiindexOrder q.2 : ℝ) =
          (multiindexOrder β : ℝ) := by
        have hs : multiindexOrder q.1 + multiindexOrder q.2 = multiindexOrder β := by
          unfold multiindexOrder; rw [← Finset.sum_add_distrib]
          exact congrArg (fun γ : Fin d → ℕ => ∑ j, γ j) (multiindexLeibnizTerms_add β q hq)
        exact_mod_cast hs
      calc
        ‖mixedPartial p_i.1 q.1 ψ_cut x ξ‖ *
            ‖mixedPartial p_i.2 q.2 (fun y η => (a_loc y η)⁻¹) x ξ‖
            ≤ (Cψ p_i.1 q.1 * weight (0 - (multiindexOrder q.1 : ℝ)) ξ) *
                (Cinv p_i.2 q.2 * weight (-m - (multiindexOrder q.2 : ℝ)) ξ) :=
              mul_le_mul (hCψ p_i.1 q.1 x ξ) (hCinv p_i.2 q.2 (x, ξ) hp) (norm_nonneg _)
                (mul_nonneg (hCψ0 p_i.1 q.1) (weight_nonneg _ _))
        _ = (Cψ p_i.1 q.1 * Cinv p_i.2 q.2) *
              (weight (0 - (multiindexOrder q.1 : ℝ)) ξ *
                weight (-m - (multiindexOrder q.2 : ℝ)) ξ) := by ring
        _ = (Cψ p_i.1 q.1 * Cinv p_i.2 q.2) * weight (-m - (multiindexOrder β : ℝ)) ξ := by
              rw [← weight_add]; congr 2; linarith
    · have hev : Function.uncurry b0 =ᶠ[𝓝 (x, ξ)]
          Function.uncurry (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) :=
        Filter.eventually_of_mem (hS_closed.isOpen_compl.mem_nhds hp) fun z hz => by
          dsimp only [Function.uncurry, b0]; rw [hψ_zero_compl z hz, zero_mul]
      rw [mixedPartial_eq_of_eventuallyEq hev α β]
      have h0 : mixedPartial α β (fun _ _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) x ξ = 0 := by
        rw [mixedPartial]
        have hf0 : (fun y : EuclideanSpace ℝ (Fin d) =>
            multiindexPartial β (fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℂ)) ξ) =
            fun _ => 0 := by
          funext y; exact congrFun (multiindexPartial_zero_function β) ξ
        rw [hf0]
        exact congrFun (multiindexPartial_zero_function α) x
      rw [h0, norm_zero]
      exact mul_nonneg hC0 (weight_nonneg _ _)
  have hKb0 : HasCompactSpatialSupport b0 K_Q := ⟨hKQ_comp, fun x hx ξ => by
    dsimp only [b0, ψ_cut]
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]⟩
  have hb0_inv : ∀ x ∈ U₁, ∀ ξ ∈ Γ₁, 2 * R₁ < ‖ξ‖ → b0 x ξ * a_loc x ξ = 1 := by
    intro x hxU₁ ξ hξΓ₁ hξ_hi
    dsimp only [b0, ψ_cut, κ]
    have hκ1 : conicHighFreqCutoff v₀ δ R₁ ξ = 1 := by
      rw [conicHighFreqCutoff_eq_angularBump_of_norm_ge v₀ δ hR₁_pos hξ_hi.le,
        angularBump_eq_one hδ_pos (by rw [← dist_eq_norm]; exact hξΓ₁.2.le), Complex.ofReal_one]
    have hxUρ : x ∈ U_ρ := hKQ_Uρ (hU₁_KQ hxU₁)
    have hξΓ : ξ ∈ Γ := by
      have hξ_pos : 0 < ‖ξ‖ := by linarith
      have hnv : NormedSpace.normalize ξ ∈ Γ :=
        hδ'_sub (Metric.mem_ball.mpr (lt_trans hξΓ₁.2 (lt_trans (half_lt_self hδ_pos) hδ_lt)))
      have hrec : ξ = ‖ξ‖ • NormedSpace.normalize ξ := by
        change ξ = ‖ξ‖ • (‖ξ‖⁻¹ • ξ)
        rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      rw [hrec]; exact hΓ hnv hξ_pos
    rw [hχ1 x hxU₁, hκ1, one_mul, one_mul,
      inv_mul_cancel₀ (ha_nz_W (x, ξ) ⟨hxUρ, hξΓ, show R₁ < ‖ξ‖ by linarith⟩)]
  -- Step 4: Recursive terms `b_rec` and Borel asymptotic sum `b_inf`
  let b_rec := parametrixTerm b0 a_loc
  have hb_rec_spec := parametrixTerm_spec hb0_cl hKb0 ha_loc_cl
  obtain ⟨b_inf, hb_inf_cl, hb_inf_K, hb_inf_rem⟩ :=
    exists_borel_asymptotic_sum b_rec (fun j => (hb_rec_spec j).1) (fun j => (hb_rec_spec j).2)
  -- Step 5: Construct infinite parametrix `Q` and `E = I - Q A`
  let Q : ProperPDO X (-m) :=
    ProperPDO.ofCompactSymbol hb_inf_cl hb_inf_K hKQ_X ρ_U U_ρ hUρ_open hKQ_Uρ hρU1
  obtain ⟨η_b, W_b, QA, _, hKQ_Wb, _, hηb1, hQA_op, hQA_sym⟩ :=
    exists_compCompactLeft hb_inf_cl hb_inf_K hKQ_X ρ_U U_ρ hUρ_open hKQ_Uρ hρU1 A
  let QA_0 : ProperPDO X 0 := ProperPDO.ofOrderLe (show -m + m ≤ 0 by linarith) QA
  let E : ProperPDO X 0 := ProperPDO.sub (ProperPDO.id X) QA_0
  have hE_op : E.op = LinearMap.id - Q.op.comp A.op := by
    change LinearMap.id - QA.op = _; rw [hQA_op]
  have hE_negInf : IsLocalOrderNegInfInCone X E.symbol U₁ Γ₁ := by
    intro r
    let N : ℕ := max 1 ⌈r⌉₊
    have hN1 : 1 ≤ N := le_max_left 1 _
    have hrN : -(N : ℝ) ≤ -r := by
      have : r ≤ (N : ℝ) := (Nat.le_ceil r).trans (Nat.cast_le.mpr (le_max_right 1 _))
      linarith
    let q_N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun x ξ => ∑ j ∈ Finset.range N, b_rec j x ξ
    let g_N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
      fun x ξ =>
        -parametrixHighPart N b0 a_loc x ξ -
        taylorSymbolPolynomial N (fun y η => b_inf y η - q_N y η) a_loc x ξ -
        classicalCompositionRemainder N (-m) b_inf a_loc x ξ
    have hg_N_cl : IsClassicalSymbol (-r) g_N := by
      have h1 : IsClassicalSymbol (-(N : ℝ)) (fun x ξ => -parametrixHighPart N b0 a_loc x ξ) := by
        have h := (isClassicalSymbol_parametrixHighPart hb0_cl hKb0 ha_loc_cl N).smul (-1 : ℂ)
        have heq : (fun x ξ => (-1 : ℂ) * parametrixHighPart N b0 a_loc x ξ) =
            fun x ξ => -parametrixHighPart N b0 a_loc x ξ := by funext x ξ; ring
        rwa [heq] at h
      have h2 : IsClassicalSymbol (-(N : ℝ))
          (fun x ξ => -taylorSymbolPolynomial N (fun y η => b_inf y η - q_N y η) a_loc x ξ) := by
        have h := (((hb_inf_rem N hN1).taylorSymbolPolynomial ha_loc_cl N).mono
          (show (-m - (N : ℝ)) + m ≤ -(N : ℝ) by linarith)).smul (-1 : ℂ)
        have heq : (fun x ξ => (-1 : ℂ) *
            taylorSymbolPolynomial N (fun y η => b_inf y η - q_N y η) a_loc x ξ) =
            fun x ξ => -taylorSymbolPolynomial N (fun y η => b_inf y η - q_N y η) a_loc x ξ := by
          funext x ξ; ring
        rwa [heq] at h
      have h3 : IsClassicalSymbol (-(N : ℝ))
          (fun x ξ => -classicalCompositionRemainder N (-m) b_inf a_loc x ξ) := by
        have h := ((isClassicalSymbol_classicalCompositionRemainder hb_inf_cl ha_loc_cl N).mono
          (show -m + m - (N : ℝ) ≤ -(N : ℝ) by linarith)).smul (-1 : ℂ)
        have heq : (fun x ξ => (-1 : ℂ) * classicalCompositionRemainder N (-m) b_inf a_loc x ξ) =
            fun x ξ => -classicalCompositionRemainder N (-m) b_inf a_loc x ξ := by
          funext x ξ; ring
        rwa [heq] at h
      have hsum := (h1.add h2).add h3
      have heq : (fun x ξ => (-parametrixHighPart N b0 a_loc x ξ +
          -taylorSymbolPolynomial N (fun y η => b_inf y η - q_N y η) a_loc x ξ) +
          -classicalCompositionRemainder N (-m) b_inf a_loc x ξ) = g_N := by
        funext x ξ; dsimp only [g_N]; ring
      rw [heq] at hsum
      exact hsum.mono hrN
    refine isLocalOrderLeInCone_of_eventuallyEq_highFreq E.isLocalSymbol hg_N_cl
      hU₁_open (hU₁U.trans hUX) hΓ₁_cone hΓ₁_open (show 0 < 2 * R₁ by positivity) ?_
    intro x hxU₁ ξ hξΓ₁ hξ_hi
    change (1 : ℂ) - QA.symbol x ξ = g_N x ξ
    rw [hQA_sym, cutoffSymbol_eq_mul_of_mem η_b _ (hUX (hU₁U hxU₁)) ξ,
      hηb1 x (hKQ_Wb (hU₁_KQ hxU₁)), one_mul,
      classicalCompositionSymbol_taylor_expansion N x ξ]
    have hqN_sm : ContDiff ℝ ∞ (q_N x) :=
      ContDiff.sum fun j _ => (hb_rec_spec j).1.contDiff_frequency x
    have htsub := taylorSymbolPolynomial_sub_left N b_inf q_N a_loc x ξ
      (hb_inf_cl.contDiff_frequency x) hqN_sm
    have hcancel := taylorSymbolPolynomial_parametrixSum_eq hb0_cl hKb0 ha_loc_cl hN1
      (hb0_inv x hxU₁ ξ hξΓ₁ hξ_hi)
    dsimp only [g_N, q_N, b_rec, a_loc] at htsub hcancel ⊢
    linear_combination htsub - hcancel
  -- Step 6: Finite parametrices `Q_N` and `E_N = I - Q_N A` for every `N ≥ 1`
  refine ⟨U₁, Γ₁, K_Q, Q, E,
    hU₁_open, hx₀U₁, hU₁U,
    hΓ₁_cone, hΓ₁_open, hξ₀Γ₁, hΓ₁_prop,
    hKQ_comp, hKQ_U, hb_inf_K, hE_op, hE_negInf, ?_⟩
  intro N hN1
  let q_N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ξ => ∑ j ∈ Finset.range N, b_rec j x ξ
  have hqN_cl : IsClassicalSymbol (-m) q_N := by
    apply IsClassicalSymbol.sum (Finset.range N)
    intro j _
    exact (hb_rec_spec j).1.mono (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hqN_K : HasCompactSpatialSupport q_N K_Q :=
    ⟨hKQ_comp, fun x hx ξ => Finset.sum_eq_zero fun j _ => (hb_rec_spec j).2.2 x hx ξ⟩
  let Q_N : ProperPDO X (-m) :=
    ProperPDO.ofCompactSymbol hqN_cl hqN_K hKQ_X ρ_U U_ρ hUρ_open hKQ_Uρ hρU1
  obtain ⟨η_N, W_N, QA_N, _, hKQ_WN, _, hηN1, hQAN_op, hQAN_sym⟩ :=
    exists_compCompactLeft hqN_cl hqN_K hKQ_X ρ_U U_ρ hUρ_open hKQ_Uρ hρU1 A
  let QA_N0 : ProperPDO X 0 := ProperPDO.ofOrderLe (show -m + m ≤ 0 by linarith) QA_N
  let E_N : ProperPDO X 0 := ProperPDO.sub (ProperPDO.id X) QA_N0
  refine ⟨Q_N, E_N, hqN_K, by change LinearMap.id - QA_N.op = _; rw [hQAN_op], ?_⟩
  let g_N : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ξ =>
      -parametrixHighPart N b0 a_loc x ξ -
      classicalCompositionRemainder N (-m) q_N a_loc x ξ
  have hg_N_cl : IsClassicalSymbol (-(N : ℝ)) g_N := by
    have h1 : IsClassicalSymbol (-(N : ℝ)) (fun x ξ => -parametrixHighPart N b0 a_loc x ξ) := by
      have h := (isClassicalSymbol_parametrixHighPart hb0_cl hKb0 ha_loc_cl N).smul (-1 : ℂ)
      have heq : (fun x ξ => (-1 : ℂ) * parametrixHighPart N b0 a_loc x ξ) =
          fun x ξ => -parametrixHighPart N b0 a_loc x ξ := by funext x ξ; ring
      rwa [heq] at h
    have h2 : IsClassicalSymbol (-(N : ℝ))
        (fun x ξ => -classicalCompositionRemainder N (-m) q_N a_loc x ξ) := by
      have h := ((isClassicalSymbol_classicalCompositionRemainder hqN_cl ha_loc_cl N).mono
        (show -m + m - (N : ℝ) ≤ -(N : ℝ) by linarith)).smul (-1 : ℂ)
      have heq : (fun x ξ => (-1 : ℂ) * classicalCompositionRemainder N (-m) q_N a_loc x ξ) =
          fun x ξ => -classicalCompositionRemainder N (-m) q_N a_loc x ξ := by
        funext x ξ; ring
      rwa [heq] at h
    have hsum := h1.add h2
    have heq : (fun x ξ => -parametrixHighPart N b0 a_loc x ξ +
        -classicalCompositionRemainder N (-m) q_N a_loc x ξ) = g_N := by
      funext x ξ; dsimp only [g_N]; ring
    rwa [heq] at hsum
  refine isLocalOrderLeInCone_of_eventuallyEq_highFreq E_N.isLocalSymbol hg_N_cl
    hU₁_open (hU₁U.trans hUX) hΓ₁_cone hΓ₁_open (show 0 < 2 * R₁ by positivity) ?_
  intro x hxU₁ ξ hξΓ₁ hξ_hi
  change (1 : ℂ) - QA_N.symbol x ξ = g_N x ξ
  rw [hQAN_sym, cutoffSymbol_eq_mul_of_mem η_N _ (hUX (hU₁U hxU₁)) ξ,
    hηN1 x (hKQ_WN (hU₁_KQ hxU₁)), one_mul,
    classicalCompositionSymbol_taylor_expansion N x ξ]
  have hcancel := taylorSymbolPolynomial_parametrixSum_eq hb0_cl hKb0 ha_loc_cl hN1
    (hb0_inv x hxU₁ ξ hξΓ₁ hξ_hi)
  dsimp only [g_N, q_N, b_rec, a_loc] at hcancel ⊢
  linear_combination -hcancel

/-- **Lemma A.13 (Microlocal parametrix)**:
If `A ∈ Ψ^m_{1,0}(X)` is microlocally elliptic at `(x₀, ξ₀)` (on `U × Γ`), then there exist a
smaller product neighborhood `U₁ × Γ₁` of `(x₀, ξ₀)`, a properly supported parametrix
`Q ∈ Ψ^{-m}_{1,0}(X)` with symbol spatially supported in a compact subset of `U` such that
`E = I - Q A` is microlocally smoothing on `U₁ × Γ₁`, and for each integer `N ≥ 1` a finite
parametrix `Q_N ∈ Ψ^{-m}_{1,0}(X)` with symbol spatially supported in `U` such that
`E_N = I - Q_N A` has order `-N` on `U₁ × Γ₁`. -/
theorem lemma_A_13 {X : Opens (EuclideanSpace ℝ (Fin d))} {m : ℝ}
    (A : ProperPDO X m) {x₀ ξ₀ : EuclideanSpace ℝ (Fin d)}
    (hell : IsMicrolocallyElliptic X m A.symbol x₀ ξ₀) :
    ∃ (U Γ U₁ Γ₁ K_Q : Set (EuclideanSpace ℝ (Fin d)))
      (Q : ProperPDO X (-m)) (E : ProperPDO X 0),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ X ∧ IsPositiveCone Γ ∧ IsOpen Γ ∧ ξ₀ ∈ Γ ∧
      IsOpen U₁ ∧ x₀ ∈ U₁ ∧ U₁ ⊆ U ∧
      IsPositiveCone Γ₁ ∧ IsOpen Γ₁ ∧ ξ₀ ∈ Γ₁ ∧ IsProperSubcone Γ₁ Γ ∧
      IsCompact K_Q ∧ K_Q ⊆ U ∧
      HasCompactSpatialSupport Q.symbol K_Q ∧
      E.op = LinearMap.id - Q.op.comp A.op ∧
      IsLocalOrderNegInfInCone X E.symbol U₁ Γ₁ ∧
      IsMicrolocallySmoothingAt E x₀ ξ₀ ∧
      ∀ N : ℕ, 1 ≤ N →
        ∃ (Q_N : ProperPDO X (-m)) (E_N : ProperPDO X 0),
          HasCompactSpatialSupport Q_N.symbol K_Q ∧
          E_N.op = LinearMap.id - Q_N.op.comp A.op ∧
          IsLocalOrderLeInCone X E_N.symbol (-(N : ℝ)) U₁ Γ₁ := by
  rcases hell with ⟨_, hξ₀, U, Γ, hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ, c, R, hc, hR, hbd⟩
  obtain ⟨U₁, Γ₁, K_Q, Q, E, hU₁_open, hx₀U₁, hU₁U, hΓ₁, hΓ₁_open, hξ₀Γ₁, hΓ₁_prop,
    hKQ_comp, hKQ_U, hKQ_Q, hE_op, hE_negInf, hfin⟩ :=
    lemma_A_13_in_nbhd A hξ₀ hU_open hx₀U hUX hΓ hΓ_open hξ₀Γ hc hR hbd
  exact ⟨U, Γ, U₁, Γ₁, K_Q, Q, E,
    hU_open, hx₀U, hUX, hΓ, hΓ_open, hξ₀Γ,
    hU₁_open, hx₀U₁, hU₁U, hΓ₁, hΓ₁_open, hξ₀Γ₁, hΓ₁_prop,
    hKQ_comp, hKQ_U, hKQ_Q, hE_op, hE_negInf, ⟨U₁, Γ₁, hx₀U₁, hξ₀Γ₁, hE_negInf⟩, hfin⟩

end Barron.Microlocal

end

