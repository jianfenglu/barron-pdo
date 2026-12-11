module

public import Barron.Approximation.Maurey
public import Barron.Wiener.DifferentialOperator
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Remark 1.4: Shallow ReLU neural network approximation in `H¹(Ω)`

This module formalizes Remark 1.4 (p. 3 of the pinned manuscript) under the
author ruling `Q-REAL` (`docs/ERRATA-AND-DEVIATIONS.md`): real-valued solutions
of uniformly elliptic second-order PDEs in `B⁰(ℝ^d)` lie in `B²(ℝ^d)` by
Corollary 1.3 / Corollary 4.5, and every real-valued function `u ∈ B²(ℝ^d)` can
be approximated on any bounded domain `Ω ⊂ ℝ^d` by an `n`-neuron real shallow
ReLU network
`u_n(x) = ∑_{j=1}^n β_j σ(w_j · x + b_j)` (`σ(t) = max(0, t)`, `β_j, b_j ∈ ℝ`,
`w_j ∈ ℝ^d`) with `H¹(Ω)` error at most `C_{Ω,d} n^{-1/2} ‖u‖_{B²}`.

We prove the Siegel–Xu [26, Corollary 1] `H¹(Ω)` bound from first principles
using:
1. the exact 1D FTC ReLU representation of `cos(r z + θ)` and `-r sin(r z + θ)`
   on `(-R, R)`,
2. the continuous ReLU atom embedding into the real Hilbert space
   `H¹(Ω) := WithLp 2 (L²(Ω; ℝ) × L²(Ω; ℝ^d))`,
3. Maurey's empirical approximation lemma (`Barron.Approximation.exists_maurey_average`).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff BoundedContinuousFunction SchwartzMap RealInnerProductSpace

namespace Barron.Approximation

open Fourier FourierRadon Symbol Operator Parametrix Differential Wiener

variable {d : ℕ}

/-! ### ReLU activation, ridge neurons, and a.e. gradients -/

/-- The ReLU activation function `σ(t) = max(0, t)`. -/
def relu (t : ℝ) : ℝ := max 0 t

/-- The right/a.e. derivative of ReLU: `1` on `(0, ∞)` and `0` on `(-∞, 0]`. -/
def reluDeriv (t : ℝ) : ℝ := if 0 < t then 1 else 0

/-- A single ReLU ridge neuron `x ↦ σ(w · x + b)`. -/
def reluNeuron (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  relu (inner ℝ w x + b)

/-- The a.e. classical gradient of a single ReLU ridge neuron. -/
def reluNeuronGrad (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  reluDeriv (inner ℝ w x + b) • w

/-- A two-layer (shallow) ReLU network with `n` hidden neurons and real parameters. -/
def shallowReLUNetwork (n : ℕ) (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin n, β j * relu (inner ℝ (w j) x + b j)

/-- The a.e. classical gradient of a shallow ReLU network. -/
def shallowReLUNetworkGrad (n : ℕ) (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d))
    (b : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin n, β j • reluNeuronGrad (w j) (b j) x

theorem relu_nonneg (t : ℝ) : 0 ≤ relu t := le_max_left 0 t

theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t := max_eq_right ht

theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 := max_eq_left ht

theorem continuous_relu : Continuous relu := continuous_const.max continuous_id

theorem continuous_reluNeuron (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Continuous (reluNeuron w b) :=
  continuous_relu.comp ((continuous_const.inner continuous_id).add continuous_const)

theorem measurable_reluDeriv : Measurable reluDeriv :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

theorem measurable_reluNeuronGrad (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    Measurable (reluNeuronGrad w b) :=
  (measurable_reluDeriv.comp ((continuous_const.inner continuous_id).add continuous_const).measurable).smul
    measurable_const

theorem norm_reluNeuron_le (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖reluNeuron w b x‖ ≤ ‖w‖ * ‖x‖ + |b| := by
  unfold reluNeuron
  rw [Real.norm_of_nonneg (relu_nonneg _)]
  unfold relu
  apply max_le
  · positivity
  · calc
      inner ℝ w x + b ≤ |inner ℝ w x| + |b| := add_le_add (le_abs_self _) (le_abs_self _)
      _ ≤ ‖w‖ * ‖x‖ + |b| := by
          gcongr
          exact abs_real_inner_le_norm w x

theorem norm_reluNeuronGrad_le (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖reluNeuronGrad w b x‖ ≤ ‖w‖ := by
  unfold reluNeuronGrad reluDeriv
  split_ifs
  · rw [one_smul]
  · rw [zero_smul, norm_zero]
    exact norm_nonneg w

/-- Away from the kink hyperplane `{x | w · x + b = 0}`, a ReLU neuron is
Fréchet differentiable with gradient `reluNeuronGrad w b x`. -/
theorem hasFDerivAt_reluNeuron_of_ne_zero (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : inner ℝ w x + b ≠ 0) :
    HasFDerivAt (reluNeuron w b) (innerSL ℝ (reluNeuronGrad w b x)) x := by
  have haff : Continuous (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ w y + b) :=
    (continuous_const.inner continuous_id).add continuous_const
  have haff_fderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => inner ℝ w y + b)
      (innerSL ℝ w) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => innerSL ℝ w y) (innerSL ℝ w) x :=
      (innerSL ℝ w).hasFDerivAt
    simpa only [innerSL_apply_apply] using h1.add_const b
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | inner ℝ w y + b < 0} :=
      isOpen_lt haff continuous_const
    have hev : reluNeuron w b =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hlt] with y hy
      exact relu_of_nonpos hy.le
    have hgrad : reluNeuronGrad w b x = 0 := by
      unfold reluNeuronGrad reluDeriv
      rw [if_neg (not_lt.mpr hlt.le), zero_smul]
    rw [hgrad, map_zero]
    exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin d) | 0 < inner ℝ w y + b} :=
      isOpen_lt continuous_const haff
    have hev : reluNeuron w b =ᶠ[𝓝 x] (fun y => inner ℝ w y + b) := by
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact relu_of_nonneg hy.le
    have hgrad : reluNeuronGrad w b x = w := by
      unfold reluNeuronGrad reluDeriv
      rw [if_pos hgt, one_smul]
    rw [hgrad]
    exact haff_fderiv.congr_of_eventuallyEq hev

/-- For nonzero `w`, the kink hyperplane `{x | w · x + b = 0}` has Lebesgue measure zero. -/
theorem measure_hyperplane_eq_zero {w : EuclideanSpace ℝ (Fin d)} (hw : w ≠ 0) (b : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) | inner ℝ w x + b = 0} = 0 := by
  let S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {x | inner ℝ w x + b = 0}
      smul_vsub_vadd_mem := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
        simp only [Set.mem_setOf_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
        rw [inner_add_right, real_inner_smul_right, inner_sub_right]
        have h1 : inner ℝ w p₁ - inner ℝ w p₂ = 0 := by linarith
        rw [h1, mul_zero, zero_add]
        exact hp₃ }
  have hne_top : S ≠ ⊤ := by
    intro htop
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := by rw [htop]; trivial
    have hw_mem : w ∈ S := by rw [htop]; trivial
    change inner ℝ w (0 : EuclideanSpace ℝ (Fin d)) + b = 0 at h0
    change inner ℝ w w + b = 0 at hw_mem
    rw [inner_zero_right, zero_add] at h0
    rw [h0, add_zero, real_inner_self_eq_norm_sq] at hw_mem
    have hwn0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    exact hwn0 (sq_eq_zero_iff.mp hw_mem)
  exact Measure.addHaar_affineSubspace (volume : Measure (EuclideanSpace ℝ (Fin d))) S hne_top

/-- Every ReLU neuron is Fréchet differentiable almost everywhere with gradient
`reluNeuronGrad w b`. -/
theorem ae_hasFDerivAt_reluNeuron (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt (reluNeuron w b) (innerSL ℝ (reluNeuronGrad w b x)) x := by
  by_cases hw : w = 0
  · subst hw
    refine ae_of_all _ fun x => ?_
    have hfn : reluNeuron (0 : EuclideanSpace ℝ (Fin d)) b = fun _ => relu b := by
      funext y
      simp only [reluNeuron, inner_zero_left, zero_add]
    have hgrad : reluNeuronGrad (0 : EuclideanSpace ℝ (Fin d)) b x = 0 := by
      simp only [reluNeuronGrad, smul_zero]
    rw [hfn, hgrad, map_zero]
    exact hasFDerivAt_const (relu b) x
  · have hnull := measure_hyperplane_eq_zero hw b
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    exact hasFDerivAt_reluNeuron_of_ne_zero w b hx

/-- Every shallow ReLU network is Fréchet differentiable almost everywhere with
gradient `shallowReLUNetworkGrad`. -/
theorem ae_hasFDerivAt_shallowReLUNetwork (n : ℕ) (β : Fin n → ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt (shallowReLUNetwork n β w b)
        (innerSL ℝ (shallowReLUNetworkGrad n β w b x)) x := by
  have hall : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ j : Fin n, HasFDerivAt (reluNeuron (w j) (b j))
        (innerSL ℝ (reluNeuronGrad (w j) (b j) x)) x :=
    ae_all_iff.mpr fun j => ae_hasFDerivAt_reluNeuron (w j) (b j)
  filter_upwards [hall] with x hx
  have hsum : HasFDerivAt (fun y => ∑ j : Fin n, β j * reluNeuron (w j) (b j) y)
      (∑ j : Fin n, β j • innerSL ℝ (reluNeuronGrad (w j) (b j) x)) x :=
    HasFDerivAt.fun_sum fun j _ => (hx j).const_mul (β j)
  have hclm : (∑ j : Fin n, β j • innerSL ℝ (reluNeuronGrad (w j) (b j) x)) =
      innerSL ℝ (shallowReLUNetworkGrad n β w b x) := by
    ext v
    simp only [shallowReLUNetworkGrad, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, sum_inner,
      real_inner_smul_left]
  rwa [hclm] at hsum

/-! ### 1D exact ReLU integral representation of cosine and sine -/

/-- Exact 1D FTC ReLU representation of `cos(r z + θ)` for `|z| < R`. -/
theorem cos_eq_relu_integral {R : ℝ} (r θ z : ℝ) (hz : |z| < R) :
    Real.cos (r * z + θ) =
      Real.cos (-r * R + θ) * relu 1 +
      (-r * Real.sin (-r * R + θ)) * relu (z + R) +
      ∫ s in Set.Icc (-R) R, (-r ^ 2 * Real.cos (r * s + θ)) * relu (z - s) := by
  have hlt1 : -R < z := (abs_lt.mp hz).1
  have hlt2 : z < R := (abs_lt.mp hz).2
  have h1 : relu 1 = 1 := relu_of_nonneg zero_le_one
  have h2 : relu (z + R) = z + R := relu_of_nonneg (by linarith)
  rw [h1, mul_one, h2]
  let f : ℝ → ℝ := fun s => (-r ^ 2 * Real.cos (r * s + θ)) * relu (z - s)
  have hf_cont : Continuous f :=
    (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).mul
      (continuous_relu.comp (continuous_const.sub continuous_id))
  have hIcc : ∫ s in Set.Icc (-R) R, f s = ∫ s in (-R)..R, f s := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hsplit : ∫ s in (-R)..R, f s = (∫ s in (-R)..z, f s) + (∫ s in z..R, f s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-R) z) (hf_cont.intervalIntegrable z R)).symm
  have hright : ∫ s in z..R, f s = 0 := by
    rw [intervalIntegral.integral_of_le hlt2.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
    have hzs : z - s ≤ 0 := by linarith [hs.1]
    simp only [f, relu_of_nonpos hzs, mul_zero]
  have hleft : ∫ s in (-R)..z, f s =
      ∫ s in (-R)..z, (-r ^ 2 * Real.cos (r * s + θ)) * (z - s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hlt1.le] at hs
    simp only [f, relu_of_nonneg (by linarith [hs.2] : 0 ≤ z - s)]
  let G : ℝ → ℝ := fun s => (-r * Real.sin (r * s + θ)) * (z - s) + Real.cos (r * s + θ)
  have hG_deriv : ∀ s ∈ Set.uIcc (-R) z,
      HasDerivAt G ((-r ^ 2 * Real.cos (r * s + θ)) * (z - s)) s := by
    intro s _
    have hlin : HasDerivAt (fun t => r * t + θ) r s := by
      simpa only [mul_one, add_zero] using ((hasDerivAt_id s).const_mul r).add_const θ
    have hsin : HasDerivAt (fun t => -r * Real.sin (r * t + θ)) (-r ^ 2 * Real.cos (r * s + θ)) s := by
      have h := (Real.hasDerivAt_sin (r * s + θ)).comp s hlin
      convert h.const_mul (-r) using 1
      ring
    have hcos : HasDerivAt (fun t => Real.cos (r * t + θ)) (-r * Real.sin (r * s + θ)) s := by
      have h := (Real.hasDerivAt_cos (r * s + θ)).comp s hlin
      convert h using 1
      ring
    have hsub : HasDerivAt (fun t => z - t) (-1) s := by
      simpa only [zero_sub] using (hasDerivAt_const s z).sub (hasDerivAt_id s)
    have htot := (hsin.mul hsub).add hcos
    convert htot using 1
    ring
  have hftc : ∫ s in (-R)..z, (-r ^ 2 * Real.cos (r * s + θ)) * (z - s) = G z - G (-R) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv ?_
    exact ((continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))).mul
      (continuous_const.sub continuous_id)).intervalIntegrable (-R) z
  change Real.cos (r * z + θ) =
    Real.cos (-r * R + θ) + (-r * Real.sin (-r * R + θ)) * (z + R) +
    ∫ s in Set.Icc (-R) R, f s
  rw [hIcc, hsplit, hright, add_zero, hleft, hftc]
  simp only [G, sub_self, mul_zero, sub_neg_eq_add, mul_neg, neg_mul]
  ring

/-- Exact 1D FTC ReLU-derivative representation of `-r sin(r z + θ)` for `|z| < R`. -/
theorem neg_sin_eq_reluDeriv_integral {R : ℝ} (r θ z : ℝ) (hz : |z| < R) :
    -r * Real.sin (r * z + θ) =
      (-r * Real.sin (-r * R + θ)) * reluDeriv (z + R) +
      ∫ s in Set.Icc (-R) R, (-r ^ 2 * Real.cos (r * s + θ)) * reluDeriv (z - s) := by
  have hlt1 : -R < z := (abs_lt.mp hz).1
  have hlt2 : z < R := (abs_lt.mp hz).2
  have hd1 : reluDeriv (z + R) = 1 := if_pos (by linarith)
  rw [hd1, mul_one]
  let g : ℝ → ℝ := fun s => -r ^ 2 * Real.cos (r * s + θ)
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  have h_ae : (fun s => g s * reluDeriv (z - s)) =ᵐ[volume.restrict (Set.Icc (-R) R)]
      Set.indicator (Set.Ioc (-R) z) g := by
    have hnull : (volume : Measure ℝ) ({-R, z} : Set ℝ) = 0 :=
      (Set.toFinite ({-R, z} : Set ℝ)).measure_zero volume
    have hnull_r : (volume.restrict (Set.Icc (-R) R)) ({-R, z} : Set ℝ) = 0 :=
      le_antisymm (le_trans (Measure.restrict_le_self _) hnull.le) (zero_le _)
    have hmem : ∀ᵐ s ∂(volume.restrict (Set.Icc (-R) R)), s ∈ Set.Icc (-R) R :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hmem, compl_mem_ae_iff.mpr hnull_r] with s hs hnot
    have hsne1 : s ≠ -R := fun h => hnot (by simp [h])
    have hsne2 : s ≠ z := fun h => hnot (by simp [h])
    by_cases hsz : s < z
    · have hmem_Ioc : s ∈ Set.Ioc (-R) z := ⟨lt_of_le_of_ne hs.1 hsne1.symm, hsz.le⟩
      rw [Set.indicator_of_mem hmem_Ioc]
      simp only [reluDeriv, if_pos (sub_pos.mpr hsz), mul_one]
    · have hgt : z < s := lt_of_le_of_ne (not_lt.mp hsz) hsne2.symm
      have hnot_Ioc : s ∉ Set.Ioc (-R) z := fun h => not_lt.mpr h.2 hgt
      rw [Set.indicator_of_notMem hnot_Ioc]
      simp only [reluDeriv, if_neg (not_lt.mpr (by linarith : z - s ≤ 0)), mul_zero]
  have hint_eq : ∫ s in Set.Icc (-R) R, g s * reluDeriv (z - s) = ∫ s in (-R)..z, g s := by
    rw [integral_congr_ae h_ae, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc]
    have hinter : Set.Ioc (-R) z ∩ Set.Icc (-R) R = Set.Ioc (-R) z :=
      Set.inter_eq_left.mpr fun s hs => ⟨hs.1.le, hs.2.trans hlt2.le⟩
    rw [hinter, ← intervalIntegral.integral_of_le hlt1.le]
  have hderiv : ∀ s ∈ Set.uIcc (-R) z,
      HasDerivAt (fun t => -r * Real.sin (r * t + θ)) (g s) s := by
    intro s _
    have hlin : HasDerivAt (fun t => r * t + θ) r s := by
      simpa only [mul_one, add_zero] using ((hasDerivAt_id s).const_mul r).add_const θ
    have h := (Real.hasDerivAt_sin (r * s + θ)).comp s hlin
    convert h.const_mul (-r) using 1
    simp only [g]
    ring
  have hftc : ∫ s in (-R)..z, g s = (-r * Real.sin (r * z + θ)) - (-r * Real.sin (r * (-R) + θ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable (-R) z)
  change -r * Real.sin (r * z + θ) =
    -r * Real.sin (-r * R + θ) + ∫ s in Set.Icc (-R) R, g s * reluDeriv (z - s)
  have harg : r * (-R) = -r * R := by ring
  rw [hint_eq, hftc, harg]
  ring

/-! ### The real Hilbert space `H¹(Ω)` and continuous ReLU atom embedding -/

/-- The product `L²(Ω; ℝ) × L²(Ω; ℝ^d)` with `ℓ²` norm, serving as the ambient
real Hilbert space for `H¹(Ω)` functions paired with their weak/a.e. gradients. -/
abbrev H1Space (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  WithLp 2 (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))

theorem isFiniteMeasure_restrict_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  exact lt_of_le_of_lt (measure_mono hR) measure_closedBall_lt_top

/-- Pack a pair `(f, g)` of `L²(Ω)` functions into `H1Space Ω`. -/
def mkH1 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)) :
    H1Space Ω :=
  WithLp.toLp 2 (hf.toLp f, hg.toLp g)

theorem norm_mkH1_sq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)) :
    ‖mkH1 hf hg‖ ^ 2 =
      (∫ x in Ω, (f x) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
      (∫ x in Ω, ‖g x‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [← real_inner_self_eq_norm_sq, mkH1, WithLp.prod_inner_apply]
  dsimp only
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]
  · apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx, real_inner_self_eq_norm_sq]

theorem inner_mkH1 {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (v : H1Space Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg : MemLp g 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)) :
    inner ℝ v (mkH1 hf hg) =
      (∫ x in Ω, ((WithLp.ofLp v).1 x) * (f x) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
      (∫ x in Ω, inner ℝ ((WithLp.ofLp v).2 x) (g x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [mkH1, WithLp.prod_inner_apply]
  dsimp only
  rw [L2.inner_def, L2.inner_def]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  · apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]

theorem mkH1_sub {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₁ : MemLp f₁ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg₁ : MemLp g₁ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hf₂ : MemLp f₂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hg₂ : MemLp g₂ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)) :
    mkH1 hf₁ hg₁ - mkH1 hf₂ hg₂ = mkH1 (hf₁.sub hf₂) (hg₁.sub hg₂) := by
  apply WithLp.ofLp_injective 2
  ext1
  · exact (MemLp.toLp_sub hf₁ hf₂).symm
  · exact (MemLp.toLp_sub hg₁ hg₂).symm

theorem memLp_reluNeuron {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    MemLp (reluNeuron w b) 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  haveI : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine MemLp.of_bound (continuous_reluNeuron w b).aestronglyMeasurable (‖w‖ * max R 0 + |b|) ?_
  have hae : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω),
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    ae_mono (Measure.restrict_mono hR le_rfl)
      (ae_restrict_mem Metric.isClosed_closedBall.measurableSet)
  filter_upwards [hae] with x hx
  have hnorm : ‖x‖ ≤ max R 0 := by
    have hx' : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    exact hx'.trans (le_max_left R 0)
  exact (norm_reluNeuron_le w b x).trans (by gcongr)

theorem memLp_reluNeuronGrad {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    MemLp (reluNeuronGrad w b) 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  haveI : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  exact MemLp.of_bound (measurable_reluNeuronGrad w b).aestronglyMeasurable ‖w‖
    (ae_of_all _ fun x => norm_reluNeuronGrad_le w b x)

/-- The ReLU ridge atom `(σ(w · x + b), ∇σ(w · x + b))` in `H1Space Ω`. -/
def atomH1 {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (p : EuclideanSpace ℝ (Fin d) × ℝ) : H1Space Ω :=
  mkH1 (memLp_reluNeuron hΩ p.1 p.2) (memLp_reluNeuronGrad hΩ p.1 p.2)

theorem memLp_shallowReLUNetwork {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (n : ℕ) (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    MemLp (shallowReLUNetwork n β w b) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  have hfn : shallowReLUNetwork n β w b = fun x => ∑ j : Fin n, β j • reluNeuron (w j) (b j) x := by
    funext x
    simp only [shallowReLUNetwork, reluNeuron, smul_eq_mul]
  rw [hfn]
  exact memLp_finset_sum Finset.univ fun j _ => (memLp_reluNeuron hΩ (w j) (b j)).const_smul (β j)

theorem memLp_shallowReLUNetworkGrad {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (n : ℕ) (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    MemLp (shallowReLUNetworkGrad n β w b) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
  have hfn : shallowReLUNetworkGrad n β w b =
      fun x => ∑ j : Fin n, β j • reluNeuronGrad (w j) (b j) x := rfl
  rw [hfn]
  exact memLp_finset_sum Finset.univ fun j _ => (memLp_reluNeuronGrad hΩ (w j) (b j)).const_smul (β j)

theorem sum_smul_atomH1 {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    (n : ℕ) (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    (∑ j : Fin n, β j • atomH1 hΩ (w j, b j)) =
      mkH1 (memLp_shallowReLUNetwork hΩ n β w b) (memLp_shallowReLUNetworkGrad hΩ n β w b) := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_sum, inner_mkH1]
  have h1 : (∑ j : Fin n, inner ℝ v (β j • atomH1 hΩ (w j, b j))) =
      (∑ j : Fin n, β j * ∫ x in Ω, ((WithLp.ofLp v).1 x) * reluNeuron (w j) (b j) x) +
      (∑ j : Fin n, β j * ∫ x in Ω, inner ℝ ((WithLp.ofLp v).2 x) (reluNeuronGrad (w j) (b j) x)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right, atomH1, inner_mkH1, mul_add]
  rw [h1]
  congr 1
  · have hint (j : Fin n) : Integrable (fun x => ((WithLp.ofLp v).1 x) * (β j * reluNeuron (w j) (b j) x))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
      (Lp.memLp (WithLp.ofLp v).1).integrable_mul ((memLp_reluNeuron hΩ (w j) (b j)).const_mul (β j))
    rw [show (fun x => ((WithLp.ofLp v).1 x) * shallowReLUNetwork n β w b x) =
        fun x => ∑ j : Fin n, ((WithLp.ofLp v).1 x) * (β j * reluNeuron (w j) (b j) x) by
          funext x; simp only [shallowReLUNetwork, reluNeuron, Finset.mul_sum]]
    rw [integral_finset_sum Finset.univ fun j _ => hint j]
    apply Finset.sum_congr rfl
    intro j _
    rw [← integral_const_mul]
    congr 1; funext x; ring
  · have hint (j : Fin n) : Integrable
        (fun x => inner ℝ ((WithLp.ofLp v).2 x) (β j • reluNeuronGrad (w j) (b j) x))
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) := by
      have hL1 := (Lp.memLp (WithLp.ofLp v).2).norm.integrable_mul
        ((memLp_reluNeuronGrad hΩ (w j) (b j)).const_smul (β j)).norm
      refine hL1.mono'
        ((Lp.aestronglyMeasurable (WithLp.ofLp v).2).inner
          ((measurable_reluNeuronGrad (w j) (b j)).const_smul (β j)).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    rw [show (fun x => inner ℝ ((WithLp.ofLp v).2 x) (shallowReLUNetworkGrad n β w b x)) =
        fun x => ∑ j : Fin n, inner ℝ ((WithLp.ofLp v).2 x) (β j • reluNeuronGrad (w j) (b j) x) by
          funext x; simp only [shallowReLUNetworkGrad, inner_sum]]
    rw [integral_finset_sum Finset.univ fun j _ => hint j]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [real_inner_smul_right]
    rw [integral_const_mul]

/-- Uniform `H¹(Ω)` norm bound for bounded-parameter ReLU atoms. -/
theorem norm_atomH1_le {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {R : ℝ} (hΩR : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    {p : EuclideanSpace ℝ (Fin d) × ℝ} (hw : ‖p.1‖ ≤ 1) (hb : |p.2| ≤ R) :
    ‖atomH1 hΩ p‖ ≤
      Real.sqrt (((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * ((2 * R) ^ 2 + 1)) := by
  haveI : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  have hsq : ‖atomH1 hΩ p‖ ^ 2 ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * ((2 * R) ^ 2 + 1) := by
    rw [atomH1, norm_mkH1_sq]
    have hae : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω),
        x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
      ae_mono (Measure.restrict_mono hΩR le_rfl)
        (ae_restrict_mem Metric.isClosed_closedBall.measurableSet)
    have h1 : (∫ x in Ω, (reluNeuron p.1 p.2 x) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        ((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * (2 * R) ^ 2 := by
      have hint := (memLp_reluNeuron hΩ p.1 p.2).integrable_sq
      calc
        (∫ x in Ω, (reluNeuron p.1 p.2 x) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
          ≤ ∫ _ in Ω, (2 * R) ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
              refine integral_mono_ae hint (integrable_const _) ?_
              filter_upwards [hae] with x hx
              have hxn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
              have hle : |reluNeuron p.1 p.2 x| ≤ 2 * R := by
                have hnr := norm_reluNeuron_le p.1 p.2 x
                rw [Real.norm_eq_abs] at hnr
                calc
                  |reluNeuron p.1 p.2 x| ≤ ‖p.1‖ * ‖x‖ + |p.2| := hnr
                  _ ≤ 1 * R + R := add_le_add (mul_le_mul hw hxn (norm_nonneg _) zero_le_one) hb
                  _ = 2 * R := by ring
              have hsq' : |reluNeuron p.1 p.2 x| ^ 2 ≤ (2 * R) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hle 2
              simpa only [sq_abs] using hsq'
        _ = ((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * (2 * R) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have h2 : (∫ x in Ω, ‖reluNeuronGrad p.1 p.2 x‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
        ((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * 1 := by
      have hint := (memLp_reluNeuronGrad hΩ p.1 p.2).norm.integrable_sq
      calc
        (∫ x in Ω, ‖reluNeuronGrad p.1 p.2 x‖ ^ 2 ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
          ≤ ∫ _ in Ω, (1 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
              refine integral_mono_ae hint (integrable_const _) (ae_of_all _ fun x => ?_)
              have hle : ‖reluNeuronGrad p.1 p.2 x‖ ≤ 1 := (norm_reluNeuronGrad_le p.1 p.2 x).trans hw
              simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * 1 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-- The ReLU atom embedding `(w, b) ↦ (σ(w · x + b), ∇σ(w · x + b))` is
everywhere continuous into `H¹(Ω)`. -/
theorem continuous_atomH1 {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω) :
    Continuous (atomH1 hΩ) := by
  haveI : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0
  have hΩR : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hae_ball : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω),
      ‖x‖ ≤ R := by
    filter_upwards [ae_mono (Measure.restrict_mono hΩR le_rfl)
      (ae_restrict_mem Metric.isClosed_closedBall.measurableSet)] with x hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  rw [continuous_iff_seqContinuous]
  intro u p hu
  have hu1 : Tendsto (fun n => (u n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hu
  have hu2 : Tendsto (fun n => (u n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hu
  obtain ⟨C1, hC1⟩ := (Metric.isBounded_range_of_tendsto _ hu1).subset_closedBall 0
  obtain ⟨C2, hC2⟩ := (Metric.isBounded_range_of_tendsto _ hu2).subset_closedBall 0
  let M1 : ℝ := max C1 ‖p.1‖
  let M2 : ℝ := max C2 |p.2|
  have hM1_nn : 0 ≤ M1 := (norm_nonneg _).trans (le_max_right _ _)
  have hu1_le (n : ℕ) : ‖(u n).1‖ ≤ M1 := by
    have hmem : (u n).1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) C1 := hC1 ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left _ _)
  have hu2_le (n : ℕ) : |(u n).2| ≤ M2 := by
    have hmem : (u n).2 ∈ Metric.closedBall (0 : ℝ) C2 := hC2 ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left _ _)
  have hval_tendsto : Tendsto (fun n =>
      ∫ x in Ω, (reluNeuron (u n).1 (u n).2 x - reluNeuron p.1 p.2 x) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (M1 * R + M2)) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact ((continuous_reluNeuron (u n).1 (u n).2).sub
        (continuous_reluNeuron p.1 p.2)).aestronglyMeasurable.pow 2
    · intro n
      filter_upwards [hae_ball] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖reluNeuron (u n).1 (u n).2 x‖ ≤ M1 * R + M2 :=
        (norm_reluNeuron_le _ _ _).trans
          (add_le_add (mul_le_mul (hu1_le n) hx (norm_nonneg _) hM1_nn) (hu2_le n))
      have h2 : ‖reluNeuron p.1 p.2 x‖ ≤ M1 * R + M2 :=
        (norm_reluNeuron_le _ _ _).trans
          (add_le_add (mul_le_mul (le_max_right _ _) hx (norm_nonneg _) hM1_nn) (le_max_right _ _))
      have hsub : |reluNeuron (u n).1 (u n).2 x - reluNeuron p.1 p.2 x| ≤ 2 * (M1 * R + M2) := by
        rw [← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (by linarith)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsub 2
    · refine ae_of_all _ fun x => ?_
      have hlim : Tendsto (fun n => reluNeuron (u n).1 (u n).2 x) atTop (𝓝 (reluNeuron p.1 p.2 x)) :=
        continuous_relu.continuousAt.tendsto.comp ((hu1.inner tendsto_const_nhds).add hu2)
      have hdiff := (hlim.sub (tendsto_const_nhds (x := reluNeuron p.1 p.2 x))).pow 2
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hdiff
  have hgrad_tendsto : Tendsto (fun n =>
      ∫ x in Ω, ‖reluNeuronGrad (u n).1 (u n).2 x - reluNeuronGrad p.1 p.2 x‖ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in Ω, (0 : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * M1) ^ 2) ?_
      (integrable_const _) ?_ ?_
    · intro n
      exact (((measurable_reluNeuronGrad (u n).1 (u n).2).sub
        (measurable_reluNeuronGrad p.1 p.2)).norm.pow_const 2).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : ‖reluNeuronGrad (u n).1 (u n).2 x - reluNeuronGrad p.1 p.2 x‖ ≤ 2 * M1 :=
        (norm_sub_le _ _).trans (by
          have h1 := (norm_reluNeuronGrad_le (u n).1 (u n).2 x).trans (hu1_le n)
          have h2 := (norm_reluNeuronGrad_le p.1 p.2 x).trans (le_max_right C1 ‖p.1‖)
          linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) hsub 2
    · by_cases hp0 : p.1 = 0
      · refine ae_of_all _ fun x => ?_
        have hzero : reluNeuronGrad p.1 p.2 x = 0 := by simp [reluNeuronGrad, hp0]
        simp_rw [hzero, sub_zero]
        refine squeeze_zero (fun n => sq_nonneg _) (fun n =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_reluNeuronGrad_le (u n).1 (u n).2 x) 2) ?_
        have hlim : Tendsto (fun n => ‖(u n).1‖ ^ 2) atTop (𝓝 (‖p.1‖ ^ 2)) := hu1.norm.pow 2
        simpa only [hp0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hlim
      · have hnull_r : ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)
            {x | inner ℝ p.1 x + p.2 = 0} = 0 :=
          le_antisymm (le_trans (Measure.restrict_le_self _) (measure_hyperplane_eq_zero hp0 p.2).le)
            (zero_le _)
        filter_upwards [compl_mem_ae_iff.mpr hnull_r] with x hx
        have haff : Tendsto (fun n => inner ℝ (u n).1 x + (u n).2) atTop
            (𝓝 (inner ℝ p.1 x + p.2)) :=
          (hu1.inner tendsto_const_nhds).add hu2
        have hderiv_ev : ∀ᶠ n in atTop,
            reluDeriv (inner ℝ (u n).1 x + (u n).2) = reluDeriv (inner ℝ p.1 x + p.2) := by
          rcases lt_or_gt_of_ne hx with hlt | hgt
          · filter_upwards [haff.eventually (gt_mem_nhds hlt)] with n hn
            simp only [reluDeriv, if_neg (not_lt.mpr hn.le), if_neg (not_lt.mpr hlt.le)]
          · filter_upwards [haff.eventually (lt_mem_nhds hgt)] with n hn
            simp only [reluDeriv, if_pos hn, if_pos hgt]
        have hgrad_lim : Tendsto (fun n => reluNeuronGrad (u n).1 (u n).2 x) atTop
            (𝓝 (reluNeuronGrad p.1 p.2 x)) := by
          have hsmul := (tendsto_const_nhds (x := reluDeriv (inner ℝ p.1 x + p.2))).smul hu1
          refine hsmul.congr' ?_
          filter_upwards [hderiv_ev] with n hn
          simp only [reluNeuronGrad, hn]
        have hdiff := (hgrad_lim.sub (tendsto_const_nhds (x := reluNeuronGrad p.1 p.2 x))).norm.pow 2
        simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          using hdiff
  have hsq_tendsto : Tendsto (fun n => ‖atomH1 hΩ (u n) - atomH1 hΩ p‖ ^ 2) atTop (𝓝 0) := by
    have hnorm_eq : ∀ n, ‖atomH1 hΩ (u n) - atomH1 hΩ p‖ ^ 2 =
        (∫ x in Ω, (reluNeuron (u n).1 (u n).2 x - reluNeuron p.1 p.2 x) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
        (∫ x in Ω, ‖reluNeuronGrad (u n).1 (u n).2 x - reluNeuronGrad p.1 p.2 x‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) := fun n => by
      rw [atomH1, atomH1, mkH1_sub, norm_mkH1_sq]
      rfl
    simp_rw [hnorm_eq]
    simpa only [add_zero] using hval_tendsto.add hgrad_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact hsqrt

/-! ### Real-part integral representation and gradient of `u ∈ B²(ℝ^d)` -/

/-- For `u ∈ B²(ℝ^d)`, extract a measurable Fourier density `g : ℝ^d → ℂ` giving
the exact norm `‖u‖ = ∫ ⟨ξ⟩² ‖g ξ‖`, the real-part cosine/sine Fourier integral,
and the explicit classical Fréchet gradient of `Re u`. -/
theorem spectralBarron_two_realPart_gradient
    (u : SpectralBarron (2 : ℝ) (EuclideanSpace ℝ (Fin d))) :
    ∃ (g : EuclideanSpace ℝ (Fin d) → ℂ)
      (uGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Measurable g ∧
      Integrable (fun ξ => (weight (2 : ℝ) ξ : ℂ) * g ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      ‖u‖ = ∫ ξ, weight (2 : ℝ) ξ * ‖g ξ‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 x).re =
          ((2 * Real.pi) ^ d)⁻¹ *
            ∫ ξ, ((g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        uGrad x = ((2 * Real.pi) ^ d)⁻¹ •
          ∫ ξ, (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        HasFDerivAt (fun y => (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 y).re)
          (innerSL ℝ (uGrad x)) x) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        ‖uGrad x‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * (2 * ‖u‖)) ∧
      Continuous uGrad := by
  obtain ⟨g, hg_meas, hg, hT⟩ := u.hasFourierDensity
  have hnorm : ‖u‖ = ∫ ξ, weight (2 : ℝ) ξ * ‖g ξ‖
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    SpectralBarron.norm_eq_integral_density u g hg hT
  have hw_ge1 (ξ : EuclideanSpace ℝ (Fin d)) : (1 : ℝ) ≤ weight (2 : ℝ) ξ := by
    have h := weight_mono (by norm_num : (0 : ℝ) ≤ 2) ξ
    unfold weight at h
    simpa only [Real.rpow_zero] using h
  have hg_int : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine hg.norm.mono' hg_meas.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (hw_ge1 ξ)
  have hg0 : Integrable (fun ξ => (weight (0 : ℝ) ξ : ℂ) * g ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine hg_int.congr (ae_of_all _ fun ξ => ?_)
    dsimp only
    have hw0 : weight (0 : ℝ) ξ = 1 := by unfold weight; exact Real.rpow_zero _
    rw [hw0, Complex.ofReal_one, one_mul]
  have hu0_eq : inclusion (by norm_num : (0 : ℝ) ≤ 2) u.1 =
      ofWeightedMeasure (WeightedMeasure.ofWeightedDensity volume 0 g hg0) := by
    apply FourierRadon.ext
    apply (angularFourierDistribution (EuclideanSpace ℝ (Fin d))).injective
    ext φ
    rw [inclusion_toDistribution]
    change (angularFourierDistribution (EuclideanSpace ℝ (Fin d)) u.toDistribution) φ = _
    rw [hT φ, fourierMeasure_spec, fourierMeasure_ofWeightedMeasure,
      WeightedMeasure.toTemperedDistribution_ofWeightedDensity_apply]
  have hfm : finiteFourierMeasure (by norm_num : (0 : ℝ) ≤ 2) u.1 =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensityᵥ g := by
    have h1 : finiteFourierMeasure (by norm_num : (0 : ℝ) ≤ 2) u.1 =
        finiteFourierMeasure (le_refl 0) (inclusion (by norm_num : (0 : ℝ) ≤ 2) u.1) := by
      apply LocalComplexMeasure.ofComplexMeasure_injective
      rw [ofComplexMeasure_finiteFourierMeasure, ofComplexMeasure_finiteFourierMeasure,
        fourierMeasure_inclusion_val]
    have h2 : finiteFourierMeasure (le_refl 0) (inclusion (by norm_num : (0 : ℝ) ≤ 2) u.1) =
        WeightedMeasure.toFinite (fourierMeasure (inclusion (by norm_num : (0 : ℝ) ≤ 2) u.1)) := rfl
    rw [h1, h2, hu0_eq, fourierMeasure_ofWeightedMeasure, WeightedMeasure.toFinite_ofWeightedDensity]
    congr 1
    funext ξ
    have hw0 : weight (0 : ℝ) ξ = 1 := by unfold weight; exact Real.rpow_zero _
    rw [hw0, Complex.ofReal_one, one_mul]
  have htoBC (x : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 x =
        ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
          ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hmeas_L1 : (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensityᵥ g =
        (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensityᵥ (hg_int.toL1 g) := by
      ext s hs
      rw [withDensityᵥ_apply hg_int hs, withDensityᵥ_apply (L1.integrable_coeFn _) hs]
      exact setIntegral_congr_ae hs ((hg_int.coeFn_toL1).mono fun ξ hξ _ => hξ.symm)
    change inverseStieltjes (finiteFourierMeasure (by norm_num : (0 : ℝ) ≤ 2) u.1) x = _
    rw [hfm, hmeas_L1, inverseStieltjes_withDensityᵥ_L1, finrank_euclideanSpace_fin]
    unfold fourierEvalL1
    congr 1
    apply integral_congr_ae
    filter_upwards [hg_int.coeFn_toL1] with ξ hξ
    rw [hξ]
    unfold Fourier.planeWave
    rw [mul_comm, real_inner_comm]
  have hre (x : EuclideanSpace ℝ (Fin d)) :
      (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 x).re =
        ((2 * Real.pi) ^ d)⁻¹ *
          ∫ ξ, ((g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [htoBC x, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    have hint_c : Integrable (fun ξ => Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine hg_int.norm.mono' (((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable).mul
        hg_meas.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ => by
      dsimp only
      rw [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re,
        Complex.add_re, Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  let uGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x =>
    ((2 * Real.pi) ^ d)⁻¹ •
      ∫ ξ, (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hbound_fn : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => 2 * (weight (2 : ℝ) ξ * ‖g ξ‖))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hint_w : Integrable (fun ξ => weight (2 : ℝ) ξ * ‖g ξ‖)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine hg.norm.congr (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
    exact hint_w.const_mul 2
  have hnorm_le_w2 (ξ : EuclideanSpace ℝ (Fin d)) : ‖ξ‖ ≤ weight (2 : ℝ) ξ := by
    have h1 : ‖ξ‖ ≤ weight (1 : ℝ) ξ := by
      unfold weight; rw [Real.rpow_one]; exact norm_le_bracket ξ
    exact h1.trans (weight_mono (by norm_num : (1 : ℝ) ≤ 2) ξ)
  have hgrad_dom (x ξ : EuclideanSpace ℝ (Fin d)) :
      ‖(-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ‖ ≤
        2 * (weight (2 : ℝ) ξ * ‖g ξ‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)| ≤
        2 * ‖g ξ‖ := by
      calc
        |-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)|
          ≤ |-(g ξ).re * Real.sin (inner ℝ x ξ)| + |(g ξ).im * Real.cos (inner ℝ x ξ)| :=
            abs_sub _ _
        _ = |(g ξ).re| * |Real.sin (inner ℝ x ξ)| + |(g ξ).im| * |Real.cos (inner ℝ x ξ)| := by
            rw [abs_mul, abs_neg, abs_mul]
        _ ≤ ‖g ξ‖ * 1 + ‖g ξ‖ * 1 :=
            add_le_add (mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_sin_le_one _)
                (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul (Complex.abs_im_le_norm _) (Real.abs_cos_le_one _)
                (abs_nonneg _) (norm_nonneg _))
        _ = 2 * ‖g ξ‖ := by ring
    calc
      |-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)| * ‖ξ‖
        ≤ (2 * ‖g ξ‖) * weight (2 : ℝ) ξ :=
          mul_le_mul habs (hnorm_le_w2 ξ) (norm_nonneg _) (by positivity)
      _ = 2 * (weight (2 : ℝ) ξ * ‖g ξ‖) := by ring
  have hF_meas (x : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable
        (fun ξ => (g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (((Complex.continuous_re.measurable.comp hg_meas).mul
        (Real.continuous_cos.comp (continuous_const.inner continuous_id)).measurable).sub
      ((Complex.continuous_im.measurable.comp hg_meas).mul
        (Real.continuous_sin.comp (continuous_const.inner continuous_id)).measurable)).aestronglyMeasurable
  have hF_int (x : EuclideanSpace ℝ (Fin d)) :
      Integrable
        (fun ξ => (g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine (hg_int.norm.const_mul 2).mono' (hF_meas x) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs]
    calc
      |(g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ)|
        ≤ |(g ξ).re| * |Real.cos (inner ℝ x ξ)| + |(g ξ).im| * |Real.sin (inner ℝ x ξ)| := by
            simpa only [abs_mul] using abs_sub ((g ξ).re * Real.cos (inner ℝ x ξ))
              ((g ξ).im * Real.sin (inner ℝ x ξ))
      _ ≤ ‖g ξ‖ * 1 + ‖g ξ‖ * 1 :=
            add_le_add (mul_le_mul (Complex.abs_re_le_norm _) (Real.abs_cos_le_one _)
                (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul (Complex.abs_im_le_norm _) (Real.abs_sin_le_one _)
                (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖g ξ‖ := by ring
  have hG_meas (x : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable
        (fun ξ => (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((((Complex.continuous_re.measurable.comp hg_meas).neg.mul
        (Real.continuous_sin.comp (continuous_const.inner continuous_id)).measurable).sub
      ((Complex.continuous_im.measurable.comp hg_meas).mul
        (Real.continuous_cos.comp (continuous_const.inner continuous_id)).measurable)).smul
      measurable_id).aestronglyMeasurable
  have hG_int (x : EuclideanSpace ℝ (Fin d)) :
      Integrable
        (fun ξ => (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hbound_fn.mono' (hG_meas x) (ae_of_all _ fun ξ => hgrad_dom x ξ)
  have hfderiv (x : EuclideanSpace ℝ (Fin d)) :
      HasFDerivAt (fun y => (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 y).re)
        (innerSL ℝ (uGrad x)) x := by
    have hfun : (fun y => (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 y).re) =
        fun y => ((2 * Real.pi) ^ d)⁻¹ *
          ∫ ξ, ((g ξ).re * Real.cos (inner ℝ y ξ) - (g ξ).im * Real.sin (inner ℝ y ξ))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := funext hre
    rw [hfun]
    let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun y ξ =>
      innerSL ℝ ((-(g ξ).re * Real.sin (inner ℝ y ξ) - (g ξ).im * Real.cos (inner ℝ y ξ)) • ξ)
    have hdiff_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := Set.univ) Filter.univ_mem
      (F := fun y ξ => (g ξ).re * Real.cos (inner ℝ y ξ) - (g ξ).im * Real.sin (inner ℝ y ξ))
      (F' := F') (bound := fun ξ => 2 * (weight (2 : ℝ) ξ * ‖g ξ‖)) (x₀ := x)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Eventually.of_forall hF_meas) (hF_int x)
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable (hG_meas x))
      (ae_of_all _ fun ξ y _ => by
        simp only [F', innerSL_apply_norm]
        exact hgrad_dom y ξ)
      hbound_fn
      (ae_of_all _ fun ξ y _ => by
        have hlin : HasFDerivAt (fun z => inner ℝ z ξ) (innerSL ℝ ξ) y := by
          have h1 : HasFDerivAt (fun z => innerSL ℝ ξ z) (innerSL ℝ ξ) y := (innerSL ℝ ξ).hasFDerivAt
          simpa only [innerSL_apply_apply, real_inner_comm] using h1
        have hcos : HasFDerivAt (fun z => (g ξ).re * Real.cos (inner ℝ z ξ))
            (((g ξ).re * -Real.sin (inner ℝ y ξ)) • innerSL ℝ ξ) y := by
          have h := ((Real.hasDerivAt_cos (inner ℝ y ξ)).comp_hasFDerivAt y hlin).const_mul (g ξ).re
          convert h using 1
          ext v
          simp [smul_eq_mul]
          ring
        have hsin : HasFDerivAt (fun z => (g ξ).im * Real.sin (inner ℝ z ξ))
            (((g ξ).im * Real.cos (inner ℝ y ξ)) • innerSL ℝ ξ) y := by
          have h := ((Real.hasDerivAt_sin (inner ℝ y ξ)).comp_hasFDerivAt y hlin).const_mul (g ξ).im
          convert h using 1
          ext v
          simp [smul_eq_mul]
          ring
        convert hcos.sub hsin using 1
        ext v
        simp only [F', ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
          innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
        ring)
    have hmul := hdiff_int.const_mul ((2 * Real.pi) ^ d)⁻¹
    convert hmul using 1
    have hint_clm : ∫ ξ, F' x ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
        innerSL ℝ (∫ ξ, (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
      (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.integral_comp_comm
        (hG_int x)
    rw [hint_clm, ← map_smul]
  have hgrad_norm (x : EuclideanSpace ℝ (Fin d)) :
      ‖uGrad x‖ ≤ ((2 * Real.pi) ^ d)⁻¹ * (2 * ‖u‖) := by
    have hcd_nn : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg (by positivity) d)
    dsimp only [uGrad]
    rw [norm_smul, Real.norm_of_nonneg hcd_nn]
    refine mul_le_mul_of_nonneg_left ?_ hcd_nn
    calc
      ‖∫ ξ, (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))‖
        ≤ ∫ ξ, ‖(-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ‖
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := norm_integral_le_integral_norm _
      _ ≤ ∫ ξ, 2 * (weight (2 : ℝ) ξ * ‖g ξ‖)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
          integral_mono (hG_int x).norm hbound_fn (fun ξ => hgrad_dom x ξ)
      _ = 2 * ‖u‖ := by rw [integral_const_mul, hnorm]
  have hgrad_cont : Continuous uGrad := by
    refine continuous_const.smul ?_
    refine continuous_of_dominated hG_meas (fun x => ae_of_all _ fun ξ => hgrad_dom x ξ)
      hbound_fn (ae_of_all _ fun ξ => ?_)
    exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_id.inner continuous_const))).sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.inner continuous_const)))).smul
      continuous_const
  exact ⟨g, uGrad, hg_meas, hg, hnorm, hre, fun _ => rfl, hfderiv, hgrad_norm, hgrad_cont⟩

/-! ### Parameterized ReLU decomposition of `u ∈ B²(ℝ^d)` -/

/-- The six pieces of the exact ReLU decomposition (constant, linear, and integral
terms for the real and imaginary parts of the Fourier density). -/
private inductive ReLUPiece
  | cRe | cIm | lRe | lIm | iRe | iIm
  deriving DecidableEq

private instance : Fintype ReLUPiece where
  elems := {.cRe, .cIm, .lRe, .lIm, .iRe, .iIm}
  complete := by rintro ⟨⟩ <;> simp

private instance : MeasurableSpace ReLUPiece := ⊤
private instance : MeasurableSingletonClass ReLUPiece := ⟨fun _ => trivial⟩

/-- Normalized direction `ξ / ‖ξ‖` (and `0` at `ξ = 0`). -/
private def unitDir (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ξ = 0 then 0 else ‖ξ‖⁻¹ • ξ

private theorem norm_unitDir_le_one (ξ : EuclideanSpace ℝ (Fin d)) : ‖unitDir ξ‖ ≤ 1 := by
  unfold unitDir
  split_ifs with h
  · rw [norm_zero]; exact zero_le_one
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

private theorem norm_smul_unitDir (ξ : EuclideanSpace ℝ (Fin d)) : ‖ξ‖ • unitDir ξ = ξ := by
  unfold unitDir
  split_ifs with h
  · rw [h, norm_zero, zero_smul]
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private theorem measurable_unitDir : Measurable (unitDir (d := d)) :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (continuous_norm.measurable.inv.smul measurable_id)

/-- Clamp a real shift to `[-R, R]` so every parameter tuple satisfies `|b| ≤ R`. -/
private def clampR (R s : ℝ) : ℝ := max (-R) (min R s)

private theorem abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : |clampR R s| ≤ R := by
  unfold clampR
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clampR_eq_self {R s : ℝ} (hs : s ∈ Set.Icc (-R) R) : clampR R s = s := by
  unfold clampR
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- The `(w, b)` ReLU neuron parameters for each piece. -/
private def reluParam (R : ℝ) :
    ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) × ℝ
  | (.cRe, _, _) => (0, 1)
  | (.cIm, _, _) => (0, 1)
  | (.lRe, ξ, _) => (unitDir ξ, R)
  | (.lIm, ξ, _) => (unitDir ξ, R)
  | (.iRe, ξ, s) => (unitDir ξ, -clampR R s)
  | (.iIm, ξ, s) => (unitDir ξ, -clampR R s)

private theorem norm_reluParam_fst_le (R : ℝ) (θ : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) :
    ‖(reluParam R θ).1‖ ≤ 1 := by
  rcases θ with ⟨k, ξ, s⟩
  cases k <;> simp only [reluParam, norm_zero, zero_le_one, norm_unitDir_le_one]

private theorem abs_reluParam_snd_le {R : ℝ} (hR : 1 ≤ R)
    (θ : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) : |(reluParam R θ).2| ≤ R := by
  rcases θ with ⟨k, ξ, s⟩
  cases k <;> simp only [reluParam, abs_one, abs_neg, abs_of_nonneg (zero_le_one.trans hR), hR,
    le_rfl, abs_clampR_le (zero_le_one.trans hR)]

private theorem measurable_reluParam (R : ℝ) : Measurable (reluParam (d := d) R) := by
  refine measurable_from_prod_countable_right fun k => ?_
  have hclamp : Measurable (clampR R) := measurable_const.max (measurable_const.min measurable_id)
  cases k
  · exact measurable_const
  · exact measurable_const
  · exact (measurable_unitDir.comp measurable_fst).prodMk measurable_const
  · exact (measurable_unitDir.comp measurable_fst).prodMk measurable_const
  · exact (measurable_unitDir.comp measurable_fst).prodMk (hclamp.comp measurable_snd).neg
  · exact (measurable_unitDir.comp measurable_fst).prodMk (hclamp.comp measurable_snd).neg

/-- The scalar density for each ReLU piece. -/
private def reluCoeff (R : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ) :
    ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ
  | (.cRe, ξ, _) => ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * (g ξ).re * Real.cos (-‖ξ‖ * R)
  | (.cIm, ξ, _) => ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * (g ξ).im * Real.cos (-‖ξ‖ * R + Real.pi / 2)
  | (.lRe, ξ, _) => ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * (g ξ).re * (-‖ξ‖ * Real.sin (-‖ξ‖ * R))
  | (.lIm, ξ, _) => ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * (g ξ).im * (-‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2))
  | (.iRe, ξ, s) => ((2 * Real.pi) ^ d)⁻¹ * (g ξ).re * (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s))
  | (.iIm, ξ, s) => ((2 * Real.pi) ^ d)⁻¹ * (g ξ).im * (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2))

private theorem measurable_reluCoeff (R : ℝ) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Measurable g) :
    Measurable (reluCoeff R g) := by
  refine measurable_from_prod_countable_right fun k => ?_
  have hgre : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (g p.1).re) :=
    Complex.continuous_re.measurable.comp (hg.comp measurable_fst)
  have hgim : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => (g p.1).im) :=
    Complex.continuous_im.measurable.comp (hg.comp measurable_fst)
  cases k
  · exact (measurable_const.mul hgre).mul
      (Real.continuous_cos.comp ((continuous_norm.comp continuous_fst).neg.mul continuous_const)).measurable
  · exact (measurable_const.mul hgim).mul
      (Real.continuous_cos.comp (((continuous_norm.comp continuous_fst).neg.mul continuous_const).add continuous_const)).measurable
  · exact (measurable_const.mul hgre).mul
      ((continuous_norm.comp continuous_fst).neg.mul
        (Real.continuous_sin.comp ((continuous_norm.comp continuous_fst).neg.mul continuous_const))).measurable
  · exact (measurable_const.mul hgim).mul
      ((continuous_norm.comp continuous_fst).neg.mul
        (Real.continuous_sin.comp (((continuous_norm.comp continuous_fst).neg.mul continuous_const).add continuous_const))).measurable
  · exact (measurable_const.mul hgre).mul
      (((continuous_norm.comp continuous_fst).pow 2).neg.mul
        (Real.continuous_cos.comp ((continuous_norm.comp continuous_fst).mul continuous_snd))).measurable
  · exact (measurable_const.mul hgim).mul
      (((continuous_norm.comp continuous_fst).pow 2).neg.mul
        (Real.continuous_cos.comp (((continuous_norm.comp continuous_fst).mul continuous_snd).add continuous_const))).measurable

private theorem weight_two_eq (ξ : EuclideanSpace ℝ (Fin d)) : weight (2 : ℝ) ξ = 1 + ‖ξ‖ ^ 2 := by
  unfold weight bracket
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (by positivity)]

private theorem abs_reluCoeff_le {R : ℝ} (hR : 1 ≤ R) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : ReLUPiece) (ξ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    |reluCoeff R g (k, ξ, s)| ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by
  have hcd_nn : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg (by positivity) d)
  have h2R_inv_le : (2 * R)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h2R_inv_nn : 0 ≤ (2 * R)⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : (1 : ℝ) ≤ weight (2 : ℝ) ξ := by rw [weight_two_eq]; linarith [sq_nonneg ‖ξ‖]
  have h2 : ‖ξ‖ ≤ weight (2 : ℝ) ξ := by rw [weight_two_eq]; nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have h3 : ‖ξ‖ ^ 2 ≤ weight (2 : ℝ) ξ := by rw [weight_two_eq]; linarith
  cases k <;> simp only [reluCoeff, abs_mul, abs_neg, abs_of_nonneg hcd_nn,
    abs_of_nonneg h2R_inv_nn, abs_of_nonneg (norm_nonneg ξ), abs_of_nonneg (sq_nonneg ‖ξ‖)]
  · calc
      ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).re| * |Real.cos (-‖ξ‖ * R)|
        ≤ ((2 * Real.pi) ^ d)⁻¹ * 1 * ‖g ξ‖ * 1 := by
          gcongr; exact Complex.abs_re_le_norm _; exact Real.abs_cos_le_one _
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by
          rw [mul_one, mul_one]; gcongr; exact le_mul_of_one_le_left (norm_nonneg _) h1
  · calc
      ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).im| * |Real.cos (-‖ξ‖ * R + Real.pi / 2)|
        ≤ ((2 * Real.pi) ^ d)⁻¹ * 1 * ‖g ξ‖ * 1 := by
          gcongr; exact Complex.abs_im_le_norm _; exact Real.abs_cos_le_one _
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by
          rw [mul_one, mul_one]; gcongr; exact le_mul_of_one_le_left (norm_nonneg _) h1
  · calc
      ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).re| * (‖ξ‖ * |Real.sin (-‖ξ‖ * R)|)
        ≤ ((2 * Real.pi) ^ d)⁻¹ * 1 * ‖g ξ‖ * (weight (2 : ℝ) ξ * 1) := by
          gcongr; exact Complex.abs_re_le_norm _; exact Real.abs_sin_le_one _
      _ = ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by ring
  · calc
      ((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).im| * (‖ξ‖ * |Real.sin (-‖ξ‖ * R + Real.pi / 2)|)
        ≤ ((2 * Real.pi) ^ d)⁻¹ * 1 * ‖g ξ‖ * (weight (2 : ℝ) ξ * 1) := by
          gcongr; exact Complex.abs_im_le_norm _; exact Real.abs_sin_le_one _
      _ = ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by ring
  · calc
      ((2 * Real.pi) ^ d)⁻¹ * |(g ξ).re| * (‖ξ‖ ^ 2 * |Real.cos (‖ξ‖ * s)|)
        ≤ ((2 * Real.pi) ^ d)⁻¹ * ‖g ξ‖ * (weight (2 : ℝ) ξ * 1) := by
          gcongr; exact Complex.abs_re_le_norm _; exact Real.abs_cos_le_one _
      _ = ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by ring
  · calc
      ((2 * Real.pi) ^ d)⁻¹ * |(g ξ).im| * (‖ξ‖ ^ 2 * |Real.cos (‖ξ‖ * s + Real.pi / 2)|)
        ≤ ((2 * Real.pi) ^ d)⁻¹ * ‖g ξ‖ * (weight (2 : ℝ) ξ * 1) := by
          gcongr; exact Complex.abs_im_le_norm _; exact Real.abs_cos_le_one _
      _ = ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by ring

private theorem sum_reluPiece {M : Type*} [AddCommMonoid M] (f : ReLUPiece → M) :
    (∑ k : ReLUPiece, f k) = f .cRe + f .cIm + f .lRe + f .lIm + f .iRe + f .iIm := by
  change Finset.sum {.cRe, .cIm, .lRe, .lIm, .iRe, .iIm} f = _
  simp [add_assoc]

/-- The reference product measure on `ReLUPiece × (ℝ^d × ℝ)` with `s ∈ [-R, R]`. -/
private def reluMeasure (d : ℕ) (R : ℝ) :
    Measure (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) :=
  (Measure.count : Measure ReLUPiece).prod
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
      ((volume : Measure ℝ).restrict (Set.Icc (-R) R)))

private theorem isFiniteMeasure_Icc (R : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-R) R)) := by
  refine ⟨?_⟩
  simp only [Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem volume_Icc_toReal {R : ℝ} (hR : 0 ≤ R) :
    (((volume : Measure ℝ).restrict (Set.Icc (-R) R)) Set.univ).toReal = 2 * R := by
  simp only [Measure.restrict_apply_univ, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem integral_reluPiece_count {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ReLUPiece → F) :
    ∫ k, f k ∂(Measure.count : Measure ReLUPiece) = ∑ k : ReLUPiece, f k := by
  rw [integral_fintype f (Integrable.of_finite)]
  simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]

private theorem integrable_reluCoeff {R : ℝ} (hR : 1 ≤ R)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : Measurable g)
    (hw2_int : Integrable (fun ξ => weight (2 : ℝ) ξ * ‖g ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (reluCoeff R g) (reluMeasure d R) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-R) R)) :=
    isFiniteMeasure_Icc R
  have hdom_inner : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) p.1 * ‖g p.1‖))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        ((volume : Measure ℝ).restrict (Set.Icc (-R) R))) :=
    (hw2_int.const_mul ((2 * Real.pi) ^ d)⁻¹).comp_fst
      ((volume : Measure ℝ).restrict (Set.Icc (-R) R))
  refine (hdom_inner.comp_snd (μ := (Measure.count : Measure ReLUPiece))).mono'
    (measurable_reluCoeff R hg_meas).aestronglyMeasurable (ae_of_all _ fun ⟨k, ξ, s⟩ => ?_)
  rw [Real.norm_eq_abs]
  exact abs_reluCoeff_le hR g k ξ s

private theorem integral_abs_reluCoeff_le {R : ℝ} (hR : 1 ≤ R)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : Measurable g)
    (hw2_int : Integrable (fun ξ => weight (2 : ℝ) ξ * ‖g ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫ θ, |reluCoeff R g θ| ∂reluMeasure d R) ≤
      2 * ((2 * Real.pi) ^ d)⁻¹ * (2 * R + 2) *
        (∫ ξ, weight (2 : ℝ) ξ * ‖g ξ‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  set μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-R) R)
  haveI : IsFiniteMeasure μI := isFiniteMeasure_Icc R
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hcd_nn : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ := inv_nonneg.mpr (pow_nonneg (by positivity) d)
  have h2R_inv_nn : 0 ≤ (2 * R)⁻¹ := inv_nonneg.mpr (by linarith)
  have hμI_univ : (μI Set.univ).toReal = 2 * R := volume_Icc_toReal hR_pos.le
  have hcoeff_int := integrable_reluCoeff hR hg_meas hw2_int
  have hcoeff_meas := measurable_reluCoeff R hg_meas
  have hdom_inner : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) p.1 * ‖g p.1‖))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI) :=
    (hw2_int.const_mul ((2 * Real.pi) ^ d)⁻¹).comp_fst μI
  have hslice_abs_int (k : ReLUPiece) :
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => |reluCoeff R g (k, p)|)
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI) := by
    refine hdom_inner.mono'
      (continuous_abs.measurable.comp
        (hcoeff_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (ae_of_all _ fun ⟨ξ, s⟩ => ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_reluCoeff_le hR g k ξ s
  have hprod1 : (∫ θ, |reluCoeff R g θ| ∂reluMeasure d R) =
      ∑ k : ReLUPiece, ∫ p, |reluCoeff R g (k, p)|
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI) := by
    have habs_int : Integrable (fun θ => |reluCoeff R g θ|) (reluMeasure d R) :=
      hcoeff_int.norm.congr (ae_of_all _ fun θ => Real.norm_eq_abs _)
    unfold reluMeasure at habs_int ⊢
    rw [integral_prod _ habs_int, integral_reluPiece_count]
  rw [hprod1, sum_reluPiece]
  set N : ℝ := ∫ ξ, weight (2 : ℝ) ξ * ‖g ξ‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
  have h0_int : Integrable (fun ξ => ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := hw2_int.const_mul _
  have h0_val : ∫ ξ, ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = ((2 * Real.pi) ^ d)⁻¹ * N :=
    integral_const_mul _ _
  have h1_w (ξ : EuclideanSpace ℝ (Fin d)) : (1 : ℝ) ≤ weight (2 : ℝ) ξ := by
    rw [weight_two_eq]; linarith [sq_nonneg ‖ξ‖]
  have h2_w (ξ : EuclideanSpace ℝ (Fin d)) : ‖ξ‖ ≤ weight (2 : ℝ) ξ := by
    rw [weight_two_eq]; nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have hpiece (k : ReLUPiece) (c : ℝ)
      (hle : ∀ ξ, ∫ s, |reluCoeff R g (k, ξ, s)| ∂μI ≤
        c * (((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖))) :
      (∫ p, |reluCoeff R g (k, p)| ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) ≤
        c * (((2 * Real.pi) ^ d)⁻¹ * N) := by
    rw [integral_prod _ (hslice_abs_int k), ← h0_val, ← integral_const_mul]
    exact integral_mono (hslice_abs_int k).integral_prod_left (h0_int.const_mul c) hle
  have hcRe : (∫ p, |reluCoeff R g (.cRe, p)| ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) ≤
      1 * (((2 * Real.pi) ^ d)⁻¹ * N) := by
    refine hpiece .cRe 1 fun ξ => ?_
    rw [one_mul]
    simp only [reluCoeff, integral_const, Measure.real_def, hμI_univ, smul_eq_mul, abs_mul,
      abs_of_nonneg hcd_nn, abs_of_nonneg h2R_inv_nn]
    calc
      2 * R * (((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).re| * |Real.cos (-‖ξ‖ * R)|)
        = ((2 * Real.pi) ^ d)⁻¹ * |(g ξ).re| * |Real.cos (-‖ξ‖ * R)| := by field_simp [hR_pos.ne']
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * ‖g ξ‖ * 1 := by
          gcongr; exact Complex.abs_re_le_norm _; exact Real.abs_cos_le_one _
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by
          rw [mul_one]; gcongr; exact le_mul_of_one_le_left (norm_nonneg _) (h1_w ξ)
  have hcIm : (∫ p, |reluCoeff R g (.cIm, p)| ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) ≤
      1 * (((2 * Real.pi) ^ d)⁻¹ * N) := by
    refine hpiece .cIm 1 fun ξ => ?_
    rw [one_mul]
    simp only [reluCoeff, integral_const, Measure.real_def, hμI_univ, smul_eq_mul, abs_mul,
      abs_of_nonneg hcd_nn, abs_of_nonneg h2R_inv_nn]
    calc
      2 * R * (((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).im| * |Real.cos (-‖ξ‖ * R + Real.pi / 2)|)
        = ((2 * Real.pi) ^ d)⁻¹ * |(g ξ).im| * |Real.cos (-‖ξ‖ * R + Real.pi / 2)| := by
          field_simp [hR_pos.ne']
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * ‖g ξ‖ * 1 := by
          gcongr; exact Complex.abs_im_le_norm _; exact Real.abs_cos_le_one _
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := by
          rw [mul_one]; gcongr; exact le_mul_of_one_le_left (norm_nonneg _) (h1_w ξ)
  have hlRe : (∫ p, |reluCoeff R g (.lRe, p)| ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) ≤
      1 * (((2 * Real.pi) ^ d)⁻¹ * N) := by
    refine hpiece .lRe 1 fun ξ => ?_
    rw [one_mul]
    simp only [reluCoeff, integral_const, Measure.real_def, hμI_univ, smul_eq_mul, abs_mul,
      abs_neg, abs_of_nonneg hcd_nn, abs_of_nonneg h2R_inv_nn, abs_of_nonneg (norm_nonneg ξ)]
    calc
      2 * R * (((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).re| * (‖ξ‖ * |Real.sin (-‖ξ‖ * R)|))
        = ((2 * Real.pi) ^ d)⁻¹ * (‖ξ‖ * |(g ξ).re|) * |Real.sin (-‖ξ‖ * R)| := by
          field_simp [hR_pos.ne']
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul (h2_w ξ) (Complex.abs_re_le_norm _) (abs_nonneg _) (weight_nonneg _ _))
            hcd_nn) (Real.abs_sin_le_one _) (abs_nonneg _)
            (mul_nonneg hcd_nn (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))
      _ = ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := mul_one _
  have hlIm : (∫ p, |reluCoeff R g (.lIm, p)| ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) ≤
      1 * (((2 * Real.pi) ^ d)⁻¹ * N) := by
    refine hpiece .lIm 1 fun ξ => ?_
    rw [one_mul]
    simp only [reluCoeff, integral_const, Measure.real_def, hμI_univ, smul_eq_mul, abs_mul,
      abs_neg, abs_of_nonneg hcd_nn, abs_of_nonneg h2R_inv_nn, abs_of_nonneg (norm_nonneg ξ)]
    calc
      2 * R * (((2 * Real.pi) ^ d)⁻¹ * (2 * R)⁻¹ * |(g ξ).im| * (‖ξ‖ * |Real.sin (-‖ξ‖ * R + Real.pi / 2)|))
        = ((2 * Real.pi) ^ d)⁻¹ * (‖ξ‖ * |(g ξ).im|) * |Real.sin (-‖ξ‖ * R + Real.pi / 2)| := by
          field_simp [hR_pos.ne']
      _ ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul (h2_w ξ) (Complex.abs_im_le_norm _) (abs_nonneg _) (weight_nonneg _ _))
            hcd_nn) (Real.abs_sin_le_one _) (abs_nonneg _)
            (mul_nonneg hcd_nn (mul_nonneg (weight_nonneg _ _) (norm_nonneg _)))
      _ = ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) := mul_one _
  have hi_le (k : ReLUPiece) :
      (∫ p, |reluCoeff R g (k, p)| ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) ≤
        (2 * R) * (((2 * Real.pi) ^ d)⁻¹ * N) := by
    refine hpiece k (2 * R) fun ξ => ?_
    have hdom_s : Integrable (fun _ : ℝ => ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖)) μI :=
      integrable_const _
    have hint_s : Integrable (fun s => |reluCoeff R g (k, ξ, s)|) μI :=
      hdom_s.mono'
        (continuous_abs.measurable.comp
          (hcoeff_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
        (ae_of_all _ fun s => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_reluCoeff_le hR g k ξ s)
    calc
      ∫ s, |reluCoeff R g (k, ξ, s)| ∂μI
        ≤ ∫ _ : ℝ, ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) ∂μI :=
          integral_mono hint_s hdom_s fun s => abs_reluCoeff_le hR g k ξ s
      _ = (2 * R) * (((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖)) := by
          rw [integral_const, Measure.real_def, hμI_univ, smul_eq_mul]
  have hiRe := hi_le .iRe
  have hiIm := hi_le .iIm
  linarith

private theorem integral_reluCoeff_reluNeuron_eq {R : ℝ} (hR : 1 ≤ R)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : Measurable g)
    (hw2_int : Integrable (fun ξ => weight (2 : ℝ) ξ * ‖g ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < R) :
    (∫ θ, reluCoeff R g θ * reluNeuron (reluParam R θ).1 (reluParam R θ).2 x ∂reluMeasure d R) =
      ((2 * Real.pi) ^ d)⁻¹ *
        ∫ ξ, ((g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-R) R)) :=
    isFiniteMeasure_Icc R
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hμI_univ := volume_Icc_toReal hR_pos.le
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-R) R)
  have hcoeff_meas := measurable_reluCoeff R hg_meas
  have hparam_meas := measurable_reluParam (d := d) R
  have hcoeff_int := integrable_reluCoeff hR hg_meas hw2_int
  have hdom_inner : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) p.1 * ‖g p.1‖))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI) :=
    (hw2_int.const_mul ((2 * Real.pi) ^ d)⁻¹).comp_fst μI
  have hrel_x_meas : Measurable (fun θ => reluNeuron (reluParam R θ).1 (reluParam R θ).2 x) :=
    (continuous_relu.comp ((continuous_fst.inner continuous_const).add continuous_snd)).measurable.comp
      hparam_meas
  have hrel_x_le (θ : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) :
      ‖reluNeuron (reluParam R θ).1 (reluParam R θ).2 x‖ ≤ 2 * R := by
    calc
      ‖reluNeuron (reluParam R θ).1 (reluParam R θ).2 x‖
        ≤ ‖(reluParam R θ).1‖ * ‖x‖ + |(reluParam R θ).2| := norm_reluNeuron_le _ _ _
      _ ≤ 1 * R + R := add_le_add
            (mul_le_mul (norm_reluParam_fst_le R θ) hx.le (norm_nonneg _) zero_le_one)
            (abs_reluParam_snd_le hR θ)
      _ = 2 * R := by ring
  have hint_x : Integrable (fun θ => reluCoeff R g θ *
      reluNeuron (reluParam R θ).1 (reluParam R θ).2 x) (reluMeasure d R) := by
    refine (hcoeff_int.norm.const_mul (2 * R)).mono'
      (hcoeff_meas.mul hrel_x_meas).aestronglyMeasurable (ae_of_all _ fun θ => ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm (2 * R)]
    exact mul_le_mul_of_nonneg_left (hrel_x_le θ) (abs_nonneg _)
  have hslice_x (k : ReLUPiece) : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      reluCoeff R g (k, p) * reluNeuron (reluParam R (k, p)).1 (reluParam R (k, p)).2 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI) := by
    refine (hdom_inner.const_mul (2 * R)).mono'
      ((hcoeff_meas.mul hrel_x_meas).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun ⟨ξ, s⟩ => ?_)
    rw [norm_mul, Real.norm_eq_abs, mul_comm (2 * R)]
    have hnn : 0 ≤ ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) ξ * ‖g ξ‖) :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (by positivity) d))
        (mul_nonneg (weight_nonneg _ _) (norm_nonneg _))
    exact mul_le_mul (abs_reluCoeff_le hR g k ξ s) (hrel_x_le (k, ξ, s)) (norm_nonneg _) hnn
  unfold reluMeasure at hint_x ⊢
  rw [integral_prod _ hint_x, integral_reluPiece_count]
  change (∑ k : ReLUPiece, ∫ p, reluCoeff R g (k, p) *
      reluNeuron (reluParam R (k, p)).1 (reluParam R (k, p)).2 x
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) = _
  simp_rw [fun k => integral_prod _ (hslice_x k)]
  rw [← integral_finset_sum Finset.univ fun k _ => (hslice_x k).integral_prod_left,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  dsimp only
  rw [sum_reluPiece]
  simp only [reluCoeff, reluParam, reluNeuron, inner_zero_left, zero_add]
  have hz_lt : |inner ℝ (unitDir ξ) x| < R := by
    calc
      |inner ℝ (unitDir ξ) x| ≤ ‖unitDir ξ‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_unitDir_le_one ξ) (norm_nonneg _)
      _ = ‖x‖ := one_mul _
      _ < R := hx
  have hrz : ‖ξ‖ * inner ℝ (unitDir ξ) x = inner ℝ x ξ := by
    rw [← real_inner_smul_left, norm_smul_unitDir, real_inner_comm]
  have hcos0 := cos_eq_relu_integral (R := R) ‖ξ‖ 0 (inner ℝ (unitDir ξ) x) hz_lt
  have hcos1 := cos_eq_relu_integral (R := R) ‖ξ‖ (Real.pi / 2) (inner ℝ (unitDir ξ) x) hz_lt
  simp only [add_zero, hrz, Real.cos_add_pi_div_two] at hcos0 hcos1
  set c_d : ℝ := ((2 * Real.pi) ^ d)⁻¹
  have hI4 : (∫ s, c_d * (g ξ).re * (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s)) *
        relu (inner ℝ (unitDir ξ) x + -clampR R s) ∂μI) =
      c_d * (g ξ).re * ∫ s in Set.Icc (-R) R, (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s)) *
        relu (inner ℝ (unitDir ξ) x - s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_ae measurableSet_Icc
    exact ae_of_all _ fun s hs => by rw [clampR_eq_self hs, sub_eq_add_neg]; ring
  have hI5 : (∫ s, c_d * (g ξ).im * (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2)) *
        relu (inner ℝ (unitDir ξ) x + -clampR R s) ∂μI) =
      c_d * (g ξ).im * ∫ s in Set.Icc (-R) R, (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2)) *
        relu (inner ℝ (unitDir ξ) x - s) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_ae measurableSet_Icc
    exact ae_of_all _ fun s hs => by rw [clampR_eq_self hs, sub_eq_add_neg]; ring
  rw [integral_const, integral_const, integral_const, integral_const, Measure.real_def, hμI_univ,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hI4, hI5]
  have hfac0 : 2 * R * (c_d * (2 * R)⁻¹ * (g ξ).re * Real.cos (-‖ξ‖ * R) * relu 1) =
      c_d * (g ξ).re * (Real.cos (-‖ξ‖ * R) * relu 1) := by field_simp [hR_pos.ne']
  have hfac1 : 2 * R * (c_d * (2 * R)⁻¹ * (g ξ).im * Real.cos (-‖ξ‖ * R + Real.pi / 2) * relu 1) =
      c_d * (g ξ).im * (Real.cos (-‖ξ‖ * R + Real.pi / 2) * relu 1) := by field_simp [hR_pos.ne']
  have hfac2 : 2 * R * (c_d * (2 * R)⁻¹ * (g ξ).re * (-‖ξ‖ * Real.sin (-‖ξ‖ * R)) *
        relu (inner ℝ (unitDir ξ) x + R)) =
      c_d * (g ξ).re * ((-‖ξ‖ * Real.sin (-‖ξ‖ * R)) * relu (inner ℝ (unitDir ξ) x + R)) := by
    field_simp [hR_pos.ne']
  have hfac3 : 2 * R * (c_d * (2 * R)⁻¹ * (g ξ).im * (-‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2)) *
        relu (inner ℝ (unitDir ξ) x + R)) =
      c_d * (g ξ).im * ((-‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2)) *
        relu (inner ℝ (unitDir ξ) x + R)) := by
    field_simp [hR_pos.ne']
  rw [hfac0, hfac1, hfac2, hfac3]
  calc
    _ = c_d * (g ξ).re * (Real.cos (-‖ξ‖ * R) * relu 1 +
          -‖ξ‖ * Real.sin (-‖ξ‖ * R) * relu (inner ℝ (unitDir ξ) x + R) +
          ∫ s in Set.Icc (-R) R, -‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s) * relu (inner ℝ (unitDir ξ) x - s)) +
        c_d * (g ξ).im * (Real.cos (-‖ξ‖ * R + Real.pi / 2) * relu 1 +
          -‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2) * relu (inner ℝ (unitDir ξ) x + R) +
          ∫ s in Set.Icc (-R) R, -‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2) *
            relu (inner ℝ (unitDir ξ) x - s)) := by ring
    _ = c_d * (g ξ).re * Real.cos (inner ℝ x ξ) + c_d * (g ξ).im * (-Real.sin (inner ℝ x ξ)) := by
        simp only [Real.cos_add_pi_div_two]
        rw [← hcos0, ← hcos1]
    _ = c_d * ((g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ)) := by ring

private theorem integral_reluCoeff_reluNeuronGrad_eq {R : ℝ} (hR : 1 ≤ R)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : Measurable g)
    (hw2_int : Integrable (fun ξ => weight (2 : ℝ) ξ * ‖g ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < R) :
    (∫ θ, reluCoeff R g θ • reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x ∂reluMeasure d R) =
      ((2 * Real.pi) ^ d)⁻¹ •
        ∫ ξ, (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-R) R)) :=
    isFiniteMeasure_Icc R
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hμI_univ := volume_Icc_toReal hR_pos.le
  let μI : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-R) R)
  have hcoeff_meas := measurable_reluCoeff R hg_meas
  have hparam_meas := measurable_reluParam (d := d) R
  have hcoeff_int := integrable_reluCoeff hR hg_meas hw2_int
  have hdom_inner : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      ((2 * Real.pi) ^ d)⁻¹ * (weight (2 : ℝ) p.1 * ‖g p.1‖))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI) :=
    (hw2_int.const_mul ((2 * Real.pi) ^ d)⁻¹).comp_fst μI
  have hgrad_x_meas : Measurable (fun θ => reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x) :=
    ((measurable_reluDeriv.comp
      ((continuous_fst.inner continuous_const).add continuous_snd).measurable).smul
      measurable_fst).comp hparam_meas
  have hint_gx : Integrable
      (fun θ => reluCoeff R g θ • reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x)
      (reluMeasure d R) := by
    refine hcoeff_int.norm.mono' (hcoeff_meas.smul hgrad_x_meas).aestronglyMeasurable
      (ae_of_all _ fun θ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((norm_reluNeuronGrad_le _ _ _).trans (norm_reluParam_fst_le R θ))
  have hslice_gx (k : ReLUPiece) : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
      reluCoeff R g (k, p) • reluNeuronGrad (reluParam R (k, p)).1 (reluParam R (k, p)).2 x)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI) := by
    refine hdom_inner.mono'
      ((hcoeff_meas.smul hgrad_x_meas).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun ⟨ξ, s⟩ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((norm_reluNeuronGrad_le _ _ _).trans (norm_reluParam_fst_le R (k, ξ, s)))).trans
      (abs_reluCoeff_le hR g k ξ s)
  unfold reluMeasure at hint_gx ⊢
  rw [integral_prod _ hint_gx, integral_reluPiece_count]
  change (∑ k : ReLUPiece, ∫ p, reluCoeff R g (k, p) •
      reluNeuronGrad (reluParam R (k, p)).1 (reluParam R (k, p)).2 x
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).prod μI)) = _
  simp_rw [fun k => integral_prod _ (hslice_gx k)]
  rw [← integral_finset_sum Finset.univ fun k _ => (hslice_gx k).integral_prod_left,
    ← integral_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  dsimp only
  rw [sum_reluPiece]
  simp only [reluCoeff, reluParam, reluNeuronGrad, smul_zero, integral_zero, zero_add]
  have hz_lt : |inner ℝ (unitDir ξ) x| < R := by
    calc
      |inner ℝ (unitDir ξ) x| ≤ ‖unitDir ξ‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_unitDir_le_one ξ) (norm_nonneg _)
      _ = ‖x‖ := one_mul _
      _ < R := hx
  have hrz : ‖ξ‖ * inner ℝ (unitDir ξ) x = inner ℝ x ξ := by
    rw [← real_inner_smul_left, norm_smul_unitDir, real_inner_comm]
  have hsin0 := neg_sin_eq_reluDeriv_integral (R := R) ‖ξ‖ 0 (inner ℝ (unitDir ξ) x) hz_lt
  have hsin1 := neg_sin_eq_reluDeriv_integral (R := R) ‖ξ‖ (Real.pi / 2) (inner ℝ (unitDir ξ) x) hz_lt
  simp only [add_zero, hrz, Real.sin_add_pi_div_two] at hsin0 hsin1
  set c_d : ℝ := ((2 * Real.pi) ^ d)⁻¹
  have hI4 : (∫ s, (c_d * (g ξ).re * (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s))) •
        (reluDeriv (inner ℝ (unitDir ξ) x + -clampR R s) • unitDir ξ) ∂μI) =
      (c_d * (g ξ).re * ∫ s in Set.Icc (-R) R, (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s)) *
        reluDeriv (inner ℝ (unitDir ξ) x - s)) • unitDir ξ := by
    simp_rw [smul_smul]
    rw [integral_smul_const, ← integral_const_mul]
    congr 1
    apply setIntegral_congr_ae measurableSet_Icc
    exact ae_of_all _ fun s hs => by rw [clampR_eq_self hs, sub_eq_add_neg]; ring
  have hI5 : (∫ s, (c_d * (g ξ).im * (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2))) •
        (reluDeriv (inner ℝ (unitDir ξ) x + -clampR R s) • unitDir ξ) ∂μI) =
      (c_d * (g ξ).im * ∫ s in Set.Icc (-R) R, (-‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2)) *
        reluDeriv (inner ℝ (unitDir ξ) x - s)) • unitDir ξ := by
    simp_rw [smul_smul]
    rw [integral_smul_const, ← integral_const_mul]
    congr 1
    apply setIntegral_congr_ae measurableSet_Icc
    exact ae_of_all _ fun s hs => by rw [clampR_eq_self hs, sub_eq_add_neg]; ring
  rw [integral_const, integral_const, Measure.real_def, hμI_univ, smul_smul, smul_smul,
    smul_smul, smul_smul, hI4, hI5, ← add_smul, ← add_smul, ← add_smul]
  have hfac2 : 2 * R * (c_d * (2 * R)⁻¹ * (g ξ).re * (-‖ξ‖ * Real.sin (-‖ξ‖ * R))) *
        reluDeriv (inner ℝ (unitDir ξ) x + R) =
      c_d * (g ξ).re * ((-‖ξ‖ * Real.sin (-‖ξ‖ * R)) *
        reluDeriv (inner ℝ (unitDir ξ) x + R)) := by field_simp [hR_pos.ne']
  have hfac3 : 2 * R * (c_d * (2 * R)⁻¹ * (g ξ).im * (-‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2))) *
        reluDeriv (inner ℝ (unitDir ξ) x + R) =
      c_d * (g ξ).im * ((-‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2)) *
        reluDeriv (inner ℝ (unitDir ξ) x + R)) := by field_simp [hR_pos.ne']
  rw [hfac2, hfac3]
  have hcomb : c_d * (g ξ).re * (-‖ξ‖ * Real.sin (-‖ξ‖ * R) * reluDeriv (inner ℝ (unitDir ξ) x + R)) +
      c_d * (g ξ).im * (-‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2) * reluDeriv (inner ℝ (unitDir ξ) x + R)) +
      c_d * (g ξ).re * (∫ s in Set.Icc (-R) R, -‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s) * reluDeriv (inner ℝ (unitDir ξ) x - s)) +
      c_d * (g ξ).im * (∫ s in Set.Icc (-R) R, -‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2) * reluDeriv (inner ℝ (unitDir ξ) x - s)) =
      c_d * (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) * ‖ξ‖ := by
    calc
      _ = c_d * (g ξ).re * (-‖ξ‖ * Real.sin (-‖ξ‖ * R) * reluDeriv (inner ℝ (unitDir ξ) x + R) +
            ∫ s in Set.Icc (-R) R, -‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s) * reluDeriv (inner ℝ (unitDir ξ) x - s)) +
          c_d * (g ξ).im * (-‖ξ‖ * Real.sin (-‖ξ‖ * R + Real.pi / 2) * reluDeriv (inner ℝ (unitDir ξ) x + R) +
            ∫ s in Set.Icc (-R) R, -‖ξ‖ ^ 2 * Real.cos (‖ξ‖ * s + Real.pi / 2) * reluDeriv (inner ℝ (unitDir ξ) x - s)) := by
            ring
      _ = c_d * (g ξ).re * (-‖ξ‖ * Real.sin (inner ℝ x ξ)) +
          c_d * (g ξ).im * (-‖ξ‖ * Real.cos (inner ℝ x ξ)) := by
          simp only [Real.sin_add_pi_div_two]
          rw [← hsin0, ← hsin1]
      _ = c_d * (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) * ‖ξ‖ := by ring
  rw [hcomb, mul_smul, norm_smul_unitDir, smul_smul]

private theorem measurable_reluNeuron_joint (R : ℝ) :
    Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      reluNeuron (reluParam R q.1).1 (reluParam R q.1).2 q.2) := by
  have h1 : Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      (reluParam R q.1).1) := measurable_fst.comp ((measurable_reluParam R).comp measurable_fst)
  have h2 : Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      (reluParam R q.1).2) := measurable_snd.comp ((measurable_reluParam R).comp measurable_fst)
  have hinn : Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      inner ℝ (reluParam R q.1).1 q.2) :=
    (continuous_fst.inner continuous_snd).measurable.comp (h1.prodMk measurable_snd)
  exact continuous_relu.measurable.comp (hinn.add h2)

private theorem measurable_reluNeuronGrad_joint (R : ℝ) :
    Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      reluNeuronGrad (reluParam R q.1).1 (reluParam R q.1).2 q.2) := by
  have h1 : Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      (reluParam R q.1).1) := measurable_fst.comp ((measurable_reluParam R).comp measurable_fst)
  have h2 : Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      (reluParam R q.1).2) := measurable_snd.comp ((measurable_reluParam R).comp measurable_fst)
  have hinn : Measurable (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
      inner ℝ (reluParam R q.1).1 q.2) :=
    (continuous_fst.inner continuous_snd).measurable.comp (h1.prodMk measurable_snd)
  exact (measurable_reluDeriv.comp (hinn.add h2)).smul h1

private theorem integral_reluCoeff_atomH1_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {R : ℝ} (hR : 1 ≤ R)
    (hΩR : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hae_lt_R : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω), ‖x‖ < R)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg_meas : Measurable g)
    (hw2_int : Integrable (fun ξ => weight (2 : ℝ) ξ * ‖g ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {uReal : EuclideanSpace ℝ (Fin d) → ℝ}
    {uGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (huReal_memLp : MemLp uReal 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (huGrad_memLp : MemLp uGrad 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
    (hre_u : ∀ x, uReal x = ((2 * Real.pi) ^ d)⁻¹ *
      ∫ ξ, ((g ξ).re * Real.cos (inner ℝ x ξ) - (g ξ).im * Real.sin (inner ℝ x ξ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
    (huGrad_eq : ∀ x, uGrad x = ((2 * Real.pi) ^ d)⁻¹ •
      ∫ ξ, (-(g ξ).re * Real.sin (inner ℝ x ξ) - (g ξ).im * Real.cos (inner ℝ x ξ)) • ξ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (∫ θ, reluCoeff R g θ • atomH1 hΩ (reluParam R θ) ∂reluMeasure d R) =
      mkH1 huReal_memLp huGrad_memLp := by
  haveI : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-R) R)) :=
    isFiniteMeasure_Icc R
  haveI : SFinite (reluMeasure d R) := by
    unfold reluMeasure; infer_instance
  let μΘ := reluMeasure d R
  let μΩ := (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω
  have hcoeff_meas := measurable_reluCoeff R hg_meas
  have hparam_meas := measurable_reluParam (d := d) R
  have hcoeff_int := integrable_reluCoeff hR hg_meas hw2_int
  have hatom_aemeas : AEStronglyMeasurable (fun θ => atomH1 hΩ (reluParam R θ)) μΘ :=
    (continuous_atomH1 hΩ).comp_aestronglyMeasurable hparam_meas.aestronglyMeasurable
  let K_atom : ℝ := Real.sqrt
    (((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * ((2 * R) ^ 2 + 1))
  have hprod_int : Integrable (fun θ => reluCoeff R g θ • atomH1 hΩ (reluParam R θ)) μΘ := by
    refine (hcoeff_int.norm.mul_const K_atom).mono'
      (hcoeff_meas.aestronglyMeasurable.smul hatom_aemeas) (ae_of_all _ fun θ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (norm_atomH1_le hΩ hΩR (norm_reluParam_fst_le R θ) (abs_reluParam_snd_le hR θ))
      (abs_nonneg _)
  apply ext_inner_left ℝ
  intro v
  have hLHS : inner ℝ v (∫ θ, reluCoeff R g θ • atomH1 hΩ (reluParam R θ) ∂μΘ) =
      ∫ θ, reluCoeff R g θ * inner ℝ v (atomH1 hΩ (reluParam R θ)) ∂μΘ := by
    have h1 : inner ℝ v (∫ θ, reluCoeff R g θ • atomH1 hΩ (reluParam R θ) ∂μΘ) =
        innerSL ℝ v (∫ θ, reluCoeff R g θ • atomH1 hΩ (reluParam R θ) ∂μΘ) := rfl
    rw [h1, ← (innerSL ℝ v).integral_comp_comm hprod_int]
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by
      dsimp only
      rw [innerSL_apply_apply, real_inner_smul_right]
  rw [hLHS]
  have hsplit_inner (θ : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) :
      reluCoeff R g θ * inner ℝ v (atomH1 hΩ (reluParam R θ)) =
        (∫ x, reluCoeff R g θ * (((WithLp.ofLp v).1 x) *
          reluNeuron (reluParam R θ).1 (reluParam R θ).2 x) ∂μΩ) +
        (∫ x, reluCoeff R g θ * inner ℝ ((WithLp.ofLp v).2 x)
          (reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x) ∂μΩ) := by
    rw [atomH1, inner_mkH1, mul_add, ← integral_const_mul, ← integral_const_mul]
  rw [integral_congr_ae (ae_of_all _ hsplit_inner)]
  have hint_v1_prod : Integrable
      (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
        reluCoeff R g q.1 * (((WithLp.ofLp v).1 q.2) *
          reluNeuron (reluParam R q.1).1 (reluParam R q.1).2 q.2))
      (μΘ.prod μΩ) := by
    have hmeas : AEStronglyMeasurable
        (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
          reluCoeff R g q.1 * (((WithLp.ofLp v).1 q.2) *
            reluNeuron (reluParam R q.1).1 (reluParam R q.1).2 q.2))
        (μΘ.prod μΩ) :=
      (hcoeff_meas.comp measurable_fst).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable (WithLp.ofLp v).1).comp_snd).mul
          (measurable_reluNeuron_joint R).aestronglyMeasurable)
    have hv1_L1 : Integrable (fun x => ‖(WithLp.ofLp v).1 x‖) μΩ :=
      ((Lp.memLp (WithLp.ofLp v).1).integrable one_le_two).norm
    refine ((hcoeff_int.norm.const_mul (2 * R)).mul_prod hv1_L1).mono' hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hae_lt_R] with ⟨θ, x⟩ hx
    rw [norm_mul, norm_mul, Real.norm_eq_abs]
    have hrel_le : ‖reluNeuron (reluParam R θ).1 (reluParam R θ).2 x‖ ≤ 2 * R := by
      calc
        ‖reluNeuron (reluParam R θ).1 (reluParam R θ).2 x‖
          ≤ ‖(reluParam R θ).1‖ * ‖x‖ + |(reluParam R θ).2| := norm_reluNeuron_le _ _ _
        _ ≤ 1 * R + R := add_le_add
              (mul_le_mul (norm_reluParam_fst_le R θ) hx.le (norm_nonneg _) zero_le_one)
              (abs_reluParam_snd_le hR θ)
        _ = 2 * R := by ring
    calc
      |reluCoeff R g θ| * (‖(WithLp.ofLp v).1 x‖ * ‖reluNeuron (reluParam R θ).1 (reluParam R θ).2 x‖)
        ≤ |reluCoeff R g θ| * (‖(WithLp.ofLp v).1 x‖ * (2 * R)) := by gcongr
      _ = 2 * R * |reluCoeff R g θ| * ‖(WithLp.ofLp v).1 x‖ := by ring
  have hint_v2_prod : Integrable
      (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
        reluCoeff R g q.1 * inner ℝ ((WithLp.ofLp v).2 q.2)
          (reluNeuronGrad (reluParam R q.1).1 (reluParam R q.1).2 q.2))
      (μΘ.prod μΩ) := by
    have hmeas : AEStronglyMeasurable
        (fun q : (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) × EuclideanSpace ℝ (Fin d) =>
          reluCoeff R g q.1 * inner ℝ ((WithLp.ofLp v).2 q.2)
            (reluNeuronGrad (reluParam R q.1).1 (reluParam R q.1).2 q.2))
        (μΘ.prod μΩ) :=
      (hcoeff_meas.comp measurable_fst).aestronglyMeasurable.mul
        (((Lp.aestronglyMeasurable (WithLp.ofLp v).2).comp_snd).inner
          (measurable_reluNeuronGrad_joint R).aestronglyMeasurable)
    have hv2_L1 : Integrable (fun x => ‖(WithLp.ofLp v).2 x‖) μΩ :=
      ((Lp.memLp (WithLp.ofLp v).2).integrable one_le_two).norm
    refine (hcoeff_int.norm.mul_prod hv2_L1).mono' hmeas (ae_of_all _ fun ⟨θ, x⟩ => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hinner_le : |inner ℝ ((WithLp.ofLp v).2 x)
        (reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x)| ≤ ‖(WithLp.ofLp v).2 x‖ := by
      calc
        |inner ℝ ((WithLp.ofLp v).2 x) (reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x)|
          ≤ ‖(WithLp.ofLp v).2 x‖ * ‖reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x‖ :=
              abs_real_inner_le_norm _ _
        _ ≤ ‖(WithLp.ofLp v).2 x‖ * 1 := mul_le_mul_of_nonneg_left
              ((norm_reluNeuronGrad_le _ _ _).trans (norm_reluParam_fst_le R θ)) (norm_nonneg _)
        _ = ‖(WithLp.ofLp v).2 x‖ := mul_one _
    exact mul_le_mul_of_nonneg_left hinner_le (abs_nonneg _)
  have hswap1 := integral_integral_swap
    (f := fun θ x => reluCoeff R g θ * (((WithLp.ofLp v).1 x) *
      reluNeuron (reluParam R θ).1 (reluParam R θ).2 x)) hint_v1_prod
  have hswap2 := integral_integral_swap
    (f := fun θ x => reluCoeff R g θ * inner ℝ ((WithLp.ofLp v).2 x)
      (reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x)) hint_v2_prod
  rw [integral_add hint_v1_prod.integral_prod_left hint_v2_prod.integral_prod_left,
    hswap1, hswap2, inner_mkH1]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hae_lt_R] with x hx
    have hfactor : (∫ θ, reluCoeff R g θ * (((WithLp.ofLp v).1 x) *
          reluNeuron (reluParam R θ).1 (reluParam R θ).2 x) ∂μΘ) =
        ((WithLp.ofLp v).1 x) * ∫ θ, reluCoeff R g θ *
          reluNeuron (reluParam R θ).1 (reluParam R θ).2 x ∂μΘ := by
      rw [← integral_const_mul]
      congr 1; funext θ; ring
    rw [hfactor, integral_reluCoeff_reluNeuron_eq hR hg_meas hw2_int hx, ← hre_u x]
  · refine integral_congr_ae ?_
    filter_upwards [hae_lt_R] with x hx
    have hgrad_x_meas : Measurable (fun θ => reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x) :=
      ((measurable_reluDeriv.comp
        ((continuous_fst.inner continuous_const).add continuous_snd).measurable).smul
        measurable_fst).comp hparam_meas
    have hint_gx : Integrable
        (fun θ => reluCoeff R g θ • reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x) μΘ := by
      refine hcoeff_int.norm.mono' (hcoeff_meas.smul hgrad_x_meas).aestronglyMeasurable
        (ae_of_all _ fun θ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((norm_reluNeuronGrad_le _ _ _).trans (norm_reluParam_fst_le R θ))
    have hpull : (∫ θ, reluCoeff R g θ * inner ℝ ((WithLp.ofLp v).2 x)
          (reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x) ∂μΘ) =
        inner ℝ ((WithLp.ofLp v).2 x)
          (∫ θ, reluCoeff R g θ • reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x ∂μΘ) := by
      have h1 : inner ℝ ((WithLp.ofLp v).2 x)
          (∫ θ, reluCoeff R g θ • reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x ∂μΘ) =
          innerSL ℝ ((WithLp.ofLp v).2 x)
            (∫ θ, reluCoeff R g θ • reluNeuronGrad (reluParam R θ).1 (reluParam R θ).2 x ∂μΘ) := rfl
      rw [h1, ← (innerSL ℝ ((WithLp.ofLp v).2 x)).integral_comp_comm hint_gx]
      congr 1; funext θ
      rw [innerSL_apply_apply, real_inner_smul_right]
    rw [hpull, integral_reluCoeff_reluNeuronGrad_eq hR hg_meas hw2_int hx, ← huGrad_eq x]

/-- Siegel–Xu [26, Corollary 1] in `H¹(Ω)`: for every bounded set `Ω ⊂ ℝ^d`,
there is a constant `C_{Ω,d} > 0` depending only on `Ω` and `d` such that every
`u ∈ B²(ℝ^d)` (via its real part `u_real`, which equals `u` when `u` is
real-valued) and every `n ≥ 1` admit an `n`-neuron real shallow ReLU network
`u_n` satisfying `‖u_real - u_n‖_{H¹(Ω)} ≤ C_{Ω,d} n^{-1/2} ‖u‖_{B²}`. -/
theorem exists_shallowReLU_H1_approx
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpectralBarron (2 : ℝ) (EuclideanSpace ℝ (Fin d))) (n : ℕ), 1 ≤ n →
        ∃ (uGrad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
          (∀ x, HasFDerivAt (fun y => (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 y).re)
            (innerSL ℝ (uGrad x)) x) ∧
          (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFDerivAt (shallowReLUNetwork n β w b)
              (innerSL ℝ (shallowReLUNetworkGrad n β w b x)) x) ∧
          Real.sqrt
            ((∫ x in Ω, ((toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 x).re -
                shallowReLUNetwork n β w b x) ^ 2
              ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
             (∫ x in Ω, ‖uGrad x - shallowReLUNetworkGrad n β w b x‖ ^ 2
              ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))) ≤
            C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖u‖ := by
  haveI : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    isFiniteMeasure_restrict_of_isBounded hΩ
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R : ℝ := max R₀ 0 + 1
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [le_max_right R₀ 0]
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-R) R)) :=
    isFiniteMeasure_Icc R
  have hΩR1 : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R - 1) := by
    have heq : R - 1 = max R₀ 0 := by dsimp only [R]; ring
    rw [heq]
    exact hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 0))
  have hΩR : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R :=
    hΩR1.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hae_lt_R : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω),
      ‖x‖ < R := by
    filter_upwards [ae_mono (Measure.restrict_mono hΩR1 le_rfl)
      (ae_restrict_mem Metric.isClosed_closedBall.measurableSet)] with x hx
    have hxn : ‖x‖ ≤ R - 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    linarith
  let c_d : ℝ := ((2 * Real.pi) ^ d)⁻¹
  let K_atom : ℝ := Real.sqrt
    (((volume : Measure (EuclideanSpace ℝ (Fin d))) Ω).toReal * ((2 * R) ^ 2 + 1))
  have hK_nn : 0 ≤ K_atom := Real.sqrt_nonneg _
  let C_const : ℝ := 2 * c_d * (2 * R + 2) * K_atom + 1
  have hC_pos : 0 < C_const := by
    have hcd_nn : 0 ≤ c_d := inv_nonneg.mpr (pow_nonneg (by positivity) d)
    have : 0 ≤ 2 * c_d * (2 * R + 2) * K_atom := by positivity
    linarith
  refine ⟨C_const, hC_pos, fun u n hn => ?_⟩
  obtain ⟨g, uGrad, hg_meas, hg, hnorm_u, hre_u, huGrad_eq, hufderiv, huGrad_bound, huGrad_cont⟩ :=
    spectralBarron_two_realPart_gradient u
  let uReal : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1 x).re
  have huReal_memLp : MemLp uReal 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    MemLp.of_bound
      (Complex.continuous_re.comp (toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1).continuous).aestronglyMeasurable
      ‖toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1‖
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans
          ((toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) u.1).norm_coe_le_norm x))
  have huGrad_memLp : MemLp uGrad 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω) :=
    MemLp.of_bound huGrad_cont.aestronglyMeasurable (c_d * (2 * ‖u‖))
      (ae_of_all _ huGrad_bound)
  let uH1 : H1Space Ω := mkH1 huReal_memLp huGrad_memLp
  let μΘ : Measure (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) := reluMeasure d R
  have hw2_int : Integrable (fun ξ => weight (2 : ℝ) ξ * ‖g ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine hg.norm.congr (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]
  have hcoeff_meas : Measurable (reluCoeff R g) := measurable_reluCoeff R hg_meas
  have hparam_meas : Measurable (reluParam (d := d) R) := measurable_reluParam R
  have hcoeff_int : Integrable (reluCoeff R g) μΘ := integrable_reluCoeff hR_ge1 hg_meas hw2_int
  let M : ℝ := ∫ θ, |reluCoeff R g θ| ∂μΘ
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hM_le : M ≤ 2 * c_d * (2 * R + 2) * ‖u‖ := by
    rw [hnorm_u]
    exact integral_abs_reluCoeff_le hR_ge1 hg_meas hw2_int
  have hatom_aemeas : AEStronglyMeasurable (fun θ => atomH1 hΩ (reluParam R θ)) μΘ :=
    (continuous_atomH1 hΩ).comp_aestronglyMeasurable hparam_meas.aestronglyMeasurable
  have hbochner_eq : (∫ θ, reluCoeff R g θ • atomH1 hΩ (reluParam R θ) ∂μΘ) = uH1 :=
    integral_reluCoeff_atomH1_eq hΩ hR_ge1 hΩR hae_lt_R hg_meas hw2_int
      huReal_memLp huGrad_memLp hre_u huGrad_eq
  -- Split into `M = 0` (so `uH1 = 0`) and `M > 0` (apply Maurey!).
  have hsqrt_pow : ((n : ℝ) ^ (-(1 / 2 : ℝ))) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n)]
  by_cases hM0 : M = 0
  · have hcoeff_zero : reluCoeff R g =ᵐ[μΘ] 0 := by
      have h := (integral_eq_zero_iff_of_nonneg (fun θ => abs_nonneg (reluCoeff R g θ))
        hcoeff_int.norm).mp hM0
      filter_upwards [h] with θ hθ
      exact abs_eq_zero.mp hθ
    have huH1_zero : uH1 = 0 := by
      rw [← hbochner_eq]
      have hz : (fun θ => reluCoeff R g θ • atomH1 hΩ (reluParam R θ)) =ᵐ[μΘ] 0 := by
        filter_upwards [hcoeff_zero] with θ hθ
        simp only [Pi.zero_apply, hθ, zero_smul]
      rw [integral_congr_ae hz]
      simp only [Pi.zero_apply, integral_zero]
    refine ⟨uGrad, fun _ => 0, fun _ => 0, fun _ => 0, hufderiv,
      ae_hasFDerivAt_shallowReLUNetwork n _ _ _, ?_⟩
    have hnet0 : mkH1 (memLp_shallowReLUNetwork hΩ n (fun _ => 0) (fun _ => 0) (fun _ => 0))
        (memLp_shallowReLUNetworkGrad hΩ n (fun _ => 0) (fun _ => 0) (fun _ => 0)) = 0 := by
      rw [← sum_smul_atomH1 hΩ]
      simp
    have hdiff0 : ‖uH1 - mkH1 (memLp_shallowReLUNetwork hΩ n (fun _ => 0) (fun _ => 0) (fun _ => 0))
        (memLp_shallowReLUNetworkGrad hΩ n (fun _ => 0) (fun _ => 0) (fun _ => 0))‖ = 0 := by
      rw [huH1_zero, hnet0, sub_zero, norm_zero]
    have hsq_eq : ‖uH1 - mkH1 (memLp_shallowReLUNetwork hΩ n (fun _ => 0) (fun _ => 0) (fun _ => 0))
        (memLp_shallowReLUNetworkGrad hΩ n (fun _ => 0) (fun _ => 0) (fun _ => 0))‖ ^ 2 =
        (∫ x in Ω, (uReal x - shallowReLUNetwork n (fun _ => 0) (fun _ => 0) (fun _ => 0) x) ^ 2) +
        (∫ x in Ω, ‖uGrad x - shallowReLUNetworkGrad n (fun _ => 0) (fun _ => 0) (fun _ => 0) x‖ ^ 2) := by
      dsimp only [uH1]
      rw [mkH1_sub, norm_mkH1_sq]
      rfl
    rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _), hdiff0]
    exact mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (norm_nonneg u)
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    let ρ : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun θ => M⁻¹ * |reluCoeff R g θ|
    let P : Measure (ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) :=
      μΘ.withDensity (fun θ => ENNReal.ofReal (ρ θ))
    have hρ_int : Integrable ρ μΘ := hcoeff_int.norm.const_mul M⁻¹
    have hρ_nn : ∀ θ, 0 ≤ ρ θ := fun θ => mul_nonneg (inv_nonneg.mpr hM_pos.le) (abs_nonneg _)
    have hP_prob : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn)]
      have hint_one : ∫ θ, ρ θ ∂μΘ = 1 := by
        simp only [ρ, integral_const_mul]
        exact inv_mul_cancel₀ hM_pos.ne'
      rw [hint_one, ENNReal.ofReal_one]
    haveI : IsProbabilityMeasure P := hP_prob
    let sgn : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
      fun θ => if 0 ≤ reluCoeff R g θ then 1 else -1
    let ψ : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ) → H1Space Ω :=
      fun θ => (sgn θ * M) • atomH1 hΩ (reluParam R θ)
    have hsgn_meas : Measurable sgn :=
      Measurable.ite (measurableSet_le measurable_const hcoeff_meas) measurable_const measurable_const
    have hψ_aemeas : AEStronglyMeasurable ψ P :=
      ((hsgn_meas.mul measurable_const).aestronglyMeasurable.smul hatom_aemeas).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hψ_bound (θ : ReLUPiece × (EuclideanSpace ℝ (Fin d) × ℝ)) : ‖ψ θ‖ ≤ M * K_atom := by
      simp only [ψ, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hM_pos]
      have hsgn_abs : |sgn θ| = 1 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      rw [hsgn_abs, one_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_atomH1_le hΩ hΩR (norm_reluParam_fst_le R θ) (abs_reluParam_snd_le hR_ge1 θ))
        hM_pos.le
    have hψ_mean : ∫ θ, ψ θ ∂P = uH1 := by
      rw [← hbochner_eq]
      have hρ_aemeas : AEMeasurable (fun θ => ENNReal.ofReal (ρ θ)) μΘ :=
        hρ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_aemeas
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      refine ae_of_all _ fun θ => ?_
      dsimp only
      rw [ENNReal.toReal_ofReal (hρ_nn θ), smul_smul]
      congr 1
      dsimp only [ρ, sgn]
      split_ifs with h
      · rw [abs_of_nonneg h]; field_simp [hM_pos.ne']
      · rw [abs_of_neg (not_le.mp h)]; field_simp [hM_pos.ne']
    obtain ⟨samp, hsamp⟩ :=
      exists_maurey_average P hψ_aemeas (mul_nonneg hM_pos.le hK_nn) hψ_bound hn
    rw [hψ_mean] at hsamp
    let β : Fin n → ℝ := fun j => (n : ℝ)⁻¹ * (sgn (samp j) * M)
    let w : Fin n → EuclideanSpace ℝ (Fin d) := fun j => (reluParam R (samp j)).1
    let b : Fin n → ℝ := fun j => (reluParam R (samp j)).2
    refine ⟨uGrad, β, w, b, hufderiv, ae_hasFDerivAt_shallowReLUNetwork n β w b, ?_⟩
    have havg_eq : (n : ℝ)⁻¹ • ∑ j : Fin n, ψ (samp j) =
        mkH1 (memLp_shallowReLUNetwork hΩ n β w b) (memLp_shallowReLUNetworkGrad hΩ n β w b) := by
      rw [Finset.smul_sum, ← sum_smul_atomH1 hΩ]
      apply Finset.sum_congr rfl
      intro j _
      simp only [ψ, β, w, b, smul_smul]
    rw [havg_eq] at hsamp
    have hsq_eq : ‖uH1 - mkH1 (memLp_shallowReLUNetwork hΩ n β w b)
        (memLp_shallowReLUNetworkGrad hΩ n β w b)‖ ^ 2 =
        (∫ x in Ω, (uReal x - shallowReLUNetwork n β w b x) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
        (∫ x in Ω, ‖uGrad x - shallowReLUNetworkGrad n β w b x‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      dsimp only [uH1]
      rw [mkH1_sub, norm_mkH1_sq]
      rfl
    rw [← hsq_eq, Real.sqrt_sq (norm_nonneg _), hsqrt_pow]
    calc
      ‖uH1 - mkH1 (memLp_shallowReLUNetwork hΩ n β w b)
          (memLp_shallowReLUNetworkGrad hΩ n β w b)‖
        ≤ M * K_atom / Real.sqrt (n : ℝ) := hsamp
      _ = M * K_atom * (Real.sqrt (n : ℝ))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * c_d * (2 * R + 2) * ‖u‖) * K_atom * (Real.sqrt (n : ℝ))⁻¹ := by gcongr
      _ = (2 * c_d * (2 * R + 2) * K_atom) * (Real.sqrt (n : ℝ))⁻¹ * ‖u‖ := by ring
      _ ≤ C_const * (Real.sqrt (n : ℝ))⁻¹ * ‖u‖ := by
          gcongr
          dsimp only [C_const]
          linarith

/-! ### Remark 1.4: Shallow ReLU approximation for elliptic PDE solutions -/

/-- Remark 1.4 (p. 3, under author ruling `Q-REAL`): for any bounded domain
`Ω ⊂ ℝ^d`, there exists a constant `C_{Ω,d} > 0` (depending ONLY on `Ω` and `d`,
uniform over all elliptic operators) such that for every uniformly elliptic
second-order differential operator `L = ∑_{|α| ≤ 2} a_α D^α` with coefficients
`a_α = c_α + f_α` (`f_α ∈ B^k(ℝ^d) ∩ C_b^∞(ℝ^d)`, `k ≥ 2`), there exists a
constant `C_L > 0` (depending only on `L`) such that every real-valued solution
`u ∈ B⁰(ℝ^d)` of `L u = f` with `f ∈ B⁰(ℝ^d)` belongs to `B²(ℝ^d)` with
`‖u‖_{B²} ≤ C_L (‖f‖_{B⁰} + ‖u‖_{B⁰})`, and for every `n ≥ 1` admits an
`n`-neuron real shallow ReLU network `u_n` satisfying
`‖u - u_n‖_{H¹(Ω)} ≤ C_{Ω,d} n^{-1/2} ‖u‖_{B²} ≤ C_{Ω,d} C_L n^{-1/2} (‖f‖_{B⁰} + ‖u‖_{B⁰})`. -/
theorem remark_1_4_elliptic_relu_approx
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded Ω) :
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
                  (β : Fin n → ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
                  (∀ x, HasFDerivAt (fun y => (toBoundedContinuous (le_refl 0) u.1 y).re)
                    (innerSL ℝ (uGrad x)) x) ∧
                  (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
                    HasFDerivAt (shallowReLUNetwork n β w b)
                      (innerSL ℝ (shallowReLUNetworkGrad n β w b x)) x) ∧
                  Real.sqrt
                    ((∫ x in Ω, ((toBoundedContinuous (le_refl 0) u.1 x).re -
                        shallowReLUNetwork n β w b x) ^ 2
                      ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) +
                     (∫ x in Ω, ‖uGrad x - shallowReLUNetworkGrad n β w b x‖ ^ 2
                      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))) ≤
                    CΩ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖v‖ := by
  obtain ⟨CΩ, hCΩ, happrox⟩ := exists_shallowReLU_H1_approx Ω hΩ
  refine ⟨CΩ, hCΩ, fun k hk c fcoeff a ha_eq hfsmooth hfbound hellip => ?_⟩
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨CL, hCL, hreg⟩ := corollary_4_5_spectralBarron k hk c fcoeff a ha_eq hfsmooth hfbound
    hellip 0 (by linarith) (by linarith)
  refine ⟨CL, hCL, fun u f hreal hLu => ?_⟩
  obtain ⟨v0, hv0_dist, hv0_norm⟩ := hreg u f hLu
  let v : SpectralBarron (2 : ℝ) (EuclideanSpace ℝ (Fin d)) :=
    castSpectralOrder (zero_add (2 : ℝ)) v0
  have hv_dist : v.toDistribution = u.toDistribution := hv0_dist
  have hv_norm : ‖v‖ ≤ CL * (‖f‖ + ‖u‖) := by
    rw [norm_castSpectralOrder]
    exact hv0_norm
  have hv_toBC (x : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) v.1 x =
        toBoundedContinuous (le_refl 0) u.1 x := by
    have hfm : finiteFourierMeasure (by norm_num : (0 : ℝ) ≤ 2) v.1 =
        finiteFourierMeasure (le_refl 0) u.1 := by
      apply LocalComplexMeasure.ofComplexMeasure_injective
      rw [ofComplexMeasure_finiteFourierMeasure, ofComplexMeasure_finiteFourierMeasure]
      exact FourierRadon.fourierMeasure_val_eq_of_toDistribution_eq v.1 u.1 hv_dist
    rw [toBoundedContinuous_apply, toBoundedContinuous_apply, hfm]
  have hv_real (x : EuclideanSpace ℝ (Fin d)) :
      toBoundedContinuous (by norm_num : (0 : ℝ) ≤ 2) v.1 x =
        ((toBoundedContinuous (le_refl 0) u.1 x).re : ℂ) := by
    rw [hv_toBC x]
    apply Complex.ext
    · simp
    · simp [hreal x]
  refine ⟨v, hv_dist, hv_real, hv_norm, fun n hn => ?_⟩
  obtain ⟨uGrad, β, w, b, hufderiv, hnetderiv, herr⟩ := happrox v n hn
  simp_rw [hv_toBC] at hufderiv herr
  exact ⟨uGrad, β, w, b, hufderiv, hnetderiv, herr⟩

end Barron.Approximation

end
