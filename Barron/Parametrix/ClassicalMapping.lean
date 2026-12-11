module

public import Barron.Parametrix.ScaleMapping
public import Barron.Operator.RadonMapping
public import Barron.Operator.BesselMapping

/-!+# Actual classical PDOs in the analytic scale interface

The existing source symbol predicate constructs the bounded realization;
no operator mapping assumption is added. Bessel orders admit every scale
index through their proved exact isometries.
-/

@[expose] public noncomputable section

open scoped SchwartzMap

namespace Barron.Parametrix

open Operator Symbol FourierRadon Differential

variable {d : ℕ} {m ρ t : ℝ}
  {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ}

/-- Original symbol membership supplies the actual bounded scale map. -/
theorem mapsFourierRadon_classical
    (ha : IsFourierRadonSymbol m ρ a) (ht : |t| ≤ ρ) :
    MapsFourierRadon (classicalQuantizationDistributionCLM ha.1).toLinearMap (t + m) t := by
  obtain ⟨hclass, hρ, A, hA, hrep, hjet⟩ := ha
  obtain ⟨C, hC, hbound⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, ‖A ξ‖ ≤ C * weight m ξ := by
    simpa using hjet (fun _ => 0)
  obtain ⟨Q, hQ, _⟩ := exists_continuous_classicalQuantization_fourierRadon
    hclass hρ ht A hA.continuous hrep ⟨C, hC⟩ hbound
  exact ⟨Q, hQ⟩

/-- Every real Bessel order has its genuine bounded action at every real
scale index, with no finite moment window restriction. -/
theorem mapsFourierRadon_bessel (s m : ℝ) :
    MapsFourierRadon
      (classicalQuantizationDistributionCLM (isClassicalSymbol_weight (d := d) m)).toLinearMap
      (s + m) s :=
  ⟨(FourierRadon.besselEquiv s m).toLinearIsometry.toContinuousLinearMap,
    fun u => besselEquiv_toDistribution s m u⟩

end Barron.Parametrix

end
