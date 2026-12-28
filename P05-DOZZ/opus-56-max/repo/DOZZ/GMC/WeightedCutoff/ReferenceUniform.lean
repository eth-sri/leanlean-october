module

public import DOZZ.GMC.SharpMoments.CutoffUIConvergenceAux
import Mathlib.Topology.Order.Compact
public import DOZZ.GMC.SharpMoments.InverseGamma
public import DOZZ.GMC.Annulus.HigherScales
public import DOZZ.GMC.FieldChaosConstantTrickConcave
public import DOZZ.GMC.FieldChaosConvexPower
public import DOZZ.GMC.Construction.RootedMarkedL1Limit
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.GMC.GmcRootedMeasure

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DOZZ.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}

/-- Convex cutoff moments increase with the coupling on sets with nonnegative covariance. -/
theorem regularizedGMC_convex_moment_le_of_gamma_le {X : Ω → Distr} (hX : IsEquatorGFF P X) {Xc : Ω → ℂ → ℝ → ℝ} (hXc : IsCircleAverage P X Xc) {γ g : ℝ} (r : ℝ) (hγ : 0 < γ) (hγg : γ ≤ g) {A : Set ℂ} (hA : MeasurableSet A) (hAtop : gmcReferenceMeasure A ≠ ⊤) (hnn : ∀ x ∈ A, ∀ y ∈ A, 0 ≤ ∫ ω, Xc ω x r * Xc ω y r ∂P) (hp : p ≤ 0 ∨ 1 ≤ p) :
    ∫⁻ ω,  regularizedGMC P Xc γ r ω A  ^ p ∂P ≤
      ∫⁻ ω,  regularizedGMC P Xc g r ω A  ^ p ∂P := by
  have hg  := lt_of_lt_of_le hγ hγg
  set c : ℝ := γ / g with hc
  have hc0  := div_nonneg hγ.le hg.le
  have hc1  := (div_le_one hg).mpr hγg
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  set ν : Measure ℂ := gmcReferenceMeasure.restrict A with hν
  have hνfin : IsFiniteMeasure ν := by
    rw [hν]
    exact isFiniteMeasure_restrict.mpr hAtop
  have hk := kahane_field_power_convex ν _ measurable_const g ⟨1, fun _ => le_rfl⟩ (circleAverage_smul_isCenteredGaussianField hX hXc r c) (circleAverage_isCenteredGaussianField hX hXc r) (by
      rw [show ν.prod ν = (gmcReferenceMeasure.prod gmcReferenceMeasure).restrict _ by
          have : IsFiniteMeasure gmcReferenceMeasure := ⟨gmcReferenceMeasure_univ_ne_top.lt_top⟩
          rw [hν, Measure.prod_restrict]]
      filter_upwards [ae_restrict_mem (hA.prod hA)] with q hq
      rw [show (fun ω => c * Xc ω q.1 r * (c * Xc ω q.2 r)) =
          fun ω => c ^ 2 * (Xc ω q.1 r * Xc ω q.2 r) by grind, integral_const_mul]
      have h0 := hnn q.1 hq.1 q.2 hq.2
      nlinarith) (by
      filter_upwards [] with x
      rw [show (fun ω => (c * Xc ..) ^ 2) = fun ω => c ^ 2 * Xc ω x r ^ 2 by grind, integral_const_mul]
      have h0 : 0 ≤ ∫ ω, Xc ω x r ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
      nlinarith) hp
  grind [regularizedGMC_apply_eq_fieldChaosMass_scaled]

/-- Lower nonnegative moments are bounded by the mass of the probability space plus a higher moment. -/
theorem lintegral_rpow_le_measure_add_larger_order {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) {q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
     ∫⁻ ω, ENNReal.rpow (f ω) p ∂P  ≤
      P Set.univ + ∫⁻ ω, ENNReal.rpow (f ω) q ∂P := by
  have hpoint ω : ENNReal.rpow (f ω) p ≤ 1 + ENNReal.rpow (f ω) q := by
    by_cases hω : f ω ≤ 1
    · exact (ENNReal.rpow_le_one hω hp).trans (by simp)
    · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge hω) hpq).trans (by simp)
  exact (lintegral_mono hpoint).trans_eq (by simp)

end DOZZ.Proofs
