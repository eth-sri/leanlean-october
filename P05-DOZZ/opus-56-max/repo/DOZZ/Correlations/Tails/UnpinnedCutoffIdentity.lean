module

public import DOZZ.Correlations.Tails.TransferredCompactTest
public import DOZZ.GMC.Assembly.CircleIntensity
public import DOZZ.GMC.Annulus.PositiveRoot
public import DOZZ.Statements.Complex.ComplexPolydisc
public import DOZZ.Statements.Hypergeom.PlanarDifferenceKernel

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DOZZ.Proofs

/-- The actual cutoff GMC integral, expressed against planar volume. -/
theorem regularized_integral_volume {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Distr} {Xc : Ω → ℂ → ℝ → ℝ} (hX : IsEquatorGFF P X) (hc : IsCircleAverage P X Xc) (γ r : ℝ) (ω : Ω) (f : ℂ → ℝ) :
     ∫ x, f x ∂regularizedGMC P Xc γ r ω  =
      ∫ x, f x * Real.exp (γ * Xc ω x r - γ ^ 2 / 2 * ∫ ω', Xc ω' x r ^ 2 ∂P) *
        normPlus x ^ (-4 : ℝ) ∂volume := by
  let  := hX.1
  have hV : Measurable  fun x : ℂ => ∫ ω', Xc ω' x r ^ 2 ∂P  := (((hc.1 r).comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right.measurable
  rw [regularizedGMC, integral_withDensity_eq_integral_toReal_smul (by
      have hC : Measurable  fun x : ℂ => Xc ω x r  :=
        (hc.1 r).comp (measurable_const.prodMk measurable_id)
      fun_prop [normPlus])
    (by simp)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _)
    (Real.rpow_nonneg (by unfold normPlus; positivity) _))]
  ring

end DOZZ.Proofs
